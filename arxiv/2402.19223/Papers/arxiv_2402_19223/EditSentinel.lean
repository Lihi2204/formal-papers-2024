module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakashima, Dominik Köppl, Mitsuru
   Funakoshi, Shunsuke Inenaga, Hideo Bannai, "Edit and Alphabet-Ordering Sensitivity of
   Lex-parse", arXiv:2402.19223, https://arxiv.org/abs/2402.19223. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19223.EditParse
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Tactic.Linarith

/-!
# Sentinel Insertion Variant `I_{$,2k} = F''_{2k} · $ba` (`main.tex:601–606`)

This module proves the exact lex-parse of the sentinel-insertion family `I_{$,2k}` from Section 4
of *Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`) under standard Lean
axioms:

- `lexParseSize_editedFibInsSentinel`: for every `k ≥ 3` and `s < a < b`, the displayed parsing
  in `main.tex:605` has exact size `2k`.
- `lexParseSize_editedFibInsSentinel_six_ne_thirteen`: public disproof of the literal `2k + 1`
  count stated in `main.tex:603` (`v(I_{$,12}) = 12 ≠ 13`).

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

private theorem lcpLen_append_left_eq_v {α : Type*} [DecidableEq α] :
    ∀ (u x y : List α), List.lcpLen (u ++ x) (u ++ y) = u.length + List.lcpLen x y
  | [], x, y => by simp
  | c :: us, x, y => by
    simp only [List.cons_append, List.lcpLen_cons_cons_self, List.length_cons,
      lcpLen_append_left_eq_v us x y]
    omega

private theorem fib_sub_two_add_v {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  conv_lhs => rw [h1]
  rw [Nat.fib_add_two, h2]

private theorem lexStep_eq_one_of_lcp_le_one {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : i < w.length) (h : ∀ m < w.length, w.drop m < w.drop i →
      List.lcpLen (w.drop i) (w.drop m) ≤ 1) :
    lexStep w i = 1 := by
  have hlcp : lexLcp w i ≤ 1 := by
    cases hp : prevSuffixPos w i with
    | none =>
      have hmin := (prevSuffixPos_eq_none_iff hi).mp hp
      rw [lexLcp_eq_zero_of_min hi hmin]; omega
    | some j =>
      have hprev := (prevSuffixPos_eq_some_iff hi).mp hp
      rw [lexLcp_eq_of_isPrevSuffix hi hprev]
      exact h j hprev.lt_length hprev.drop_lt
  rw [lexStep_eq_max, max_eq_left hlcp]

/-! ## Sentinel Insertion Variant `I_{$,2k} = F''_{2k} · $ba` (`main.tex:601–606`) -/

theorem length_editedFibInsSentinel {α : Type*} (s a b : α) {k : ℕ} (hk : 3 ≤ k) :
    (editedFibInsSentinel s a b k).length = Nat.fib k + 1 := by
  have h2 : 2 ≤ Nat.fib k := fibWord_two_le_length hk
  simp only [editedFibInsSentinel_eq, List.length_append, length_dropLast2, length_fibWord,
    List.length_cons, List.length_nil]
  omega

/-- For `k ≥ 3`, `F_{2k}` ends with `[a, b, a, b, a]`. -/
private theorem fibWord_even_ends_with_ababa {α : Type*} (a b : α) :
    ∀ k, 3 ≤ k → [a, b, a, b, a] <:+ fibWord a b (2 * k)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by
    have hF6 : fibWord a b 6 = [a, b, a, a, b, a, b, a] := by
      rw [fibWord_add_three a b 3, fibWord_add_three a b 2, fibWord_add_three a b 1,
        fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
    exact ⟨[a, b, a], by rw [hF6]; rfl⟩
  | k + 4, _ => by
    have ih := fibWord_even_ends_with_ababa a b (k + 3) (by omega)
    have hstep : fibWord a b (2 * (k + 4)) =
        fibWord a b (2 * (k + 4) - 1) ++ fibWord a b (2 * (k + 3)) := by
      rw [fibWord_succ_succ a b (by omega), show 2 * (k + 4) - 2 = 2 * (k + 3) by omega]
    rw [hstep]; exact ih.trans (List.suffix_append _ _)

/-- Transfer of `IsPrevSuffix` from `T_{2k}` to `I_{$,2k} = F''_{2k} ++ [s, b, a]` when
`p, j < f_{2k} - 2` and both suffixes start with the same character (`w[p] = w[j]`). -/
theorem isPrevSuffix_editedFibInsSentinel_of_editedFibSub {α : Type*} [LinearOrder α]
    {s a b : α} (hsa : s < a) (hab : a < b) {k p j : ℕ} (hk : 3 ≤ k)
    (hp : p < Nat.fib (2 * k) - 2) (hj : j < Nat.fib (2 * k) - 2)
    (hhead : (dropLast2 (fibWord a b (2 * k)))[p]'(by simp; omega) =
      (dropLast2 (fibWord a b (2 * k)))[j]'(by simp; omega))
    (hprev : IsPrevSuffix (editedFibSub a b (2 * k)) p j) :
    IsPrevSuffix (editedFibInsSentinel s a b (2 * k)) p j := by
  let w := dropLast2 (fibWord a b (2 * k))
  let S := editedFibInsSentinel s a b (2 * k)
  have hw_len : w.length = Nat.fib (2 * k) - 2 := by simp [w]
  have hlenS : S.length = Nat.fib (2 * k) + 1 := length_editedFibInsSentinel s a b (by omega)
  have h2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
  have hmin_a : ∀ c ∈ w, a ≤ c := min_a_dropLast2_fibWord hab (2 * k)
  have hmin_s : ∀ c ∈ w, s < c := fun c hc ↦ lt_of_lt_of_le hsa (hmin_a c hc)
  have hT_eq : editedFibSub a b (2 * k) = w ++ List.replicate 2 a := by simp [w, editedFibSub_eq]
  have hS_eq : S = w ++ [s, b, a] := editedFibInsSentinel_eq s a b (2 * k)
  have hord : ∀ x y, x < w.length → y < w.length →
      (S.drop x < S.drop y ↔
       (editedFibSub a b (2 * k)).drop x < (editedFibSub a b (2 * k)).drop y) := by
    intro x y hx hy
    rw [hS_eq, hT_eq, append_sentinel_drop_lt_iff hmin_s hx hy,
      append_replicate_min_drop_lt_iff hmin_a 2 hx hy]
  have hw_bin : IsBinary a b w := ⟨fun c hc ↦ by
    rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take] at hc
    exact (isBinary_fibWord a b (2 * k)).mem c (List.mem_of_mem_take hc)⟩
  have hS_get_w : ∀ x (hx : x < w.length),
      S.drop x = w[x]'hx :: (w.drop (x + 1) ++ [s, b, a]) := by
    intro x hx
    rw [hS_eq, List.drop_append_of_le_length (le_of_lt hx), List.drop_eq_getElem_cons hx]; rfl
  have hS_lt_ba : ∀ x (hx : x < w.length), w[x]'hx = a → S.drop x < [b, a] := by
    intro x hx hxa; rw [hS_get_w x hx, hxa]; exact List.Lex.rel hab
  have hba_lt_S : ∀ x (hx : x < w.length), w[x]'hx = b → [b, a] < S.drop x := by
    intro x hx hxb
    rw [hS_get_w x hx, hxb]
    have hx1 : x + 1 < w.length := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx) with hlast | hlt
      · exfalso
        obtain ⟨u, hu⟩ := fibWord_even_ends_with_baba a b k hk
        have hw_u : w = u ++ [b, a] := by
          have h1 : fibWord a b (2 * k) = (u ++ [b, a]) ++ [b, a] := by
            rw [← hu]; simp [List.append_assoc]
          rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take, h1,
            List.length_append, List.length_cons, List.length_singleton, Nat.add_sub_cancel,
            List.take_left]
        have hulen : u.length = w.length - 2 := by
          have := congrArg List.length hw_u; simp at this; omega
        have h2_w : 2 ≤ w.length := by
          have hm6 := Nat.fib_mono (show 6 ≤ 2 * k by omega)
          have hf6 : Nat.fib 6 = 8 := by decide
          omega
        have hd1 : w.drop (w.length - 1) = [a] := by
          have hd2 : w.drop (w.length - 2) = [b, a] := by rw [← hulen, hw_u, List.drop_left]
          rw [show w.length - 1 = (w.length - 2) + 1 by omega, ← List.drop_drop, hd2]; rfl
        have hg := List.drop_eq_getElem_cons (l := w) (i := x) hx
        have hdx : w.drop x = [a] := by rw [show x = w.length - 1 by omega]; exact hd1
        rw [hdx] at hg; exact ne_of_lt hab ((List.cons.inj hg).1.trans hxb)
      · exact hlt
    have hxa : w[x + 1]'hx1 = a := by
      rcases hw_bin.mem _ (List.getElem_mem hx1) with ha1 | hb1
      · exact ha1
      · exfalso
        apply fibWord_no_bb (ne_of_lt hab) (2 * k)
        refine ⟨w.take x, w.drop (x + 2) ++ (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 2), ?_⟩
        have hd : w.drop x = b :: b :: w.drop (x + 2) := by
          rw [List.drop_eq_getElem_cons hx, hxb, List.drop_eq_getElem_cons hx1, hb1]
        have h1 : w = w.take x ++ [b, b] ++ w.drop (x + 2) := by
          calc w = w.take x ++ w.drop x := (List.take_append_drop x w).symm
            _ = w.take x ++ (b :: b :: w.drop (x + 2)) := by rw [hd]
            _ = w.take x ++ [b, b] ++ w.drop (x + 2) := by simp
        have h2 := List.take_append_drop (Nat.fib (2 * k) - 2) (fibWord a b (2 * k))
        rw [← length_fibWord a b (2 * k), ← dropLast2_eq_take, length_fibWord] at h2
        change w ++ (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 2) = fibWord a b (2 * k) at h2
        rw [h1] at h2; simpa [List.append_assoc] using h2
    rw [List.drop_eq_getElem_cons hx1, hxa, List.cons_append]
    cases hne : w.drop (x + 1 + 1) ++ [s, b, a] with
    | nil => simp at hne
    | cons _ _ => exact List.Lex.cons (List.Lex.cons List.Lex.nil)
  refine ⟨by rw [hlenS]; omega, (hord j p (by omega) (by omega)).mpr hprev.drop_lt,
    fun m hm hmlt ↦ ?_⟩
  rw [hlenS] at hm
  rcases lt_or_ge m w.length with hml | hmge
  · by_contra hgt; push Not at hgt
    have hmT := (hord m p hml (by omega)).mp hmlt
    have hgtT := (hord j m (by omega) hml).mp hgt
    exact not_lt_of_ge (hprev.max_lt m (by rw [length_editedFibSub a b (by omega)]; omega) hmT) hgtT
  · rcases (show m = w.length ∨ m = w.length + 1 ∨ m = w.length + 2 by omega) with
        rfl | rfl | rfl
    · have hd : S.drop w.length = [s, b, a] := by rw [hS_eq, List.drop_left]
      rw [hd, hS_get_w j (by omega)]
      exact le_of_lt (List.Lex.rel (hmin_s _ (List.getElem_mem _)))
    · have hd : S.drop (w.length + 1) = [b, a] := by
        rw [← List.drop_drop, show S.drop w.length = [s, b, a] by rw [hS_eq, List.drop_left]]; rfl
      rw [hd] at hmlt ⊢
      rcases hw_bin.mem _ (List.getElem_mem (by omega : p < w.length)) with hpa | hpb
      · exact absurd (lt_trans hmlt (hS_lt_ba p (by omega) hpa)) (lt_irrefl _)
      · have hjb : w[j]'(by omega) = b := hhead.symm.trans hpb
        exact le_of_lt (hba_lt_S j (by omega) hjb)
    · have hd : S.drop (w.length + 2) = [a] := by
        rw [← List.drop_drop, show S.drop w.length = [s, b, a] by rw [hS_eq, List.drop_left]]; rfl
      rw [hd, hS_get_w j (by omega)]
      rcases hw_bin.mem _ (List.getElem_mem (by omega : j < w.length)) with hja | hjb
      · rw [hja]
        cases hne : w.drop (j + 1) ++ [s, b, a] with
        | nil => simp at hne
        | cons _ _ => exact le_of_lt (List.Lex.cons List.Lex.nil)
      · rw [hjb]; exact le_of_lt (List.Lex.rel hab)

theorem lexStep_editedFibInsSentinel_zero {α : Type*} [LinearOrder α] {s a b : α}
    (hsa : s < a) (hab : a < b) {k : ℕ} (hk : 3 ≤ k) :
    lexStep (editedFibInsSentinel s a b (2 * k)) 0 = Nat.fib (2 * k - 1) - 2 := by
  let S := editedFibInsSentinel s a b (2 * k)
  let w := dropLast2 (fibWord a b (2 * k))
  have hlenS : S.length = Nat.fib (2 * k) + 1 := length_editedFibInsSentinel s a b (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have h3_1 : 3 ≤ Nat.fib (2 * k - 1) := by
    have hm5 := Nat.fib_mono (show 5 ≤ 2 * k - 1 by omega)
    have hf5 : Nat.fib 5 = 5 := by decide
    omega
  have hodd1 : ¬Even (2 * k - 1) := by intro ⟨t, ht⟩; omega
  have ⟨hd2_1, hF1_end, _⟩ := fibWord_fibG_split a b (2 * k - 1) (by omega)
  have hF1_full : fibWord a b (2 * k - 1) = dropLast2 (fibWord a b (2 * k - 1)) ++ [a, b] := by
    rw [dropLast2_eq_take, length_fibWord,
      ← show (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 2) = [a, b] by
        simpa [hodd1] using hF1_end, List.take_append_drop]
  have hw_0 : w = dropLast2 (fibWord a b (2 * k - 1)) ++
      ([a, b] ++ dropLast2 (fibWord a b (2 * k - 2))) := by
    have hF := fibWord_succ_succ a b (k := 2 * k) (by omega)
    have hd2 : w = fibWord a b (2 * k - 1) ++ dropLast2 (fibWord a b (2 * k - 2)) := by
      rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take, hF,
        List.length_append, length_fibWord, length_fibWord, List.take_append,
        List.take_of_length_le (by rw [length_fibWord]; omega), length_fibWord,
        show Nat.fib (2 * k - 1) + Nat.fib (2 * k - 2) - 2 - Nat.fib (2 * k - 1) =
          Nat.fib (2 * k - 2) - 2 by omega, dropLast2_eq_take, length_fibWord]
    conv_lhs => rw [hd2, hF1_full]
    simp [List.append_assoc]
  have hw_f2 : w.drop (Nat.fib (2 * k - 2)) = dropLast2 (fibWord a b (2 * k - 1)) := by
    have hF := fibWord_eq_fibWord_append_fibG a b (k := 2 * k) (by omega)
    have hlg : (fibG a b (2 * k - 1)).length = Nat.fib (2 * k - 1) := length_fibG a b (by omega)
    have hd2 : w = fibWord a b (2 * k - 2) ++ dropLast2 (fibG a b (2 * k - 1)) := by
      rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take, hF,
        List.length_append, length_fibWord, hlg, List.take_append,
        List.take_of_length_le (by rw [length_fibWord]; omega), length_fibWord,
        show Nat.fib (2 * k - 2) + Nat.fib (2 * k - 1) - 2 - Nat.fib (2 * k - 2) =
          Nat.fib (2 * k - 1) - 2 by omega, dropLast2_eq_take, hlg]
    rw [hd2, ← length_fibWord a b (2 * k - 2), List.drop_left, ← hd2_1]
  have hhead : w[0]'(by simp [w]; omega) = w[Nat.fib (2 * k - 2)]'(by simp [w]; omega) := by
    have hFa : [a] <+: dropLast2 (fibWord a b (2 * k - 1)) := by
      obtain ⟨t, ht⟩ := fibWord_prefix_le a b (j := 2) (k := 2 * k - 1) (by omega) (by omega)
      rw [dropLast2_eq_take, length_fibWord, ← ht, List.take_append,
        List.take_of_length_le (by simp [fibWord_two]; omega), fibWord_two]
      exact List.prefix_append _ _
    obtain ⟨t, ht⟩ := hFa
    have h1 : w[0]'(by simp [w]; omega) = a := by
      have hg := List.drop_eq_getElem_cons (l := w) (i := 0) (by simp [w]; omega)
      conv_lhs at hg => rw [List.drop_zero, hw_0, ← ht]
      exact (List.cons.inj hg).1.symm
    have h2 : w[Nat.fib (2 * k - 2)]'(by simp [w]; omega) = a := by
      have hg := List.drop_eq_getElem_cons (l := w) (i := Nat.fib (2 * k - 2)) (by simp [w]; omega)
      rw [hw_f2, ← ht] at hg; exact (List.cons.inj hg).1.symm
    rw [h1, h2]
  have hprev := isPrevSuffix_editedFibInsSentinel_of_editedFibSub hsa hab hk (by omega) (by omega)
    hhead (isPrevSuffix_editedFibSub_zero hab hk)
  have hlcp : lexLcp S 0 = Nat.fib (2 * k - 1) - 2 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenS]; omega) hprev, List.drop_zero]
    change S.lcpLen (S.drop (Nat.fib (2 * k - 2))) = Nat.fib (2 * k - 1) - 2
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
      List.drop_append_of_le_length (by simp [w]; omega), hw_f2]
    conv_lhs => rw [hw_0]
    rw [List.append_assoc, lcpLen_append_left_eq_v, length_dropLast2, length_fibWord]
    simp [List.lcpLen_cons_cons, ne_of_gt hsa]
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- Phrase `a · Y_i` of `I_{$,2k}` (`k ≥ 4`, `1 ≤ i ≤ k - 3`, `s < a < b`):
starting at `f_{2k} - f_{2i+4} - 2`, `lexStep = f_{2i+2}`. -/
theorem lexStep_editedFibInsSentinel_aY {α : Type*} [LinearOrder α] {s a b : α}
    (hsa : s < a) (hab : a < b) {k i : ℕ} (hk : 4 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 3) :
    lexStep (editedFibInsSentinel s a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 2) =
      Nat.fib (2 * i + 2) := by
  let S := editedFibInsSentinel s a b (2 * k)
  let w := dropLast2 (fibWord a b (2 * k))
  have hw_len : w.length = Nat.fib (2 * k) - 2 := by simp [w]
  have hlenS : S.length = Nat.fib (2 * k) + 1 := length_editedFibInsSentinel s a b (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add_v (k := 2 * k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add_v (k := 2 * k - 2) (by omega)
  have hfib_k3 := fib_sub_two_add_v (k := 2 * k - 3) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  rw [show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hfib_k2
  rw [show 2 * k - 3 - 2 = 2 * k - 5 by omega, show 2 * k - 3 - 1 = 2 * k - 4 by omega] at hfib_k3
  have h2i2 : 2 ≤ Nat.fib (2 * i + 2) := fibWord_two_le_length (by omega)
  have h2i4 : 2 ≤ Nat.fib (2 * i + 4) := fibWord_two_le_length (by omega)
  have h2k4 : 2 ≤ Nat.fib (2 * k - 4) := fibWord_two_le_length (by omega)
  have h2k5 : 2 ≤ Nat.fib (2 * k - 5) := fibWord_two_le_length (by omega)
  have hmono_i2 : Nat.fib (2 * i + 2) ≤ Nat.fib (2 * k - 4) := Nat.fib_mono (by omega)
  have hmono_i4 : Nat.fib (2 * i + 4) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
  let p1 := Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1
  let j1 := Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1
  have hp1_pos : 1 ≤ p1 := by omega
  have hj1_pos : 1 ≤ j1 := by omega
  have hp1_lt : p1 < w.length := by omega
  have hj1_lt : j1 < w.length := by omega
  have hw_bin : IsBinary a b w := ⟨fun c hc ↦ by
    rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take] at hc
    exact (isBinary_fibWord a b (2 * k)).mem c (List.mem_of_mem_take hc)⟩
  have hw_nobb : ¬([b, b] <:+: w) := fun ⟨u, v, huv⟩ ↦ by
    apply fibWord_no_bb (ne_of_lt hab) (2 * k)
    have h2 := List.take_append_drop (Nat.fib (2 * k) - 2) (fibWord a b (2 * k))
    rw [← length_fibWord a b (2 * k), ← dropLast2_eq_take, length_fibWord] at h2
    change w ++ (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 2) = fibWord a b (2 * k) at h2
    rw [← huv] at h2
    exact ⟨u, v ++ (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 2), by
      simpa [List.append_assoc] using h2⟩
  -- Both `w[p1] = b` and `w[j1] = b` (since `subY` starts with `b`).
  have hY_b : subY a b k i = b :: dropLast2 (fibWord a b (2 * i + 2)) :=
    subY_eq_cons_dropLast2 a b (k := k) hi1 (by omega)
  have hlen_Y : (subY a b k i).length = Nat.fib (2 * i + 2) - 1 := by rw [hY_b]; simp; omega
  have hS_X : subY a b k i ++ [b] <+: S.drop p1 := by
    have h1 := subX_eq_subY_append_subZ a b (k := k) hi1 (by omega)
    rw [subX_eq, subZ_eq_cons_sigSuf hab (by omega) (by omega)] at h1
    have hfib_i4 := fib_sub_two_add_v (k := 2 * i + 4) (by omega)
    rw [show 2 * i + 4 - 2 = 2 * i + 2 by omega, show 2 * i + 4 - 1 = 2 * i + 3 by omega] at hfib_i4
    have h2i3 : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
    have htk := congrArg (List.take (Nat.fib (2 * i + 2))) h1
    conv_lhs at htk =>
      rw [editedFibSub_eq, List.drop_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by
          rw [List.length_drop, length_dropLast2, length_fibWord]; omega)]
    have hR : (subY a b k i ++ (b :: sigSuf a b i ++ [a, a])).take (Nat.fib (2 * i + 2)) =
        subY a b k i ++ [b] := by
      rw [List.take_append, List.take_of_length_le (by omega), hlen_Y,
        show Nat.fib (2 * i + 2) - (Nat.fib (2 * i + 2) - 1) = 1 by omega]; rfl
    rw [hR] at htk
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
      List.drop_append_of_le_length (le_of_lt hp1_lt)]
    have hpw : subY a b k i ++ [b] <+: w.drop p1 := by
      rw [← htk]; exact List.take_prefix _ _
    exact hpw.trans (List.prefix_append _ _)
  have hS_prev1 : subY a b k i ++ [a] <+: S.drop j1 := by
    have h1 := editedFibSub_drop_subX_prev a b hk hi1 hik
    have htk := congrArg (List.take (Nat.fib (2 * i + 2))) h1
    conv_lhs at htk =>
      rw [editedFibSub_eq, List.drop_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by
          rw [List.length_drop, length_dropLast2, length_fibWord]; omega)]
    have hR : (subY a b k i ++ [a] ++
        (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k - 3) - 1)).take (Nat.fib (2 * i + 2)) =
        subY a b k i ++ [a] := by
      rw [List.take_left' (by simp [hlen_Y]; omega)]
    rw [hR] at htk
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
      List.drop_append_of_le_length (le_of_lt hj1_lt)]
    have hpw : subY a b k i ++ [a] <+: w.drop j1 := by
      rw [← htk]; exact List.take_prefix _ _
    exact hpw.trans (List.prefix_append _ _)
  have hw_p1_b : w[p1]'hp1_lt = b := by
    obtain ⟨t, ht⟩ := hS_X
    rw [hY_b] at ht
    have hg := List.drop_eq_getElem_cons (l := w) (i := p1) hp1_lt
    have hS_p1 : S.drop p1 = w[p1]'hp1_lt :: (w.drop (p1 + 1) ++ [s, b, a]) := by
      rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
        List.drop_append_of_le_length (le_of_lt hp1_lt), hg]; rfl
    rw [← ht] at hS_p1; exact (List.cons.inj hS_p1).1.symm
  have hw_j1_b : w[j1]'hj1_lt = b := by
    obtain ⟨t, ht⟩ := hS_prev1
    rw [hY_b] at ht
    have hg := List.drop_eq_getElem_cons (l := w) (i := j1) hj1_lt
    have hS_j1 : S.drop j1 = w[j1]'hj1_lt :: (w.drop (j1 + 1) ++ [s, b, a]) := by
      rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
        List.drop_append_of_le_length (le_of_lt hj1_lt), hg]; rfl
    rw [← ht] at hS_j1; exact (List.cons.inj hS_j1).1.symm
  have hprev1 : IsPrevSuffix S p1 j1 :=
    isPrevSuffix_editedFibInsSentinel_of_editedFibSub hsa hab (by omega)
      (by omega) (by omega) (by rw [hw_p1_b, hw_j1_b]) (isPrevSuffix_subX hab hk hi1 hik)
  -- Predecessor of any `b` in `w` (`x ≥ 1`) is `a`.
  have hpred_a : ∀ x (hx1 : 1 ≤ x) (hxl : x < w.length), w[x]'hxl = b →
      w[x - 1]'(by omega) = a := by
    intro x hx1 hxl hxb
    rcases hw_bin.mem _ (List.getElem_mem (by omega : x - 1 < w.length)) with ha1 | hb1
    · exact ha1
    · exfalso
      apply hw_nobb
      refine ⟨w.take (x - 1), w.drop (x + 1), ?_⟩
      have hd : w.drop (x - 1) = b :: b :: w.drop (x + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), hb1, show x - 1 + 1 = x by omega,
          List.drop_eq_getElem_cons hxl, hxb]
      calc w.take (x - 1) ++ [b, b] ++ w.drop (x + 1)
          = w.take (x - 1) ++ (b :: b :: w.drop (x + 1)) := by simp
        _ = w.take (x - 1) ++ w.drop (x - 1) := by rw [← hd]
        _ = w := List.take_append_drop (x - 1) w
  have hp0_a : w[p1 - 1]'(by omega) = a := hpred_a p1 hp1_pos hp1_lt hw_p1_b
  have hj0_a : w[j1 - 1]'(by omega) = a := hpred_a j1 hj1_pos hj1_lt hw_j1_b
  have hS_p0 : S.drop (p1 - 1) = a :: S.drop p1 := by
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
      List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.drop_eq_getElem_cons (by omega), hp0_a, show p1 - 1 + 1 = p1 by omega]; rfl
  have hS_j0 : S.drop (j1 - 1) = a :: S.drop j1 := by
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
      List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.drop_eq_getElem_cons (by omega), hj0_a, show j1 - 1 + 1 = j1 by omega]; rfl
  -- `-1` shift of `IsPrevSuffix S p1 j1` to `IsPrevSuffix S (p1 - 1) (j1 - 1)`:
  have hprev0 : IsPrevSuffix S (p1 - 1) (j1 - 1) := by
    refine ⟨by rw [hlenS]; omega,
      by rw [hS_p0, hS_j0]; exact List.Lex.cons hprev1.drop_lt, fun m hm hmlt ↦ ?_⟩
    rw [hS_p0] at hmlt
    rw [hS_j0]
    rw [hlenS] at hm
    rcases lt_or_ge m w.length with hml | hmge
    · have hSm : S.drop m = w[m]'hml :: S.drop (m + 1) := by
        rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
          List.drop_append_of_le_length (le_of_lt hml), List.drop_eq_getElem_cons hml,
          List.drop_append_of_le_length (by omega)]; rfl
      rw [hSm] at hmlt ⊢
      rcases hw_bin.mem _ (List.getElem_mem hml) with hma | hmb
      · rw [hma] at hmlt ⊢
        have hmt : S.drop (m + 1) < S.drop p1 := by
          cases hmlt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
        have hle := hprev1.max_lt (m + 1) (by rw [hlenS]; omega) hmt
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact le_of_lt (List.Lex.cons hlt)
        · rw [heq]
      · rw [hmb] at hmlt; exact absurd hmlt (not_lt_of_gt (List.Lex.rel hab))
    · rcases (show m = w.length ∨ m = w.length + 1 ∨ m = w.length + 2 by omega) with
          rfl | rfl | rfl
      · have hd : S.drop w.length = [s, b, a] := by
          rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k), List.drop_left]
        rw [hd]; exact le_of_lt (List.Lex.rel hsa)
      · have hd : S.drop (w.length + 1) = [b, a] := by
          rw [← List.drop_drop, show S.drop w.length = [s, b, a] by
            rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
              List.drop_left]]; rfl
        rw [hd] at hmlt; exact absurd hmlt (not_lt_of_gt (List.Lex.rel hab))
      · have hd : S.drop (w.length + 2) = [a] := by
          rw [← List.drop_drop, show S.drop w.length = [s, b, a] by
            rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
              List.drop_left]]; rfl
        rw [hd]
        cases hjne : S.drop j1 with
        | nil =>
          exfalso; have := congrArg List.length hjne
          simp [hlenS] at this; omega
        | cons _ _ => exact le_of_lt (List.Lex.cons List.Lex.nil)
  obtain ⟨rx, hrx⟩ := hS_X
  obtain ⟨rp, hrp⟩ := hS_prev1
  have hp_eq : p1 - 1 = Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 2 := by omega
  rw [hp_eq] at hprev0 hS_p0
  have hlcp : lexLcp S (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 2) = Nat.fib (2 * i + 2) := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenS]; omega) hprev0, hS_p0, hS_j0, ← hrx, ← hrp,
      List.lcpLen_cons_cons_self, List.append_assoc, List.append_assoc, lcpLen_append_left_eq_v,
      hlen_Y]
    simp only [List.cons_append, List.nil_append, List.lcpLen_cons_cons, ne_of_gt hab, ↓reduceIte]
    omega
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- Phrase `Z_{i-1}[..|Z_{i-1}| - 2]` of `I_{$,2k}` (`k ≥ 3`, `1 ≤ i ≤ k - 2`, `s < a < b`):
starting at `f_{2k} - f_{2i+3} - 2`, `lexStep = f_{2i+1}`. -/
theorem lexStep_editedFibInsSentinel_subZ {α : Type*} [LinearOrder α] {s a b : α}
    (hsa : s < a) (hab : a < b) {k i : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 2) :
    lexStep (editedFibInsSentinel s a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      Nat.fib (2 * i + 1) := by
  let S := editedFibInsSentinel s a b (2 * k)
  let w := dropLast2 (fibWord a b (2 * k))
  have hlenS : S.length = Nat.fib (2 * k) + 1 := length_editedFibInsSentinel s a b (by omega)
  have h2i1 : 2 ≤ Nat.fib (2 * i + 1) := fibWord_two_le_length (by omega)
  have h2i3 : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hmono13 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2k2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hw_b : ∀ j (hj : j ≤ k - 2),
      w[Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 2]'(by
        have := fibWord_two_le_length (k := 2 * j + 3) (by omega)
        have := Nat.fib_mono (show 2 * j + 3 ≤ 2 * k - 1 by omega)
        simp [w]; omega) = b := by
    intro j hj
    have h2j : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
    have hmj : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
    have hd := dropLast2_fibWord_even_drop_b_sigSuf hab hk hj
    have hg := List.drop_eq_getElem_cons (l := w)
      (i := Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 2) (by simp [w]; omega)
    rw [show w.drop _ = b :: sigSuf a b j from hd] at hg
    exact (List.cons.inj hg).1.symm
  have hhead : w[Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2]'(by simp [w]; omega) =
      w[Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2]'(by simp [w]; omega) := by
    rw [hw_b i hik]
    have h := hw_b (i - 1) (by omega)
    simpa [show 2 * (i - 1) + 3 = 2 * i + 1 by omega] using h.symm
  have hprev := isPrevSuffix_editedFibInsSentinel_of_editedFibSub hsa hab hk (by omega) (by omega)
    hhead (isPrevSuffix_subZ hab hk hi1 hik)
  have hS_Z : ∀ j, j ≤ k - 2 →
      S.drop (Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 2) = b :: sigSuf a b j ++ [s, b, a] := by
    intro j hj
    have h2j : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
    have hmj : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
      List.drop_append_of_le_length (by simp [w]; omega),
      dropLast2_fibWord_even_drop_b_sigSuf hab hk hj]
  have hZi := hS_Z i hik
  have hZi1 : S.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) =
      b :: sigSuf a b (i - 1) ++ [s, b, a] := by
    simpa [show 2 * (i - 1) + 3 = 2 * i + 1 by omega] using hS_Z (i - 1) (by omega)
  have hpref : sigSuf a b (i - 1) ++ [a, b] <+: sigSuf a b i := by
    have h1 := sigSuf_append_ab_prefix_phiPowA a b i hi1
    have h2 : phiPowA a b i <+: sigSuf a b i := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons]
      exact List.prefix_append _ _
    exact h1.trans h2
  obtain ⟨t, ht⟩ := hpref
  have hlcp : lexLcp S (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) = Nat.fib (2 * i + 1) := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenS]; omega) hprev, hZi, hZi1, ← ht,
      List.cons_append, List.cons_append, List.lcpLen_cons_cons_self,
      List.append_assoc, List.append_assoc, lcpLen_append_left_eq_v,
      length_sigSuf (ne_of_lt hab), show 2 * (i - 1) + 3 = 2 * i + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.lcpLen_cons_cons, ne_of_gt hsa, ↓reduceIte]
    omega
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- Final five phrases of `I_{$,2k}` (`k ≥ 3`, `s < a < b`):
`lexParseFrom I_{$,2k} (f_{2k} - 5) = [[a], [b, a], [s], [b], [a]]`, matching `main.tex:605`. -/
theorem lexParseFrom_editedFibInsSentinel_tail {α : Type*} [LinearOrder α] {s a b : α}
    (hsa : s < a) (hab : a < b) {k : ℕ} (hk : 3 ≤ k) :
    lexParseFrom (editedFibInsSentinel s a b (2 * k)) (Nat.fib (2 * k) - 5) =
      [[a], [b, a], [s], [b], [a]] := by
  let S := editedFibInsSentinel s a b (2 * k)
  let w := dropLast2 (fibWord a b (2 * k))
  have hw_len : w.length = Nat.fib (2 * k) - 2 := by simp [w]
  have hlenS : S.length = Nat.fib (2 * k) + 1 := length_editedFibInsSentinel s a b (by omega)
  have h5 : 5 ≤ Nat.fib (2 * k) := by
    have hm6 := Nat.fib_mono (show 6 ≤ 2 * k by omega)
    have hf6 : Nat.fib 6 = 8 := by decide
    omega
  obtain ⟨u, hu⟩ := fibWord_even_ends_with_ababa a b k hk
  have hw_u : w = u ++ [a, b, a] := by
    have h1 : fibWord a b (2 * k) = (u ++ [a, b, a]) ++ [b, a] := by
      rw [← hu]; simp [List.append_assoc]
    rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take, h1,
      List.length_append, List.length_cons, List.length_singleton, Nat.add_sub_cancel,
      List.take_left]
  have hS_u : u ++ [a, b, a, s, b, a] = S := by
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k), hw_u]
    simp [List.append_assoc]
  have hulen : u.length = Nat.fib (2 * k) - 5 := by
    have := congrArg List.length hS_u; simp [hlenS] at this; omega
  have hdrop5 : S.drop (Nat.fib (2 * k) - 5) = [a, b, a, s, b, a] := by
    rw [← hulen, ← hS_u, List.drop_left]
  have hdrop4 : S.drop (Nat.fib (2 * k) - 4) = [b, a, s, b, a] := by
    rw [show Nat.fib (2 * k) - 4 = (Nat.fib (2 * k) - 5) + 1 by omega, ← List.drop_drop, hdrop5]
    rfl
  have hdrop2 : S.drop (Nat.fib (2 * k) - 2) = [s, b, a] := by
    rw [show Nat.fib (2 * k) - 2 = (Nat.fib (2 * k) - 5) + 3 by omega, ← List.drop_drop, hdrop5]
    rfl
  have hdrop1 : S.drop (Nat.fib (2 * k) - 1) = [b, a] := by
    rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 5) + 4 by omega, ← List.drop_drop, hdrop5]
    rfl
  have hdrop0 : S.drop (Nat.fib (2 * k)) = [a] := by
    rw [show Nat.fib (2 * k) = (Nat.fib (2 * k) - 5) + 5 by omega, ← List.drop_drop, hdrop5]; rfl
  have hmin_a : ∀ c ∈ w, a ≤ c := min_a_dropLast2_fibWord hab (2 * k)
  have hmin_s : ∀ c ∈ w, s < c := fun c hc ↦ lt_of_lt_of_le hsa (hmin_a c hc)
  have hw_bin : IsBinary a b w := ⟨fun c hc ↦ by
    rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take] at hc
    exact (isBinary_fibWord a b (2 * k)).mem c (List.mem_of_mem_take hc)⟩
  -- Key helper: `S.drop (f_{2k} - 4)` is strictly smaller than every other `b`-suffix in `w`.
  have hmin_b_w : ∀ q (hq : q < w.length), w[q]'hq = b →
      S.drop (Nat.fib (2 * k) - 4) ≤ S.drop q := by
    intro q hq hqb
    have hT_min := (isExplicitAt_iff_min_with_head (by
      rw [length_editedFibSub a b (by omega)]; omega)).mp
      (isExplicitAt_editedFibSub_sub_four hab hk)
    have hTq : (editedFibSub a b (2 * k))[q]'(by
        rw [length_editedFibSub a b (by omega)]; omega) =
        (editedFibSub a b (2 * k))[Nat.fib (2 * k) - 4]'(by
          rw [length_editedFibSub a b (by omega)]; omega) := by
      have h1 : (editedFibSub a b (2 * k))[q]'(by
          rw [length_editedFibSub a b (by omega)]; omega) = w[q]'hq := by
        have hEq := congrArg (fun l ↦ l[q]?) (editedFibSub_eq a b (2 * k))
        rw [List.getElem?_eq_getElem (by rw [length_editedFibSub a b (by omega)]; omega),
          List.getElem?_append_left hq, List.getElem?_eq_getElem hq] at hEq
        exact Option.some.inj hEq
      have h2 : (editedFibSub a b (2 * k))[Nat.fib (2 * k) - 4]'(by
          rw [length_editedFibSub a b (by omega)]; omega) = b := by
        obtain ⟨u', hu'⟩ := editedFibSub_ends_with_baaa a b hk
        have hlenT := length_editedFibSub a b (k := 2 * k) (by omega)
        have hu'l : u'.length = Nat.fib (2 * k) - 4 := by
          have := congrArg List.length hu'
          simp only [List.length_append, List.length_cons, List.length_nil, hlenT] at this
          omega
        have hd : (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - 4) = [b, a, a, a] := by
          rw [← hu'l, ← hu', List.drop_left]
        have hg := List.drop_eq_getElem_cons (l := editedFibSub a b (2 * k))
          (i := Nat.fib (2 * k) - 4) (by rw [length_editedFibSub a b (by omega)]; omega)
        rw [hd] at hg; exact (List.cons.inj hg).1.symm
      rw [h1, hqb, h2]
    have hleT := hT_min q (by rw [length_editedFibSub a b (by omega)]; omega) hTq
    by_contra hlt; push Not at hlt
    rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
      append_sentinel_drop_lt_iff hmin_s hq (by omega)] at hlt
    have hltT : (editedFibSub a b (2 * k)).drop q <
        (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - 4) := by
      rw [show editedFibSub a b (2 * k) = w ++ List.replicate 2 a by simp [w, editedFibSub_eq],
        append_replicate_min_drop_lt_iff hmin_a 2 hq (by omega)]
      exact hlt
    exact not_lt_of_ge hleT hltT
  -- 1. At `f_{2k} - 5` (`[a, b, a, s, b, a]`): `lexStep = 1`.
  have hstep5 : lexStep S (Nat.fib (2 * k) - 5) = 1 := by
    refine lexStep_eq_one_of_lcp_le_one (by rw [hlenS]; omega) fun m hm hmlt ↦ ?_
    by_contra hgt; push Not at hgt
    have ⟨_, _, htk⟩ := List.le_lcpLen_iff.mp (show 2 ≤ List.lcpLen (S.drop (Nat.fib (2 * k) - 5))
      (S.drop m) by omega)
    rw [hdrop5] at htk
    have hpref2 : [a, b] <+: S.drop m := by
      rw [show ([a, b] : List α) = List.take 2 [a, b, a, s, b, a] from rfl, htk]
      exact List.take_prefix 2 (S.drop m)
    obtain ⟨r, hr⟩ := hpref2
    have hm_lt : m + 1 < w.length := by
      rcases lt_or_ge (m + 1) w.length with hlt | hge
      · exact hlt
      · exfalso
        rw [hlenS] at hm
        rcases (show m = w.length - 1 ∨ m = w.length ∨ m = w.length + 1 ∨ m = w.length + 2
          by omega) with rfl | rfl | rfl | rfl
        · have hd : S.drop (w.length - 1) = [a, s, b, a] := by
            rw [show w.length - 1 = (Nat.fib (2 * k) - 5) + 2 by omega, ← List.drop_drop, hdrop5]
            rfl
          rw [hd] at hr
          exact ne_of_lt (lt_trans hsa hab) (List.cons.inj (List.cons.inj hr).2).1.symm
        · have hd : S.drop w.length = [s, b, a] := by rw [hw_len]; exact hdrop2
          rw [hd] at hr; exact ne_of_lt hsa (List.cons.inj hr).1.symm
        · have hd : S.drop (w.length + 1) = [b, a] := by
            rw [show w.length + 1 = Nat.fib (2 * k) - 1 by omega]; exact hdrop1
          rw [hd] at hr; exact ne_of_lt hab (List.cons.inj hr).1
        · have hd : S.drop (w.length + 2) = [a] := by
            rw [show w.length + 2 = Nat.fib (2 * k) by omega]; exact hdrop0
          rw [hd] at hr; have := congrArg List.length hr; simp at this
    have hmb : w[m + 1]'hm_lt = b := by
      have hd : S.drop (m + 1) = b :: r := by rw [← List.drop_drop, ← hr]; rfl
      have hg := List.drop_eq_getElem_cons (l := w) (i := m + 1) hm_lt
      have hS1 : S.drop (m + 1) = w[m + 1]'hm_lt :: (w.drop (m + 2) ++ [s, b, a]) := by
        rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
          List.drop_append_of_le_length (le_of_lt hm_lt), hg]; rfl
      rw [hd] at hS1; exact (List.cons.inj hS1).1.symm
    have hSm_lt : S.drop (m + 1) < S.drop (Nat.fib (2 * k) - 4) := by
      rw [hdrop5, ← hr] at hmlt
      rw [hdrop4, show S.drop (m + 1) = b :: r by rw [← List.drop_drop, ← hr]; rfl]
      cases hmlt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
    exact not_lt_of_ge (hmin_b_w (m + 1) hm_lt hmb) hSm_lt
  -- 2. At `f_{2k} - 4` (`[b, a, s, b, a]`): previous suffix is `f_{2k} - 1` (`[b, a]`), `lcp = 2`!
  have hprev4 : IsPrevSuffix S (Nat.fib (2 * k) - 4) (Nat.fib (2 * k) - 1) := by
    refine ⟨by rw [hlenS]; omega,
      by rw [hdrop1, hdrop4]; exact List.Lex.cons (List.Lex.cons List.Lex.nil),
      fun m hm hmlt ↦ ?_⟩
    rw [hdrop1]
    rw [hlenS] at hm
    rcases lt_or_ge m w.length with hml | hmge
    · have hSm : S.drop m = w[m]'hml :: (w.drop (m + 1) ++ [s, b, a]) := by
        rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
          List.drop_append_of_le_length (le_of_lt hml), List.drop_eq_getElem_cons hml]; rfl
      rcases hw_bin.mem _ (List.getElem_mem hml) with hma | hmb
      · rw [hSm, hma]; exact le_of_lt (List.Lex.rel hab)
      · exact absurd hmlt (not_lt_of_ge (hmin_b_w m hml hmb))
    · rcases (show m = w.length ∨ m = w.length + 1 ∨ m = w.length + 2 by omega) with
          rfl | rfl | rfl
      · rw [hw_len, hdrop2]; exact le_of_lt (List.Lex.rel (lt_trans hsa hab))
      · rw [show w.length + 1 = Nat.fib (2 * k) - 1 by omega, hdrop1]
      · rw [show w.length + 2 = Nat.fib (2 * k) by omega, hdrop0]; exact le_of_lt (List.Lex.rel hab)
  have hstep4 : lexStep S (Nat.fib (2 * k) - 4) = 2 := by
    have hlcp : lexLcp S (Nat.fib (2 * k) - 4) = 2 := by
      rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenS]; omega) hprev4, hdrop4, hdrop1]
      simp [List.lcpLen_cons_cons_self]
    rw [lexStep_eq_max, hlcp]; rfl
  -- 3. At `f_{2k} - 2` (`[s, b, a]`): rank 0 -> `lexStep = 1`.
  have hstep2 : lexStep S (Nat.fib (2 * k) - 2) = 1 := by
    have hmin_s0 : ∀ m < S.length, S.drop (Nat.fib (2 * k) - 2) ≤ S.drop m := by
      intro m hm
      rw [hdrop2]
      rw [hlenS] at hm
      rcases lt_or_ge m w.length with hml | hmge
      · rw [show S = w ++ [s, b, a] from editedFibInsSentinel_eq s a b (2 * k),
          List.drop_append_of_le_length (le_of_lt hml), List.drop_eq_getElem_cons hml]
        exact le_of_lt (List.Lex.rel (hmin_s _ (List.getElem_mem hml)))
      · rcases (show m = w.length ∨ m = w.length + 1 ∨ m = w.length + 2 by omega) with
            rfl | rfl | rfl
        · rw [hw_len, hdrop2]
        · rw [show w.length + 1 = Nat.fib (2 * k) - 1 by omega, hdrop1]
          exact le_of_lt (List.Lex.rel (lt_trans hsa hab))
        · rw [show w.length + 2 = Nat.fib (2 * k) by omega, hdrop0]
          exact le_of_lt (List.Lex.rel hsa)
    rw [lexStep_eq_max, lexLcp_eq_zero_of_min (by rw [hlenS]; omega) hmin_s0]; rfl
  -- 4. At `f_{2k} - 1` (`[b, a]`): smallest `b`-suffix of `S` -> `lexStep = 1`.
  have hstep1 : lexStep S (Nat.fib (2 * k) - 1) = 1 := by
    have hexp : IsExplicitAt S (Nat.fib (2 * k) - 1) := by
      rw [isExplicitAt_iff_min_with_head (by rw [hlenS]; omega)]
      intro m hm hhead
      have hget1 : S[Nat.fib (2 * k) - 1]'(by rw [hlenS]; omega) = b := by
        have hg := List.drop_eq_getElem_cons (l := S) (i := Nat.fib (2 * k) - 1)
          (by rw [hlenS]; omega)
        rw [hdrop1] at hg; exact (List.cons.inj hg).1.symm
      rw [hget1] at hhead
      rw [hdrop1]
      rw [hlenS] at hm
      rcases lt_or_ge m w.length with hml | hmge
      · have hmb : w[m]'hml = b := by
          have hq := congrArg (fun l ↦ l[m]?) (editedFibInsSentinel_eq s a b (2 * k))
          rw [List.getElem?_eq_getElem (by rw [hlenS]; omega), List.getElem?_append_left hml,
            List.getElem?_eq_getElem hml] at hq
          exact (Option.some.inj hq).symm.trans hhead
        rw [← hdrop1]
        exact le_trans (le_of_lt hprev4.drop_lt) (hmin_b_w m hml hmb)
      · rcases (show m = w.length ∨ m = w.length + 1 ∨ m = w.length + 2 by omega) with
            rfl | rfl | rfl
        · exfalso
          have hg := List.drop_eq_getElem_cons (l := S) (i := w.length) (by rw [hlenS]; omega)
          conv_lhs at hg => rw [hw_len, hdrop2]
          exact ne_of_lt (lt_trans hsa hab) ((List.cons.inj hg).1.trans hhead)
        · rw [show w.length + 1 = Nat.fib (2 * k) - 1 by omega, hdrop1]
        · exfalso
          have hg := List.drop_eq_getElem_cons (l := S) (i := w.length + 2) (by rw [hlenS]; omega)
          conv_lhs at hg => rw [show w.length + 2 = Nat.fib (2 * k) by omega, hdrop0]
          exact ne_of_lt hab ((List.cons.inj hg).1.trans hhead)
    rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp).2]; rfl
  -- 5. At `f_{2k}` (`[a]`): last character -> `lexStep = 1`.
  have hstep0 : lexStep S (Nat.fib (2 * k)) = 1 := by
    have h1 := lexStep_le_remaining (w := S) (i := Nat.fib (2 * k)) (by rw [hlenS]; omega)
    have h2 := one_le_lexStep S (Nat.fib (2 * k))
    rw [hlenS] at h1; omega
  rw [lexParseFrom_of_lt (by rw [hlenS]; omega), hstep5, hdrop5,
    show Nat.fib (2 * k) - 5 + 1 = Nat.fib (2 * k) - 4 by omega,
    lexParseFrom_of_lt (by rw [hlenS]; omega), hstep4, hdrop4,
    show Nat.fib (2 * k) - 4 + 2 = Nat.fib (2 * k) - 2 by omega,
    lexParseFrom_of_lt (by rw [hlenS]; omega), hstep2, hdrop2,
    show Nat.fib (2 * k) - 2 + 1 = Nat.fib (2 * k) - 1 by omega,
    lexParseFrom_of_lt (by rw [hlenS]; omega), hstep1, hdrop1,
    show Nat.fib (2 * k) - 1 + 1 = Nat.fib (2 * k) by omega,
    lexParseFrom_of_lt (by rw [hlenS]; omega), hstep0, hdrop0,
    show Nat.fib (2 * k) + 1 = S.length by rw [hlenS],
    lexParseFrom_of_ge le_rfl]
  rfl

/-- Inductive tail of `lexParseFrom (editedFibInsSentinel s a b (2 * k))` starting at
`f_{2k} - f_{2i+4} - 2` (`0 ≤ i ≤ k - 3`), producing `2 * i + 5` phrases. -/
theorem length_lexParseFrom_editedFibInsSentinel_chain {α : Type*} [LinearOrder α] {s a b : α}
    (hsa : s < a) (hab : a < b) {k : ℕ} (hk : 3 ≤ k) :
    ∀ i, i ≤ k - 3 →
      (lexParseFrom (editedFibInsSentinel s a b (2 * k))
        (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 2)).length = 2 * i + 5 := by
  intro i
  induction i with
  | zero =>
    intro _
    have hf4 : Nat.fib (2 * 0 + 4) = 3 := by decide
    rw [hf4, show Nat.fib (2 * k) - 3 - 2 = Nat.fib (2 * k) - 5 by omega,
      lexParseFrom_editedFibInsSentinel_tail hsa hab hk]; rfl
  | succ i ih =>
    intro hik
    have hk4 : 4 ≤ k := by omega
    have hlenS := length_editedFibInsSentinel s a b (k := 2 * k) (by omega)
    have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
    have hfib_i4 := fib_sub_two_add_v (k := 2 * (i + 1) + 4) (by omega)
    have hfib_i3 := fib_sub_two_add_v (k := 2 * (i + 1) + 3) (by omega)
    rw [show 2 * (i + 1) + 4 - 2 = 2 * (i + 1) + 2 by omega,
      show 2 * (i + 1) + 4 - 1 = 2 * (i + 1) + 3 by omega] at hfib_i4
    rw [show 2 * (i + 1) + 3 - 2 = 2 * (i + 1) + 1 by omega,
      show 2 * (i + 1) + 3 - 1 = 2 * (i + 1) + 2 by omega] at hfib_i3
    have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
    have h2_i2 : 2 ≤ Nat.fib (2 * (i + 1) + 2) := fibWord_two_le_length (by omega)
    have h2_i1 : 2 ≤ Nat.fib (2 * (i + 1) + 1) := fibWord_two_le_length (by omega)
    have hmono : Nat.fib (2 * (i + 1) + 4) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
    have hstepA := lexStep_editedFibInsSentinel_aY hsa hab hk4 (i := i + 1) (by omega) (by omega)
    have hstepZ := lexStep_editedFibInsSentinel_subZ hsa hab hk (i := i + 1) (by omega) (by omega)
    rw [lexParseFrom_of_lt (by rw [hlenS]; omega), hstepA,
      show Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 4) - 2 + Nat.fib (2 * (i + 1) + 2) =
        Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 3) - 2 by omega,
      lexParseFrom_of_lt (by rw [hlenS]; omega), hstepZ,
      show Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 3) - 2 + Nat.fib (2 * (i + 1) + 1) =
        Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 2 by
        rw [show 2 * i + 4 = 2 * (i + 1) + 2 by omega]; omega,
      List.length_cons, List.length_cons, ih (by omega)]
    omega

/-- **Sentinel insertion exact lex-parse size (`main.tex:601–606`, repaired from `2k + 1` to
`2k`)**: for every `k ≥ 3` and `s < a < b`, the displayed parsing in `main.tex:605` of
`F''_{2k} · $ba` has exactly `1 + 2(k - 3) + 5 = 2k` phrases. -/
theorem lexParseSize_editedFibInsSentinel {α : Type*} [LinearOrder α] {s a b : α}
    (hsa : s < a) (hab : a < b) {k : ℕ} (hk : 3 ≤ k) :
    lexParseSize (editedFibInsSentinel s a b (2 * k)) = 2 * k := by
  have hlenS := length_editedFibInsSentinel s a b (k := 2 * k) (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  rw [lexParseSize_eq_length, lexParse_eq_from_zero,
    lexParseFrom_of_lt (by rw [hlenS]; omega),
    lexStep_editedFibInsSentinel_zero hsa hab hk, Nat.zero_add,
    show Nat.fib (2 * k - 1) - 2 = Nat.fib (2 * k) - Nat.fib (2 * (k - 3) + 4) - 2 by
      rw [show 2 * (k - 3) + 4 = 2 * k - 2 by omega]; omega,
    List.length_cons, length_lexParseFrom_editedFibInsSentinel_chain hsa hab hk (k - 3) le_rfl]
  omega

/-- **Disproof of the literal count `2k + 1` in `main.tex:603`**: for `k = 6` and any `s < a < b`,
`v(F''_{12} · $ba) = 12 ≠ 2 * 6 + 1 = 13`. -/
theorem lexParseSize_editedFibInsSentinel_six_ne_thirteen {α : Type*} [LinearOrder α]
    {s a b : α} (hsa : s < a) (hab : a < b) :
    lexParseSize (editedFibInsSentinel s a b (2 * 6)) ≠ 2 * 6 + 1 := by
  rw [lexParseSize_editedFibInsSentinel hsa hab (by omega)]
  omega

end Papers.arxiv_2402_19223

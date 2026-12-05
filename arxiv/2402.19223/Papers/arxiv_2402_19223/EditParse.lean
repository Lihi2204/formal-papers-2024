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

public import Papers.arxiv_2402_19223.EditLowerBounds
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Tactic.Linarith

/-!
# Lex-parse of Substituted Fibonacci Words `T_{2k}` (Lemma 12 and Theorem 3)

This module proves Lemma 12 and Theorem 3 from Section 4 of
*Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`) under standard Lean
axioms:

- **Lemma 12 (`lem:left-ref`, `main.tex:556`)**: `isPrevSuffix_subX`, `lexStep_subX` — the
  previous suffix of `X_i` in `T_{2k}` is `Y_i · a · maxsuf`.
- First phrase (`lexStep_editedFibSub_zero`), final three phrases
  (`lexParseFrom_editedFibSub_tail`), and inductive tail (`length_lexParseFrom_editedFibSub_subX`).
- **Theorem 3 (`thm:comp-sensitivity_LB`, `main.tex:293`)**: `lexParseSize_editedFibSub` and
  `exists_editDist_one_lexParseSize` — `ED(F_{2k}, T_{2k}) = 1` and `v(T_{2k}) = 2k - 2`.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Cslib.Algorithms.Lean.SuffixArray

private theorem append_lt_append_left_iff' {α : Type*} [LinearOrder α] :
    ∀ (u x y : List α), u ++ x < u ++ y ↔ x < y
  | [], _, _ => Iff.rfl
  | c :: us, x, y => by
    simp only [List.cons_append]
    have hcons : (c :: (us ++ x) < c :: (us ++ y)) ↔ (us ++ x < us ++ y) := by
      constructor
      · intro h; cases h with | rel hlt => exact absurd hlt (lt_irrefl _) | cons h => exact h
      · exact List.Lex.cons
    rw [hcons]
    exact append_lt_append_left_iff' us x y

private theorem lcpLen_append_left_eq' {α : Type*} [DecidableEq α] :
    ∀ (u x y : List α), List.lcpLen (u ++ x) (u ++ y) = u.length + List.lcpLen x y
  | [], x, y => by simp
  | c :: us, x, y => by
    simp only [List.cons_append, List.lcpLen_cons_cons_self, List.length_cons,
      lcpLen_append_left_eq' us x y]
    omega

private theorem isPrefix_of_prefix_of_le_of_le' {α : Type*} [LinearOrder α] {u x y z : List α}
    (hx : u <+: x) (hy : u <+: y) (hxz : x ≤ z) (hzy : z ≤ y) : u <+: z := by
  have hlcp_xy : u.length ≤ List.lcpLen x y := by
    rw [List.le_lcpLen_iff]
    refine ⟨hx.length_le, hy.length_le, ?_⟩
    obtain ⟨tx, rfl⟩ := hx; obtain ⟨ty, rfl⟩ := hy
    rw [List.take_left, List.take_left]
  have hlcp_xz : List.lcpLen x y ≤ List.lcpLen x z :=
    List.lcpLen_le_lcpLen_of_le_of_le_left hxz hzy
  have htake : x.take u.length = z.take u.length :=
    (List.le_lcpLen_iff.mp (le_trans hlcp_xy hlcp_xz)).2.2
  have hxu : x.take u.length = u := by obtain ⟨tx, rfl⟩ := hx; exact List.take_left
  rw [← hxu, htake]
  exact List.take_prefix _ _

private theorem le_of_isPrefix' {α : Type*} [LinearOrder α] {u v : List α} (h : u <+: v) :
    u ≤ v := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp
  | cons c cs =>
    exact le_of_lt (by simpa using (append_lt_append_left_iff' u [] (c :: cs)).mpr List.Lex.nil)

private theorem fib_sub_two_add' {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  conv_lhs => rw [h1]
  rw [Nat.fib_add_two, h2]

/-- Shared decomposition of the previous suffix of `X_i` in `T_{2k}`:
`T_{2k}.drop (f_{2k-3} - f_{2i+2} - 1) = Y_i ++ [a] ++ T_{2k}.drop (f_{2k-3} - 1)`. -/
theorem editedFibSub_drop_subX_prev {α : Type*} (a b : α)
    {k i : ℕ} (hk : 4 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 3) :
    (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1) =
      subY a b k i ++ [a] ++ (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k - 3) - 1) := by
  let T := editedFibSub a b (2 * k)
  have hfib_k := fib_sub_two_add' (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add' (k := 2 * k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add' (k := 2 * k - 2) (by omega)
  have hfib_k3 := fib_sub_two_add' (k := 2 * k - 3) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  rw [show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hfib_k2
  rw [show 2 * k - 3 - 2 = 2 * k - 5 by omega, show 2 * k - 3 - 1 = 2 * k - 4 by omega] at hfib_k3
  have h2i2 : 2 ≤ Nat.fib (2 * i + 2) := fibWord_two_le_length (by omega)
  have h2k4 : 2 ≤ Nat.fib (2 * k - 4) := fibWord_two_le_length (by omega)
  have h2k5 : 2 ≤ Nat.fib (2 * k - 5) := fibWord_two_le_length (by omega)
  have hmono_i2 : Nat.fib (2 * i + 2) ≤ Nat.fib (2 * k - 4) := Nat.fib_mono (by omega)
  have hF3_pref : fibWord a b (2 * k - 3) <+: dropLast2 (fibWord a b (2 * k)) := by
    obtain ⟨t, ht⟩ := fibWord_prefix_le a b (j := 2 * k - 3) (k := 2 * k) (by omega) (by omega)
    rw [dropLast2_eq_take, length_fibWord, ← ht, List.take_append,
      List.take_of_length_le (by rw [length_fibWord]; omega)]
    exact List.prefix_append _ _
  have hT_split : T = dropLast1 (fibWord a b (2 * k - 3)) ++ T.drop (Nat.fib (2 * k - 3) - 1) := by
    have htake : T.take (Nat.fib (2 * k - 3) - 1) = dropLast1 (fibWord a b (2 * k - 3)) := by
      obtain ⟨r, hr⟩ := hF3_pref
      rw [show T = dropLast2 (fibWord a b (2 * k)) ++ [a, a] from editedFibSub_eq a b (2 * k),
        ← hr, List.append_assoc,
        List.take_append_of_le_length (by rw [length_fibWord]; omega),
        dropLast1_eq_take, length_fibWord]
    rw [← htake, List.take_append_drop]
  have hodd3 : ¬Even (2 * k - 3) := by intro ⟨t, ht⟩; omega
  have ⟨hd2_3, hF3_end, _⟩ := fibWord_fibG_split a b (2 * k - 3) (by omega)
  have hF3_1 : dropLast1 (fibWord a b (2 * k - 3)) =
      dropLast2 (fibWord a b (2 * k - 3)) ++ [a] := by
    have h3_full : fibWord a b (2 * k - 3) = dropLast2 (fibWord a b (2 * k - 3)) ++ [a, b] := by
      rw [dropLast2_eq_take, length_fibWord,
        ← show (fibWord a b (2 * k - 3)).drop (Nat.fib (2 * k - 3) - 2) = [a, b] by
          simpa [hodd3] using hF3_end, List.take_append_drop]
    conv_lhs =>
      rw [dropLast1_eq_take, h3_full, List.length_append, List.length_cons, List.length_singleton,
        show (dropLast2 (fibWord a b (2 * k - 3))).length + 2 - 1 =
          (dropLast2 (fibWord a b (2 * k - 3))).length + 1 by omega,
        List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    rfl
  have hG3_d2 : dropLast2 (fibWord a b (2 * k - 3)) =
      fibWord a b (2 * k - 5) ++ dropLast2 (fibWord a b (2 * k - 4)) := by
    rw [hd2_3, dropLast2_eq_take, fibG_of_ge_three a b (by omega),
      show 2 * k - 3 - 2 = 2 * k - 5 by omega, show 2 * k - 3 - 1 = 2 * k - 4 by omega,
      List.length_append, length_fibWord, length_fibWord, List.take_append,
      List.take_of_length_le (by rw [length_fibWord]; omega), length_fibWord,
      show Nat.fib (2 * k - 5) + Nat.fib (2 * k - 4) - 2 - Nat.fib (2 * k - 5) =
        Nat.fib (2 * k - 4) - 2 by omega, dropLast2_eq_take, length_fibWord]
  have hYi_suf : subY a b k i <:+ dropLast2 (fibWord a b (2 * k - 3)) := by
    rw [subY_eq_cons_dropLast2 a b (k := k) hi1 (by omega), hG3_d2]
    rcases eq_or_lt_of_le hik with rfl | hilt
    · rw [show 2 * (k - 3) + 2 = 2 * k - 4 by omega]
      have hodd5 : ¬Even (2 * k - 5) := by intro ⟨t, ht⟩; omega
      have ⟨_, h5_end, _⟩ := fibWord_fibG_split a b (2 * k - 5) (by omega)
      have hd5 : (fibWord a b (2 * k - 5)).drop (Nat.fib (2 * k - 5) - 1) = [b] := by
        rw [show Nat.fib (2 * k - 5) - 1 = (Nat.fib (2 * k - 5) - 2) + 1 by omega,
          ← List.drop_drop, h5_end]; simp [hodd5]
      have hF5 : fibWord a b (2 * k - 5) =
          (fibWord a b (2 * k - 5)).take (Nat.fib (2 * k - 5) - 1) ++ [b] := by
        rw [← hd5, List.take_append_drop]
      exact ⟨(fibWord a b (2 * k - 5)).take (Nat.fib (2 * k - 5) - 1),
        by rw [hF5]; simp [List.append_assoc]⟩
    · obtain ⟨u, hu⟩ := cons_b_fibWord_even_suffix a b (r := i + 1) (k := k - 2)
        (by omega) (by omega)
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * (k - 2) = 2 * k - 4 by omega] at hu
      have hd : dropLast2 (fibWord a b (2 * k - 4)) =
          u ++ (b :: dropLast2 (fibWord a b (2 * i + 2))) := by
        rw [dropLast2_eq_take, ← hu, List.take_append]
        have hulen : u.length + Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * k - 4) := by
          have := congrArg List.length hu; simp only [List.length_append, List.length_cons,
            length_fibWord] at this; omega
        rw [List.take_of_length_le (by
          simp [List.length_append, List.length_cons, length_fibWord]; omega)]
        congr 1
        rw [show (u ++ b :: fibWord a b (2 * i + 2)).length - 2 - u.length =
          (Nat.fib (2 * i + 2) - 2) + 1 by
          simp only [List.length_append, List.length_cons, length_fibWord]; omega,
          List.take_succ_cons, dropLast2_eq_take, length_fibWord]
      exact ⟨fibWord a b (2 * k - 5) ++ u, by rw [hd, List.append_assoc]⟩
  obtain ⟨p, hp⟩ := hYi_suf
  have hlen_Y : (subY a b k i).length = Nat.fib (2 * i + 2) - 1 := by
    rw [subY_eq_cons_dropLast2 a b (k := k) hi1 (by omega)]; simp; omega
  have hplen : p.length = Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1 := by
    have := congrArg List.length hp
    simp only [List.length_append, length_dropLast2, length_fibWord, hlen_Y] at this
    omega
  change T.drop (Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1) =
    subY a b k i ++ [a] ++ T.drop (Nat.fib (2 * k - 3) - 1)
  conv_lhs => rw [hT_split, hF3_1, ← hp]
  rw [List.append_assoc, List.append_assoc, ← hplen, List.drop_left]
  simp [List.append_assoc]

/-! ## Lemma 12 (`lem:left-ref`) and Theorem 3 (`thm:comp-sensitivity_LB`) -/

/-- **Lemma 12 (`lem:left-ref`, `main.tex:556`)**: For `k ≥ 4`, `1 ≤ i ≤ k - 3`, and `a < b`,
the previous suffix of `X_i` in `T_{2k}` is `Y_i · a · maxsuf`, starting at 0-based position
`f_{2k-3} - f_{2i+2} - 1`. -/
theorem isPrevSuffix_subX {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 4 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 3) :
    IsPrevSuffix (editedFibSub a b (2 * k))
      (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1)
      (Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1) := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have hfib_k := fib_sub_two_add' (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add' (k := 2 * k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add' (k := 2 * k - 2) (by omega)
  have hfib_k3 := fib_sub_two_add' (k := 2 * k - 3) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  rw [show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hfib_k2
  rw [show 2 * k - 3 - 2 = 2 * k - 5 by omega, show 2 * k - 3 - 1 = 2 * k - 4 by omega] at hfib_k3
  have h2i2 : 2 ≤ Nat.fib (2 * i + 2) := fibWord_two_le_length (by omega)
  have h2i4 : 2 ≤ Nat.fib (2 * i + 4) := fibWord_two_le_length (by omega)
  have h2k4 : 2 ≤ Nat.fib (2 * k - 4) := fibWord_two_le_length (by omega)
  have h2k5 : 2 ≤ Nat.fib (2 * k - 5) := fibWord_two_le_length (by omega)
  have hmono_i2 : Nat.fib (2 * i + 2) ≤ Nat.fib (2 * k - 4) := Nat.fib_mono (by omega)
  have hmono_i4 : Nat.fib (2 * i + 4) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
  have hprev_eq : T.drop (Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1) =
      subY a b k i ++ [a] ++ T.drop (Nat.fib (2 * k - 3) - 1) :=
    editedFibSub_drop_subX_prev a b hk hi1 hik
  have hX_split : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) =
      subY a b k i ++ (b :: sigSuf a b i ++ [a, a]) := by
    have h1 := subX_eq_subY_append_subZ a b (k := k) hi1 (by omega)
    rw [subX_eq, subZ_eq_cons_sigSuf hab (by omega) (by omega)] at h1
    exact h1
  refine ⟨by rw [hlenT]; omega, ?_, fun m hm hmlt ↦ ?_⟩
  · rw [hprev_eq, hX_split, List.append_assoc, append_lt_append_left_iff']
    exact List.Lex.rel hab
  · rw [hprev_eq]
    rw [hX_split] at hmlt
    by_contra hgt; push Not at hgt
    have hpref_Y : subY a b k i <+: T.drop m :=
      isPrefix_of_prefix_of_le_of_le'
        (by rw [List.append_assoc]; exact List.prefix_append _ _)
        (List.prefix_append _ _) (le_of_lt hgt) (le_of_lt hmlt)
    obtain ⟨r, hr⟩ := hpref_Y
    have hlen_Y : (subY a b k i).length = Nat.fib (2 * i + 2) - 1 := by
      rw [subY_eq_cons_dropLast2 a b (k := k) hi1 (by omega)]; simp; omega
    have hmr_lt : m + (Nat.fib (2 * i + 2) - 1) < T.length := by
      rcases eq_or_lt_of_le (show m + (Nat.fib (2 * i + 2) - 1) ≤ T.length by
        have := congrArg List.length hr; simp [hlen_Y] at this; omega) with heq | hlt
      · exfalso
        have hr0 : r = [] := by
          have := congrArg List.length hr; simp [hlen_Y] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hr0; rw [List.append_nil] at hr
        rw [← hr, List.append_assoc] at hgt
        exact not_lt_of_ge (le_of_isPrefix' (List.prefix_append _ _)) hgt
      · exact hlt
    have hr_eq : r = T.drop (m + (Nat.fib (2 * i + 2) - 1)) := by
      rw [← List.drop_drop, ← hr, ← hlen_Y, List.drop_left]
    rw [← hr, List.append_assoc, append_lt_append_left_iff'] at hgt
    rw [← hr, append_lt_append_left_iff'] at hmlt
    rw [hr_eq, List.drop_eq_getElem_cons hmr_lt] at hgt hmlt
    rcases (isBinary_editedFibSub a b (2 * k)).mem _ (List.getElem_mem hmr_lt) with ha | hb
    · rw [ha] at hgt
      have htail_gt :
          T.drop (Nat.fib (2 * k - 3) - 1) < T.drop (m + (Nat.fib (2 * i + 2) - 1) + 1) := by
        cases hgt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
      have hmax := maxsuf_editedFibSub hab (by omega : 3 ≤ k)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmr_lt) with hlast | hlt1
      · rw [List.drop_eq_nil_of_le (le_of_eq hlast.symm)] at htail_gt
        cases hne : T.drop (Nat.fib (2 * k - 3) - 1) <;> rw [hne] at htail_gt <;> cases htail_gt
      · exact not_lt_of_ge (hmax _ hlt1) htail_gt
    · rw [hb] at hmlt
      have htail_lt : T.drop (m + (Nat.fib (2 * i + 2) - 1) + 1) < sigSuf a b i ++ [a, a] := by
        cases hmlt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
      let idx := m + (Nat.fib (2 * i + 2) - 1)
      have hidx_lt : idx < T.length := hmr_lt
      have hm1_lt : idx + 1 < T.length := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hidx_lt) with hlast | hlt
        · exfalso
          obtain ⟨u, hu⟩ := editedFibSub_ends_with_baaa a b (by omega : 3 ≤ k)
          change u ++ [b, a, a, a] = T at hu
          have hulen : u.length = T.length - 4 := by
            have := congrArg List.length hu; simp at this; omega
          have hdrop1 : T.drop (T.length - 1) = [a] := by
            have h4 : T.drop (T.length - 4) = [b, a, a, a] := by
              rw [← hulen, ← hu, List.drop_left]
            rw [show T.length - 1 = (T.length - 4) + 3 by rw [hlenT]; omega, ← List.drop_drop, h4]
            rfl
          have hg := List.drop_eq_getElem_cons (l := T) (i := idx) hidx_lt
          have hdi : T.drop idx = [a] := by rw [show idx = T.length - 1 by omega]; exact hdrop1
          rw [hdi] at hg
          exact ne_of_lt hab ((List.cons.inj hg).1.trans hb)
        · exact hlt
      have hnext_a : T[idx + 1]'hm1_lt = a := by
        rcases (isBinary_editedFibSub a b (2 * k)).mem _ (List.getElem_mem hm1_lt) with h1 | h2
        · exact h1
        · exfalso
          apply editedFibSub_no_bb (ne_of_lt hab) (2 * k)
          refine ⟨T.take idx, T.drop (idx + 2), ?_⟩
          have hd : T.drop idx = b :: b :: T.drop (idx + 2) := by
            rw [List.drop_eq_getElem_cons hidx_lt, List.drop_eq_getElem_cons hm1_lt, hb, h2]
          calc T.take idx ++ [b, b] ++ T.drop (idx + 2)
              = T.take idx ++ (b :: b :: T.drop (idx + 2)) := by simp
            _ = T.take idx ++ T.drop idx := by rw [← hd]
            _ = T := List.take_append_drop idx T
      have hsa := isSuffixArray_suffixArray T
      have ⟨hSA0, hSA1, hSAr⟩ := suffixArray_editedFibSub hab (k := k) (by omega)
      have hSA_i2 : (suffixArray T)[i + 2]'(by
          rw [hsa.length_eq, hlenT]; have := fib_two_mul_ge_add_one k (by omega); omega) =
          Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1 := by
        simpa [show 2 * (i + 2) - 1 = 2 * i + 3 by omega] using hSAr (i + 2) (by omega) (by omega)
      have hT_sig :
          T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1) = sigSuf a b i ++ [a, a] := by
        have h1 := @List.drop_drop _ 1 (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) T
        rw [show Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2 + 1 =
          Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1 by
          have := fibWord_two_le_length (k := 2 * i + 3) (by omega)
          have := Nat.fib_mono (show 2 * i + 3 ≤ 2 * k - 1 by omega); omega] at h1
        have hZ := subZ_eq_cons_sigSuf hab (k := k) (i := i) (by omega) (by omega)
        rw [subZ_eq] at hZ
        rw [← h1, show T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) = _ from hZ]; rfl
      obtain ⟨rk, hrk, hsrk⟩ := hsa.exists_getElem_eq hm1_lt
      have hrk_lt : rk < i + 2 := (hsa.lt_iff_drop_lt hrk (by
        rw [hsa.length_eq, hlenT]; have := fib_two_mul_ge_add_one k (by omega); omega)).mpr (by
        rw [hsrk, hSA_i2, hT_sig]; exact htail_lt)
      have hm_ge : Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 1 ≤ idx + 1 := by
        rcases (show rk = 0 ∨ rk = 1 ∨ (2 ≤ rk ∧ rk ≤ i + 1) by omega) with
            rfl | rfl | ⟨h2, hle⟩
        · rw [hSA0] at hsrk
          have := Nat.fib_mono (show 2 * i + 1 ≤ 2 * k by omega); omega
        · rw [hSA1] at hsrk
          have := fibWord_two_le_length (k := 2 * i + 1) (by omega)
          have := Nat.fib_mono (show 2 * i + 1 ≤ 2 * k by omega); omega
        · have h := hSAr rk h2 (by omega)
          rw [h] at hsrk
          have hmono := Nat.fib_mono (show 2 * rk - 1 ≤ 2 * i + 1 by omega)
          omega
      have hfib_i3 := fib_sub_two_add' (k := 2 * i + 3) (by omega)
      have hfib_i4 := fib_sub_two_add' (k := 2 * i + 4) (by omega)
      rw [show 2 * i + 3 - 2 = 2 * i + 1 by omega,
        show 2 * i + 3 - 1 = 2 * i + 2 by omega] at hfib_i3
      rw [show 2 * i + 4 - 2 = 2 * i + 2 by omega,
        show 2 * i + 4 - 1 = 2 * i + 3 by omega] at hfib_i4
      have hF2i2_eq : fibWord a b (2 * i + 2) = dropLast2 (fibWord a b (2 * i + 2)) ++ [b, a] := by
        have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * i + 2) (by omega)
        have hev : Even (2 * i + 2) := ⟨i + 1, by omega⟩
        rw [dropLast2_eq_take, length_fibWord,
          ← show (fibWord a b (2 * i + 2)).drop (Nat.fib (2 * i + 2) - 2) = [b, a] by
            simpa [hev] using h2, List.take_append_drop]
      have hF2i2_pref : b :: fibWord a b (2 * i + 2) <+: T.drop m := by
        have hY := subY_eq_cons_dropLast2 a b (k := k) hi1 (by omega)
        rw [← hr, hY, hr_eq, show m + (Nat.fib (2 * i + 2) - 1) = idx from rfl,
          List.drop_eq_getElem_cons hidx_lt, hb, List.drop_eq_getElem_cons hm1_lt, hnext_a]
        conv_lhs => rw [hF2i2_eq]
        exact ⟨T.drop (idx + 2), by simp [List.append_assoc]⟩
      let p0 := Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1
      have hp0_lt : p0 < m := by omega
      let q := m - p0
      have hq_ge : Nat.fib (2 * i + 2) ≤ q := by omega
      have hdrop_q : (editedFibSub a b (2 * i + 4)).drop (q - 1) = T.drop m := by
        have hX := subX_eq_cons_editedFibSub a b (k := k) hi1 (by omega)
        have h1 : (b :: editedFibSub a b (2 * i + 4)).drop q = T.drop m := by
          rw [← hX, subX_eq, List.drop_drop, show p0 + q = m by omega]
        rw [show q = (q - 1) + 1 by omega, List.drop_succ_cons] at h1
        exact h1
      have hocc_T : IsOccAt (fibWord a b (2 * i + 2)) (editedFibSub a b (2 * i + 4)) q := by
        have hdrop_q' : (editedFibSub a b (2 * i + 4)).drop q = T.drop (m + 1) := by
          rw [show q = (q - 1) + 1 by omega, ← List.drop_drop, hdrop_q, List.drop_drop]
        obtain ⟨u, hu⟩ := hF2i2_pref
        have hpref_q : fibWord a b (2 * i + 2) <+: (editedFibSub a b (2 * i + 4)).drop q := by
          rw [hdrop_q', ← List.drop_drop, ← hu]; exact ⟨u, rfl⟩
        exact ⟨by
          have := hpref_q.length_le
          rw [List.length_drop, length_fibWord, length_editedFibSub a b (by omega)] at this
          rw [length_fibWord, length_editedFibSub a b (by omega)]
          omega, hpref_q⟩
      have hmem := mem_occPositions.mpr hocc_T
      rw [show 2 * i + 2 = 2 * i + 4 - 2 by omega] at hmem
      rw [(occPositions_fibWord_in_editedFibSub (ne_of_lt hab) (by omega : 6 ≤ 2 * i + 4)).1,
        show 2 * i + 4 - 2 = 2 * i + 2 by omega] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hq_eq : q = Nat.fib (2 * i + 2) := by omega
      have hT_prev_a : (editedFibSub a b (2 * i + 4))[Nat.fib (2 * i + 2) - 1]'(by
          rw [length_editedFibSub a b (by omega)]; omega) = a := by
        have hpref : fibWord a b (2 * i + 2) <+: editedFibSub a b (2 * i + 4) := by
          obtain ⟨t, ht⟩ := fibWord_prefix_le a b (j := 2 * i + 2) (k := 2 * i + 4)
            (by omega) (by omega)
          have h2i1 : 2 ≤ Nat.fib (2 * i + 1) := fibWord_two_le_length (by omega)
          rw [editedFibSub_eq, dropLast2_eq_take, length_fibWord, ← ht, List.take_append,
            List.take_of_length_le (by rw [length_fibWord]; omega)]
          exact (List.prefix_append _ _).trans (List.prefix_append _ _)
        obtain ⟨t, ht⟩ := hpref
        have hget : (editedFibSub a b (2 * i + 4))[Nat.fib (2 * i + 2) - 1]'(by
            rw [length_editedFibSub a b (by omega)]; omega) =
            (fibWord a b (2 * i + 2))[Nat.fib (2 * i + 2) - 1]'(by rw [length_fibWord]; omega) := by
          have : (editedFibSub a b (2 * i + 4))[Nat.fib (2 * i + 2) - 1]'(by
              rw [length_editedFibSub a b (by omega)]; omega) =
              (fibWord a b (2 * i + 2) ++ t)[Nat.fib (2 * i + 2) - 1]'(by
                rw [ht, length_editedFibSub a b (by omega)]; omega) := by
            congr 1; exact ht.symm
          rw [this, List.getElem_append_left (by rw [length_fibWord]; omega)]
        rw [hget]
        have hd1 : (fibWord a b (2 * i + 2)).drop (Nat.fib (2 * i + 2) - 1) = [a] := by
          rw [hF2i2_eq, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
            length_dropLast2, length_fibWord,
            show Nat.fib (2 * i + 2) - 1 - (Nat.fib (2 * i + 2) - 2) = 1 by omega]; rfl
        have hg := List.drop_eq_getElem_cons (l := fibWord a b (2 * i + 2))
          (i := Nat.fib (2 * i + 2) - 1) (by rw [length_fibWord]; omega)
        rw [hd1] at hg; exact (List.cons.inj hg).1.symm
      have hT_prev_b : (editedFibSub a b (2 * i + 4))[Nat.fib (2 * i + 2) - 1]'(by
          rw [length_editedFibSub a b (by omega)]; omega) = b := by
        obtain ⟨u, hu⟩ := hF2i2_pref
        have hg := List.drop_eq_getElem_cons (l := editedFibSub a b (2 * i + 4))
          (i := Nat.fib (2 * i + 2) - 1) (by rw [length_editedFibSub a b (by omega)]; omega)
        have hd : (editedFibSub a b (2 * i + 4)).drop (Nat.fib (2 * i + 2) - 1) = T.drop m := by
          rw [← hq_eq]; exact hdrop_q
        rw [hd, ← hu] at hg
        exact (List.cons.inj hg).1.symm
      exact ne_of_lt hab (hT_prev_a.symm.trans hT_prev_b)

theorem lexStep_subX {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 4 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 3) :
    lexStep (editedFibSub a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) =
      Nat.fib (2 * i + 2) - 1 := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have h2i2 : 2 ≤ Nat.fib (2 * i + 2) := fibWord_two_le_length (by omega)
  have h2i4 : 2 ≤ Nat.fib (2 * i + 4) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 4) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add' (k := 2 * k) (by omega)
  have h2k1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have hprev := isPrevSuffix_subX hab hk hi1 hik
  have hX_split : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) =
      subY a b k i ++ (b :: sigSuf a b i ++ [a, a]) := by
    have h1 := subX_eq_subY_append_subZ a b (k := k) hi1 (by omega)
    rw [subX_eq, subZ_eq_cons_sigSuf hab (by omega) (by omega)] at h1
    exact h1
  have hlen_Y : (subY a b k i).length = Nat.fib (2 * i + 2) - 1 := by
    rw [subY_eq_cons_dropLast2 a b (k := k) hi1 (by omega)]; simp; omega
  have hprev_eq := editedFibSub_drop_subX_prev a b hk hi1 hik
  have hlcp : lexLcp T (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) = Nat.fib (2 * i + 2) - 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenT]; omega) hprev, hX_split, hprev_eq,
      List.append_assoc, lcpLen_append_left_eq', hlen_Y]
    simp [List.lcpLen_cons_cons, ne_of_gt hab]
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- Previous suffix of position `0` in `T_{2k}` (`k ≥ 3`, `a < b`) is `f_{2k-2}`. -/
theorem isPrevSuffix_editedFibSub_zero {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    IsPrevSuffix (editedFibSub a b (2 * k)) 0 (Nat.fib (2 * k - 2)) := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have hfib_k := fib_sub_two_add' (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hmono21 : Nat.fib (2 * k - 2) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hodd1 : ¬Even (2 * k - 1) := by intro ⟨t, ht⟩; omega
  have ⟨hd2_1, hF1_end, _⟩ := fibWord_fibG_split a b (2 * k - 1) (by omega)
  have hF1_b : fibWord a b (2 * k - 1) = dropLast1 (fibWord a b (2 * k - 1)) ++ [b] := by
    have hd1 : (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 1) = [b] := by
      rw [show Nat.fib (2 * k - 1) - 1 = (Nat.fib (2 * k - 1) - 2) + 1 by omega,
        ← List.drop_drop, hF1_end]; simp [hodd1]
    rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
  have hT_0 : T = dropLast1 (fibWord a b (2 * k - 1)) ++
      ([b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, a]) := by
    have hF : fibWord a b (2 * k) = fibWord a b (2 * k - 1) ++ fibWord a b (2 * k - 2) :=
      fibWord_succ_succ a b (by omega)
    have hd2 : dropLast2 (fibWord a b (2 * k)) =
        fibWord a b (2 * k - 1) ++ dropLast2 (fibWord a b (2 * k - 2)) := by
      rw [dropLast2_eq_take, hF, List.length_append, length_fibWord, length_fibWord,
        List.take_append, List.take_of_length_le (by rw [length_fibWord]; omega),
        length_fibWord, show Nat.fib (2 * k - 1) + Nat.fib (2 * k - 2) - 2 - Nat.fib (2 * k - 1) =
          Nat.fib (2 * k - 2) - 2 by omega, dropLast2_eq_take, length_fibWord]
    conv_lhs =>
      rw [show T = dropLast2 (fibWord a b (2 * k)) ++ [a, a] from editedFibSub_eq a b (2 * k),
        hd2, hF1_b]
    simp [List.append_assoc]
  have hT_f2 : T.drop (Nat.fib (2 * k - 2)) = dropLast1 (fibWord a b (2 * k - 1)) ++ [a] := by
    have hF := fibWord_eq_fibWord_append_fibG a b (k := 2 * k) (by omega)
    have hlg : (fibG a b (2 * k - 1)).length = Nat.fib (2 * k - 1) := length_fibG a b (by omega)
    have hd2 : dropLast2 (fibWord a b (2 * k)) =
        fibWord a b (2 * k - 2) ++ dropLast2 (fibG a b (2 * k - 1)) := by
      rw [dropLast2_eq_take, hF, List.length_append, length_fibWord, hlg, List.take_append,
        List.take_of_length_le (by rw [length_fibWord]; omega), length_fibWord,
        show Nat.fib (2 * k - 2) + Nat.fib (2 * k - 1) - 2 - Nat.fib (2 * k - 2) =
          Nat.fib (2 * k - 1) - 2 by omega, dropLast2_eq_take, hlg]
    have hF1_1 : dropLast1 (fibWord a b (2 * k - 1)) =
        dropLast2 (fibWord a b (2 * k - 1)) ++ [a] := by
      have hfull : fibWord a b (2 * k - 1) = dropLast2 (fibWord a b (2 * k - 1)) ++ [a, b] := by
        rw [dropLast2_eq_take, length_fibWord,
          ← show (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 2) = [a, b] by
            simpa [hodd1] using hF1_end, List.take_append_drop]
      conv_lhs =>
        rw [dropLast1_eq_take, hfull, List.length_append, List.length_cons, List.length_singleton,
          show (dropLast2 (fibWord a b (2 * k - 1))).length + 2 - 1 =
            (dropLast2 (fibWord a b (2 * k - 1))).length + 1 by omega,
          List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rfl
    rw [show T = dropLast2 (fibWord a b (2 * k)) ++ [a, a] from editedFibSub_eq a b (2 * k),
      hd2, List.append_assoc, ← length_fibWord a b (2 * k - 2), List.drop_left, ← hd2_1, hF1_1]
    simp [List.append_assoc]
  change IsPrevSuffix T 0 (Nat.fib (2 * k - 2))
  refine ⟨by rw [hlenT]; omega, ?_, fun m hm hmlt ↦ ?_⟩
  · rw [List.drop_zero, hT_f2]
    conv_rhs => rw [hT_0]
    rw [append_lt_append_left_iff']; exact List.Lex.rel hab
  · rw [hT_f2]
    rw [List.drop_zero] at hmlt
    by_contra hgt; push Not at hgt
    have hpref_x : dropLast1 (fibWord a b (2 * k - 1)) <+: T.drop m :=
      isPrefix_of_prefix_of_le_of_le' (List.prefix_append _ _)
        (by rw [hT_0]; exact List.prefix_append _ _) (le_of_lt hgt) (le_of_lt hmlt)
    obtain ⟨r, hr⟩ := hpref_x
    have hlen_x : (dropLast1 (fibWord a b (2 * k - 1))).length = Nat.fib (2 * k - 1) - 1 := by
      simp
    have hmr_lt : m + (Nat.fib (2 * k - 1) - 1) < T.length := by
      rcases eq_or_lt_of_le (show m + (Nat.fib (2 * k - 1) - 1) ≤ T.length by
        have := congrArg List.length hr; simp [hlen_x] at this; omega) with heq | hlt
      · exfalso
        have hr0 : r = [] := by
          have := congrArg List.length hr; simp [hlen_x] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hr0; rw [List.append_nil] at hr
        rw [← hr] at hgt
        exact not_lt_of_ge (le_of_isPrefix' (List.prefix_append _ _)) hgt
      · exact hlt
    have hr_eq : r = T.drop (m + (Nat.fib (2 * k - 1) - 1)) := by
      rw [← List.drop_drop, ← hr, ← hlen_x, List.drop_left]
    rw [← hr, append_lt_append_left_iff'] at hgt
    conv at hmlt => rhs; rw [hT_0]
    rw [← hr, append_lt_append_left_iff'] at hmlt
    have hmlt_r := hmlt
    rw [hr_eq, List.drop_eq_getElem_cons hmr_lt] at hgt hmlt
    rcases (isBinary_editedFibSub a b (2 * k)).mem _ (List.getElem_mem hmr_lt) with ha | hb
    · obtain ⟨u, hu⟩ := fibWord_odd_ends_with_aab a b (m := 2 * k - 1) (by omega) hodd1
      have hF1_aa : dropLast1 (fibWord a b (2 * k - 1)) = u ++ [a, a] := by
        rw [dropLast1_eq_take, hu, List.length_append, List.length_cons, List.length_cons,
          List.length_singleton, show u.length + 3 - 1 = u.length + 2 by omega,
          List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
      have hulen : u.length = Nat.fib (2 * k - 1) - 3 := by
        have := congrArg List.length hF1_aa; simp at this; omega
      have h3_1 : 3 ≤ Nat.fib (2 * k - 1) := by
        have hmono5 := Nat.fib_mono (show 5 ≤ 2 * k - 1 by omega)
        have hf5 : Nat.fib 5 = 5 := by decide
        omega
      have haaa : IsOccAt [a, a, a] T (m + u.length) := by
        have hd : T.drop (m + u.length) =
            a :: a :: a :: T.drop (m + (Nat.fib (2 * k - 1) - 1) + 1) := by
          rw [← List.drop_drop, ← hr, hF1_aa, List.append_assoc, List.drop_left, hr_eq,
            List.drop_eq_getElem_cons hmr_lt, ha]; rfl
        exact ⟨by
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_cons, List.length_nil] at this ⊢
          omega, ⟨_, by rw [hd]; rfl⟩⟩
      have hm_eq := editedFibSub_aaa_unique (ne_of_lt hab) hk haaa
      have hm_f2 : m = Nat.fib (2 * k - 2) := by omega
      rw [hm_f2, hT_f2] at hr
      rw [hr_eq, List.drop_eq_getElem_cons hmr_lt, ha] at hr
      have hnil := List.append_cancel_left hr
      have hcons := (List.cons.inj hnil).2
      rw [ha, hcons] at hgt; exact lt_irrefl _ hgt
    · have hm0 : 0 < m := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
        · exfalso
          rw [List.drop_zero] at hr
          have hr_tail := List.append_cancel_left (hr.trans hT_0)
          rw [hr_tail] at hmlt_r
          exact lt_irrefl _ hmlt_r
        · exact hpos
      have hF1_pref : fibWord a b (2 * k - 1) <+: T.drop m := by
        rw [← hr, hr_eq, List.drop_eq_getElem_cons hmr_lt, hb]
        conv_lhs => rw [hF1_b]
        exact ⟨T.drop (m + (Nat.fib (2 * k - 1) - 1) + 1), by simp [List.append_assoc]⟩
      have hlen_m : m + Nat.fib (2 * k - 1) ≤ Nat.fib (2 * k) := by
        have := hF1_pref.length_le; rw [List.length_drop, hlenT, length_fibWord] at this; omega
      have hF2_occ : IsOccAt (fibWord a b (2 * k - 2)) T m :=
        ⟨by rw [hlenT, length_fibWord]; omega,
          (fibWord_prefix_le a b (j := 2 * k - 2) (k := 2 * k - 1) (by omega)
            (by omega)).trans hF1_pref⟩
      have hmem := mem_occPositions.mpr hF2_occ
      rw [(occPositions_fibWord_in_editedFibSub (ne_of_lt hab) (by omega : 6 ≤ 2 * k)).1] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hm_f2 : m = Nat.fib (2 * k - 2) := by omega
      have hget : T.drop (m + (Nat.fib (2 * k - 1) - 1)) = [a] := by
        rw [← List.drop_drop, hm_f2, hT_f2, ← hlen_x, List.drop_left]
      rw [List.drop_eq_getElem_cons hmr_lt, hb] at hget
      exact ne_of_lt hab (List.cons.inj hget).1.symm

/-- First phrase of `T_{2k}` (`k ≥ 3`, `a < b`): `lexStep T_{2k} 0 = f_{2k-1} - 1`. -/
theorem lexStep_editedFibSub_zero {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexStep (editedFibSub a b (2 * k)) 0 = Nat.fib (2 * k - 1) - 1 := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have hfib_k := fib_sub_two_add' (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hodd1 : ¬Even (2 * k - 1) := by intro ⟨t, ht⟩; omega
  have ⟨hd2_1, hF1_end, _⟩ := fibWord_fibG_split a b (2 * k - 1) (by omega)
  have hF1_b : fibWord a b (2 * k - 1) = dropLast1 (fibWord a b (2 * k - 1)) ++ [b] := by
    have hd1 : (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 1) = [b] := by
      rw [show Nat.fib (2 * k - 1) - 1 = (Nat.fib (2 * k - 1) - 2) + 1 by omega,
        ← List.drop_drop, hF1_end]; simp [hodd1]
    rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
  have hT_0 : T = dropLast1 (fibWord a b (2 * k - 1)) ++
      ([b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, a]) := by
    have hF : fibWord a b (2 * k) = fibWord a b (2 * k - 1) ++ fibWord a b (2 * k - 2) :=
      fibWord_succ_succ a b (by omega)
    have hd2 : dropLast2 (fibWord a b (2 * k)) =
        fibWord a b (2 * k - 1) ++ dropLast2 (fibWord a b (2 * k - 2)) := by
      rw [dropLast2_eq_take, hF, List.length_append, length_fibWord, length_fibWord,
        List.take_append, List.take_of_length_le (by rw [length_fibWord]; omega),
        length_fibWord, show Nat.fib (2 * k - 1) + Nat.fib (2 * k - 2) - 2 - Nat.fib (2 * k - 1) =
          Nat.fib (2 * k - 2) - 2 by omega, dropLast2_eq_take, length_fibWord]
    conv_lhs =>
      rw [show T = dropLast2 (fibWord a b (2 * k)) ++ [a, a] from editedFibSub_eq a b (2 * k),
        hd2, hF1_b]
    simp [List.append_assoc]
  have hT_f2 : T.drop (Nat.fib (2 * k - 2)) = dropLast1 (fibWord a b (2 * k - 1)) ++ [a] := by
    have hF := fibWord_eq_fibWord_append_fibG a b (k := 2 * k) (by omega)
    have hlg : (fibG a b (2 * k - 1)).length = Nat.fib (2 * k - 1) := length_fibG a b (by omega)
    have hd2 : dropLast2 (fibWord a b (2 * k)) =
        fibWord a b (2 * k - 2) ++ dropLast2 (fibG a b (2 * k - 1)) := by
      rw [dropLast2_eq_take, hF, List.length_append, length_fibWord, hlg, List.take_append,
        List.take_of_length_le (by rw [length_fibWord]; omega), length_fibWord,
        show Nat.fib (2 * k - 2) + Nat.fib (2 * k - 1) - 2 - Nat.fib (2 * k - 2) =
          Nat.fib (2 * k - 1) - 2 by omega, dropLast2_eq_take, hlg]
    have hF1_1 : dropLast1 (fibWord a b (2 * k - 1)) =
        dropLast2 (fibWord a b (2 * k - 1)) ++ [a] := by
      have hfull : fibWord a b (2 * k - 1) = dropLast2 (fibWord a b (2 * k - 1)) ++ [a, b] := by
        rw [dropLast2_eq_take, length_fibWord,
          ← show (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 2) = [a, b] by
            simpa [hodd1] using hF1_end, List.take_append_drop]
      conv_lhs =>
        rw [dropLast1_eq_take, hfull, List.length_append, List.length_cons, List.length_singleton,
          show (dropLast2 (fibWord a b (2 * k - 1))).length + 2 - 1 =
            (dropLast2 (fibWord a b (2 * k - 1))).length + 1 by omega,
          List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      rfl
    rw [show T = dropLast2 (fibWord a b (2 * k)) ++ [a, a] from editedFibSub_eq a b (2 * k),
      hd2, List.append_assoc, ← length_fibWord a b (2 * k - 2), List.drop_left, ← hd2_1, hF1_1]
    simp [List.append_assoc]
  have hprev0 : IsPrevSuffix T 0 (Nat.fib (2 * k - 2)) := isPrevSuffix_editedFibSub_zero hab hk
  have hlcp0 : lexLcp T 0 = Nat.fib (2 * k - 1) - 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenT]; omega) hprev0, List.drop_zero, hT_f2]
    conv_lhs => rw [hT_0]
    rw [lcpLen_append_left_eq', length_dropLast1, length_fibWord]
    simp [List.lcpLen_cons_cons, ne_of_gt hab]
  change lexStep T 0 = Nat.fib (2 * k - 1) - 1
  rw [lexStep_eq_max, hlcp0, max_eq_right (by omega)]

/-- Position `f_{2k} - 4` in `T_{2k}` (`[b, a, a, a]`) is the lexicographically smallest
`b`-suffix of `T_{2k}`, hence an explicit phrase (`IsExplicitAt`). -/
theorem isExplicitAt_editedFibSub_sub_four {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    IsExplicitAt (editedFibSub a b (2 * k)) (Nat.fib (2 * k) - 4) := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have h4 : 4 ≤ Nat.fib (2 * k) := by
    have hmono6 := Nat.fib_mono (show 6 ≤ 2 * k by omega)
    have hf6 : Nat.fib 6 = 8 := by decide
    omega
  obtain ⟨u, hu⟩ := editedFibSub_ends_with_baaa a b hk
  change u ++ [b, a, a, a] = T at hu
  have hulen : u.length = Nat.fib (2 * k) - 4 := by
    have := congrArg List.length hu; simp [hlenT] at this; omega
  have hdrop4 : T.drop (Nat.fib (2 * k) - 4) = [b, a, a, a] := by rw [← hulen, ← hu, List.drop_left]
  have hdrop3 : T.drop (Nat.fib (2 * k) - 3) = [a, a, a] := by
    rw [show Nat.fib (2 * k) - 3 = (Nat.fib (2 * k) - 4) + 1 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hdrop2 : T.drop (Nat.fib (2 * k) - 2) = [a, a] := by
    rw [show Nat.fib (2 * k) - 2 = (Nat.fib (2 * k) - 4) + 2 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hdrop1 : T.drop (Nat.fib (2 * k) - 1) = [a] := by
    rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 4) + 3 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hsa := isSuffixArray_suffixArray T
  have ⟨hSA0, hSA1, hSAr⟩ := suffixArray_editedFibSub hab (k := k) (by omega)
  have hSA2 : (suffixArray T)[2]'(by rw [hsa.length_eq, hlenT]; omega) = Nat.fib (2 * k) - 3 := by
    have h := hSAr 2 le_rfl (by omega)
    have hf3 : Nat.fib (2 * 2 - 1) = 2 := by decide
    rw [hf3, show Nat.fib (2 * k) - 2 - 1 = Nat.fib (2 * k) - 3 by omega] at h
    exact h
  rw [isExplicitAt_iff_min_with_head (by rw [hlenT]; omega)]
  intro m hm hhead
  have hget4 : T[Nat.fib (2 * k) - 4]'(by rw [hlenT]; omega) = b := by
    have hg := List.drop_eq_getElem_cons (l := T) (i := Nat.fib (2 * k) - 4)
      (by rw [hlenT]; omega)
    rw [hdrop4] at hg; exact (List.cons.inj hg).1.symm
  rw [hget4] at hhead
  have hm_lt3 : m + 1 < Nat.fib (2 * k) - 2 := by
    rcases lt_or_ge m (Nat.fib (2 * k) - 3) with hlt | hge
    · omega
    · exfalso
      rcases (show m = Nat.fib (2 * k) - 3 ∨ m = Nat.fib (2 * k) - 2 ∨ m = Nat.fib (2 * k) - 1
        by rw [hlenT] at hm; omega) with rfl | rfl | rfl
      · have hg := List.drop_eq_getElem_cons (l := T) (i := Nat.fib (2 * k) - 3) hm
        rw [hdrop3] at hg; exact ne_of_lt hab ((List.cons.inj hg).1.trans hhead)
      · have hg := List.drop_eq_getElem_cons (l := T) (i := Nat.fib (2 * k) - 2) hm
        rw [hdrop2] at hg; exact ne_of_lt hab ((List.cons.inj hg).1.trans hhead)
      · have hg := List.drop_eq_getElem_cons (l := T) (i := Nat.fib (2 * k) - 1) hm
        rw [hdrop1] at hg; exact ne_of_lt hab ((List.cons.inj hg).1.trans hhead)
  obtain ⟨rk, hrk, hsrk⟩ := hsa.exists_getElem_eq (by rw [hlenT]; omega : m + 1 < T.length)
  have hrk_ge2 : 2 ≤ rk := by
    by_contra hlt; push Not at hlt
    rcases (show rk = 0 ∨ rk = 1 by omega) with rfl | rfl
    · rw [hSA0] at hsrk; omega
    · rw [hSA1] at hsrk; omega
  have hle_tail : [a, a, a] ≤ T.drop (m + 1) := by
    rw [← hdrop3, ← hSA2, ← hsrk]
    rcases eq_or_lt_of_le hrk_ge2 with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hsa.drop_lt_drop hlt hrk)
  rw [hdrop4, List.drop_eq_getElem_cons hm, hhead]
  rcases lt_or_eq_of_le hle_tail with hlt | heq
  · exact le_of_lt (List.Lex.cons hlt)
  · rw [heq]

/-- Last three phrases of `T_{2k}` (`k ≥ 3`, `a < b`):
`lexParseFrom T_{2k} (f_{2k} - 4) = [[b], [a, a], [a]]`. -/
theorem lexParseFrom_editedFibSub_tail {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexParseFrom (editedFibSub a b (2 * k)) (Nat.fib (2 * k) - 4) = [[b], [a, a], [a]] := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have h4 : 4 ≤ Nat.fib (2 * k) := by
    have hmono6 := Nat.fib_mono (show 6 ≤ 2 * k by omega)
    have hf6 : Nat.fib 6 = 8 := by decide
    omega
  obtain ⟨u, hu⟩ := editedFibSub_ends_with_baaa a b hk
  change u ++ [b, a, a, a] = T at hu
  have hulen : u.length = Nat.fib (2 * k) - 4 := by
    have := congrArg List.length hu; simp [hlenT] at this; omega
  have hdrop4 : T.drop (Nat.fib (2 * k) - 4) = [b, a, a, a] := by rw [← hulen, ← hu, List.drop_left]
  have hdrop3 : T.drop (Nat.fib (2 * k) - 3) = [a, a, a] := by
    rw [show Nat.fib (2 * k) - 3 = (Nat.fib (2 * k) - 4) + 1 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hdrop2 : T.drop (Nat.fib (2 * k) - 2) = [a, a] := by
    rw [show Nat.fib (2 * k) - 2 = (Nat.fib (2 * k) - 4) + 2 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hdrop1 : T.drop (Nat.fib (2 * k) - 1) = [a] := by
    rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 4) + 3 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hsa := isSuffixArray_suffixArray T
  have ⟨hSA0, hSA1, hSAr⟩ := suffixArray_editedFibSub hab (k := k) (by omega)
  have hSA2 : (suffixArray T)[2]'(by rw [hsa.length_eq, hlenT]; omega) = Nat.fib (2 * k) - 3 := by
    have h := hSAr 2 le_rfl (by omega)
    have hf3 : Nat.fib (2 * 2 - 1) = 2 := by decide
    rw [hf3, show Nat.fib (2 * k) - 2 - 1 = Nat.fib (2 * k) - 3 by omega] at h
    exact h
  have hexp4 := isExplicitAt_editedFibSub_sub_four hab hk
  have hstep4 : lexStep T (Nat.fib (2 * k) - 4) = 1 := by
    rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp4).2]; rfl
  have hprev3 : IsPrevSuffix T (Nat.fib (2 * k) - 3) (Nat.fib (2 * k) - 2) := by
    refine ⟨by rw [hlenT]; omega,
      by rw [hdrop2, hdrop3]; exact List.Lex.cons (List.Lex.cons List.Lex.nil),
      fun m hm hmlt ↦ ?_⟩
    obtain ⟨rk, hrk, hsrk⟩ := hsa.exists_getElem_eq hm
    have hrk_lt : rk < 2 := (hsa.lt_iff_drop_lt hrk (by rw [hsa.length_eq, hlenT]; omega)).mpr
      (by rw [hsrk, hSA2]; exact hmlt)
    rcases (show rk = 0 ∨ rk = 1 by omega) with rfl | rfl
    · rw [← hsrk, hSA0, hdrop1, hdrop2]; exact le_of_lt (List.Lex.cons List.Lex.nil)
    · rw [← hsrk, hSA1]
  have hstep3 : lexStep T (Nat.fib (2 * k) - 3) = 2 := by
    have hlcp : lexLcp T (Nat.fib (2 * k) - 3) = 2 := by
      rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenT]; omega) hprev3, hdrop3, hdrop2]
      simp [List.lcpLen_cons_cons_self]
    rw [lexStep_eq_max, hlcp]; rfl
  have hstep1 : lexStep T (Nat.fib (2 * k) - 1) = 1 := by
    have h1 := lexStep_le_remaining (w := T) (i := Nat.fib (2 * k) - 1) (by rw [hlenT]; omega)
    have h2 := one_le_lexStep T (Nat.fib (2 * k) - 1)
    rw [hlenT] at h1; omega
  rw [lexParseFrom_of_lt (by rw [hlenT]; omega), hstep4, hdrop4,
    show Nat.fib (2 * k) - 4 + 1 = Nat.fib (2 * k) - 3 by omega,
    lexParseFrom_of_lt (by rw [hlenT]; omega), hstep3, hdrop3,
    show Nat.fib (2 * k) - 3 + 2 = Nat.fib (2 * k) - 1 by omega,
    lexParseFrom_of_lt (by rw [hlenT]; omega), hstep1, hdrop1,
    show Nat.fib (2 * k) - 1 + 1 = T.length by rw [hlenT]; omega,
    lexParseFrom_of_ge le_rfl]
  rfl

/-- Inductive tail of `lexParseFrom (editedFibSub a b (2 * k))` starting at `X_i` (`0 ≤ i ≤ k - 3`),
producing `2 * i + 3` phrases. -/
theorem length_lexParseFrom_editedFibSub_subX {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ i, i ≤ k - 3 →
      (lexParseFrom (editedFibSub a b (2 * k))
        (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1)).length = 2 * i + 3 := by
  intro i
  induction i with
  | zero =>
    intro _
    have hf4 : Nat.fib (2 * 0 + 4) = 3 := by decide
    rw [hf4, show Nat.fib (2 * k) - 3 - 1 = Nat.fib (2 * k) - 4 by omega,
      lexParseFrom_editedFibSub_tail hab hk]; rfl
  | succ i ih =>
    intro hik
    have hk4 : 4 ≤ k := by omega
    have hlenT : (editedFibSub a b (2 * k)).length = Nat.fib (2 * k) :=
      length_editedFibSub a b (by omega)
    have hfib_k := fib_sub_two_add' (k := 2 * k) (by omega)
    have hfib_i4 := fib_sub_two_add' (k := 2 * (i + 1) + 4) (by omega)
    have hfib_i3 := fib_sub_two_add' (k := 2 * (i + 1) + 3) (by omega)
    rw [show 2 * (i + 1) + 4 - 2 = 2 * (i + 1) + 2 by omega,
      show 2 * (i + 1) + 4 - 1 = 2 * (i + 1) + 3 by omega] at hfib_i4
    rw [show 2 * (i + 1) + 3 - 2 = 2 * (i + 1) + 1 by omega,
      show 2 * (i + 1) + 3 - 1 = 2 * (i + 1) + 2 by omega] at hfib_i3
    have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
    have h2_i2 : 2 ≤ Nat.fib (2 * (i + 1) + 2) := fibWord_two_le_length (by omega)
    have h2_i1 : 2 ≤ Nat.fib (2 * (i + 1) + 1) := fibWord_two_le_length (by omega)
    have hmono : Nat.fib (2 * (i + 1) + 4) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
    have hstepX := lexStep_subX hab hk4 (i := i + 1) (by omega) (by omega)
    have hstepZ := lexStep_subZ hab hk (i := i + 1) (by omega) (by omega)
    rw [lexParseFrom_of_lt (by rw [hlenT]; omega), hstepX,
      show Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 4) - 1 + (Nat.fib (2 * (i + 1) + 2) - 1) =
        Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 3) - 2 by omega,
      lexParseFrom_of_lt (by rw [hlenT]; omega), hstepZ,
      show Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 3) - 2 + (Nat.fib (2 * (i + 1) + 1) + 1) =
        Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1 by
        rw [show 2 * i + 4 = 2 * (i + 1) + 2 by omega]; omega,
      List.length_cons, List.length_cons, ih (by omega)]
    omega

/-- **Theorem 3 (`thm:comp-sensitivity_LB`, `main.tex:293`)** (exact lex-parse size):
for every `k ≥ 3` and `a < b`, `v(T_{2k}) = 2k - 2`. -/
theorem lexParseSize_editedFibSub {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexParseSize (editedFibSub a b (2 * k)) = 2 * k - 2 := by
  have hlenT : (editedFibSub a b (2 * k)).length = Nat.fib (2 * k) :=
    length_editedFibSub a b (by omega)
  have hfib_k := fib_sub_two_add' (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  rw [lexParseSize_eq_length, lexParse_eq_from_zero,
    lexParseFrom_of_lt (by rw [hlenT]; omega), lexStep_editedFibSub_zero hab hk, Nat.zero_add,
    show Nat.fib (2 * k - 1) - 1 = Nat.fib (2 * k) - Nat.fib (2 * (k - 3) + 4) - 1 by
      rw [show 2 * (k - 3) + 4 = 2 * k - 2 by omega]; omega,
    List.length_cons, length_lexParseFrom_editedFibSub_subX hab hk (k - 3) le_rfl]
  omega

/-- **Theorem 3 (`thm:comp-sensitivity_LB`, `main.tex:293`)**: For every `k ≥ 6` (indeed `k ≥ 3`)
and `a < b`, there exists a string `w` of length `f_{2k}` with `ED(F_{2k}, w) = 1` and
`v(w) = 2k - 2`. -/
theorem exists_editDist_one_lexParseSize {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 6 ≤ k) :
    ∃ w : List α,
      w.length = Nat.fib (2 * k) ∧
      editDistUnit (fibWord a b (2 * k)) w = 1 ∧
      lexParseSize w = 2 * k - 2 := by
  refine ⟨editedFibSub a b (2 * k), length_editedFibSub a b (by omega), ?_,
    lexParseSize_editedFibSub hab (by omega)⟩
  have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega)
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hF_eq : fibWord a b (2 * k) = dropLast2 (fibWord a b (2 * k)) ++ [b] ++ [a] := by
    have h2' : (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 2) = [b, a] := by simpa [hev] using h2
    have h1 := List.take_append_drop (Nat.fib (2 * k) - 2) (fibWord a b (2 * k))
    rw [h2', ← length_fibWord a b (2 * k), ← dropLast2_eq_take] at h1
    simpa [List.append_assoc] using h1.symm
  have hT_eq : editedFibSub a b (2 * k) = dropLast2 (fibWord a b (2 * k)) ++ [a] ++ [a] := by
    rw [editedFibSub_eq]; simp [List.append_assoc]
  rw [hF_eq, hT_eq]
  exact editDistUnit_eq_one_of_sub (ne_of_gt hab)

end Papers.arxiv_2402_19223

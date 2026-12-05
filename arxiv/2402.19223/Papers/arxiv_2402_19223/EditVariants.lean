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
public import Papers.arxiv_2402_19223.AlphabetOrdering
import CslibFrontier.Foundations.Data.List.CommonPrefix
import Mathlib.Tactic.Linarith

/-!
# Deletion and Insertion Variants of Edited Fibonacci Words

This module proves the exact lex-parse sizes for the deletion and insertion variants from
Section 4 of *Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`) under
standard Lean axioms:

- **Deletion `D_{2k} = F''_{2k} · a`** (`main.tex:600`): `lexParseSize_editedFibDel` proves
  `v(D_{2k}) = 2k - 2` for all `k ≥ 3` and `a < b`.
- **Binary insertion `I_{2,k} = F''_{2k} · aba = G_{2k} · a`** (2-letter alphabet):
  `lexParseSize_editedFibInsBin` proves `v(I_{2,k}) = k + 1` for all `k ≥ 3` and `a < b`.

The sentinel insertion variant `I_{$,2k}` (`main.tex:601–606`) is formalized in `EditSentinel.lean`.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Cslib.Algorithms.Lean.SuffixArray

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

/-! ## Deletion Variant `D_{2k} = F''_{2k} · a` (`main.tex:600`) -/

theorem length_editedFibDel {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    (editedFibDel a b k).length = Nat.fib k - 1 := by
  have h2 : 2 ≤ Nat.fib k := fibWord_two_le_length hk
  simp only [editedFibDel_eq, List.length_append, length_dropLast2, length_fibWord,
    List.length_singleton]
  omega

/-- Suffix-order transfer from `T_{2k} = F''_{2k} ++ [a, a]` to `D_{2k} = F''_{2k} ++ [a]`:
any previous-suffix relation strictly inside `F''_{2k}` transfers directly to `D_{2k}`. -/
theorem isPrevSuffix_editedFibDel_of_editedFibSub {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {k p j : ℕ} (hk : 3 ≤ k)
    (hp : p < Nat.fib (2 * k) - 2) (hj : j < Nat.fib (2 * k) - 2)
    (hprev : IsPrevSuffix (editedFibSub a b (2 * k)) p j) :
    IsPrevSuffix (editedFibDel a b (2 * k)) p j := by
  let w := dropLast2 (fibWord a b (2 * k))
  have hw_len : w.length = Nat.fib (2 * k) - 2 := by simp [w]
  have hmin : ∀ c ∈ w, a ≤ c := min_a_dropLast2_fibWord hab (2 * k)
  have hT_eq : editedFibSub a b (2 * k) = w ++ List.replicate 2 a := by simp [w, editedFibSub_eq]
  have hD_eq : editedFibDel a b (2 * k) = w ++ List.replicate 1 a := by simp [w, editedFibDel_eq]
  have hlenD : (editedFibDel a b (2 * k)).length = Nat.fib (2 * k) - 1 :=
    length_editedFibDel a b (by omega)
  have h2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
  have hord : ∀ x y, x < w.length → y < w.length →
      ((editedFibDel a b (2 * k)).drop x < (editedFibDel a b (2 * k)).drop y ↔
       (editedFibSub a b (2 * k)).drop x < (editedFibSub a b (2 * k)).drop y) := by
    intro x y hx hy
    rw [hD_eq, hT_eq, append_replicate_min_drop_lt_iff hmin 1 hx hy,
      append_replicate_min_drop_lt_iff hmin 2 hx hy]
  refine ⟨by rw [hlenD]; omega, (hord j p (by omega) (by omega)).mpr hprev.drop_lt,
    fun m hm hmlt ↦ ?_⟩
  rw [hlenD] at hm
  rcases lt_or_eq_of_le (show m ≤ Nat.fib (2 * k) - 2 by omega) with hml | rfl
  · by_contra hgt; push Not at hgt
    have hmT : (editedFibSub a b (2 * k)).drop m < (editedFibSub a b (2 * k)).drop p :=
      (hord m p (by omega) (by omega)).mp hmlt
    have hgtT : (editedFibSub a b (2 * k)).drop j < (editedFibSub a b (2 * k)).drop m :=
      (hord j m (by omega) (by omega)).mp hgt
    have hlenT := length_editedFibSub a b (k := 2 * k) (by omega)
    exact not_lt_of_ge (hprev.max_lt m (by rw [hlenT]; omega) hmT) hgtT
  · conv_lhs =>
      rw [hD_eq, List.drop_append, List.drop_eq_nil_of_le (by rw [hw_len]), List.nil_append,
        hw_len, Nat.sub_self, List.drop_zero]
    conv_rhs =>
      rw [hD_eq, List.drop_append_of_le_length (le_of_lt (by rw [hw_len]; exact hj))]
    have hne : w.drop j ≠ [] := by
      intro h0; have := congrArg List.length h0; simp [hw_len] at this; omega
    exact le_of_lt (replicate_lt_append_replicate 1 hne fun c hc ↦ hmin c (List.mem_of_mem_drop hc))

theorem lexStep_editedFibDel_zero {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexStep (editedFibDel a b (2 * k)) 0 = Nat.fib (2 * k - 1) - 1 := by
  let D := editedFibDel a b (2 * k)
  have hlenD : D.length = Nat.fib (2 * k) - 1 := length_editedFibDel a b (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have h3_1 : 3 ≤ Nat.fib (2 * k - 1) := by
    have hmono5 := Nat.fib_mono (show 5 ≤ 2 * k - 1 by omega)
    have hf5 : Nat.fib 5 = 5 := by decide
    omega
  have hprev : IsPrevSuffix D 0 (Nat.fib (2 * k - 2)) :=
    isPrevSuffix_editedFibDel_of_editedFibSub hab hk (by omega) (by omega)
      (isPrevSuffix_editedFibSub_zero hab hk)
  have hodd1 : ¬Even (2 * k - 1) := by intro ⟨t, ht⟩; omega
  have ⟨hd2_1, hF1_end, _⟩ := fibWord_fibG_split a b (2 * k - 1) (by omega)
  have hF1_b : fibWord a b (2 * k - 1) = dropLast1 (fibWord a b (2 * k - 1)) ++ [b] := by
    have hd1 : (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 1) = [b] := by
      rw [show Nat.fib (2 * k - 1) - 1 = (Nat.fib (2 * k - 1) - 2) + 1 by omega,
        ← List.drop_drop, hF1_end]; simp [hodd1]
    rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
  have hD_0 : D = dropLast1 (fibWord a b (2 * k - 1)) ++
      ([b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a]) := by
    have hF := fibWord_succ_succ a b (k := 2 * k) (by omega)
    have hd2 : dropLast2 (fibWord a b (2 * k)) =
        fibWord a b (2 * k - 1) ++ dropLast2 (fibWord a b (2 * k - 2)) := by
      rw [dropLast2_eq_take, hF, List.length_append, length_fibWord, length_fibWord,
        List.take_append, List.take_of_length_le (by rw [length_fibWord]; omega),
        length_fibWord, show Nat.fib (2 * k - 1) + Nat.fib (2 * k - 2) - 2 - Nat.fib (2 * k - 1) =
          Nat.fib (2 * k - 2) - 2 by omega, dropLast2_eq_take, length_fibWord]
    conv_lhs =>
      rw [show D = dropLast2 (fibWord a b (2 * k)) ++ [a] from editedFibDel_eq a b (2 * k),
        hd2, hF1_b]
    simp [List.append_assoc]
  have hD_f2 : D.drop (Nat.fib (2 * k - 2)) = dropLast1 (fibWord a b (2 * k - 1)) := by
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
    rw [show D = dropLast2 (fibWord a b (2 * k)) ++ [a] from editedFibDel_eq a b (2 * k),
      hd2, List.append_assoc, ← length_fibWord a b (2 * k - 2), List.drop_left, ← hd2_1, hF1_1]
  have hlcp : lexLcp D 0 = Nat.fib (2 * k - 1) - 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenD]; omega) hprev, List.drop_zero, hD_f2]
    conv_lhs => rw [hD_0]
    have h := lcpLen_append_left_eq_v (dropLast1 (fibWord a b (2 * k - 1)))
      ([b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a]) []
    simpa [length_dropLast1, length_fibWord] using h
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

theorem lexStep_editedFibDel_subX {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 4 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 3) :
    lexStep (editedFibDel a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) =
      Nat.fib (2 * i + 2) - 1 := by
  let D := editedFibDel a b (2 * k)
  let T := editedFibSub a b (2 * k)
  have hlenD : D.length = Nat.fib (2 * k) - 1 := length_editedFibDel a b (by omega)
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
  have hprev : IsPrevSuffix D (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1)
      (Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1) :=
    isPrevSuffix_editedFibDel_of_editedFibSub hab (by omega) (by omega) (by omega)
      (isPrevSuffix_subX hab hk hi1 hik)
  have hTD : T = D ++ [a] := by simp [T, D, editedFibSub_eq, editedFibDel_eq, List.append_assoc]
  have hlen_Y : (subY a b k i).length = Nat.fib (2 * i + 2) - 1 := by
    rw [subY_eq_cons_dropLast2 a b (k := k) hi1 (by omega)]; simp; omega
  have hD_X : subY a b k i ++ [b] <+: D.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) := by
    have h1 := subX_eq_subY_append_subZ a b (k := k) hi1 (by omega)
    rw [subX_eq, subZ_eq_cons_sigSuf hab (by omega) (by omega)] at h1
    change T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) =
      subY a b k i ++ (b :: sigSuf a b i ++ [a, a]) at h1
    have htk := congrArg (List.take (Nat.fib (2 * i + 2))) h1
    have hfib_i4 := fib_sub_two_add_v (k := 2 * i + 4) (by omega)
    rw [show 2 * i + 4 - 2 = 2 * i + 2 by omega, show 2 * i + 4 - 1 = 2 * i + 3 by omega] at hfib_i4
    have h2i3 : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
    rw [hTD, List.drop_append_of_le_length (by rw [hlenD]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, hlenD]; omega)] at htk
    have hR : (subY a b k i ++ (b :: sigSuf a b i ++ [a, a])).take (Nat.fib (2 * i + 2)) =
        subY a b k i ++ [b] := by
      rw [List.take_append, List.take_of_length_le (by omega), hlen_Y,
        show Nat.fib (2 * i + 2) - (Nat.fib (2 * i + 2) - 1) = 1 by omega]; rfl
    rw [hR] at htk; rw [← htk]; exact List.take_prefix _ _
  have hD_prev :
      subY a b k i ++ [a] <+: D.drop (Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1) := by
    have h1 := editedFibSub_drop_subX_prev a b hk hi1 hik
    change T.drop (Nat.fib (2 * k - 3) - Nat.fib (2 * i + 2) - 1) =
      subY a b k i ++ [a] ++ T.drop (Nat.fib (2 * k - 3) - 1) at h1
    have htk := congrArg (List.take (Nat.fib (2 * i + 2))) h1
    conv_lhs at htk =>
      rw [hTD, List.drop_append_of_le_length (by rw [hlenD]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hlenD]; omega)]
    have hR : (subY a b k i ++ [a] ++ T.drop (Nat.fib (2 * k - 3) - 1)).take (Nat.fib (2 * i + 2)) =
        subY a b k i ++ [a] := by
      rw [List.take_left' (by simp [hlen_Y]; omega)]
    rw [hR] at htk; rw [← htk]; exact List.take_prefix _ _
  obtain ⟨rx, hrx⟩ := hD_X
  obtain ⟨rp, hrp⟩ := hD_prev
  have hlcp : lexLcp D (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) = Nat.fib (2 * i + 2) - 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenD]; omega) hprev, ← hrx, ← hrp,
      List.append_assoc, List.append_assoc, lcpLen_append_left_eq_v, hlen_Y]
    simp [List.lcpLen_cons_cons, ne_of_gt hab]
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

theorem lexStep_editedFibDel_subZ {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 2) :
    lexStep (editedFibDel a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      Nat.fib (2 * i + 1) + 1 := by
  let D := editedFibDel a b (2 * k)
  have hlenD : D.length = Nat.fib (2 * k) - 1 := length_editedFibDel a b (by omega)
  have h2i1 : 2 ≤ Nat.fib (2 * i + 1) := fibWord_two_le_length (by omega)
  have h2i3 : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hmono13 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2k2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hprev : IsPrevSuffix D (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2)
      (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) :=
    isPrevSuffix_editedFibDel_of_editedFibSub hab hk (by omega) (by omega)
      (isPrevSuffix_subZ hab hk hi1 hik)
  have hD_Z : ∀ j, j ≤ k - 2 →
      D.drop (Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 2) = b :: sigSuf a b j ++ [a] := by
    intro j hj
    have h2j : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
    have hmj : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
    rw [show D = dropLast2 (fibWord a b (2 * k)) ++ [a] from editedFibDel_eq a b (2 * k),
      List.drop_append_of_le_length (by simp; omega),
      dropLast2_fibWord_even_drop_b_sigSuf hab hk hj]
  have hZi := hD_Z i hik
  have hZi1 : D.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) =
      b :: sigSuf a b (i - 1) ++ [a] := by
    simpa [show 2 * (i - 1) + 3 = 2 * i + 1 by omega] using hD_Z (i - 1) (by omega)
  have hpref : sigSuf a b (i - 1) ++ [a, b] <+: sigSuf a b i := by
    have h1 := sigSuf_append_ab_prefix_phiPowA a b i hi1
    have h2 : phiPowA a b i <+: sigSuf a b i := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons]
      exact List.prefix_append _ _
    exact h1.trans h2
  obtain ⟨t, ht⟩ := hpref
  have hlcp : lexLcp D (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) = Nat.fib (2 * i + 1) + 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenD]; omega) hprev, hZi, hZi1, ← ht,
      List.cons_append, List.cons_append, List.lcpLen_cons_cons_self,
      List.append_assoc, List.append_assoc, lcpLen_append_left_eq_v,
      length_sigSuf (ne_of_lt hab), show 2 * (i - 1) + 3 = 2 * i + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.lcpLen_cons_cons_self, List.lcpLen_nil_right]
    omega
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- Last three phrases of `D_{2k}` (`k ≥ 3`, `a < b`):
`lexParseFrom D_{2k} (f_{2k} - 4) = [[b], [a], [a]]`. -/
theorem lexParseFrom_editedFibDel_tail {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexParseFrom (editedFibDel a b (2 * k)) (Nat.fib (2 * k) - 4) = [[b], [a], [a]] := by
  let D := editedFibDel a b (2 * k)
  let w := dropLast2 (fibWord a b (2 * k))
  have hlenD : D.length = Nat.fib (2 * k) - 1 := length_editedFibDel a b (by omega)
  have h4 : 4 ≤ Nat.fib (2 * k) := by
    have hmono6 := Nat.fib_mono (show 6 ≤ 2 * k by omega)
    have hf6 : Nat.fib 6 = 8 := by decide
    omega
  obtain ⟨u, hu⟩ := fibWord_even_ends_with_baba a b k hk
  have hw_eq : w = u ++ [b, a] := by
    have h1 : fibWord a b (2 * k) = (u ++ [b, a]) ++ [b, a] := by
      rw [← hu]; simp [List.append_assoc]
    rw [show w = dropLast2 (fibWord a b (2 * k)) from rfl, dropLast2_eq_take, h1,
      List.length_append, List.length_cons, List.length_singleton, Nat.add_sub_cancel,
      List.take_left]
  have hD_u : u ++ [b, a, a] = D := by
    rw [show D = w ++ [a] from editedFibDel_eq a b (2 * k), hw_eq]; simp [List.append_assoc]
  have hulen : u.length = Nat.fib (2 * k) - 4 := by
    have := congrArg List.length hD_u; simp [hlenD] at this; omega
  have hdrop4 : D.drop (Nat.fib (2 * k) - 4) = [b, a, a] := by
    rw [← hulen, ← hD_u, List.drop_left]
  have hdrop3 : D.drop (Nat.fib (2 * k) - 3) = [a, a] := by
    rw [show Nat.fib (2 * k) - 3 = (Nat.fib (2 * k) - 4) + 1 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hdrop2 : D.drop (Nat.fib (2 * k) - 2) = [a] := by
    rw [show Nat.fib (2 * k) - 2 = (Nat.fib (2 * k) - 4) + 2 by omega, ← List.drop_drop, hdrop4]
    rfl
  have hmin : ∀ c ∈ w, a ≤ c := min_a_dropLast2_fibWord hab (2 * k)
  have hw_len : w.length = Nat.fib (2 * k) - 2 := by simp [w]
  have hstep4 : lexStep D (Nat.fib (2 * k) - 4) = 1 := by
    have hexp : IsExplicitAt D (Nat.fib (2 * k) - 4) := by
      rw [isExplicitAt_iff_min_with_head (by rw [hlenD]; omega)]
      intro m hm hhead
      have hget4 : D[Nat.fib (2 * k) - 4]'(by rw [hlenD]; omega) = b := by
        have hg := List.drop_eq_getElem_cons (l := D) (i := Nat.fib (2 * k) - 4)
          (by rw [hlenD]; omega)
        rw [hdrop4] at hg; exact (List.cons.inj hg).1.symm
      rw [hget4] at hhead
      have hm_lt : m < w.length := by
        rcases lt_or_eq_of_le (show m ≤ Nat.fib (2 * k) - 2 by rw [hlenD] at hm; omega)
          with hlt | rfl
        · omega
        · exfalso
          have hg := List.drop_eq_getElem_cons (l := D) (i := Nat.fib (2 * k) - 2) hm
          rw [hdrop2] at hg; exact ne_of_lt hab ((List.cons.inj hg).1.trans hhead)
      have hT_min := (isExplicitAt_iff_min_with_head (by
        rw [length_editedFibSub a b (by omega)]; omega)).mp
        (isExplicitAt_editedFibSub_sub_four hab hk)
      have hTm : (editedFibSub a b (2 * k))[m]'(by
          rw [length_editedFibSub a b (by omega)]; omega) =
          (editedFibSub a b (2 * k))[Nat.fib (2 * k) - 4]'(by
            rw [length_editedFibSub a b (by omega)]; omega) := by
        have h1 : D[m]'hm = w[m]'hm_lt := by
          have : D = w ++ [a] := editedFibDel_eq a b (2 * k)
          have hq := congrArg (fun l ↦ l[m]?) this
          rw [List.getElem?_eq_getElem hm, List.getElem?_append_left hm_lt,
            List.getElem?_eq_getElem hm_lt] at hq
          exact Option.some.inj hq
        have h2 : (editedFibSub a b (2 * k))[m]'(by
            rw [length_editedFibSub a b (by omega)]; omega) = w[m]'hm_lt := by
          have : editedFibSub a b (2 * k) = w ++ [a, a] := editedFibSub_eq a b (2 * k)
          have hq := congrArg (fun l ↦ l[m]?) this
          rw [List.getElem?_eq_getElem (by rw [length_editedFibSub a b (by omega)]; omega),
            List.getElem?_append_left hm_lt, List.getElem?_eq_getElem hm_lt] at hq
          exact Option.some.inj hq
        have h3 : (editedFibSub a b (2 * k))[Nat.fib (2 * k) - 4]'(by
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
        rw [h2, ← h1, hhead, h3]
      have hleT := hT_min m (by rw [length_editedFibSub a b (by omega)]; omega) hTm
      by_contra hlt; push Not at hlt
      have hltT : (editedFibSub a b (2 * k)).drop m <
          (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - 4) := by
        rw [show D = w ++ List.replicate 1 a by simp [D, w, editedFibDel_eq]] at hlt
        rw [show editedFibSub a b (2 * k) = w ++ List.replicate 2 a by simp [w, editedFibSub_eq],
          append_replicate_min_drop_lt_iff hmin 2 hm_lt (by omega)]
        exact (append_replicate_min_drop_lt_iff hmin 1 hm_lt (by omega)).mp hlt
      exact not_lt_of_ge hleT hltT
    rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp).2]; rfl
  have hstep3 : lexStep D (Nat.fib (2 * k) - 3) = 1 := by
    refine lexStep_eq_one_of_lcp_le_one (by rw [hlenD]; omega) fun m hm hmlt ↦ ?_
    have hmlt_orig := hmlt
    rw [hdrop3] at hmlt ⊢
    rcases lt_or_eq_of_le (show m ≤ Nat.fib (2 * k) - 2 by rw [hlenD] at hm; omega) with hml | rfl
    · exfalso
      have hT_lt : (editedFibSub a b (2 * k)).drop m <
          (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - 3) := by
        rw [show D = w ++ List.replicate 1 a by simp [D, w, editedFibDel_eq]] at hmlt_orig
        rw [show editedFibSub a b (2 * k) = w ++ List.replicate 2 a by simp [w, editedFibSub_eq],
          append_replicate_min_drop_lt_iff hmin 2 (by omega) (by omega)]
        exact (append_replicate_min_drop_lt_iff hmin 1 (by omega) (by omega)).mp hmlt_orig
      have hsa := isSuffixArray_suffixArray (editedFibSub a b (2 * k))
      have hlenT := length_editedFibSub a b (k := 2 * k) (by omega)
      have ⟨hSA0, hSA1, hSAr⟩ := suffixArray_editedFibSub hab (k := k) (by omega)
      have hSA2 :
          (suffixArray (editedFibSub a b (2 * k)))[2]'(by rw [hsa.length_eq, hlenT]; omega) =
          Nat.fib (2 * k) - 3 := by
        have h := hSAr 2 le_rfl (by omega)
        have hf3 : Nat.fib (2 * 2 - 1) = 2 := by decide
        rw [hf3, show Nat.fib (2 * k) - 2 - 1 = Nat.fib (2 * k) - 3 by omega] at h; exact h
      obtain ⟨rk, hrk, hsrk⟩ := hsa.exists_getElem_eq (by rw [hlenT]; omega :
        m < (editedFibSub a b (2 * k)).length)
      have hrk_lt : rk < 2 := (hsa.lt_iff_drop_lt hrk (by rw [hsa.length_eq, hlenT]; omega)).mpr
        (by rw [hsrk, hSA2]; exact hT_lt)
      rcases (show rk = 0 ∨ rk = 1 by omega) with rfl | rfl
      · rw [hSA0] at hsrk; omega
      · rw [hSA1] at hsrk; omega
    · rw [hdrop2]; simp [List.lcpLen_cons_cons_self]
  have hstep2 : lexStep D (Nat.fib (2 * k) - 2) = 1 := by
    have h1 := lexStep_le_remaining (w := D) (i := Nat.fib (2 * k) - 2) (by rw [hlenD]; omega)
    have h2 := one_le_lexStep D (Nat.fib (2 * k) - 2)
    rw [hlenD] at h1; omega
  rw [lexParseFrom_of_lt (by rw [hlenD]; omega), hstep4, hdrop4,
    show Nat.fib (2 * k) - 4 + 1 = Nat.fib (2 * k) - 3 by omega,
    lexParseFrom_of_lt (by rw [hlenD]; omega), hstep3, hdrop3,
    show Nat.fib (2 * k) - 3 + 1 = Nat.fib (2 * k) - 2 by omega,
    lexParseFrom_of_lt (by rw [hlenD]; omega), hstep2, hdrop2,
    show Nat.fib (2 * k) - 2 + 1 = D.length by rw [hlenD]; omega,
    lexParseFrom_of_ge le_rfl]
  rfl

/-- Inductive tail of `lexParseFrom (editedFibDel a b (2 * k))` starting at `X_i` (`0 ≤ i ≤ k - 3`),
producing `2 * i + 3` phrases. -/
theorem length_lexParseFrom_editedFibDel_subX {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ i, i ≤ k - 3 →
      (lexParseFrom (editedFibDel a b (2 * k))
        (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1)).length = 2 * i + 3 := by
  intro i
  induction i with
  | zero =>
    intro _
    have hf4 : Nat.fib (2 * 0 + 4) = 3 := by decide
    rw [hf4, show Nat.fib (2 * k) - 3 - 1 = Nat.fib (2 * k) - 4 by omega,
      lexParseFrom_editedFibDel_tail hab hk]; rfl
  | succ i ih =>
    intro hik
    have hk4 : 4 ≤ k := by omega
    have hlenD : (editedFibDel a b (2 * k)).length = Nat.fib (2 * k) - 1 :=
      length_editedFibDel a b (by omega)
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
    have hstepX := lexStep_editedFibDel_subX hab hk4 (i := i + 1) (by omega) (by omega)
    have hstepZ := lexStep_editedFibDel_subZ hab hk (i := i + 1) (by omega) (by omega)
    rw [lexParseFrom_of_lt (by rw [hlenD]; omega), hstepX,
      show Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 4) - 1 + (Nat.fib (2 * (i + 1) + 2) - 1) =
        Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 3) - 2 by omega,
      lexParseFrom_of_lt (by rw [hlenD]; omega), hstepZ,
      show Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 3) - 2 + (Nat.fib (2 * (i + 1) + 1) + 1) =
        Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1 by
        rw [show 2 * i + 4 = 2 * (i + 1) + 2 by omega]; omega,
      List.length_cons, List.length_cons, ih (by omega)]
    omega

/-- **Deletion sensitivity lower-bound family (`main.tex:600`)**:
for every `k ≥ 3` and `a < b`, `v(F''_{2k} · a) = 2k - 2`. -/
theorem lexParseSize_editedFibDel {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexParseSize (editedFibDel a b (2 * k)) = 2 * k - 2 := by
  have hlenD : (editedFibDel a b (2 * k)).length = Nat.fib (2 * k) - 1 :=
    length_editedFibDel a b (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  rw [lexParseSize_eq_length, lexParse_eq_from_zero,
    lexParseFrom_of_lt (by rw [hlenD]; omega), lexStep_editedFibDel_zero hab hk, Nat.zero_add,
    show Nat.fib (2 * k - 1) - 1 = Nat.fib (2 * k) - Nat.fib (2 * (k - 3) + 4) - 1 by
      rw [show 2 * (k - 3) + 4 = 2 * k - 2 by omega]; omega,
    List.length_cons, length_lexParseFrom_editedFibDel_subX hab hk (k - 3) le_rfl]
  omega

/-! ## Binary Insertion Variant `I_{2,k} = F''_{2k} · aba = G_{2k} · a` -/

theorem editedFibInsBin_eq_fibG_append_a {α : Type*} (a b : α) {k : ℕ} (hk : 2 ≤ k) :
    editedFibInsBin a b (2 * k) = fibG a b (2 * k) ++ [a] := by
  have ⟨hd2, _, hGe⟩ := fibWord_fibG_split a b (2 * k) (by omega)
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hlg : (fibG a b (2 * k)).length = Nat.fib (2 * k) := length_fibG a b (by omega)
  have hG_eq : fibG a b (2 * k) = dropLast2 (fibWord a b (2 * k)) ++ [a, b] := by
    rw [hd2, dropLast2_eq_take, hlg,
      ← show (fibG a b (2 * k)).drop (Nat.fib (2 * k) - 2) = [a, b] by simpa [hev] using hGe,
      List.take_append_drop]
  rw [editedFibInsBin_eq, hG_eq]; simp [List.append_assoc]

theorem length_editedFibInsBin {α : Type*} (a b : α) {k : ℕ} (hk : 2 ≤ k) :
    (editedFibInsBin a b (2 * k)).length = Nat.fib (2 * k) + 1 := by
  rw [editedFibInsBin_eq_fibG_append_a a b hk, List.length_append, length_fibG a b (by omega),
    List.length_singleton]

/-- Transfer `IsPrevSuffix` from `G_{2k}` to `I_{2,k} = G_{2k} ++ [a]`. -/
private theorem isPrevSuffix_editedFibInsBin_of_fibG {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {k p j : ℕ} (hk : 2 ≤ k)
    (hp : p < Nat.fib (2 * k)) (hj : j < Nat.fib (2 * k))
    (hprev : IsPrevSuffix (fibG a b (2 * k)) p j) :
    IsPrevSuffix (editedFibInsBin a b (2 * k)) p j := by
  have hlg : (fibG a b (2 * k)).length = Nat.fib (2 * k) := length_fibG a b (by omega)
  have hmin : ∀ c ∈ fibG a b (2 * k), a ≤ c := fun c hc ↦ by
    have hF := fibWord_eq_fibWord_append_fibG a b (k := 2 * k + 1) (by omega)
    have hmem : c ∈ fibWord a b (2 * k + 1) := by
      rw [hF, show 2 * k + 1 - 1 = 2 * k by omega]; exact List.mem_append_right _ hc
    rcases (isBinary_fibWord a b (2 * k + 1)).mem c hmem with rfl | rfl
    · exact le_rfl
    · exact le_of_lt hab
  have hI_eq : editedFibInsBin a b (2 * k) = fibG a b (2 * k) ++ List.replicate 1 a := by
    simpa using editedFibInsBin_eq_fibG_append_a a b hk
  have hlenI := length_editedFibInsBin a b hk
  refine ⟨by rw [hlenI]; omega, ?_, fun m hm hmlt ↦ ?_⟩
  · rw [hI_eq, append_replicate_min_drop_lt_iff hmin 1 (by omega) (by omega)]
    exact hprev.drop_lt
  · rw [hlenI] at hm
    rcases lt_or_eq_of_le (show m ≤ Nat.fib (2 * k) by omega) with hml | rfl
    · rw [hI_eq, append_replicate_min_drop_lt_iff hmin 1 (by omega) (by omega)] at hmlt
      by_contra hgt; push Not at hgt
      rw [hI_eq, append_replicate_min_drop_lt_iff hmin 1 (by omega) (by omega)] at hgt
      exact not_lt_of_ge (hprev.max_lt m (by omega) hmlt) hgt
    · conv_lhs =>
        rw [hI_eq, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlg,
          Nat.sub_self, List.drop_zero]
      conv_rhs => rw [hI_eq, List.drop_append_of_le_length (by omega)]
      have hne : (fibG a b (2 * k)).drop j ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [hlg] at this; omega
      exact le_of_lt (replicate_lt_append_replicate 1 hne fun c hc ↦
        hmin c (List.mem_of_mem_drop hc))

/-- Restriction of `ao_critical_suffix_odd` from `F_{2k+1} = F_{2k-1} ++ G_{2k}` to `G_{2k}`:
for `3 ≤ j ≤ k`, `IsPrevSuffix G_{2k} (f_{2k} - f_{2j}) (f_{2k} - f_{2j-1})`. -/
private theorem isPrevSuffix_fibG_even_step {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k j : ℕ} (hk : 3 ≤ k) (hj3 : 3 ≤ j) (hjk : j ≤ k) :
    IsPrevSuffix (fibG a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * j))
      (Nat.fib (2 * k) - Nat.fib (2 * j - 1)) := by
  have hodd : ¬Even (2 * k + 1) := by intro ⟨t, ht⟩; omega
  have hev : Even (2 * j - 2) := ⟨j - 1, by omega⟩
  have hprevF := ao_critical_suffix_odd hab (k := 2 * k + 1) (i := 2 * j - 2)
    (by omega) hodd (by omega) (by omega) hev
  rw [show 2 * j - 2 + 2 = 2 * j by omega, show 2 * j - 2 + 1 = 2 * j - 1 by omega] at hprevF
  have hF_eq : fibWord a b (2 * k + 1) = fibWord a b (2 * k - 1) ++ fibG a b (2 * k) := by
    simpa [show 2 * k + 1 - 2 = 2 * k - 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega] using
      fibWord_eq_fibWord_append_fibG a b (k := 2 * k + 1) (by omega)
  have hfib_k1 := fib_sub_two_add_v (k := 2 * k + 1) (by omega)
  rw [show 2 * k + 1 - 2 = 2 * k - 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega] at hfib_k1
  have hmono_j : Nat.fib (2 * j) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
  have hmono_j1 : Nat.fib (2 * j - 1) ≤ Nat.fib (2 * j) := Nat.fib_mono (by omega)
  have h2j1 : 2 ≤ Nat.fib (2 * j - 1) := fibWord_two_le_length (by omega)
  have hlg : (fibG a b (2 * k)).length = Nat.fib (2 * k) := length_fibG a b (by omega)
  have hdrop : ∀ q, q < Nat.fib (2 * k) →
      (fibWord a b (2 * k + 1)).drop (Nat.fib (2 * k - 1) + q) = (fibG a b (2 * k)).drop q := by
    intro q _
    rw [hF_eq, ← List.drop_drop, ← length_fibWord a b (2 * k - 1), List.drop_left]
  refine ⟨by rw [hlg]; omega, ?_, fun m hm hmlt ↦ ?_⟩
  · rw [← hdrop _ (by omega), ← hdrop _ (by omega),
      show Nat.fib (2 * k - 1) + (Nat.fib (2 * k) - Nat.fib (2 * j - 1)) =
        Nat.fib (2 * k + 1) - Nat.fib (2 * j - 1) by omega,
      show Nat.fib (2 * k - 1) + (Nat.fib (2 * k) - Nat.fib (2 * j)) =
        Nat.fib (2 * k + 1) - Nat.fib (2 * j) by omega]
    exact hprevF.drop_lt
  · rw [hlg] at hm
    rw [← hdrop m hm, ← hdrop _ (by omega),
      show Nat.fib (2 * k - 1) + (Nat.fib (2 * k) - Nat.fib (2 * j)) =
        Nat.fib (2 * k + 1) - Nat.fib (2 * j) by omega] at hmlt
    have hle := hprevF.max_lt (Nat.fib (2 * k - 1) + m) (by rw [length_fibWord]; omega) hmlt
    rw [hdrop m hm, show Nat.fib (2 * k + 1) - Nat.fib (2 * j - 1) =
        Nat.fib (2 * k - 1) + (Nat.fib (2 * k) - Nat.fib (2 * j - 1)) by omega,
      hdrop _ (by omega)] at hle
    exact hle

/-- First phrase of `I_{2,k}` (`k ≥ 3`, `a < b`): `lexStep I_{2,k} 0 = f_{2k-1} + 1`. -/
theorem lexStep_editedFibInsBin_zero {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexStep (editedFibInsBin a b (2 * k)) 0 = Nat.fib (2 * k - 1) + 1 := by
  let I := editedFibInsBin a b (2 * k)
  have hlenI : I.length = Nat.fib (2 * k) + 1 := length_editedFibInsBin a b (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hprevG := isPrevSuffix_fibG_even_step hab hk hk le_rfl
  rw [Nat.sub_self, show Nat.fib (2 * k) - Nat.fib (2 * k - 1) = Nat.fib (2 * k - 2) by omega]
    at hprevG
  have hprevI : IsPrevSuffix I 0 (Nat.fib (2 * k - 2)) :=
    isPrevSuffix_editedFibInsBin_of_fibG hab (by omega) (by omega) (by omega) hprevG
  have hG_split : fibG a b (2 * k) = fibWord a b (2 * k - 1) ++ fibG a b (2 * k - 2) := by
    simpa [show 2 * k - 1 = 2 * k - 1 by rfl] using
      fibG_eq_fibWord_append_fibG_sub a b (k := 2 * k) (by omega)
  have hG_drop : (fibG a b (2 * k)).drop (Nat.fib (2 * k - 2)) = fibWord a b (2 * k - 1) := by
    rw [fibG_of_ge_three a b (by omega), ← length_fibWord a b (2 * k - 2), List.drop_left]
  have hG2_head : [a] <+: fibG a b (2 * k - 2) := by
    rw [fibG_of_ge_three a b (by omega)]
    have hF_a : [a] <+: fibWord a b (2 * k - 2 - 2) := by
      simpa [fibWord_two] using
        fibWord_prefix_le a b (j := 2) (k := 2 * k - 2 - 2) (by omega) (by omega)
    exact hF_a.trans (List.prefix_append _ _)
  obtain ⟨t, ht⟩ := hG2_head
  have hlcp : lexLcp I 0 = Nat.fib (2 * k - 1) + 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenI]; omega) hprevI, List.drop_zero,
      show I = fibG a b (2 * k) ++ [a] from editedFibInsBin_eq_fibG_append_a a b (by omega),
      List.drop_append_of_le_length (by rw [length_fibG a b (by omega)]; omega), hG_drop,
      hG_split, List.append_assoc, lcpLen_append_left_eq_v, length_fibWord, ← ht]
    simp [List.lcpLen_cons_cons_self]
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- Interior step of `I_{2,k}` (`k ≥ 4`, `3 ≤ j ≤ k - 1`, `a < b`):
at position `f_{2k} - f_{2j} + 1`, `lexStep = f_{2j-1}`. -/
theorem lexStep_editedFibInsBin_step {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k j : ℕ} (hk : 4 ≤ k) (hj3 : 3 ≤ j) (hjk : j ≤ k - 1) :
    lexStep (editedFibInsBin a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * j) + 1) =
      Nat.fib (2 * j - 1) := by
  let I := editedFibInsBin a b (2 * k)
  let G := fibG a b (2 * k)
  have hlg : G.length = Nat.fib (2 * k) := length_fibG a b (by omega)
  have hlenI : I.length = Nat.fib (2 * k) + 1 := length_editedFibInsBin a b (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have hfib_2j := fib_sub_two_add_v (k := 2 * j) (by omega)
  rw [show 2 * j - 2 = 2 * j - 2 by rfl] at hfib_2j
  have h2j1 : 2 ≤ Nat.fib (2 * j - 1) := fibWord_two_le_length (by omega)
  have h2j2 : 2 ≤ Nat.fib (2 * j - 2) := fibWord_two_le_length (by omega)
  have hmono_j : Nat.fib (2 * j) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
  have h2k1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have hprevG0 := isPrevSuffix_fibG_even_step hab (k := k) (j := j) (by omega) hj3 (by omega)
  have hF_eq : fibWord a b (2 * k + 1) = fibWord a b (2 * k - 1) ++ G := by
    simpa [G, show 2 * k + 1 - 2 = 2 * k - 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega] using
      fibWord_eq_fibWord_append_fibG a b (k := 2 * k + 1) (by omega)
  have hG_bin : IsBinary a b G := ⟨fun c hc ↦
    (isBinary_fibWord a b (2 * k + 1)).mem c (by rw [hF_eq]; exact List.mem_append_right _ hc)⟩
  have hG_nobb : ¬([b, b] <:+: G) := fun ⟨u, v, huv⟩ ↦
    fibWord_no_bb (ne_of_lt hab) (2 * k + 1)
      ⟨fibWord a b (2 * k - 1) ++ u, v, by rw [hF_eq, ← huv]; simp [List.append_assoc]⟩
  have hG_head_a : [a] <+: G := by
    rw [show G = fibWord a b (2 * k - 2) ++ fibWord a b (2 * k - 1) from
      fibG_of_ge_three a b (by omega)]
    have hFa : [a] <+: fibWord a b (2 * k - 2) := by
      simpa [fibWord_two] using
        fibWord_prefix_le a b (j := 2) (k := 2 * k - 2) (by omega) (by omega)
    exact hFa.trans (List.prefix_append _ _)
  -- Compute `G.drop (f_{2k} - f_{2j}) = G_{2j}` and `G.drop (f_{2k} - f_{2j-1}) = F_{2j-1}`.
  have hpar : Even ((2 * k + 1) - (2 * j - 2 + 1)) := ⟨k - j + 1, by omega⟩
  have ⟨hsuf1, hsuf2, _, hfact⟩ := aoSuf_properties a b (i := 2 * j - 2) (k := 2 * k + 1)
    (by omega) (by omega) hpar
  rw [aoSuf_eq, show 2 * j - 2 + 1 = 2 * j - 1 by omega] at hsuf1 hfact
  rw [aoSufPrime_eq, show 2 * j - 2 + 2 = 2 * j by omega] at hsuf2 hfact
  have hfib_k1 := fib_sub_two_add_v (k := 2 * k + 1) (by omega)
  rw [show 2 * k + 1 - 2 = 2 * k - 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega] at hfib_k1
  have hG_drop_j : G.drop (Nat.fib (2 * k) - Nat.fib (2 * j)) = fibG a b (2 * j) := by
    obtain ⟨p, hp⟩ := hsuf2
    have hlgj : (fibG a b (2 * j)).length = Nat.fib (2 * j) := length_fibG a b (by omega)
    have hpl : p.length = Nat.fib (2 * k + 1) - Nat.fib (2 * j) := by
      have := congrArg List.length hp
      simp only [List.length_append, length_fibWord, hlgj] at this; omega
    have hFd : (fibWord a b (2 * k + 1)).drop (Nat.fib (2 * k + 1) - Nat.fib (2 * j)) =
        fibG a b (2 * j) := by rw [← hp, ← hpl, List.drop_left]
    rw [← hFd, hF_eq, show Nat.fib (2 * k + 1) - Nat.fib (2 * j) =
        Nat.fib (2 * k - 1) + (Nat.fib (2 * k) - Nat.fib (2 * j)) by omega,
      ← List.drop_drop, ← length_fibWord a b (2 * k - 1), List.drop_left]
  have hG_drop_j1 : G.drop (Nat.fib (2 * k) - Nat.fib (2 * j - 1)) = fibWord a b (2 * j - 1) := by
    obtain ⟨p, hp⟩ := hsuf1
    have hpl : p.length = Nat.fib (2 * k + 1) - Nat.fib (2 * j - 1) := by
      have := congrArg List.length hp
      simp only [List.length_append, length_fibWord] at this; omega
    have hFd : (fibWord a b (2 * k + 1)).drop (Nat.fib (2 * k + 1) - Nat.fib (2 * j - 1)) =
        fibWord a b (2 * j - 1) := by rw [← hp, ← hpl, List.drop_left]
    rw [← hFd, hF_eq, show Nat.fib (2 * k + 1) - Nat.fib (2 * j - 1) =
        Nat.fib (2 * k - 1) + (Nat.fib (2 * k) - Nat.fib (2 * j - 1)) by omega,
      ← List.drop_drop, ← length_fibWord a b (2 * k - 1), List.drop_left]
  -- Both `F_{2j-1}` and `G_{2j}` start with `[a, b]`.
  have hF_ab : [a, b] <+: fibWord a b (2 * j - 1) := by
    have hF3 : fibWord a b 3 = [a, b] := by
      rw [fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
    simpa [hF3] using fibWord_prefix_le a b (j := 3) (k := 2 * j - 1) (by omega) (by omega)
  obtain ⟨uF, huF⟩ := hF_ab
  have hG_drop_j_cons : G.drop (Nat.fib (2 * k) - Nat.fib (2 * j)) =
      a :: (b :: uF ++ fibG a b (2 * j - 2)) := by
    rw [hG_drop_j, hfact, ← huF]; rfl
  have hG_drop_j1_cons : G.drop (Nat.fib (2 * k) - Nat.fib (2 * j - 1)) = a :: b :: uF := by
    rw [hG_drop_j1, ← huF]; rfl
  have hG_drop_j_succ : G.drop (Nat.fib (2 * k) - Nat.fib (2 * j) + 1) =
      b :: uF ++ fibG a b (2 * j - 2) := by
    rw [← List.drop_drop, hG_drop_j_cons]; rfl
  have hG_drop_j1_succ : G.drop (Nat.fib (2 * k) - Nat.fib (2 * j - 1) + 1) = b :: uF := by
    rw [← List.drop_drop, hG_drop_j1_cons]; rfl
  -- `+1` shift of `IsPrevSuffix` on `G`:
  have hprevG1 : IsPrevSuffix G (Nat.fib (2 * k) - Nat.fib (2 * j) + 1)
      (Nat.fib (2 * k) - Nat.fib (2 * j - 1) + 1) := by
    refine ⟨by rw [hlg]; omega, ?_, fun m hm hmlt ↦ ?_⟩
    · have h := hprevG0.drop_lt
      rw [hG_drop_j_cons, hG_drop_j1_cons] at h
      rw [hG_drop_j_succ, hG_drop_j1_succ]
      cases h with | rel h' => exact absurd h' (lt_irrefl _) | cons h' => exact h'
    · rw [List.drop_eq_getElem_cons hm] at hmlt ⊢
      rcases hG_bin.mem _ (List.getElem_mem hm) with ha | hb
      · rw [ha, hG_drop_j1_succ]; exact le_of_lt (List.Lex.rel hab)
      · have hm_pos : 0 < m := by
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
          · exfalso
            obtain ⟨t, ht⟩ := hG_head_a
            have hg := List.drop_eq_getElem_cons (l := G) (i := 0) hm
            conv_lhs at hg => rw [List.drop_zero, ← ht]
            exact ne_of_lt hab ((List.cons.inj hg).1.trans hb)
          · exact hpos
        have hm1_a : G[m - 1]'(by omega) = a := by
          rcases hG_bin.mem _ (List.getElem_mem (by omega : m - 1 < G.length)) with ha1 | hb1
          · exact ha1
          · exfalso
            apply hG_nobb
            refine ⟨G.take (m - 1), G.drop (m + 1), ?_⟩
            have hd : G.drop (m - 1) = b :: b :: G.drop (m + 1) := by
              rw [List.drop_eq_getElem_cons (by omega), hb1,
                show m - 1 + 1 = m by omega, List.drop_eq_getElem_cons hm, hb]
            calc G.take (m - 1) ++ [b, b] ++ G.drop (m + 1)
                = G.take (m - 1) ++ (b :: b :: G.drop (m + 1)) := by simp
              _ = G.take (m - 1) ++ G.drop (m - 1) := by rw [← hd]
              _ = G := List.take_append_drop (m - 1) G
        have hdrop_m1 : G.drop (m - 1) = a :: G.drop m := by
          rw [List.drop_eq_getElem_cons (by omega), hm1_a, show m - 1 + 1 = m by omega]
        have hmlt' : G.drop (m - 1) < G.drop (Nat.fib (2 * k) - Nat.fib (2 * j)) := by
          rw [hdrop_m1, hG_drop_j_cons, ← hG_drop_j_succ, List.drop_eq_getElem_cons hm]
          exact List.Lex.cons hmlt
        have hle := hprevG0.max_lt (m - 1)
          (by rw [length_fibG a b (by omega)]; rw [hlg] at hm; omega) hmlt'
        rw [hdrop_m1, List.drop_eq_getElem_cons hm, hG_drop_j1_cons, ← hG_drop_j1_succ] at hle
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hle (List.Lex.cons hgt)
  have hprevI := isPrevSuffix_editedFibInsBin_of_fibG hab (by omega) (by omega) (by omega) hprevG1
  have hG2_head : [a] <+: fibG a b (2 * j - 2) := by
    rw [fibG_of_ge_three a b (by omega)]
    have hFa : [a] <+: fibWord a b (2 * j - 2 - 2) := by
      simpa [fibWord_two] using
        fibWord_prefix_le a b (j := 2) (k := 2 * j - 2 - 2) (by omega) (by omega)
    exact hFa.trans (List.prefix_append _ _)
  obtain ⟨t2, ht2⟩ := hG2_head
  have huF_len : (b :: uF).length = Nat.fib (2 * j - 1) - 1 := by
    have := congrArg List.length huF
    simp only [List.length_append, List.length_cons, List.length_nil, length_fibWord] at this
    simp only [List.length_cons]; omega
  have hlcp : lexLcp I (Nat.fib (2 * k) - Nat.fib (2 * j) + 1) = Nat.fib (2 * j - 1) := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenI]; omega) hprevI]
    change (I.drop _).lcpLen (I.drop _) = Nat.fib (2 * j - 1)
    rw [show I = G ++ [a] from editedFibInsBin_eq_fibG_append_a a b (by omega),
      List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      hG_drop_j_succ, hG_drop_j1_succ, List.append_assoc, lcpLen_append_left_eq_v, huF_len, ← ht2]
    simp only [List.cons_append, List.lcpLen_cons_cons_self, List.lcpLen_nil_right]
    omega
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- Last three phrases of `I_{2,k}` (`k ≥ 3`, `a < b`):
`lexParseFrom I_{2,k} (f_{2k} - 2) = [[a], [b], [a]]`. -/
theorem lexParseFrom_editedFibInsBin_tail {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexParseFrom (editedFibInsBin a b (2 * k)) (Nat.fib (2 * k) - 2) = [[a], [b], [a]] := by
  let I := editedFibInsBin a b (2 * k)
  have hlenI : I.length = Nat.fib (2 * k) + 1 := length_editedFibInsBin a b (by omega)
  have h2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
  have hdrop2 : I.drop (Nat.fib (2 * k) - 2) = [a, b, a] := by
    rw [show I = dropLast2 (fibWord a b (2 * k)) ++ [a, b, a] from editedFibInsBin_eq a b (2 * k),
      show Nat.fib (2 * k) - 2 = (dropLast2 (fibWord a b (2 * k))).length by simp, List.drop_left]
  have hdrop1 : I.drop (Nat.fib (2 * k) - 1) = [b, a] := by
    rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 2) + 1 by omega, ← List.drop_drop, hdrop2]
    rfl
  have hdrop0 : I.drop (Nat.fib (2 * k)) = [a] := by
    rw [show Nat.fib (2 * k) = (Nat.fib (2 * k) - 2) + 2 by omega, ← List.drop_drop, hdrop2]; rfl
  have hI_bin : IsBinary a b I := ⟨fun c hc ↦ by
    rw [show I = dropLast2 (fibWord a b (2 * k)) ++ [a, b, a] from editedFibInsBin_eq a b (2 * k),
      List.mem_append] at hc
    rcases hc with h1 | h2'
    · rw [dropLast2_eq_take] at h1
      exact (isBinary_fibWord a b (2 * k)).mem c (List.mem_of_mem_take h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2'
      rcases h2' with rfl | rfl | rfl <;> simp⟩
  have hI_nobb : ¬([b, b] <:+: I) := by
    rintro ⟨u, v, huv⟩
    have hF_eq : fibWord a b (2 * k + 1) = fibWord a b (2 * k - 1) ++ fibG a b (2 * k) := by
      simpa [show 2 * k + 1 - 2 = 2 * k - 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega] using
        fibWord_eq_fibWord_append_fibG a b (k := 2 * k + 1) (by omega)
    rw [show I = fibG a b (2 * k) ++ [a] from editedFibInsBin_eq_fibG_append_a a b (by omega)]
      at huv
    have hlen_u : u.length + 2 ≤ (fibG a b (2 * k)).length := by
      by_contra hgt; push Not at hgt
      have hL : (u ++ [b, b] ++ v)[u.length + 1]? = some b := by
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        simp [show u.length + 1 - u.length = 1 by omega]
      have hR : (fibG a b (2 * k) ++ [a])[u.length + 1]? =
          ([a])[u.length + 1 - (fibG a b (2 * k)).length]? :=
        List.getElem?_append_right (by omega)
      have hget : some b = ([a])[u.length + 1 - (fibG a b (2 * k)).length]? := by
        rw [← hL, huv, hR]
      rcases (show u.length + 1 - (fibG a b (2 * k)).length = 0 ∨
          1 ≤ u.length + 1 - (fibG a b (2 * k)).length by omega) with h0 | h1'
      · rw [h0] at hget; simp at hget; exact ne_of_lt hab hget.symm
      · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at hget
        simp at hget
    have htk := congrArg (List.take (fibG a b (2 * k)).length) huv
    rw [List.take_left] at htk
    have hpref : u ++ [b, b] <+: fibG a b (2 * k) := by
      rw [← htk, List.take_append, List.take_of_length_le (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      exact List.prefix_append _ _
    obtain ⟨r, hr⟩ := hpref
    exact fibWord_no_bb (ne_of_lt hab) (2 * k + 1)
      ⟨fibWord a b (2 * k - 1) ++ u, r, by rw [hF_eq, ← hr]; simp [List.append_assoc]⟩
  have hstep2 : lexStep I (Nat.fib (2 * k) - 2) = 1 := by
    refine lexStep_eq_one_of_lcp_le_one (by rw [hlenI]; omega) fun m hm hmlt ↦ ?_
    rw [hdrop2] at hmlt ⊢
    by_contra hgt; push Not at hgt
    have hpref2 : [a, b] <+: I.drop m := by
      have ⟨_, _, htk⟩ := List.le_lcpLen_iff.mp (show 2 ≤ List.lcpLen [a, b, a] (I.drop m)
        by omega)
      rw [show ([a, b] : List α) = List.take 2 [a, b, a] from rfl, htk]
      exact List.take_prefix 2 (I.drop m)
    obtain ⟨r, hr⟩ := hpref2
    rw [← hr] at hmlt
    cases r with
    | nil =>
      have hm_eq : m = Nat.fib (2 * k) - 1 := by
        have := congrArg List.length hr; simp [hlenI] at this; omega
      rw [hm_eq, hdrop1, List.append_nil] at hr
      exact ne_of_lt hab (List.cons.inj hr).1
    | cons c cs =>
      cases hmlt with
      | rel h => exact absurd h (lt_irrefl _)
      | cons h =>
        cases h with
        | rel h' => exact absurd h' (lt_irrefl _)
        | cons h' =>
          cases h' with
          | rel hca =>
            have hmem : c ∈ I := List.mem_of_mem_drop (by rw [← hr]; simp)
            rcases hI_bin.mem c hmem with rfl | rfl
            · exact lt_irrefl _ hca
            · exact lt_irrefl _ (lt_trans hab hca)
          | cons hnil => cases hnil
  have hstep1 : lexStep I (Nat.fib (2 * k) - 1) = 1 := by
    have hexp : IsExplicitAt I (Nat.fib (2 * k) - 1) := by
      rw [isExplicitAt_iff_min_with_head (by rw [hlenI]; omega)]
      intro m hm hhead
      have hget1 : I[Nat.fib (2 * k) - 1]'(by rw [hlenI]; omega) = b := by
        have hg := List.drop_eq_getElem_cons (l := I) (i := Nat.fib (2 * k) - 1)
          (by rw [hlenI]; omega)
        rw [hdrop1] at hg; exact (List.cons.inj hg).1.symm
      rw [hget1] at hhead
      rw [hdrop1, List.drop_eq_getElem_cons hm, hhead]
      rcases (show m + 1 < I.length ∨ m = Nat.fib (2 * k) by rw [hlenI] at hm; omega)
        with hm1 | rfl
      · rw [List.drop_eq_getElem_cons hm1]
        rcases hI_bin.mem _ (List.getElem_mem hm1) with ha1 | hb1
        · rw [ha1]
          cases I.drop (m + 2) with
          | nil => exact le_rfl
          | cons _ _ => exact le_of_lt (List.Lex.cons (List.Lex.cons List.Lex.nil))
        · exfalso
          apply hI_nobb
          refine ⟨I.take m, I.drop (m + 2), ?_⟩
          have hd : I.drop m = b :: b :: I.drop (m + 2) := by
            rw [List.drop_eq_getElem_cons hm, hhead, List.drop_eq_getElem_cons hm1, hb1]
          calc I.take m ++ [b, b] ++ I.drop (m + 2) = I.take m ++ (b :: b :: I.drop (m + 2)) := by
                simp
            _ = I.take m ++ I.drop m := by rw [← hd]
            _ = I := List.take_append_drop m I
      · exfalso
        have hg := List.drop_eq_getElem_cons (l := I) (i := Nat.fib (2 * k)) hm
        rw [hdrop0] at hg; exact ne_of_lt hab ((List.cons.inj hg).1.trans hhead)
    rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp).2]; rfl
  have hstep0 : lexStep I (Nat.fib (2 * k)) = 1 := by
    have h1 := lexStep_le_remaining (w := I) (i := Nat.fib (2 * k)) (by rw [hlenI]; omega)
    have h2 := one_le_lexStep I (Nat.fib (2 * k))
    rw [hlenI] at h1; omega
  rw [lexParseFrom_of_lt (by rw [hlenI]; omega), hstep2, hdrop2,
    show Nat.fib (2 * k) - 2 + 1 = Nat.fib (2 * k) - 1 by omega,
    lexParseFrom_of_lt (by rw [hlenI]; omega), hstep1, hdrop1,
    show Nat.fib (2 * k) - 1 + 1 = Nat.fib (2 * k) by omega,
    lexParseFrom_of_lt (by rw [hlenI]; omega), hstep0, hdrop0,
    show Nat.fib (2 * k) + 1 = I.length by rw [hlenI],
    lexParseFrom_of_ge le_rfl]
  rfl

/-- Inductive tail of `lexParseFrom (editedFibInsBin a b (2 * k))` starting at
`f_{2k} - f_{2j} + 1` (`2 ≤ j ≤ k - 1`), producing `j + 1` phrases. -/
theorem length_lexParseFrom_editedFibInsBin_chain {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {k : ℕ} (hk : 3 ≤ k) :
    ∀ j, 2 ≤ j → j ≤ k - 1 →
      (lexParseFrom (editedFibInsBin a b (2 * k))
        (Nat.fib (2 * k) - Nat.fib (2 * j) + 1)).length = j + 1 := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j ih =>
    intro hj2 hjk
    rcases eq_or_lt_of_le hj2 with hjeq | hj3
    · have hj1 : j = 1 := by omega
      subst hj1
      have hf4 : Nat.fib (2 * (1 + 1)) = 3 := by decide
      have h4 : 4 ≤ Nat.fib (2 * k) := by
        have hm6 := Nat.fib_mono (show 6 ≤ 2 * k by omega)
        have hf6 : Nat.fib 6 = 8 := by decide
        omega
      rw [hf4, show Nat.fib (2 * k) - 3 + 1 = Nat.fib (2 * k) - 2 by omega,
        lexParseFrom_editedFibInsBin_tail hab hk]; rfl
    · have hk4 : 4 ≤ k := by omega
      have hlenI := length_editedFibInsBin a b (k := k) (by omega)
      have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
      have hfib_j := fib_sub_two_add_v (k := 2 * (j + 1)) (by omega)
      rw [show 2 * (j + 1) - 2 = 2 * j by omega] at hfib_j
      have hmono : Nat.fib (2 * (j + 1)) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
      have h2k1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
      have h2j : 2 ≤ Nat.fib (2 * j) := fibWord_two_le_length (by omega)
      have hstep := lexStep_editedFibInsBin_step hab hk4 (j := j + 1) (by omega) (by omega)
      rw [lexParseFrom_of_lt (by rw [hlenI]; omega), hstep,
        show Nat.fib (2 * k) - Nat.fib (2 * (j + 1)) + 1 + Nat.fib (2 * (j + 1) - 1) =
          Nat.fib (2 * k) - Nat.fib (2 * j) + 1 by omega,
        List.length_cons, ih (by omega) (by omega)]

/-- **Binary-alphabet insertion lower-bound family**: for every `k ≥ 3` and `a < b`,
`v(F''_{2k} · aba) = k + 1`. -/
theorem lexParseSize_editedFibInsBin {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexParseSize (editedFibInsBin a b (2 * k)) = k + 1 := by
  have hlenI := length_editedFibInsBin a b (k := k) (by omega)
  have hfib_k := fib_sub_two_add_v (k := 2 * k) (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  rw [lexParseSize_eq_length, lexParse_eq_from_zero,
    lexParseFrom_of_lt (by rw [hlenI]; omega), lexStep_editedFibInsBin_zero hab hk, Nat.zero_add,
    show Nat.fib (2 * k - 1) + 1 = Nat.fib (2 * k) - Nat.fib (2 * (k - 1)) + 1 by
      rw [show 2 * (k - 1) = 2 * k - 2 by omega]; omega,
    List.length_cons, length_lexParseFrom_editedFibInsBin_chain hab hk (k - 1) (by omega) le_rfl]
  omega

end Papers.arxiv_2402_19223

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

public import Papers.arxiv_2402_19223.UpperBounds
public import Papers.arxiv_2402_19223.AlphabetOrderingPadded
public import Papers.arxiv_2402_19223.EditParse
public import Papers.arxiv_2402_19223.EditVariants
public import Papers.arxiv_2402_19223.EditSentinel
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Edit Sensitivity Lower Bounds (`Theorem 2`) and `Θ(log n)` Tight Bounds

This module extends the Fibonacci edit lower-bound families (`T_{2k}`, `D_{2k}`, `I_{2,k}`) to
arbitrary string lengths `n ≥ 24` by prepending runs `b^m` (`m ≥ 3`), and combines the result with
`UpperBounds` (Theorem 1) and `AlphabetOrderingPadded` (Section 5) to establish tight `Θ(log n)`
bounds for all four sensitivity measures of lex-parse on every nontrivial linearly ordered
alphabet `α`.

## Main results

- `lexParseSize_replicate_b_editedFibSub`: `v(b^m · T_{2k}) = 2k` for `k ≥ 4`, `m ≥ 3`, `a < b`.
- `lexParseSize_replicate_b_editedFibDel`: `v(b^m · D_{2k}) = 2k` for `k ≥ 4`, `m ≥ 3`, `a < b`.
- `lexParseSize_replicate_b_editedFibInsBin`: `v(b^m · I_{2,k}) = k + 3` for `k ≥ 4`, `m ≥ 3`,
  `a < b`.
- `msSub_isBigO_log_lower`, `msDel_isBigO_log_lower`, `msIns_isBigO_log_lower`,
  `edit_sensitivity_lower_bounds`: **Theorem 2 (`thm:sensitivity_LB`, `main.tex:283`)** —
  `MS_sub(v, n), MS_del(v, n), MS_ins(v, n) ∈ Ω(log n)`.
- `sensitivity_theta_log`: combined tight `Θ(log n)` bounds for `MS_sub`, `MS_ins`, `MS_del`, and
  `AOS` on any nontrivial linearly ordered alphabet `α`.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Filter Asymptotics

/-! ## Local List, Lexicographic, and Fibonacci Helpers -/

private theorem append_lt_append_left_iff_s {α : Type*} [LinearOrder α] :
    ∀ (u x y : List α), u ++ x < u ++ y ↔ x < y
  | [], _, _ => Iff.rfl
  | c :: us, x, y => by
    simp only [List.cons_append]
    have hcons : (c :: (us ++ x) < c :: (us ++ y)) ↔ (us ++ x < us ++ y) := by
      constructor
      · intro h; cases h with | rel hlt => exact absurd hlt (lt_irrefl _) | cons h => exact h
      · exact List.Lex.cons
    rw [hcons]
    exact append_lt_append_left_iff_s us x y

private theorem lt_of_proper_prefix_s {α : Type*} [LinearOrder α] {u v : List α}
    (hpref : u <+: v) (hlt : u.length < v.length) : u < v := by
  obtain ⟨t, rfl⟩ := hpref
  have hne : t ≠ [] := by intro h; subst h; simp at hlt
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hnil : ([] : List α) < c :: cs := List.Lex.nil
  simpa using (append_lt_append_left_iff_s u [] (c :: cs)).mpr hnil

private theorem prefix_of_lt_of_append_gt {α : Type*} [LinearOrder α] :
    ∀ {u v s : List α}, u < v → v ++ s < u ++ s → u <+: v
  | [], _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, hlt, _ => by cases hlt
  | x :: xs, y :: ys, s, hlt, hgt => by
    cases hlt with
    | rel hxy =>
      exfalso
      simp only [List.cons_append] at hgt
      cases hgt with
      | rel hyx => exact lt_irrefl _ (lt_trans hxy hyx)
      | cons _ => exact lt_irrefl _ hxy
    | cons htail =>
      simp only [List.cons_append] at hgt
      have hgt' : ys ++ s < xs ++ s := by
        cases hgt with
        | rel h => exact absurd h (lt_irrefl _)
        | cons h => exact h
      exact List.cons_prefix_cons.mpr ⟨rfl, prefix_of_lt_of_append_gt htail hgt'⟩

private theorem isPrefix_of_prefix_of_le_of_le_s {α : Type*} [LinearOrder α] {u x y z : List α}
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

private theorem lcpLen_append_left_eq_s {α : Type*} [DecidableEq α] :
    ∀ (u x y : List α), List.lcpLen (u ++ x) (u ++ y) = u.length + List.lcpLen x y
  | [], x, y => by simp
  | c :: us, x, y => by
    simp only [List.cons_append, List.lcpLen_cons_cons_self, List.length_cons,
      lcpLen_append_left_eq_s us x y]
    omega

private theorem fib_sub_two_add_s {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  conv_lhs => rw [h1]
  rw [Nat.fib_add_two, h2]

private theorem fib_even_bounds_s {k : ℕ} (hk : 4 ≤ k) :
    Nat.fib (2 * k) = Nat.fib (2 * k - 2) + Nat.fib (2 * k - 1) ∧
    Nat.fib (2 * k - 1) = Nat.fib (2 * k - 3) + Nat.fib (2 * k - 2) ∧
    2 ≤ Nat.fib (2 * k - 2) ∧
    2 ≤ Nat.fib (2 * k - 3) := by
  have hfib_k := fib_sub_two_add_s (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add_s (k := 2 * k - 1) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  exact ⟨hfib_k, hfib_k1, fibWord_two_le_length (by omega), fibWord_two_le_length (by omega)⟩

private theorem fib_le_two_pow_s : ∀ n, Nat.fib n ≤ 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [Nat.fib_add_two, pow_succ', pow_succ']
    have h1 := fib_le_two_pow_s n
    have h2 := fib_le_two_pow_s (n + 1)
    have hmono : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ## Generic Transfer When Prepended Character Exceeds All Suffixes -/

private theorem lexLcp_cons_succ_of_gt_all {α : Type*} [LinearOrder α] {c : α} {W : List α}
    (hgt : ∀ i < W.length, W.drop i < c :: W) {r : ℕ} (hr : r < W.length) :
    lexLcp (c :: W) (r + 1) = lexLcp W r := by
  have hr' : r + 1 < (c :: W).length := by simp; omega
  cases hpr : prevSuffixPos W r with
  | none =>
    have hmin := (prevSuffixPos_eq_none_iff hr).mp hpr
    rw [lexLcp_eq_zero_of_min hr hmin]
    refine lexLcp_eq_zero_of_min hr' fun m hm ↦ ?_
    cases m with
    | zero => simpa using le_of_lt (hgt r hr)
    | succ m' => simpa using hmin m' (by simp at hm; omega)
  | some j =>
    have hprev := (prevSuffixPos_eq_some_iff hr).mp hpr
    rw [lexLcp_eq_of_isPrevSuffix hr hprev]
    have hprev_c : IsPrevSuffix (c :: W) (r + 1) (j + 1) := by
      refine ⟨by simp only [List.length_cons, Nat.add_lt_add_iff_right]; exact hprev.lt_length,
        by simpa using hprev.drop_lt, fun m hm hlt ↦ ?_⟩
      cases m with
      | zero => exact absurd hlt (not_lt_of_gt (by simpa using hgt r hr))
      | succ m' => simpa using hprev.max_lt m' (by simp at hm; omega) (by simpa using hlt)
    rw [lexLcp_eq_of_isPrevSuffix hr' hprev_c]; simp

private theorem lexParseFrom_cons_succ_of_gt_all {α : Type*} [LinearOrder α] {c : α} {W : List α}
    (hgt : ∀ i < W.length, W.drop i < c :: W) (r : ℕ) :
    lexParseFrom (c :: W) (r + 1) = lexParseFrom W r := by
  suffices h : ∀ d r, W.length - r = d → lexParseFrom (c :: W) (r + 1) = lexParseFrom W r from
    h (W.length - r) r rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hd
    rcases lt_or_ge r W.length with hr | hr
    · have hstep : lexStep (c :: W) (r + 1) = lexStep W r := by
        rw [lexStep_eq_max, lexStep_eq_max, lexLcp_cons_succ_of_gt_all hgt hr]
      have hpos : 1 ≤ lexStep W r := one_le_lexStep W r
      rw [lexParseFrom_of_lt (by simp; omega : r + 1 < (c :: W).length),
        lexParseFrom_of_lt hr, hstep, List.drop_succ_cons,
        show r + 1 + lexStep W r = (r + lexStep W r) + 1 by omega]
      congr 1
      exact ih (W.length - (r + lexStep W r)) (by omega) (r + lexStep W r) rfl
    · rw [lexParseFrom_of_ge (by simp; omega : (c :: W).length ≤ r + 1), lexParseFrom_of_ge hr]

private theorem isPrevSuffix_cons_zero_of_maxsuf {α : Type*} [LinearOrder α] {c : α} {W : List α}
    {j : ℕ} (hj : j < W.length) (hmax : ∀ i < W.length, W.drop i ≤ W.drop j)
    (hlt : W.drop j < c :: W) :
    IsPrevSuffix (c :: W) 0 (j + 1) := by
  refine ⟨by simp; omega, by simpa using hlt, fun m hm hmlt ↦ ?_⟩
  cases m with
  | zero => exact absurd hmlt (lt_irrefl _)
  | succ m' => simpa using hmax m' (by simp at hm; omega)

/-! ## Common Prefix / `maxsuf` Comparison for `F''_{2k} ++ suf` -/

private theorem dropLast2_fibWord_even_prefixes {α : Type*} (a b : α)
    {k : ℕ} (hk : 4 ≤ k) :
    (dropLast2 (fibWord a b (2 * k - 2)) ++ [b, a] <+: dropLast2 (fibWord a b (2 * k))) ∧
    ([b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] <+:
      (dropLast2 (fibWord a b (2 * k))).drop (Nat.fib (2 * k - 3) - 1)) := by
  let F := fibWord a b (2 * k)
  let w := dropLast2 F
  have hlenF : F.length = Nat.fib (2 * k) := length_fibWord a b (2 * k)
  have hfib_k := fib_sub_two_add_s (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add_s (k := 2 * k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add_s (k := 2 * k - 2) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  rw [show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hfib_k2
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have h2_3 : 2 ≤ Nat.fib (2 * k - 3) := fibWord_two_le_length (by omega)
  have h2_4 : 2 ≤ Nat.fib (2 * k - 4) := fibWord_two_le_length (by omega)
  have hev2 : Even (2 * k - 2) := ⟨k - 1, by omega⟩
  have ⟨hd2_eq, hFe2, hGe2⟩ := fibWord_fibG_split a b (2 * k - 2) (by omega)
  have hF2_eq : fibWord a b (2 * k - 2) = dropLast2 (fibWord a b (2 * k - 2)) ++ [b, a] := by
    rw [dropLast2_eq_take, length_fibWord,
      ← show (fibWord a b (2 * k - 2)).drop (Nat.fib (2 * k - 2) - 2) = [b, a]
        by simpa [hev2] using hFe2, List.take_append_drop]
  have hG2_eq : fibG a b (2 * k - 2) = dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] := by
    have hlg : (fibG a b (2 * k - 2)).length = Nat.fib (2 * k - 2) := length_fibG a b (by omega)
    rw [hd2_eq, dropLast2_eq_take, hlg,
      ← show (fibG a b (2 * k - 2)).drop (Nat.fib (2 * k - 2) - 2) = [a, b]
        by simpa [hev2] using hGe2, List.take_append_drop]
  have hF_dec1 : F = fibWord a b (2 * k - 1) ++ fibWord a b (2 * k - 2) :=
    fibWord_succ_succ a b (by omega)
  have hF_dec2 :
      F = fibWord a b (2 * k - 3) ++ fibG a b (2 * k - 2) ++ fibWord a b (2 * k - 2) := by
    have h1 : fibWord a b (2 * k - 1) = fibWord a b (2 * k - 2) ++ fibWord a b (2 * k - 3) := by
      rw [fibWord_succ_succ a b (by omega), show 2 * k - 1 - 1 = 2 * k - 2 by omega,
        show 2 * k - 1 - 2 = 2 * k - 3 by omega]
    have h2 : fibWord a b (2 * k - 2) = fibWord a b (2 * k - 3) ++ fibWord a b (2 * k - 4) := by
      rw [fibWord_succ_succ a b (by omega), show 2 * k - 2 - 1 = 2 * k - 3 by omega,
        show 2 * k - 2 - 2 = 2 * k - 4 by omega]
    rw [hF_dec1, h1, h2, fibG_of_ge_three a b (by omega),
      show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega]
    simp [List.append_assoc]
  have hpref1 : dropLast2 (fibWord a b (2 * k - 2)) ++ [b, a] <+: w := by
    rw [← hF2_eq]
    obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ 2 * k - 2)
      (by omega : 2 * k - 2 ≤ 2 * k)
    change fibWord a b (2 * k - 2) ++ t = F at ht
    rw [show w = dropLast2 F from rfl, dropLast2_eq_take, hlenF, ← ht, List.take_append,
      List.take_of_length_le (by rw [length_fibWord]; omega)]
    exact List.prefix_append _ _
  have hodd3 : fibWord a b (2 * k - 3) = dropLast1 (fibWord a b (2 * k - 3)) ++ [b] := by
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k - 3) (by omega)
    have hodd : ¬Even (2 * k - 3) := by intro ⟨t, ht⟩; omega
    have hd1 : (fibWord a b (2 * k - 3)).drop (Nat.fib (2 * k - 3) - 1) = [b] := by
      rw [show Nat.fib (2 * k - 3) - 1 = (Nat.fib (2 * k - 3) - 2) + 1 by omega,
        ← List.drop_drop, h2]
      simp [hodd]
    rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
  have hpref2 : [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] <+:
      w.drop (Nat.fib (2 * k - 3) - 1) := by
    have hprefF : fibWord a b (2 * k - 3) ++ fibG a b (2 * k - 2) <+: w := by
      have hlg : (fibG a b (2 * k - 2)).length = Nat.fib (2 * k - 2) := length_fibG a b (by omega)
      rw [show w = dropLast2 F from rfl, dropLast2_eq_take, hlenF, hF_dec2, List.take_append,
        List.take_of_length_le (by rw [List.length_append, length_fibWord, hlg]; omega)]
      exact List.prefix_append _ _
    obtain ⟨r, hr⟩ := hprefF
    rw [← hr, hodd3, hG2_eq]
    simp only [List.append_assoc]
    rw [show Nat.fib (2 * k - 3) - 1 = (dropLast1 (fibWord a b (2 * k - 3))).length by simp,
      List.drop_left]
    exact ⟨r, by simp [List.append_assoc]⟩
  exact ⟨hpref1, hpref2⟩

private theorem cons_b_append_step_zero_data {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 4 ≤ k) (suf : List α) :
    let W := dropLast2 (fibWord a b (2 * k)) ++ suf
    W.drop (Nat.fib (2 * k - 3) - 1) < b :: W ∧
    List.lcpLen (b :: W) (W.drop (Nat.fib (2 * k - 3) - 1)) = Nat.fib (2 * k - 2) - 1 := by
  intro W
  have ⟨hfib_k, hfib_k1, h2_2, h2_3⟩ := fib_even_bounds_s hk
  have ⟨hpref1, hpref2⟩ := dropLast2_fibWord_even_prefixes a b hk
  obtain ⟨r₁, hr₁⟩ := hpref1
  obtain ⟨r₂, hr₂⟩ := hpref2
  have hbW : b :: W = (b :: dropLast2 (fibWord a b (2 * k - 2))) ++ [b, a] ++ (r₁ ++ suf) := by
    simp only [W, ← hr₁, List.append_assoc, List.cons_append]
  have hWdrop : W.drop (Nat.fib (2 * k - 3) - 1) =
      (b :: dropLast2 (fibWord a b (2 * k - 2))) ++ [a, b] ++ (r₂ ++ suf) := by
    rw [show W = dropLast2 (fibWord a b (2 * k)) ++ suf from rfl,
      List.drop_append_of_le_length (by simp; omega), ← hr₂]
    simp [List.append_assoc]
  constructor
  · rw [hbW, hWdrop, List.append_assoc, List.append_assoc, append_lt_append_left_iff_s]
    exact List.Lex.rel hab
  · rw [hbW, hWdrop, List.append_assoc, List.append_assoc, lcpLen_append_left_eq_s]
    simp only [List.length_cons, length_dropLast2, length_fibWord, List.cons_append,
      List.lcpLen_cons_cons, ne_of_gt hab, ↓reduceIte]
    omega

private theorem dropLast2_fibWord_head_a {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    [a] <+: dropLast2 (fibWord a b (2 * k)) := by
  have h4 : 4 ≤ Nat.fib (2 * k) := by
    have hm6 := Nat.fib_mono (show 6 ≤ 2 * k by omega)
    have hf6 : Nat.fib 6 = 8 := by decide
    omega
  obtain ⟨t, ht⟩ := fibWord_prefix_le a b (j := 2) (k := 2 * k) (by omega) (by omega)
  rw [fibWord_two] at ht
  rw [dropLast2_eq_take, length_fibWord, ← ht, List.take_append,
    List.take_of_length_le (by simp; omega)]
  exact List.prefix_append _ _

private theorem head?_append_lt_b {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) (suf : List α) :
    ∀ c ∈ (dropLast2 (fibWord a b (2 * k)) ++ suf).head?, c < b := by
  obtain ⟨t, ht⟩ := dropLast2_fibWord_head_a a b hk
  intro c hc
  rw [← ht, List.singleton_append, List.cons_append, List.head?_cons, Option.mem_some_iff] at hc
  rw [← hc]
  exact hab

/-! ## Padded Substitution Family `b^m · T_{2k}` -/

/-- For `k ≥ 4` and `a < b`, prepending a single `b` to `T_{2k}` produces `2k - 1` lex-parse
phrases. -/
theorem lexParseSize_cons_b_editedFibSub {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 4 ≤ k) :
    lexParseSize (b :: editedFibSub a b (2 * k)) = 2 * k - 1 := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have ⟨hfib_k, hfib_k1, h2_2, h2_3⟩ := fib_even_bounds_s hk
  have hmax : ∀ i < T.length, T.drop i ≤ T.drop (Nat.fib (2 * k - 3) - 1) :=
    maxsuf_editedFibSub hab (by omega)
  have ⟨hlt0, hlcp0⟩ : T.drop (Nat.fib (2 * k - 3) - 1) < b :: T ∧
      List.lcpLen (b :: T) (T.drop (Nat.fib (2 * k - 3) - 1)) = Nat.fib (2 * k - 2) - 1 := by
    simpa [T, editedFibSub_eq] using cons_b_append_step_zero_data hab hk [a, a]
  have hgt_all : ∀ i < T.length, T.drop i < b :: T := fun i hi ↦ lt_of_le_of_lt (hmax i hi) hlt0
  have hprev0 : IsPrevSuffix (b :: T) 0 (Nat.fib (2 * k - 3)) := by
    have h := isPrevSuffix_cons_zero_of_maxsuf (by rw [hlenT]; omega) hmax hlt0
    rwa [show Nat.fib (2 * k - 3) - 1 + 1 = Nat.fib (2 * k - 3) by omega] at h
  have hstep0 : lexStep (b :: T) 0 = Nat.fib (2 * k - 2) - 1 := by
    rw [lexStep_eq_max, lexLcp_eq_of_isPrevSuffix (by simp) hprev0, List.drop_zero,
      show Nat.fib (2 * k - 3) = (Nat.fib (2 * k - 3) - 1) + 1 by omega, List.drop_succ_cons,
      hlcp0, max_eq_right (by omega)]
  have hstepZ : lexStep T (Nat.fib (2 * k - 2) - 2) = Nat.fib (2 * k - 3) + 1 := by
    have h := lexStep_subZ hab (k := k) (i := k - 2) (by omega) (by omega) le_rfl
    simpa [T, show 2 * (k - 2) + 3 = 2 * k - 1 by omega,
      show 2 * (k - 2) + 1 = 2 * k - 3 by omega,
      show Nat.fib (2 * k) - Nat.fib (2 * k - 1) - 2 = Nat.fib (2 * k - 2) - 2 by omega] using h
  have htail := length_lexParseFrom_editedFibSub_subX hab (k := k) (by omega) (k - 3) le_rfl
  rw [show 2 * (k - 3) + 4 = 2 * k - 2 by omega,
    show Nat.fib (2 * k) - Nat.fib (2 * k - 2) - 1 = Nat.fib (2 * k - 1) - 1 by omega] at htail
  rw [lexParseSize_eq_length, lexParse_eq_from_zero, lexParseFrom_of_lt (by simp), hstep0,
    Nat.zero_add, show Nat.fib (2 * k - 2) - 1 = (Nat.fib (2 * k - 2) - 2) + 1 by omega,
    lexParseFrom_cons_succ_of_gt_all hgt_all, lexParseFrom_of_lt (by rw [hlenT]; omega), hstepZ,
    show Nat.fib (2 * k - 2) - 2 + (Nat.fib (2 * k - 3) + 1) = Nat.fib (2 * k - 1) - 1 by omega,
    List.length_cons, List.length_cons, htail]
  omega

/-- For `k ≥ 4`, `m ≥ 3`, and `a < b`, `v(b^m · T_{2k}) = 2k`. -/
theorem lexParseSize_replicate_b_editedFibSub {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k m : ℕ} (hk : 4 ≤ k) (hm : 3 ≤ m) :
    lexParseSize (List.replicate m b ++ editedFibSub a b (2 * k)) = 2 * k := by
  have hlenT : (editedFibSub a b (2 * k)).length = Nat.fib (2 * k) :=
    length_editedFibSub a b (by omega)
  have h2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
  have hhead : ∀ c ∈ (editedFibSub a b (2 * k)).head?, c < b := by
    rw [editedFibSub_eq]; exact head?_append_lt_b hab (by omega) [a, a]
  have hmax : ∀ c ∈ editedFibSub a b (2 * k), c ≤ b := fun c hc ↦ by
    rcases (isBinary_editedFibSub a b (2 * k)).mem c hc with rfl | rfl
    · exact le_of_lt hab
    · exact le_rfl
  have hne : editedFibSub a b (2 * k) ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [lexParseSize_eq_length, lexParse_replicate_append_ge_three hm hhead hmax
    (editedFibSub_no_bb (ne_of_lt hab) (2 * k)) hne, List.length_cons, ← lexParseSize_eq_length,
    lexParseSize_cons_b_editedFibSub hab hk]
  omega

/-! ## Padded Deletion Family `b^m · D_{2k}` -/

private theorem maxsuf_editedFibDel {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 4 ≤ k) :
    ∀ i < (editedFibDel a b (2 * k)).length,
      (editedFibDel a b (2 * k)).drop i ≤
        (editedFibDel a b (2 * k)).drop (Nat.fib (2 * k - 3) - 1) := by
  let w := dropLast2 (fibWord a b (2 * k))
  let D := editedFibDel a b (2 * k)
  let T := editedFibSub a b (2 * k)
  have hlenD : D.length = Nat.fib (2 * k) - 1 := length_editedFibDel a b (by omega)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have hwlen : w.length = Nat.fib (2 * k) - 2 := by simp [w]
  have ⟨hfib_k, hfib_k1, h2_2, h2_3⟩ := fib_even_bounds_s hk
  have hmin : ∀ c ∈ w, a ≤ c := min_a_dropLast2_fibWord hab (2 * k)
  intro i hi
  rcases lt_or_eq_of_le (show i ≤ Nat.fib (2 * k) - 2 by rw [hlenD] at hi; omega) with hilt | rfl
  · by_contra hgt; push Not at hgt
    have hTlt : T.drop (Nat.fib (2 * k - 3) - 1) < T.drop i := by
      rw [show T = w ++ List.replicate 2 a by simp [T, w, editedFibSub_eq],
        append_replicate_min_drop_lt_iff hmin 2 (by omega) (by omega)]
      rw [show editedFibDel a b (2 * k) = w ++ List.replicate 1 a
        by simp [w, editedFibDel_eq]] at hgt
      exact (append_replicate_min_drop_lt_iff hmin 1 (by omega) (by omega)).mp hgt
    exact not_lt_of_ge (maxsuf_editedFibSub hab (by omega) i (by rw [hlenT]; omega)) hTlt
  · have hDlast : D.drop (Nat.fib (2 * k) - 2) = [a] := by
      rw [show D = w ++ [a] from editedFibDel_eq a b (2 * k), ← hwlen, List.drop_left]
    obtain ⟨r₂, hr₂⟩ := (dropLast2_fibWord_even_prefixes a b hk).2
    have hDmax : D.drop (Nat.fib (2 * k - 3) - 1) =
        b :: (dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] ++ r₂ ++ [a]) := by
      rw [show D = w ++ [a] from editedFibDel_eq a b (2 * k),
        List.drop_append_of_le_length (by omega), ← hr₂]
      simp [List.append_assoc]
    rw [hDlast, hDmax]
    exact le_of_lt (List.Lex.rel hab)

/-- For `k ≥ 4` and `a < b`, prepending a single `b` to `D_{2k}` produces `2k - 1` lex-parse
phrases. -/
theorem lexParseSize_cons_b_editedFibDel {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 4 ≤ k) :
    lexParseSize (b :: editedFibDel a b (2 * k)) = 2 * k - 1 := by
  let D := editedFibDel a b (2 * k)
  have hlenD : D.length = Nat.fib (2 * k) - 1 := length_editedFibDel a b (by omega)
  have ⟨hfib_k, hfib_k1, h2_2, h2_3⟩ := fib_even_bounds_s hk
  have hmax : ∀ i < D.length, D.drop i ≤ D.drop (Nat.fib (2 * k - 3) - 1) :=
    maxsuf_editedFibDel hab hk
  have ⟨hlt0, hlcp0⟩ : D.drop (Nat.fib (2 * k - 3) - 1) < b :: D ∧
      List.lcpLen (b :: D) (D.drop (Nat.fib (2 * k - 3) - 1)) = Nat.fib (2 * k - 2) - 1 := by
    simpa [D, editedFibDel_eq] using cons_b_append_step_zero_data hab hk [a]
  have hgt_all : ∀ i < D.length, D.drop i < b :: D := fun i hi ↦ lt_of_le_of_lt (hmax i hi) hlt0
  have hprev0 : IsPrevSuffix (b :: D) 0 (Nat.fib (2 * k - 3)) := by
    have h := isPrevSuffix_cons_zero_of_maxsuf (by rw [hlenD]; omega) hmax hlt0
    rwa [show Nat.fib (2 * k - 3) - 1 + 1 = Nat.fib (2 * k - 3) by omega] at h
  have hstep0 : lexStep (b :: D) 0 = Nat.fib (2 * k - 2) - 1 := by
    rw [lexStep_eq_max, lexLcp_eq_of_isPrevSuffix (by simp) hprev0, List.drop_zero,
      show Nat.fib (2 * k - 3) = (Nat.fib (2 * k - 3) - 1) + 1 by omega, List.drop_succ_cons,
      hlcp0, max_eq_right (by omega)]
  have hstepZ : lexStep D (Nat.fib (2 * k - 2) - 2) = Nat.fib (2 * k - 3) + 1 := by
    have h := lexStep_editedFibDel_subZ hab (k := k) (i := k - 2) (by omega) (by omega) le_rfl
    simpa [D, show 2 * (k - 2) + 3 = 2 * k - 1 by omega,
      show 2 * (k - 2) + 1 = 2 * k - 3 by omega,
      show Nat.fib (2 * k) - Nat.fib (2 * k - 1) - 2 = Nat.fib (2 * k - 2) - 2 by omega] using h
  have htail := length_lexParseFrom_editedFibDel_subX hab (k := k) (by omega) (k - 3) le_rfl
  rw [show 2 * (k - 3) + 4 = 2 * k - 2 by omega,
    show Nat.fib (2 * k) - Nat.fib (2 * k - 2) - 1 = Nat.fib (2 * k - 1) - 1 by omega] at htail
  rw [lexParseSize_eq_length, lexParse_eq_from_zero, lexParseFrom_of_lt (by simp), hstep0,
    Nat.zero_add, show Nat.fib (2 * k - 2) - 1 = (Nat.fib (2 * k - 2) - 2) + 1 by omega,
    lexParseFrom_cons_succ_of_gt_all hgt_all, lexParseFrom_of_lt (by rw [hlenD]; omega), hstepZ,
    show Nat.fib (2 * k - 2) - 2 + (Nat.fib (2 * k - 3) + 1) = Nat.fib (2 * k - 1) - 1 by omega,
    List.length_cons, List.length_cons, htail]
  omega

/-- For `k ≥ 4`, `m ≥ 3`, and `a < b`, `v(b^m · D_{2k}) = 2k`. -/
theorem lexParseSize_replicate_b_editedFibDel {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k m : ℕ} (hk : 4 ≤ k) (hm : 3 ≤ m) :
    lexParseSize (List.replicate m b ++ editedFibDel a b (2 * k)) = 2 * k := by
  have hlenD : (editedFibDel a b (2 * k)).length = Nat.fib (2 * k) - 1 :=
    length_editedFibDel a b (by omega)
  have h2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
  have hhead : ∀ c ∈ (editedFibDel a b (2 * k)).head?, c < b := by
    rw [editedFibDel_eq]; exact head?_append_lt_b hab (by omega) [a]
  have hmax : ∀ c ∈ editedFibDel a b (2 * k), c ≤ b := fun c hc ↦ by
    have hmemT : c ∈ editedFibSub a b (2 * k) := by
      rw [editedFibDel_eq] at hc; rw [editedFibSub_eq]
      rcases List.mem_append.mp hc with h1 | h2'
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h2' ⊢; exact h2')
    rcases (isBinary_editedFibSub a b (2 * k)).mem c hmemT with rfl | rfl
    · exact le_of_lt hab
    · exact le_rfl
  have hnobb : ¬([b, b] <:+: editedFibDel a b (2 * k)) := fun ⟨u, v, huv⟩ ↦ by
    apply editedFibSub_no_bb (ne_of_lt hab) (2 * k)
    refine ⟨u, v ++ [a], ?_⟩
    have hT : editedFibSub a b (2 * k) = editedFibDel a b (2 * k) ++ [a] := by
      rw [editedFibSub_eq, editedFibDel_eq]; simp [List.append_assoc]
    rw [hT, ← huv]; simp [List.append_assoc]
  have hne : editedFibDel a b (2 * k) ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [lexParseSize_eq_length, lexParse_replicate_append_ge_three hm hhead hmax hnobb hne,
    List.length_cons, ← lexParseSize_eq_length, lexParseSize_cons_b_editedFibDel hab hk]
  omega

/-! ## Padded Binary-Alphabet Insertion Family `b^m · I_{2,k}` -/

private theorem editedFibInsBin_no_bb {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    ¬([b, b] <:+: editedFibInsBin a b (2 * k)) := by
  rintro ⟨u, v, huv⟩
  have hF_eq : fibWord a b (2 * k + 1) = fibWord a b (2 * k - 1) ++ fibG a b (2 * k) := by
    simpa [show 2 * k + 1 - 2 = 2 * k - 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega] using
      fibWord_eq_fibWord_append_fibG a b (k := 2 * k + 1) (by omega)
  rw [editedFibInsBin_eq_fibG_append_a a b (by omega)] at huv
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

private theorem isBinary_editedFibInsBin {α : Type*} (a b : α) (k : ℕ) :
    IsBinary a b (editedFibInsBin a b k) := ⟨fun c hc ↦ by
  rw [editedFibInsBin_eq, List.mem_append] at hc
  rcases hc with h1 | h2
  · rw [dropLast2_eq_take] at h1
    exact (isBinary_fibWord a b k).mem c (List.mem_of_mem_take h1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl <;> simp⟩

private theorem maxsuf_editedFibInsBin {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 4 ≤ k) :
    ∀ i < (editedFibInsBin a b (2 * k)).length,
      (editedFibInsBin a b (2 * k)).drop i ≤
        (editedFibInsBin a b (2 * k)).drop (Nat.fib (2 * k - 3) - 1) := by
  let F := fibWord a b (2 * k)
  let w := dropLast2 F
  let T := editedFibSub a b (2 * k)
  let I := editedFibInsBin a b (2 * k)
  have hlenF : F.length = Nat.fib (2 * k) := length_fibWord a b (2 * k)
  have hlenI : I.length = Nat.fib (2 * k) + 1 := length_editedFibInsBin a b (by omega)
  have hwlen : w.length = Nat.fib (2 * k) - 2 := by simp [w, hlenF]
  have hfib_k := fib_sub_two_add_s (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add_s (k := 2 * k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add_s (k := 2 * k - 2) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  rw [show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hfib_k2
  have h2_2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have h2_3 : 2 ≤ Nat.fib (2 * k - 3) := fibWord_two_le_length (by omega)
  have h2_4 : 2 ≤ Nat.fib (2 * k - 4) := fibWord_two_le_length (by omega)
  have hF_eq : F = w ++ [b, a] := by
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega)
    have hev : Even (2 * k) := ⟨k, by omega⟩
    rw [show w = dropLast2 F from rfl, dropLast2_eq_take, hlenF,
      ← show F.drop (Nat.fib (2 * k) - 2) = [b, a] by simpa [hev] using h2, List.take_append_drop]
  have hTI_lt : ∀ p < Nat.fib (2 * k) - 2, T.drop p < I.drop p := fun p hp ↦ by
    rw [show T = w ++ [a, a] from editedFibSub_eq a b (2 * k),
      show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k),
      List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      append_lt_append_left_iff_s]
    exact List.Lex.cons (List.Lex.rel hab)
  have hIF_lt : ∀ p < Nat.fib (2 * k) - 2, I.drop p < F.drop p := fun p hp ↦ by
    rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k),
      List.drop_append_of_le_length (by omega)]
    conv_rhs => rw [hF_eq, List.drop_append_of_le_length (by omega)]
    exact (append_lt_append_left_iff_s _ [a, b, a] [b, a]).mpr (List.Lex.rel hab)
  obtain ⟨r₂, hr₂⟩ := (dropLast2_fibWord_even_prefixes a b hk).2
  have hImax_pref : b :: dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] <+:
      I.drop (Nat.fib (2 * k - 3) - 1) := by
    rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k),
      List.drop_append_of_le_length (by omega), ← hr₂]
    exact ⟨r₂ ++ [a, b, a], by simp [List.append_assoc]⟩
  have hImax_ba : [b, a] <+: I.drop (Nat.fib (2 * k - 3) - 1) := by
    obtain ⟨t, ht⟩ := dropLast2_fibWord_head_a a b (k := k - 1) (by omega)
    rw [show 2 * (k - 1) = 2 * k - 2 by omega] at ht
    obtain ⟨s, hs⟩ := hImax_pref
    refine ⟨t ++ [a, b] ++ s, ?_⟩
    rw [← hs, ← ht]; simp [List.append_assoc]
  intro i hi
  rcases lt_or_ge i (Nat.fib (2 * k) - 2) with hilt | hige
  · rcases eq_or_ne i (Nat.fib (2 * k - 3) - 1) with rfl | hne3
    · exact le_rfl
    rcases eq_or_ne i (Nat.fib (2 * k - 1) - 1) with rfl | hne1
    · -- Compare `I.drop (f_{2k-1} - 1)` vs `I.drop (f_{2k-3} - 1)`: former is a proper prefix.
      have hF_dec1 : F = fibWord a b (2 * k - 1) ++ fibWord a b (2 * k - 2) :=
        fibWord_succ_succ a b (by omega)
      have hF_dec2 :
          F = fibWord a b (2 * k - 3) ++ fibG a b (2 * k - 2) ++ fibWord a b (2 * k - 2) := by
        have h1 : fibWord a b (2 * k - 1) = fibWord a b (2 * k - 2) ++ fibWord a b (2 * k - 3) := by
          rw [fibWord_succ_succ a b (by omega), show 2 * k - 1 - 1 = 2 * k - 2 by omega,
            show 2 * k - 1 - 2 = 2 * k - 3 by omega]
        have h2 : fibWord a b (2 * k - 2) = fibWord a b (2 * k - 3) ++ fibWord a b (2 * k - 4) := by
          rw [fibWord_succ_succ a b (by omega), show 2 * k - 2 - 1 = 2 * k - 3 by omega,
            show 2 * k - 2 - 2 = 2 * k - 4 by omega]
        rw [hF_dec1, h1, h2, fibG_of_ge_three a b (by omega),
          show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega]
        simp [List.append_assoc]
      have hodd_b : ∀ r, 3 ≤ r → ¬Even r → fibWord a b r = dropLast1 (fibWord a b r) ++ [b] := by
        intro r hr hrodd
        have ⟨_, h2, _⟩ := fibWord_fibG_split a b r hr
        have h2r := fibWord_two_le_length hr
        have hd1 : (fibWord a b r).drop (Nat.fib r - 1) = [b] := by
          rw [show Nat.fib r - 1 = (Nat.fib r - 2) + 1 by omega, ← List.drop_drop, h2]
          simp [hrodd]
        rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
      have ⟨hd2_eq, _, hGe⟩ := fibWord_fibG_split a b (2 * k - 2) (by omega)
      have hev2 : Even (2 * k - 2) := ⟨k - 1, by omega⟩
      have hG_eq : fibG a b (2 * k - 2) = dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] := by
        have hlg : (fibG a b (2 * k - 2)).length = Nat.fib (2 * k - 2) := length_fibG a b (by omega)
        rw [hd2_eq, dropLast2_eq_take, hlg,
          ← show (fibG a b (2 * k - 2)).drop (Nat.fib (2 * k - 2) - 2) = [a, b]
            by simpa [hev2] using hGe, List.take_append_drop]
      have hdF1 : w = fibWord a b (2 * k - 1) ++ dropLast2 (fibWord a b (2 * k - 2)) := by
        rw [show w = dropLast2 F from rfl, dropLast2_eq_take, hF_dec1, List.length_append,
          length_fibWord, length_fibWord, List.take_append,
          List.take_of_length_le (by rw [length_fibWord]; omega), length_fibWord,
          show Nat.fib (2 * k - 1) + Nat.fib (2 * k - 2) - 2 - Nat.fib (2 * k - 1) =
            Nat.fib (2 * k - 2) - 2 by omega, dropLast2_eq_take, length_fibWord]
      have hdF2 : w = fibWord a b (2 * k - 3) ++ fibG a b (2 * k - 2) ++
          dropLast2 (fibWord a b (2 * k - 2)) := by
        have hlg : (fibG a b (2 * k - 2)).length = Nat.fib (2 * k - 2) := length_fibG a b (by omega)
        rw [show w = dropLast2 F from rfl, dropLast2_eq_take, hF_dec2, List.length_append,
          List.length_append, length_fibWord, length_fibWord, hlg, List.take_append,
          List.take_of_length_le (by rw [List.length_append, length_fibWord, hlg]; omega),
          List.length_append, length_fibWord, hlg,
          show Nat.fib (2 * k - 3) + Nat.fib (2 * k - 2) + Nat.fib (2 * k - 2) - 2 -
            (Nat.fib (2 * k - 3) + Nat.fib (2 * k - 2)) = Nat.fib (2 * k - 2) - 2 by omega,
          dropLast2_eq_take, length_fibWord]
      have hI_p1 : I.drop (Nat.fib (2 * k - 1) - 1) =
          [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b, a] := by
        rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k), hdF1,
          hodd_b (2 * k - 1) (by omega) (by intro ⟨t, ht⟩; omega)]
        simp only [List.append_assoc]
        rw [show Nat.fib (2 * k - 1) - 1 = (dropLast1 (fibWord a b (2 * k - 1))).length by simp,
          List.drop_left]
      have hI_p3 : I.drop (Nat.fib (2 * k - 3) - 1) =
          [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] ++
            dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b, a] := by
        rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k), hdF2,
          hodd_b (2 * k - 3) (by omega) (by intro ⟨t, ht⟩; omega), hG_eq]
        simp only [List.append_assoc]
        rw [show Nat.fib (2 * k - 3) - 1 = (dropLast1 (fibWord a b (2 * k - 3))).length by simp,
          List.drop_left]
      obtain ⟨t, ht⟩ := dropLast2_fibWord_head_a a b (k := k - 1) (by omega)
      rw [show 2 * (k - 1) = 2 * k - 2 by omega] at ht
      have hpref_p13 : I.drop (Nat.fib (2 * k - 1) - 1) <+: I.drop (Nat.fib (2 * k - 3) - 1) := by
        rw [hI_p1, hI_p3]
        refine ⟨t ++ [a, b, a], ?_⟩
        calc [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b, a] ++ (t ++ [a, b, a])
            = [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] ++ ([a] ++ t) ++ [a, b, a] := by
                simp [List.append_assoc]
          _ = [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] ++
                dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b, a] := by rw [ht]
      exact le_of_lt (lt_of_proper_prefix_s hpref_p13 (by
        rw [List.length_drop, List.length_drop, hlenI]; omega))
    · -- General `i < f_{2k} - 2` other than `f_{2k-3} - 1` and `f_{2k-1} - 1`.
      have hF_lt : F.drop i < F.drop (Nat.fib (2 * k - 3) - 1) :=
        (fibWord_even_top_two_suffixes hab k (by omega)).2 i (by rw [hlenF]; omega) hne1 hne3
      by_contra hgt; push Not at hgt
      let L := Nat.fib (2 * k) - Nat.fib (2 * k - 3) - 1
      have hL_pos : 1 + Nat.fib (2 * k - 4) + Nat.fib (2 * k - 2) ≤ L := by
        have h5 : 2 ≤ Nat.fib (2 * k - 5) := fibWord_two_le_length (by omega)
        have hfib_k3 := fib_sub_two_add_s (k := 2 * k - 3) (by omega)
        rw [show 2 * k - 3 - 2 = 2 * k - 5 by omega,
          show 2 * k - 3 - 1 = 2 * k - 4 by omega] at hfib_k3
        omega
      have hT3_pref :
          (F.drop (Nat.fib (2 * k - 3) - 1)).take L <+: T.drop (Nat.fib (2 * k - 3) - 1) := by
        have h1 : (F.drop (Nat.fib (2 * k - 3) - 1)).take L =
            w.drop (Nat.fib (2 * k - 3) - 1) := by
          rw [show w = dropLast2 F from rfl, dropLast2_eq_take, List.drop_take, hlenF]
          congr 1; omega
        rw [h1, show T = w ++ [a, a] from editedFibSub_eq a b (2 * k),
          List.drop_append_of_le_length (by omega)]
        exact List.prefix_append _ _
      have hFi_pref : (F.drop (Nat.fib (2 * k - 3) - 1)).take L <+: F.drop i :=
        isPrefix_of_prefix_of_le_of_le_s hT3_pref (List.take_prefix _ _)
          (le_of_lt (lt_trans (hTI_lt _ (by omega)) (lt_trans hgt (hIF_lt i hilt))))
          (le_of_lt hF_lt)
      have hocc : IsOccAt (fibWord a b (2 * k - 2)) F (i + (1 + Nat.fib (2 * k - 4))) := by
        have hF_drop_f2 : fibWord a b (2 * k - 2) <+: F.drop (Nat.fib (2 * k - 2)) := by
          have h1 : F = fibWord a b (2 * k - 2) ++ fibG a b (2 * k - 1) :=
            fibWord_eq_fibWord_append_fibG a b (by omega)
          have h2 : fibG a b (2 * k - 1) = fibWord a b (2 * k - 2) ++ fibG a b (2 * k - 3) := by
            rw [fibG_of_ge_three a b (by omega), show 2 * k - 1 - 2 = 2 * k - 3 by omega,
              show 2 * k - 1 - 1 = 2 * k - 2 by omega]
            have hF2 := fibWord_succ_succ a b (k := 2 * k - 2) (by omega)
            rw [show 2 * k - 2 - 1 = 2 * k - 3 by omega,
              show 2 * k - 2 - 2 = 2 * k - 4 by omega] at hF2
            rw [hF2, fibG_of_ge_three a b (by omega), show 2 * k - 3 - 2 = 2 * k - 5 by omega,
              show 2 * k - 3 - 1 = 2 * k - 4 by omega]
            have hF3 := fibWord_succ_succ a b (k := 2 * k - 3) (by omega)
            rw [show 2 * k - 3 - 1 = 2 * k - 4 by omega,
              show 2 * k - 3 - 2 = 2 * k - 5 by omega] at hF3
            rw [hF3]; simp [List.append_assoc]
          rw [h1, ← length_fibWord a b (2 * k - 2), List.drop_left, h2]
          exact List.prefix_append _ _
        obtain ⟨t1, ht1⟩ := hFi_pref
        have hdrop_eq : ((F.drop (Nat.fib (2 * k - 3) - 1)).take L).drop (1 + Nat.fib (2 * k - 4)) =
            (F.drop (Nat.fib (2 * k - 2))).take (L - (1 + Nat.fib (2 * k - 4))) := by
          rw [List.drop_take, List.drop_drop,
            show Nat.fib (2 * k - 3) - 1 + (1 + Nat.fib (2 * k - 4)) = Nat.fib (2 * k - 2) by omega]
        have hpref_sub : fibWord a b (2 * k - 2) <+:
            (F.drop (Nat.fib (2 * k - 2))).take (L - (1 + Nat.fib (2 * k - 4))) := by
          obtain ⟨r, hr⟩ := hF_drop_f2
          rw [← hr, List.take_append, List.take_of_length_le (by rw [length_fibWord]; omega)]
          exact List.prefix_append _ _
        have hpref_i : fibWord a b (2 * k - 2) <+: F.drop (i + (1 + Nat.fib (2 * k - 4))) := by
          rw [← List.drop_drop, ← ht1, List.drop_append_of_le_length (by
            rw [List.length_take, List.length_drop, hlenF]; omega), hdrop_eq]
          exact hpref_sub.trans (List.prefix_append _ _)
        exact ⟨by
          have := hpref_i.length_le
          rw [List.length_drop, hlenF, length_fibWord] at this
          rw [hlenF, length_fibWord]; omega, hpref_i⟩
      have hi_le : i ≤ Nat.fib (2 * k - 3) + 1 := by
        have hl := hFi_pref.length_le
        rw [List.length_take, List.length_drop, List.length_drop, hlenF] at hl; omega
      have h5_3 : 5 ≤ Nat.fib (2 * k - 3) := by
        have hmono5 := Nat.fib_mono (show 5 ≤ 2 * k - 3 by omega)
        have hf5 : Nat.fib 5 = 5 := by decide
        omega
      have hmem := mem_occPositions.mpr hocc
      rw [occPositions_fibWord_sub_two (ne_of_lt hab) (by omega)] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
  · -- Tail positions `i ∈ {f_{2k} - 2, f_{2k} - 1, f_{2k}}`.
    have hdrop_tail : I.drop (Nat.fib (2 * k) - 2) = [a, b, a] := by
      rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k), ← hwlen, List.drop_left]
    rcases (show i = Nat.fib (2 * k) - 2 ∨ i = Nat.fib (2 * k) - 1 ∨ i = Nat.fib (2 * k)
        by rw [hlenI] at hi; omega) with rfl | rfl | rfl
    · obtain ⟨s, hs⟩ := hImax_ba
      rw [hdrop_tail, ← hs]; exact le_of_lt (List.Lex.rel hab)
    · have h1 : I.drop (Nat.fib (2 * k) - 1) = [b, a] := by
        rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 2) + 1 by omega,
          ← List.drop_drop, hdrop_tail]; rfl
      rw [h1]
      exact le_of_lt (lt_of_proper_prefix_s hImax_ba (by
        rw [List.length_drop, hlenI]; simp; omega))
    · have h0 : I.drop (Nat.fib (2 * k)) = [a] := by
        rw [show Nat.fib (2 * k) = (Nat.fib (2 * k) - 2) + 2 by omega,
          ← List.drop_drop, hdrop_tail]; rfl
      obtain ⟨s, hs⟩ := hImax_ba
      rw [h0, ← hs]; exact le_of_lt (List.Lex.rel hab)

private theorem sigSuf_append_aba_prefix {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (j : ℕ) :
    sigSuf a b j ++ [a, b, a] <+: sigSuf a b (j + 1) := by
  have h1 : sigSuf a b j ++ [a, b] <+: phiPowA a b (j + 1) :=
    sigSuf_append_ab_prefix_phiPowA a b (j + 1) (by omega)
  have h2 : phiPowA a b (j + 1) <+: sigSuf a b (j + 1) := by
    rw [sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons]
    exact List.prefix_append _ _
  obtain ⟨r, hr⟩ := h1.trans h2
  have hlen_j : (sigSuf a b j).length = Nat.fib (2 * j + 3) - 1 :=
    length_sigSuf (ne_of_lt hab) j
  have hlen_j1 : (sigSuf a b (j + 1)).length = Nat.fib (2 * (j + 1) + 3) - 1 :=
    length_sigSuf (ne_of_lt hab) (j + 1)
  have h2_3 : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
  have h3_4 : 3 ≤ Nat.fib (2 * j + 4) := by
    have hm4 := Nat.fib_mono (show 4 ≤ 2 * j + 4 by omega)
    have hf4 : Nat.fib 4 = 3 := by decide
    omega
  have hfib_j5 := fib_sub_two_add_s (k := 2 * (j + 1) + 3) (by omega)
  rw [show 2 * (j + 1) + 3 - 2 = 2 * j + 3 by omega,
    show 2 * (j + 1) + 3 - 1 = 2 * j + 4 by omega] at hfib_j5
  have hr_ne : r ≠ [] := by
    intro h0; subst h0
    have := congrArg List.length hr
    simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil,
      hlen_j, hlen_j1] at this
    omega
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hr_ne
  -- Embed `sigSuf a b (j + 1)` inside `fibWord a b (2 * (j + 3))`.
  have hsig_eq := (dropLast2_fibWord_even_sigSuf_spec hab (k := j + 3) (by omega)).1 (j + 1) le_rfl
  have hF_suf : ∃ u v, u ++ sigSuf a b (j + 1) ++ v = fibWord a b (2 * (j + 3)) := by
    refine ⟨(dropLast2 (fibWord a b (2 * (j + 3)))).take
        (Nat.fib (2 * (j + 3)) - Nat.fib (2 * (j + 1) + 3) - 1),
      (fibWord a b (2 * (j + 3))).drop (Nat.fib (2 * (j + 3)) - 2), ?_⟩
    rw [← hsig_eq, List.take_append_drop, dropLast2_eq_take, length_fibWord, List.take_append_drop]
  obtain ⟨u, v, huv⟩ := hF_suf
  have hc_mem : c ∈ fibWord a b (2 * (j + 3)) := by
    rw [← huv]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [← hr]; simp
  rcases (isBinary_fibWord a b (2 * (j + 3))).mem c hc_mem with hca | hcb
  · exact ⟨cs, by rw [← hr, hca]; simp [List.append_assoc]⟩
  · exfalso
    apply fibWord_no_bb (ne_of_lt hab) (2 * (j + 3))
    refine ⟨u ++ sigSuf a b j ++ [a], cs ++ v, ?_⟩
    rw [← huv, ← hr, hcb]; simp [List.append_assoc]

private theorem sigSuf_prefix_of_le {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    sigSuf a b j₁ <+: sigSuf a b j₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    exact ih.trans ((List.prefix_append (sigSuf a b m) [a, b, a]).trans
      (sigSuf_append_aba_prefix hab m))

private theorem lexStep_editedFibInsBin_subZ_top {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {k : ℕ} (hk : 4 ≤ k) :
    lexStep (editedFibInsBin a b (2 * k)) (Nat.fib (2 * k - 2) - 2) = Nat.fib (2 * k - 3) + 3 := by
  let F := fibWord a b (2 * k)
  let w := dropLast2 F
  let I := editedFibInsBin a b (2 * k)
  have hlenF : F.length = Nat.fib (2 * k) := length_fibWord a b (2 * k)
  have hlenI : I.length = Nat.fib (2 * k) + 1 := length_editedFibInsBin a b (by omega)
  have hwlen : w.length = Nat.fib (2 * k) - 2 := by simp [w, hlenF]
  have ⟨hfib_k, hfib_k1, h2_2, h2_3⟩ := fib_even_bounds_s hk
  have hpos_top : Nat.fib (2 * k - 2) - 2 = Nat.fib (2 * k) - Nat.fib (2 * (k - 2) + 3) - 2 := by
    rw [show 2 * (k - 2) + 3 = 2 * k - 1 by omega]; omega
  have hpos_prev : Nat.fib (2 * k) - Nat.fib (2 * k - 3) - 2 =
      Nat.fib (2 * k) - Nat.fib (2 * (k - 3) + 3) - 2 := by
    rw [show 2 * (k - 3) + 3 = 2 * k - 3 by omega]
  have hI_Z : ∀ j, j ≤ k - 2 →
      I.drop (Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 2) = b :: sigSuf a b j ++ [a, b, a] := by
    intro j hj
    have h2j : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
    have hmj : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
    rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k),
      List.drop_append_of_le_length (by omega),
      dropLast2_fibWord_even_drop_b_sigSuf hab (by omega) hj]
  have hZ_top : I.drop (Nat.fib (2 * k - 2) - 2) = b :: sigSuf a b (k - 2) ++ [a, b, a] := by
    rw [hpos_top]; exact hI_Z (k - 2) le_rfl
  have hZ_prev : I.drop (Nat.fib (2 * k) - Nat.fib (2 * k - 3) - 2) =
      b :: sigSuf a b (k - 3) ++ [a, b, a] := by
    rw [hpos_prev]; exact hI_Z (k - 3) (by omega)
  have hpref_aba : sigSuf a b (k - 3) ++ [a, b, a] <+: sigSuf a b (k - 2) := by
    simpa [show k - 3 + 1 = k - 2 by omega] using sigSuf_append_aba_prefix hab (k - 3)
  have hlen_s3 : (sigSuf a b (k - 3)).length = Nat.fib (2 * k - 3) - 1 := by
    simpa [show 2 * (k - 3) + 3 = 2 * k - 3 by omega] using length_sigSuf (ne_of_lt hab) (k - 3)
  have hlen_s2 : (sigSuf a b (k - 2)).length = Nat.fib (2 * k - 1) - 1 := by
    simpa [show 2 * (k - 2) + 3 = 2 * k - 1 by omega] using length_sigSuf (ne_of_lt hab) (k - 2)
  have haa_pref : ∀ j, 1 ≤ j → [a, a] <+: sigSuf a b j := by
    intro j hj
    have h01 : [a, a, b, a] <+: sigSuf a b 1 := by
      have h := sigSuf_append_aba_prefix hab 0
      have hs0 : sigSuf a b 0 = [a] := by
        rw [sigSuf_eq_flatten, phiPowADesc_zero, List.flatten_singleton]
      simpa [hs0] using h
    have h2' : [a, a] <+: [a, a, b, a] := ⟨[b, a], rfl⟩
    exact (h2'.trans h01).trans (sigSuf_prefix_of_le hab hj)
  obtain ⟨u_ba, hu_ba⟩ := fibWord_even_ends_with_baba a b k (by omega)
  change u_ba ++ [b, a, b, a] = F at hu_ba
  have hw_ba : u_ba ++ [b, a] = w := by
    have h1 : F = (u_ba ++ [b, a]) ++ [b, a] := by rw [← hu_ba]; simp [List.append_assoc]
    rw [show w = dropLast2 F from rfl, dropLast2_eq_take, h1, List.length_append,
      List.length_cons, List.length_singleton, Nat.add_sub_cancel, List.take_left]
  have ⟨hsig_eq, hsig_least⟩ := dropLast2_fibWord_even_sigSuf_spec hab (k := k) (by omega)
  have hprev : IsPrevSuffix I (Nat.fib (2 * k - 2) - 2)
      (Nat.fib (2 * k) - Nat.fib (2 * k - 3) - 2) := by
    refine ⟨by rw [hlenI]; omega, ?_, fun m hm hmlt ↦ ?_⟩
    · rw [hZ_prev, hZ_top, List.cons_append, List.cons_append]
      exact List.Lex.cons (lt_of_proper_prefix_s
        (hpref_aba.trans (List.prefix_append _ _)) (by simp [hlen_s3, hlen_s2]; omega))
    · by_contra hgt; push Not at hgt
      rw [hZ_top] at hmlt
      rw [hZ_prev] at hgt
      have hm_b : I[m]'hm = b := by
        rw [List.drop_eq_getElem_cons hm] at hgt
        rcases (isBinary_editedFibInsBin a b (2 * k)).mem _ (List.getElem_mem hm) with ha | hb
        · rw [ha] at hgt; exact absurd hgt (not_lt_of_gt (List.Lex.rel hab))
        · exact hb
      have hdrop_tail : I.drop (Nat.fib (2 * k) - 2) = [a, b, a] := by
        rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k), ← hwlen, List.drop_left]
      have hm1_lt : m + 1 < I.length := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hlt | hlast
        · exact hlt
        · exfalso
          have hm_eq : m = Nat.fib (2 * k) := by rw [hlenI] at hlast; omega
          have hdm : I.drop m = [a] := by
            rw [hm_eq, show Nat.fib (2 * k) = (Nat.fib (2 * k) - 2) + 2 by omega,
              ← List.drop_drop, hdrop_tail]; rfl
          have hg := List.drop_eq_getElem_cons (l := I) (i := m) hm
          rw [hdm] at hg; exact ne_of_lt hab ((List.cons.inj hg).1.trans hm_b)
      rw [List.drop_eq_getElem_cons hm, hm_b, List.cons_append] at hmlt hgt
      have hmid1 : sigSuf a b (k - 3) ++ [a, b, a] < I.drop (m + 1) := by
        cases hgt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
      have hmid2 : I.drop (m + 1) < sigSuf a b (k - 2) ++ [a, b, a] := by
        cases hmlt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
      have hm1_w : m + 1 < w.length := by
        by_contra hge; push Not at hge
        rcases (show m + 1 = Nat.fib (2 * k) - 2 ∨ m + 1 = Nat.fib (2 * k) - 1 ∨
            m + 1 = Nat.fib (2 * k) by rw [hwlen] at hge; rw [hlenI] at hm1_lt; omega)
          with h1 | h2 | h3
        · rw [h1, hdrop_tail] at hmid2
          obtain ⟨t, ht⟩ := haa_pref (k - 2) (by omega)
          rw [← ht] at hmid2
          exact not_lt_of_gt (List.Lex.cons (List.Lex.rel hab)) hmid2
        · have hd1 : I.drop (m + 1) = [b, a] := by
            rw [h2, show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 2) + 1 by omega,
              ← List.drop_drop, hdrop_tail]; rfl
          rw [hd1] at hmid2
          obtain ⟨t, ht⟩ := haa_pref (k - 2) (by omega)
          rw [← ht] at hmid2
          exact not_lt_of_gt (List.Lex.rel hab) hmid2
        · have hd0 : I.drop (m + 1) = [a] := by
            rw [h3, show Nat.fib (2 * k) = (Nat.fib (2 * k) - 2) + 2 by omega,
              ← List.drop_drop, hdrop_tail]; rfl
          rw [hd0] at hmid1
          obtain ⟨t, ht⟩ := haa_pref (k - 3) (by omega)
          rw [← ht] at hmid1
          exact not_lt_of_gt (List.Lex.cons List.Lex.nil) hmid1
      have hI_drop_m1 : I.drop (m + 1) = w.drop (m + 1) ++ [a, b, a] := by
        rw [show I = w ++ [a, b, a] from editedFibInsBin_eq a b (2 * k),
          List.drop_append_of_le_length (le_of_lt hm1_w)]
      rw [hI_drop_m1] at hmid1 hmid2
      have hw_lt_s2 : w.drop (m + 1) < sigSuf a b (k - 2) := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [heq] at hmid2; exact lt_irrefl _ hmid2
        · obtain ⟨t, ht⟩ := prefix_of_lt_of_append_gt hlt hmid2
          have ht_ne : t ≠ [] := by
            intro h0; subst h0; simp only [List.append_nil] at ht; rw [← ht] at hlt
            exact lt_irrefl _ hlt
          have ht_lt : t ++ [a, b, a] < [a, b, a] := by
            rw [← ht, List.append_assoc, append_lt_append_left_iff_s] at hmid2; exact hmid2
          have ht_bin : IsBinary a b t := ⟨fun c hc ↦ by
            have hmw : c ∈ w :=
              List.mem_of_mem_drop (by rw [← ht]; exact List.mem_append_right _ hc)
            rw [show w = dropLast2 F from rfl, dropLast2_eq_take] at hmw
            exact (isBinary_fibWord a b (2 * k)).mem c (List.mem_of_mem_take hmw)⟩
          obtain ⟨c₁, t₁, rfl⟩ := List.exists_cons_of_ne_nil ht_ne
          rcases ht_bin.mem c₁ (List.mem_cons_self ..) with hc1a | hc1b
          · rw [hc1a] at ht ht_lt ht_bin
            cases t₁ with
            | nil =>
              -- `w.drop (m + 1) = sigSuf (k - 2) ++ [a]`, contradicting `w` ends with `[b, a]`.
              have hs2_w : sigSuf a b (k - 2) =
                  w.drop (Nat.fib (2 * k) - Nat.fib (2 * k - 1) - 1) := by
                simpa [show 2 * (k - 2) + 3 = 2 * k - 1 by omega] using
                  (hsig_eq (k - 2) le_rfl).symm
              have hlen_w2 : 2 ≤ (sigSuf a b (k - 2)).length := by rw [hlen_s2]; omega
              have hu_len : u_ba.length = w.length - 2 := by
                have := congrArg List.length hw_ba; simp at this; omega
              have hlast2 : ∀ p, p + 2 ≤ w.length →
                  (w.drop p).drop ((w.drop p).length - 2) = [b, a] := by
                intro p hp
                rw [List.drop_drop, List.length_drop,
                  show p + (w.length - p - 2) = u_ba.length by omega, ← hw_ba, List.drop_left]
              have h1 := hlast2 (m + 1) (by
                have := congrArg List.length ht
                simp only [List.length_append, List.length_singleton] at this
                rw [List.length_drop] at this; omega)
              have h2 := hlast2 (Nat.fib (2 * k) - Nat.fib (2 * k - 1) - 1) (by rw [hwlen]; omega)
              rw [← hs2_w] at h2
              have h3 : (sigSuf a b (k - 2) ++ [a]).drop
                  ((sigSuf a b (k - 2) ++ [a]).length - 2) = [a, a] := by
                have hs2_last : (sigSuf a b (k - 2)).drop ((sigSuf a b (k - 2)).length - 1) =
                    [a] := by
                  rw [show (sigSuf a b (k - 2)).length - 1 = ((sigSuf a b (k - 2)).length - 2) + 1
                    by omega, ← List.drop_drop, h2]; rfl
                rw [List.length_append, List.length_singleton,
                  show (sigSuf a b (k - 2)).length + 1 - 2 = (sigSuf a b (k - 2)).length - 1
                    by omega, List.drop_append_of_le_length (by omega), hs2_last]; rfl
              rw [← ht, h3] at h1
              exact ne_of_lt hab (List.cons.inj h1).1
            | cons c₂ t₂ =>
              rcases ht_bin.mem c₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with hc2a | hc2b
              · rw [hc2a] at ht ht_lt ht_bin
                -- `[a, a, a]` inside `w <+: F`, contradicting `fibWord_no_aaa`.
                have hs2_w : sigSuf a b (k - 2) =
                    w.drop (Nat.fib (2 * k) - Nat.fib (2 * k - 1) - 1) := by
                  simpa [show 2 * (k - 2) + 3 = 2 * k - 1 by omega] using
                    (hsig_eq (k - 2) le_rfl).symm
                have hu_len : u_ba.length = w.length - 2 := by
                  have := congrArg List.length hw_ba; simp at this; omega
                have hs2_ends_a : ∃ p', p' ++ [a] = sigSuf a b (k - 2) := by
                  refine ⟨(sigSuf a b (k - 2)).take ((sigSuf a b (k - 2)).length - 1), ?_⟩
                  have hd1 : (sigSuf a b (k - 2)).drop ((sigSuf a b (k - 2)).length - 1) = [a] := by
                    rw [hs2_w, List.drop_drop, List.length_drop,
                      show Nat.fib (2 * k) - Nat.fib (2 * k - 1) - 1 +
                        (w.length - (Nat.fib (2 * k) - Nat.fib (2 * k - 1) - 1) - 1) =
                        u_ba.length + 1 by rw [hwlen] at *; omega,
                      ← hw_ba, ← List.drop_drop, List.drop_left]
                    rfl
                  rw [← hd1, List.take_append_drop]
                obtain ⟨p', hp'⟩ := hs2_ends_a
                apply fibWord_no_aaa (ne_of_lt hab) (2 * k)
                refine ⟨w.take (m + 1) ++ p', t₂ ++ F.drop (Nat.fib (2 * k) - 2), ?_⟩
                have hF_w : w ++ F.drop (Nat.fib (2 * k) - 2) = F := by
                  rw [show w = dropLast2 F from rfl, dropLast2_eq_take, hlenF,
                    List.take_append_drop]
                have hwm : w.take (m + 1) ++ (p' ++ [a]) ++ (a :: a :: t₂) = w := by
                  rw [hp', List.append_assoc, ht, List.take_append_drop]
                calc w.take (m + 1) ++ p' ++ [a, a, a] ++ (t₂ ++ F.drop (Nat.fib (2 * k) - 2))
                    = (w.take (m + 1) ++ (p' ++ [a]) ++ (a :: a :: t₂)) ++
                        F.drop (Nat.fib (2 * k) - 2) := by simp [List.append_assoc]
                  _ = w ++ F.drop (Nat.fib (2 * k) - 2) := by rw [hwm]
                  _ = F := hF_w
              · rw [hc2b] at ht_lt ht_bin
                -- `t = a :: b :: t₂`, so `a :: b :: (t₂ ++ [a, b, a]) < [a, b, a]`.
                simp only [List.cons_append] at ht_lt
                have ht2_lt : t₂ ++ [a, b, a] < [a] := by
                  cases ht_lt with
                  | rel h => exact absurd h (lt_irrefl _)
                  | cons h1 =>
                    cases h1 with
                    | rel h => exact absurd h (lt_irrefl _)
                    | cons h2 => exact h2
                cases t₂ with
                | nil =>
                  exact not_lt_of_gt (List.Lex.cons List.Lex.nil) ht2_lt
                | cons d ds =>
                  have hd_mem : d ∈ a :: b :: d :: ds := by simp
                  rcases ht_bin.mem d hd_mem with hda | hdb
                  · rw [hda, List.cons_append] at ht2_lt
                    cases ds <;> exact not_lt_of_gt (List.Lex.cons List.Lex.nil) ht2_lt
                  · rw [hdb, List.cons_append] at ht2_lt
                    exact not_lt_of_gt (List.Lex.rel hab) ht2_lt
          · rw [hc1b] at ht_lt; exact not_lt_of_gt (List.Lex.rel hab) ht_lt
      -- Now `w.drop (m + 1) < sigSuf a b (k - 2)`, so by `hsig_least`, `w.drop (m + 1) = sigSuf t`.
      have hex_t : ∃ t ≤ k - 2, m + 1 = Nat.fib (2 * k) - Nat.fib (2 * t + 3) - 1 := by
        by_contra hno; push Not at hno
        exact not_lt_of_gt (hsig_least (m + 1) hm1_w hno) hw_lt_s2
      obtain ⟨t, htk, hm1_eq⟩ := hex_t
      have hw_eq_t : w.drop (m + 1) = sigSuf a b t := by rw [hm1_eq]; exact hsig_eq t htk
      rw [hw_eq_t] at hw_lt_s2 hmid1
      have ht_lt : t < k - 2 := by
        rcases eq_or_lt_of_le htk with rfl | hlt
        · exact absurd hw_lt_s2 (lt_irrefl _)
        · exact hlt
      rcases eq_or_lt_of_le (show t ≤ k - 3 by omega) with rfl | ht_lt3
      · exact lt_irrefl _ hmid1
      · have hpref_t3 : sigSuf a b t ++ [a, b, a] <+: sigSuf a b (k - 3) :=
          (sigSuf_append_aba_prefix hab t).trans (sigSuf_prefix_of_le hab (by omega))
        have hlt_t3 : sigSuf a b t ++ [a, b, a] < sigSuf a b (k - 3) ++ [a, b, a] :=
          lt_of_proper_prefix_s (hpref_t3.trans (List.prefix_append _ _)) (by
            have hlt_len := hpref_t3.length_le
            simp only [List.length_append, List.length_cons, List.length_nil] at hlt_len ⊢
            omega)
        exact lt_irrefl _ (lt_trans hmid1 hlt_t3)
  have hlcp : lexLcp I (Nat.fib (2 * k - 2) - 2) = Nat.fib (2 * k - 3) + 3 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenI]; omega) hprev, hZ_top, hZ_prev]
    obtain ⟨t, ht⟩ := hpref_aba
    rw [← ht, List.cons_append, List.cons_append, List.lcpLen_cons_cons_self, List.append_assoc]
    have hl := lcpLen_append_left_eq_s (sigSuf a b (k - 3) ++ [a, b, a]) (t ++ [a, b, a]) []
    simp only [List.append_nil, List.lcpLen_nil_right, Nat.add_zero] at hl
    change (sigSuf a b (k - 3) ++ [a, b, a] ++ (t ++ [a, b, a])).lcpLen
        (sigSuf a b (k - 3) ++ [a, b, a]) + 1 = Nat.fib (2 * k - 3) + 3
    rw [hl]
    simp only [List.length_append, List.length_cons, List.length_nil, hlen_s3]
    omega
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-- For `k ≥ 4` and `a < b`, prepending a single `b` to `I_{2,k}` produces `k + 2` lex-parse
phrases. -/
theorem lexParseSize_cons_b_editedFibInsBin {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 4 ≤ k) :
    lexParseSize (b :: editedFibInsBin a b (2 * k)) = k + 2 := by
  let I := editedFibInsBin a b (2 * k)
  have hlenI : I.length = Nat.fib (2 * k) + 1 := length_editedFibInsBin a b (by omega)
  have ⟨hfib_k, hfib_k1, h2_2, h2_3⟩ := fib_even_bounds_s hk
  have hmax : ∀ i < I.length, I.drop i ≤ I.drop (Nat.fib (2 * k - 3) - 1) :=
    maxsuf_editedFibInsBin hab hk
  have ⟨hlt0, hlcp0⟩ : I.drop (Nat.fib (2 * k - 3) - 1) < b :: I ∧
      List.lcpLen (b :: I) (I.drop (Nat.fib (2 * k - 3) - 1)) = Nat.fib (2 * k - 2) - 1 := by
    simpa [I, editedFibInsBin_eq] using cons_b_append_step_zero_data hab hk [a, b, a]
  have hgt_all : ∀ i < I.length, I.drop i < b :: I := fun i hi ↦ lt_of_le_of_lt (hmax i hi) hlt0
  have hprev0 : IsPrevSuffix (b :: I) 0 (Nat.fib (2 * k - 3)) := by
    have h := isPrevSuffix_cons_zero_of_maxsuf (by rw [hlenI]; omega) hmax hlt0
    rwa [show Nat.fib (2 * k - 3) - 1 + 1 = Nat.fib (2 * k - 3) by omega] at h
  have hstep0 : lexStep (b :: I) 0 = Nat.fib (2 * k - 2) - 1 := by
    rw [lexStep_eq_max, lexLcp_eq_of_isPrevSuffix (by simp) hprev0, List.drop_zero,
      show Nat.fib (2 * k - 3) = (Nat.fib (2 * k - 3) - 1) + 1 by omega, List.drop_succ_cons,
      hlcp0, max_eq_right (by omega)]
  have hstep1 : lexStep I (Nat.fib (2 * k - 2) - 2) = Nat.fib (2 * k - 3) + 3 :=
    lexStep_editedFibInsBin_subZ_top hab hk
  have htail := length_lexParseFrom_editedFibInsBin_chain hab (k := k) (by omega) (k - 1)
    (by omega) le_rfl
  rw [show 2 * (k - 1) = 2 * k - 2 by omega,
    show Nat.fib (2 * k) - Nat.fib (2 * k - 2) + 1 = Nat.fib (2 * k - 1) + 1 by omega] at htail
  rw [lexParseSize_eq_length, lexParse_eq_from_zero, lexParseFrom_of_lt (by simp), hstep0,
    Nat.zero_add, show Nat.fib (2 * k - 2) - 1 = (Nat.fib (2 * k - 2) - 2) + 1 by omega,
    lexParseFrom_cons_succ_of_gt_all hgt_all, lexParseFrom_of_lt (by rw [hlenI]; omega), hstep1,
    show Nat.fib (2 * k - 2) - 2 + (Nat.fib (2 * k - 3) + 3) = Nat.fib (2 * k - 1) + 1 by omega,
    List.length_cons, List.length_cons, htail]
  omega

/-- For `k ≥ 4`, `m ≥ 3`, and `a < b`, `v(b^m · I_{2,k}) = k + 3`. -/
theorem lexParseSize_replicate_b_editedFibInsBin {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {k m : ℕ} (hk : 4 ≤ k) (hm : 3 ≤ m) :
    lexParseSize (List.replicate m b ++ editedFibInsBin a b (2 * k)) = k + 3 := by
  have hlenI : (editedFibInsBin a b (2 * k)).length = Nat.fib (2 * k) + 1 :=
    length_editedFibInsBin a b (by omega)
  have hhead : ∀ c ∈ (editedFibInsBin a b (2 * k)).head?, c < b := by
    rw [editedFibInsBin_eq]; exact head?_append_lt_b hab (by omega) [a, b, a]
  have hmax : ∀ c ∈ editedFibInsBin a b (2 * k), c ≤ b := fun c hc ↦ by
    rcases (isBinary_editedFibInsBin a b (2 * k)).mem c hc with rfl | rfl
    · exact le_of_lt hab
    · exact le_rfl
  have hne : editedFibInsBin a b (2 * k) ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [lexParseSize_eq_length, lexParse_replicate_append_ge_three hm hhead hmax
    (editedFibInsBin_no_bb hab (by omega)) hne, List.length_cons, ← lexParseSize_eq_length,
    lexParseSize_cons_b_editedFibInsBin hab hk]

/-! ## Theorem 2 (`thm:sensitivity_LB`): `MS_sub, MS_del, MS_ins ∈ Ω(log n)` -/

private theorem exists_fib_bucket_ge_four {n : ℕ} (hn : 24 ≤ n) :
    ∃ k, 4 ≤ k ∧ Nat.fib (2 * k) + 3 ≤ n ∧ n < Nat.fib (2 * (k + 1)) + 3 := by
  have hbase : Nat.fib (2 * 4) + 3 ≤ n := by
    have : Nat.fib (2 * 4) = 21 := by decide
    omega
  have hub : ∃ k, 4 ≤ k ∧ n < Nat.fib (2 * (k + 1)) + 3 := by
    refine ⟨n + 4, by omega, ?_⟩
    have hgt := fib_gt_sub_three (2 * (n + 5) - 3)
    rw [show 2 * (n + 5) - 3 + 3 = 2 * (n + 4 + 1) by omega] at hgt
    omega
  let k := Nat.find hub
  have hk_spec := Nat.find_spec hub
  refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
  rcases eq_or_lt_of_le hk_spec.1 with hk4 | hkgt
  · rw [show k = 4 from hk4.symm]; exact hbase
  · have hprev := Nat.find_min hub (show k - 1 < k by omega)
    push Not at hprev
    have := hprev (by omega)
    rwa [show k - 1 + 1 = k by omega] at this

private theorem fibWord_even_eq_dropLast2_append_b_a {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    fibWord a b (2 * k) = dropLast2 (fibWord a b (2 * k)) ++ [b] ++ [a] := by
  have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega)
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have h2' : (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 2) = [b, a] := by simpa [hev] using h2
  have h1 := List.take_append_drop (Nat.fib (2 * k) - 2) (fibWord a b (2 * k))
  rw [h2', ← length_fibWord a b (2 * k), ← dropLast2_eq_take] at h1
  simpa [List.append_assoc] using h1.symm

private theorem log_le_two_k_add_three_mul_log_two {n k : ℕ} (hn : 24 ≤ n) (hk : 4 ≤ k)
    (hhi : n < Nat.fib (2 * (k + 1)) + 3) :
    Real.log (n : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * Real.log 2 := by
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (2 * k + 3) := by
    have hfib_le := fib_le_two_pow_s (2 * (k + 1))
    have hpow_ge : 3 ≤ 2 ^ (2 * (k + 1)) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnat : n ≤ 2 ^ (2 * k + 3) := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, pow_succ']
      omega
    exact_mod_cast hnat
  calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * k + 3)) :=
        Real.log_le_log (by positivity) hn_le_pow
    _ = ((2 * k + 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * k + 3)

private theorem isBigO_log_of_fib_lower {α : Type*} [LinearOrder α] [Nontrivial α] (f : ℕ → ℝ)
    (hf_nonneg : ∀ n, 0 ≤ f n)
    (hstep : ∀ a b : α, a < b → ∀ k m, 4 ≤ k → 3 ≤ m →
      ((k + 3 : ℕ) : ℝ) / 5 ≤ f (m + Nat.fib (2 * k))) :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] f := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  obtain ⟨a, b, hab⟩ : ∃ a b : α, a < b := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h⟩
    · exact ⟨y, x, h⟩
  refine IsBigO.of_bound (10 * Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 24] with n hn
  obtain ⟨k, hk4, hlo, hhi⟩ := exists_fib_bucket_ge_four hn
  have hms : ((k + 3 : ℕ) : ℝ) / 5 ≤ f n := by
    have h := hstep a b hab k (n - Nat.fib (2 * k)) hk4 (by omega)
    rwa [show n - Nat.fib (2 * k) + Nat.fib (2 * k) = n by omega] at h
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (hf_nonneg n)]
  have hlin : ((2 * k + 3 : ℕ) : ℝ) ≤ 2 * ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
  calc Real.log (n : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * Real.log 2 :=
        log_le_two_k_add_three_mul_log_two hn hk4 hhi
    _ ≤ (2 * ((k + 3 : ℕ) : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hlin (le_of_lt hlog2_pos)
    _ = (10 * Real.log 2) * (((k + 3 : ℕ) : ℝ) / 5) := by ring
    _ ≤ (10 * Real.log 2) * f n := mul_le_mul_of_nonneg_left hms (by positivity)

/-- **Theorem 2 (`thm:sensitivity_LB`, `main.tex:283`) — substitution**:
`MS_sub(v, n) ∈ Ω(log n)` (`Real.log =O[atTop] msSub α`) for any nontrivial linearly ordered
alphabet `α`. -/
theorem msSub_isBigO_log_lower (α : Type*) [LinearOrder α] [Nontrivial α] :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msSub α := by
  refine isBigO_log_of_fib_lower (α := α) (msSub α) (msSub_nonneg α) fun a b hab k m hk4 hm3 ↦ ?_
  let w₁ := List.replicate m b ++ fibWord a b (2 * k)
  let w₂ := List.replicate m b ++ editedFibSub a b (2 * k)
  have h1 : w₁.length = m + Nat.fib (2 * k) := by simp [w₁]
  have h2 : w₂.length = m + Nat.fib (2 * k) := by
    simp [w₂, length_editedFibSub a b (k := 2 * k) (by omega)]
  have hed : editDistUnit w₁ w₂ = 1 := by
    have hFeq := fibWord_even_eq_dropLast2_append_b_a a b (k := k) (by omega)
    have hw₁ : w₁ = (List.replicate m b ++ dropLast2 (fibWord a b (2 * k))) ++ [b] ++ [a] := by
      conv_lhs => rw [show w₁ = List.replicate m b ++ fibWord a b (2 * k) from rfl, hFeq]
      simp [List.append_assoc]
    have hw₂ : w₂ = (List.replicate m b ++ dropLast2 (fibWord a b (2 * k))) ++ [a] ++ [a] := by
      simp [w₂, editedFibSub_eq, List.append_assoc]
    rw [hw₁, hw₂]
    exact editDistUnit_eq_one_of_sub (ne_of_gt hab)
  have h := le_msSub_of_mem h1 h2 hed
  rw [lexParseSize_replicate_b_fibWord_even_lt hab (by omega) hm3,
    lexParseSize_replicate_b_editedFibSub hab hk4 hm3] at h
  have hle : ((k + 3 : ℕ) : ℝ) / 5 ≤ ((2 * k : ℕ) : ℝ) / 5 := by
    have : ((k + 3 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ 2 * k)
    linarith
  exact le_trans hle (by exact_mod_cast h)

/-- **Theorem 2 (`thm:sensitivity_LB`, `main.tex:283`) — deletion**:
`MS_del(v, n) ∈ Ω(log n)` (`Real.log =O[atTop] msDel α`) for any nontrivial linearly ordered
alphabet `α`. -/
theorem msDel_isBigO_log_lower (α : Type*) [LinearOrder α] [Nontrivial α] :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msDel α := by
  refine isBigO_log_of_fib_lower (α := α) (msDel α) (msDel_nonneg α) fun a b hab k m hk4 hm3 ↦ ?_
  let w₁ := List.replicate m b ++ fibWord a b (2 * k)
  let w₂ := List.replicate m b ++ editedFibDel a b (2 * k)
  have h1 : w₁.length = m + Nat.fib (2 * k) := by simp [w₁]
  have h2 : w₂.length = m + Nat.fib (2 * k) - 1 := by
    have h2k := fibWord_two_le_length (k := 2 * k) (by omega)
    have hlenD := length_editedFibDel a b (k := 2 * k) (by omega)
    simp [w₂, hlenD]; omega
  have hed : editDistUnit w₁ w₂ = 1 := by
    have hFeq := fibWord_even_eq_dropLast2_append_b_a a b (k := k) (by omega)
    have hw₁ : w₁ = (List.replicate m b ++ dropLast2 (fibWord a b (2 * k))) ++ [b] ++ [a] := by
      conv_lhs => rw [show w₁ = List.replicate m b ++ fibWord a b (2 * k) from rfl, hFeq]
      simp [List.append_assoc]
    have hw₂ : w₂ = (List.replicate m b ++ dropLast2 (fibWord a b (2 * k))) ++ [a] := by
      simp [w₂, editedFibDel_eq, List.append_assoc]
    rw [hw₁, hw₂]
    exact editDistUnit_eq_one_of_del _ _ b
  have h := le_msDel_of_mem h1 h2 hed
  rw [lexParseSize_replicate_b_fibWord_even_lt hab (by omega) hm3,
    lexParseSize_replicate_b_editedFibDel hab hk4 hm3] at h
  have hle : ((k + 3 : ℕ) : ℝ) / 5 ≤ ((2 * k : ℕ) : ℝ) / 5 := by
    have : ((k + 3 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ 2 * k)
    linarith
  exact le_trans hle (by exact_mod_cast h)

/-- **Theorem 2 (`thm:sensitivity_LB`, `main.tex:283`) — insertion**:
`MS_ins(v, n) ∈ Ω(log n)` (`Real.log =O[atTop] msIns α`) for any nontrivial linearly ordered
alphabet `α` (using the binary-alphabet insertion family `b^m · I_{2,k}`, requiring no sentinel). -/
theorem msIns_isBigO_log_lower (α : Type*) [LinearOrder α] [Nontrivial α] :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msIns α := by
  refine isBigO_log_of_fib_lower (α := α) (msIns α) (msIns_nonneg α) fun a b hab k m hk4 hm3 ↦ ?_
  let w₁ := List.replicate m b ++ fibWord a b (2 * k)
  let w₂ := List.replicate m b ++ editedFibInsBin a b (2 * k)
  have h1 : w₁.length = m + Nat.fib (2 * k) := by simp [w₁]
  have h2 : w₂.length = m + Nat.fib (2 * k) + 1 := by
    have hlenI := length_editedFibInsBin a b (k := k) (by omega)
    simp [w₂, hlenI]; omega
  have hed : editDistUnit w₁ w₂ = 1 := by
    have hFeq := fibWord_even_eq_dropLast2_append_b_a a b (k := k) (by omega)
    have hw₁ : w₁ = (List.replicate m b ++ dropLast2 (fibWord a b (2 * k))) ++ [b, a] := by
      conv_lhs => rw [show w₁ = List.replicate m b ++ fibWord a b (2 * k) from rfl, hFeq]
      simp [List.append_assoc]
    have hw₂ : w₂ = (List.replicate m b ++ dropLast2 (fibWord a b (2 * k))) ++ [a] ++ [b, a] := by
      simp [w₂, editedFibInsBin_eq, List.append_assoc]
    rw [hw₁, hw₂]
    exact editDistUnit_eq_one_of_ins _ _ a
  have h := le_msIns_of_mem h1 h2 hed
  rw [lexParseSize_replicate_b_fibWord_even_lt hab (by omega) hm3,
    lexParseSize_replicate_b_editedFibInsBin hab hk4 hm3] at h
  exact_mod_cast h

/-- **Theorem 2 (`thm:sensitivity_LB`, `main.tex:283`)**: Combined edit-sensitivity lower bounds
`MS_sub(v, n), MS_ins(v, n), MS_del(v, n) ∈ Ω(log n)` for every nontrivial linearly ordered
alphabet `α`. -/
theorem edit_sensitivity_lower_bounds (α : Type*) [LinearOrder α] [Nontrivial α] :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msSub α ∧
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msIns α ∧
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msDel α :=
  ⟨msSub_isBigO_log_lower α, msIns_isBigO_log_lower α, msDel_isBigO_log_lower α⟩

/-- **Combined tight `Θ(log n)` sensitivity theorem**: For every nontrivial linearly ordered
alphabet `α`, all four sensitivity measures of lex-parse (`MS_sub`, `MS_ins`, `MS_del`, `AOS`)
are simultaneously `O(log n)` and `Ω(log n)`. -/
theorem sensitivity_theta_log (α : Type*) [LinearOrder α] [Nontrivial α] :
    (msSub α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msSub α) ∧
    (msIns α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msIns α) ∧
    (msDel α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msDel α) ∧
    (aos α =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] aos α) :=
  ⟨⟨msSub_isBigO_log α, msSub_isBigO_log_lower α⟩,
   ⟨msIns_isBigO_log α, msIns_isBigO_log_lower α⟩,
   ⟨msDel_isBigO_log α, msDel_isBigO_log_lower α⟩,
   ⟨aos_isBigO_log α, aos_isBigO_log_lower α⟩⟩

/-! ## Non-Degenerate Ground Witnesses on `Bool` and `Fin 3` -/

/-- Non-vacuity witness on `Bool` (`false < true`, `k = 4`): all four sensitivity lower-bound
families and the `Θ(log n)` headline theorem instantiate on concrete non-degenerate words. -/
example :
    lexParseSize (fibWord false true 8) = 4 ∧
    lexParseSize (editedFibSub false true 8) = 6 ∧
    lexParseSize (editedFibDel false true 8) = 6 ∧
    lexParseSize (editedFibInsBin false true 8) = 5 ∧
    (msSub Bool =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] msSub Bool) := by
  have hab : false < true := by decide
  refine ⟨?_, lexParseSize_editedFibSub hab (k := 4) (by omega),
    lexParseSize_editedFibDel hab (k := 4) (by omega),
    lexParseSize_editedFibInsBin hab (k := 4) (by omega),
    (sensitivity_theta_log Bool).1⟩
  rw [lexParseSize_eq_length, lexParse_fibWord_even_lt hab (by omega : 6 ≤ 8) ⟨4, rfl⟩]
  rfl

/-- Non-vacuity witness on `Fin 3` (`0 < 1 < 2`, `k = 4`): concrete instantiation of sentinel
insertion `I_{$,8}` (`v = 8`) alongside the `Θ(log n)` headline bounds. -/
example :
    lexParseSize (editedFibInsSentinel (0 : Fin 3) 1 2 8) = 8 ∧
    (aos (Fin 3) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] aos (Fin 3)) :=
  ⟨lexParseSize_editedFibInsSentinel (by decide) (by decide) (k := 4) (by omega),
   (sensitivity_theta_log (Fin 3)).2.2.2⟩

end Papers.arxiv_2402_19223

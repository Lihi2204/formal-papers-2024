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

public import Papers.arxiv_2402_19223.PrimitivesAndFib
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases

/-!
# Alphabet-Ordering Sensitivity Lower Bounds on Fibonacci Words

This module proves the core Fibonacci lex-parse theorems in Section 5 of *Edit and
Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`), establishing exact lex-parses of
Fibonacci words under both alphabet orderings `a < b` and `b < a`:

- **Lemma 13 (`lemFourFactorsEvenN`, `main.tex:646`)**: `lexParse_fibWord_even_lt` — for even
  `k ≥ 6` and `a < b`, `lexParse F_k` has `4` phrases.
- **Lemma 17 (`lemFourFactorsOddN`, `main.tex:798`)**: `lexParse_fibWord_odd_gt` — for odd
  `k ≥ 7` and `b < a`, `lexParse F_k` has `4` phrases.
- **Lemma 14 (`lem:suf-suf`, `main.tex:680`)**: `aoSuf_properties` — structural suffix and
  factorization identities for `suf_i = F_{i+1}` and `suf'_i = G_{i+2}`.
- **Lemma 15 (`lem:ao-critical-suffix`, `main.tex:701`)**: `isPrevSuffix_aoSufPrime_aoSuf` and
  `ao_critical_suffix_odd` — previous suffix of `suf'_i` in `F_k` is `suf_i` (proved uniformly
  for both parities via `fibWord_occ_sigma_aligned`).
- **Lemma 16 (`lemLogFactorsOddN`, `main.tex:755`)**: `lexParse_fibWord_odd_lt` — exact
  logarithmic lex-parse of `F_k` for odd `k ≥ 7` and `a < b` (`⌈k/2⌉ + 1` phrases).
- **Lemma 18 (`lemLogFactorsEvenN`, `main.tex:806`)**: counterexample
  `lexParse_fibWord_eight_ne_literal_lemma18` showing that the `F_6`-terminated literal tail fails
  at `k = 8`, paired with the sharp repaired theorem `lexParse_fibWord_even_gt` (descending tail
  ending at `F_4`, empty for `k = 6`, giving `⌈k/2⌉ + 1` phrases for all even `k ≥ 6`).
- **Theorem 4 (`thmAOLowerBound`, `main.tex:613`)**: `lexParseSize_fibWord_cases` — all four
  cases `(a)–(d)` for every `k ≥ 6`.

The padded arbitrary-length lower bound `AOS(v, n) ∈ Ω(log n)` is proved in
`Papers.arxiv_2402_19223.AlphabetOrderingPadded`. All declarations live in
`namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

/-! ## Lexicographic Order and Fibonacci Helper Lemmas -/

private theorem append_lt_append_left_iff {α : Type*} [LinearOrder α] :
    ∀ (u x y : List α), u ++ x < u ++ y ↔ x < y
  | [], _, _ => Iff.rfl
  | c :: us, x, y => by
    simp only [List.cons_append]
    have hcons : (c :: (us ++ x) < c :: (us ++ y)) ↔ (us ++ x < us ++ y) := by
      constructor
      · intro h; cases h with | rel hlt => exact absurd hlt (lt_irrefl _) | cons h => exact h
      · exact List.Lex.cons
    rw [hcons]
    exact append_lt_append_left_iff us x y

private theorem append_lt_append_of_lt_eq_len {α : Type*} [LinearOrder α] :
    ∀ {x y : List α}, x < y → x.length = y.length → ∀ t₁ t₂, x ++ t₁ < y ++ t₂
  | [], [], h, _, _, _ => absurd h (lt_irrefl _)
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | c₁ :: x', c₂ :: y', h, hlen, t₁, t₂ => by
    simp only [List.cons_append]
    cases h with
    | rel hlt => exact List.Lex.rel hlt
    | cons htail =>
      exact List.Lex.cons (append_lt_append_of_lt_eq_len htail (by simpa using hlen) t₁ t₂)

private theorem lt_of_proper_prefix {α : Type*} [LinearOrder α] {u v : List α}
    (hpref : u <+: v) (hlt : u.length < v.length) : u < v := by
  obtain ⟨t, rfl⟩ := hpref
  have hne : t ≠ [] := by intro h; subst h; simp at hlt
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hnil : ([] : List α) < c :: cs := List.Lex.nil
  simpa using (append_lt_append_left_iff u [] (c :: cs)).mpr hnil

private theorem le_of_isPrefix {α : Type*} [LinearOrder α] {u v : List α} (h : u <+: v) :
    u ≤ v := by
  rcases eq_or_lt_of_le h.length_le with heq | hlt
  · obtain ⟨t, rfl⟩ := h
    have ht : t = [] := by
      simp only [List.length_append, Nat.left_eq_add, List.length_eq_zero_iff] at heq
      exact heq
    subst ht; simp
  · exact le_of_lt (lt_of_proper_prefix h hlt)

private theorem isPrefix_of_prefix_of_le_of_le {α : Type*} [LinearOrder α] {u x y z : List α}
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

private theorem lcpLen_append_left_eq {α : Type*} [DecidableEq α] :
    ∀ (u x y : List α), List.lcpLen (u ++ x) (u ++ y) = u.length + List.lcpLen x y
  | [], x, y => by simp
  | c :: us, x, y => by
    simp only [List.cons_append, List.lcpLen_cons_cons_self, List.length_cons,
      lcpLen_append_left_eq us x y]
    omega

private theorem fib_sub_two_add' {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  conv_lhs => rw [h1]
  rw [Nat.fib_add_two, h2]

private theorem fibMorphism_iterate_append' {α : Type*} [DecidableEq α] (a b : α) :
    ∀ t (u v : List α),
      (fibMorphism a b)^[t] (u ++ v) = (fibMorphism a b)^[t] u ++ (fibMorphism a b)^[t] v
  | 0, _, _ => rfl
  | t + 1, u, v => by
    simp [Function.iterate_succ_apply', fibMorphism_iterate_append' a b t, fibMorphism_append]

/-- Structural identity `G_k = F_{k-1} · G_{k-2}` for `k ≥ 5`. -/
theorem fibG_eq_fibWord_append_fibG_sub {α : Type*} (a b : α) {k : ℕ} (hk : 5 ≤ k) :
    fibG a b k = fibWord a b (k - 1) ++ fibG a b (k - 2) := by
  rw [fibG_of_ge_three a b (by omega), fibG_of_ge_three a b (by omega)]
  have h1 : fibWord a b (k - 1) = fibWord a b (k - 2) ++ fibWord a b (k - 3) := by
    rw [fibWord_succ_succ a b (by omega), show k - 1 - 1 = k - 2 by omega,
      show k - 1 - 2 = k - 3 by omega]
  have h2 : fibWord a b (k - 2) = fibWord a b (k - 3) ++ fibWord a b (k - 4) := by
    rw [fibWord_succ_succ a b (by omega), show k - 2 - 1 = k - 3 by omega,
      show k - 2 - 2 = k - 4 by omega]
  rw [show k - 2 - 2 = k - 4 by omega, show k - 2 - 1 = k - 3 by omega]
  calc fibWord a b (k - 2) ++ fibWord a b (k - 1)
      = fibWord a b (k - 2) ++ (fibWord a b (k - 2) ++ fibWord a b (k - 3)) := by rw [h1]
    _ = fibWord a b (k - 2) ++ ((fibWord a b (k - 3) ++ fibWord a b (k - 4)) ++
          fibWord a b (k - 3)) := by rw [h2]
    _ = (fibWord a b (k - 2) ++ fibWord a b (k - 3)) ++
          (fibWord a b (k - 4) ++ fibWord a b (k - 3)) := by simp [List.append_assoc]
    _ = fibWord a b (k - 1) ++ (fibWord a b (k - 4) ++ fibWord a b (k - 3)) := by rw [h1]

private theorem fibWord_vs_fibG_order {α : Type*} [LinearOrder α] {a b : α} {k : ℕ} (hk : 3 ≤ k)
    (hab : a ≠ b) :
    List.lcpLen (fibWord a b k) (fibG a b k) = Nat.fib k - 2 ∧
    ((Even k → a < b → fibG a b k < fibWord a b k) ∧
     (¬Even k → b < a → fibG a b k < fibWord a b k) ∧
     (¬Even k → a < b → fibWord a b k < fibG a b k) ∧
     (Even k → b < a → fibWord a b k < fibG a b k)) := by
  have ⟨hpref, hFend, hGend⟩ := fibWord_fibG_split a b k hk
  have hF : fibWord a b k = dropLast2 (fibWord a b k) ++ (fibWord a b k).drop (Nat.fib k - 2) := by
    simp [dropLast2_eq_take]
  have hG : fibG a b k = dropLast2 (fibWord a b k) ++ (fibG a b k).drop (Nat.fib k - 2) := by
    rw [hpref]; simp [dropLast2_eq_take, length_fibG a b hk]
  have hlen2 : (dropLast2 (fibWord a b k)).length = Nat.fib k - 2 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hF, hG]
    rw [lcpLen_append_left_eq, hlen2, hFend, hGend]
    split_ifs <;> simp [List.lcpLen_cons_cons, hab, hab.symm]
  · intro hev hlt
    conv_lhs => rw [hG]
    conv_rhs => rw [hF]
    rw [append_lt_append_left_iff, hFend, hGend]
    simp only [hev, ↓reduceIte]
    exact List.Lex.rel hlt
  · intro hodd hlt
    conv_lhs => rw [hG]
    conv_rhs => rw [hF]
    rw [append_lt_append_left_iff, hFend, hGend]
    simp only [hodd, ↓reduceIte]
    exact List.Lex.rel hlt
  · intro hodd hlt
    conv_lhs => rw [hF]
    conv_rhs => rw [hG]
    rw [append_lt_append_left_iff, hFend, hGend]
    simp only [hodd, ↓reduceIte]
    exact List.Lex.rel hlt
  · intro hev hlt
    conv_lhs => rw [hF]
    conv_rhs => rw [hG]
    rw [append_lt_append_left_iff, hFend, hGend]
    simp only [hev, ↓reduceIte]
    exact List.Lex.rel hlt

private theorem fibWord_drop_fib_sub_one {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    (fibWord a b k).drop (Nat.fib (k - 1)) = fibWord a b (k - 2) := by
  rw [fibWord_succ_succ a b hk, ← length_fibWord a b (k - 1), List.drop_left]

/-- Dropping the first `f_{k-2}` symbols of `F_k` (`k ≥ 4`) yields `G_{k-1}`. -/
theorem fibWord_drop_fib_sub_two {α : Type*} (a b : α) {k : ℕ} (hk : 4 ≤ k) :
    (fibWord a b k).drop (Nat.fib (k - 2)) = fibG a b (k - 1) := by
  rw [fibWord_eq_fibWord_append_fibG a b hk, ← length_fibWord a b (k - 2), List.drop_left]

/-! ## Constant-Size Lex-Parse: Lemmas 13 and 17 (Cases (c) and (b)) -/

/-- Shared 4-phrase lex-parse theorem covering both Lemma 13 (even `k ≥ 6`, `a < b`) and
Lemma 17 (odd `k ≥ 7`, `b < a`). -/
private theorem lexParse_fibWord_four_of_lt_fibG {α : Type*} [LinearOrder α] {a b : α}
    {k : ℕ} (hk : 6 ≤ k) (hab : a ≠ b)
    (hFG : fibWord a b (k - 3) < fibG a b (k - 3))
    (hexp1 : IsExplicitAt (fibWord a b k) (Nat.fib k - 2))
    (hexp2 : IsExplicitAt (fibWord a b k) (Nat.fib k - 1)) :
    lexParse (fibWord a b k) =
      [fibWord a b (k - 2),
       ((fibWord a b k).drop (Nat.fib (k - 2))).take (Nat.fib (k - 1) - 2),
       [(fibWord a b k)[Nat.fib k - 2]'(by
         rw [length_fibWord]
         have := fibWord_two_le_length (k := k) (by omega)
         omega)],
       [(fibWord a b k)[Nat.fib k - 1]'(by
         rw [length_fibWord]
         have := fibWord_two_le_length (k := k) (by omega)
         omega)]] := by
  have hfib_k := fib_sub_two_add' (k := k) (by omega)
  have hfib_k1 := fib_sub_two_add' (k := k - 1) (by omega)
  rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega] at hfib_k1
  have hlen2 : 2 ≤ Nat.fib (k - 3) := fibWord_two_le_length (by omega)
  have hlen3 : 2 ≤ Nat.fib (k - 2) := fibWord_two_le_length (by omega)
  have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
  -- Compare the three `F_{k-2}`-prefixed suffixes: `F_{k-2} < F_k < G_{k-1}`.
  have hF_split : fibWord a b k =
      fibWord a b (k - 2) ++ fibWord a b (k - 3) ++ fibWord a b (k - 2) := by
    rw [fibWord_succ_succ a b (by omega), fibWord_succ_succ a b (by omega),
      show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega]
  have hG_split : fibG a b (k - 1) = fibWord a b (k - 2) ++ fibG a b (k - 3) := by
    simpa [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] using
      fibG_eq_fibWord_append_fibG_sub a b (k := k - 1) (by omega)
  have hlt1 : fibWord a b (k - 2) < fibWord a b k :=
    lt_of_proper_prefix (fibWord_prefix_le a b (by omega) (by omega))
      (by simp only [length_fibWord]; omega)
  have hlt2 : fibWord a b k < fibG a b (k - 1) := by
    rw [hF_split, List.append_assoc, hG_split, append_lt_append_left_iff]
    have hlen_eq : (fibWord a b (k - 3)).length = (fibG a b (k - 3)).length := by
      rw [length_fibWord, length_fibG a b (by omega)]
    simpa using append_lt_append_of_lt_eq_len hFG hlen_eq (fibWord a b (k - 2)) []
  have hocc_only : ∀ m < Nat.fib k, fibWord a b (k - 2) <+: (fibWord a b k).drop m →
      m = 0 ∨ m = Nat.fib (k - 2) ∨ m = Nat.fib (k - 1) := by
    intro m hm hpref
    have hocc : IsOccAt (fibWord a b (k - 2)) (fibWord a b k) m :=
      ⟨by have := hpref.length_le; rw [List.length_drop, hlen_k] at this; omega, hpref⟩
    have hmem := mem_occPositions.mpr hocc
    rw [occPositions_fibWord_sub_two hab hk] at hmem
    simpa using hmem
  -- Step 1: `prevSuffixPos F_k 0 = some f_{k-1}`, `lexLcp = f_{k-2}`.
  have hprev0 : IsPrevSuffix (fibWord a b k) 0 (Nat.fib (k - 1)) := by
    refine ⟨by rw [hlen_k]; omega, ?_, fun m hm hmlt ↦ ?_⟩
    · rw [List.drop_zero, fibWord_drop_fib_sub_one a b (by omega)]
      exact hlt1
    · rw [List.drop_zero] at hmlt
      rw [fibWord_drop_fib_sub_one a b (by omega)]
      by_contra hgt
      push Not at hgt
      have hpref := isPrefix_of_prefix_of_le_of_le (List.prefix_refl _)
        (fibWord_prefix_le a b (by omega) (by omega)) (le_of_lt hgt) (le_of_lt hmlt)
      rcases hocc_only m (by rw [hlen_k] at hm; exact hm) hpref with rfl | rfl | rfl
      · exact lt_irrefl _ hmlt
      · rw [fibWord_drop_fib_sub_two a b (by omega)] at hmlt
        exact not_lt_of_gt hlt2 hmlt
      · rw [fibWord_drop_fib_sub_one a b (by omega)] at hgt
        exact lt_irrefl _ hgt
  have hlcp0 : lexLcp (fibWord a b k) 0 = Nat.fib (k - 2) := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlen_k]; omega) hprev0, List.drop_zero,
      fibWord_drop_fib_sub_one a b (by omega)]
    rw [hF_split, List.append_assoc]
    have h := lcpLen_append_left_eq (fibWord a b (k - 2))
      (fibWord a b (k - 3) ++ fibWord a b (k - 2)) []
    simp only [List.append_nil, List.lcpLen_nil_right, Nat.add_zero, length_fibWord] at h
    exact h
  have hstep0 : lexStep (fibWord a b k) 0 = Nat.fib (k - 2) := by
    rw [lexStep_eq_max, hlcp0, max_eq_right (by omega)]
  -- Step 2: `prevSuffixPos F_k f_{k-2} = some 0`, `lexLcp = f_{k-1} - 2`.
  have hprev1 : IsPrevSuffix (fibWord a b k) (Nat.fib (k - 2)) 0 := by
    refine ⟨by rw [hlen_k]; omega, ?_, fun m hm hmlt ↦ ?_⟩
    · rw [List.drop_zero, fibWord_drop_fib_sub_two a b (by omega)]
      exact hlt2
    · rw [List.drop_zero]
      rw [fibWord_drop_fib_sub_two a b (by omega)] at hmlt
      by_contra hgt
      push Not at hgt
      have hpref := isPrefix_of_prefix_of_le_of_le
        (fibWord_prefix_le a b (j := k - 2) (by omega) (by omega))
        (by rw [hG_split]; exact List.prefix_append _ _)
        (le_of_lt hgt) (le_of_lt hmlt)
      rcases hocc_only m (by rw [hlen_k] at hm; exact hm) hpref with rfl | rfl | rfl
      · exact lt_irrefl _ hgt
      · rw [fibWord_drop_fib_sub_two a b (by omega)] at hmlt
        exact lt_irrefl _ hmlt
      · rw [fibWord_drop_fib_sub_one a b (by omega)] at hgt
        exact not_lt_of_gt hlt1 hgt
  have hlcp1 : lexLcp (fibWord a b k) (Nat.fib (k - 2)) = Nat.fib (k - 1) - 2 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlen_k]; omega) hprev1, List.drop_zero,
      fibWord_drop_fib_sub_two a b (by omega), hG_split, hF_split, List.append_assoc,
      lcpLen_append_left_eq, length_fibWord]
    have hlcp_tail : List.lcpLen (fibG a b (k - 3))
        (fibWord a b (k - 3) ++ fibWord a b (k - 2)) = Nat.fib (k - 3) - 2 := by
      have ⟨hpr, hFe, hGe⟩ := fibWord_fibG_split a b (k - 3) (by omega)
      have hlg : (fibG a b (k - 3)).length = Nat.fib (k - 3) := length_fibG a b (by omega)
      let p := dropLast2 (fibWord a b (k - 3))
      have hp_len : p.length = Nat.fib (k - 3) - 2 := by simp [p]
      have hF3 : fibWord a b (k - 3) = p ++ (fibWord a b (k - 3)).drop (Nat.fib (k - 3) - 2) := by
        simp [p, dropLast2_eq_take]
      have hG3 : fibG a b (k - 3) = p ++ (fibG a b (k - 3)).drop (Nat.fib (k - 3) - 2) := by
        simp only [p, hpr, dropLast2_eq_take, hlg, List.take_append_drop]
      rw [hG3, hF3, List.append_assoc, lcpLen_append_left_eq, hp_len, hFe, hGe]
      split_ifs <;> simp [List.lcpLen_cons_cons, hab, hab.symm]
    rw [hlcp_tail]
    omega
  have hstep1 : lexStep (fibWord a b k) (Nat.fib (k - 2)) = Nat.fib (k - 1) - 2 := by
    rw [lexStep_eq_max, hlcp1, max_eq_right (by omega)]
  -- Step 3 & 4: explicit single-character phrases at `f_k - 2` and `f_k - 1`.
  have hstep2 : lexStep (fibWord a b k) (Nat.fib k - 2) = 1 := by
    rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp1).2]; rfl
  have hstep3 : lexStep (fibWord a b k) (Nat.fib k - 1) = 1 := by
    rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp2).2]; rfl
  have htake0 : ((fibWord a b k).drop 0).take (Nat.fib (k - 2)) = fibWord a b (k - 2) := by
    rw [List.drop_zero, hF_split, List.append_assoc, ← length_fibWord a b (k - 2), List.take_left]
  have htake2 : ((fibWord a b k).drop (Nat.fib k - 2)).take 1 =
      [(fibWord a b k)[Nat.fib k - 2]'(by rw [hlen_k]; omega)] := by
    rw [List.drop_eq_getElem_cons (by rw [hlen_k]; omega)]; rfl
  have htake3 : ((fibWord a b k).drop (Nat.fib k - 1)).take 1 =
      [(fibWord a b k)[Nat.fib k - 1]'(by rw [hlen_k]; omega)] := by
    rw [List.drop_eq_getElem_cons (by rw [hlen_k]; omega)]; rfl
  rw [lexParse_eq_from_zero,
    lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep0, htake0, Nat.zero_add,
    lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep1,
    show Nat.fib (k - 2) + (Nat.fib (k - 1) - 2) = Nat.fib k - 2 by omega,
    lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep2, htake2,
    show Nat.fib k - 2 + 1 = Nat.fib k - 1 by omega,
    lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep3, htake3,
    show Nat.fib k - 1 + 1 = Nat.fib k by omega,
    lexParseFrom_of_ge (by rw [hlen_k])]

/-- **Lemma 13 (`lemFourFactorsEvenN`, `main.tex:646`)**: For even `k ≥ 6` and `a < b`, the
lex-parse of `F_k` is `[F_{k-2}, F_k[f_{k-2}+1..f_k-2], b, a]` (4 phrases). -/
theorem lexParse_fibWord_even_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 6 ≤ k) (heven : Even k) :
    lexParse (fibWord a b k) =
      [fibWord a b (k - 2),
       ((fibWord a b k).drop (Nat.fib (k - 2))).take (Nat.fib (k - 1) - 2),
       [b], [a]] := by
  have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
  have hlen2 : 2 ≤ Nat.fib k := fibWord_two_le_length (by omega)
  have hodd3 : ¬Even (k - 3) := by
    obtain ⟨m, rfl⟩ := heven; intro ⟨t, ht⟩; omega
  have hFG := (fibWord_vs_fibG_order (a := a) (b := b) (k := k - 3) (by omega)
    (ne_of_lt hab)).2.2.2.1 hodd3 hab
  have hdrop2 : (fibWord a b k).drop (Nat.fib k - 2) = [b, a] := by
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b k (by omega)
    simpa [heven] using h2
  have hget2 : (fibWord a b k)[Nat.fib k - 2]'(by rw [hlen_k]; omega) = b := by
    have := List.drop_eq_getElem_cons (l := fibWord a b k) (i :=
      Nat.fib k - 2) (by rw [hlen_k]; omega)
    rw [hdrop2] at this; exact (List.cons.inj this).1.symm
  have hget1 : (fibWord a b k)[Nat.fib k - 1]'(by rw [hlen_k]; omega) = a := by
    have hdrop1 : (fibWord a b k).drop (Nat.fib k - 1) = [a] := by
      have : Nat.fib k - 1 = (Nat.fib k - 2) + 1 := by omega
      rw [this, ← List.drop_drop, hdrop2]; rfl
    have := List.drop_eq_getElem_cons (l := fibWord a b k) (i :=
      Nat.fib k - 1) (by rw [hlen_k]; omega)
    rw [hdrop1] at this; exact (List.cons.inj this).1.symm
  have hexp1 : IsExplicitAt (fibWord a b k) (Nat.fib k - 2) := by
    rw [isExplicitAt_iff_min_with_head (by rw [hlen_k]; omega)]
    intro m hm hhead
    rw [hdrop2]
    rw [hget2] at hhead
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hlast | hm1
    · exfalso
      have hm_eq : m = Nat.fib k - 1 := by rw [hlen_k] at hlast; omega
      subst hm_eq
      exact ne_of_lt hab (hget1.symm.trans hhead)
    · have hnext : (fibWord a b k)[m + 1]'hm1 = a := by
        rcases (isBinary_fibWord a b k).mem _ (List.getElem_mem hm1) with ha' | hb'
        · exact ha'
        · exfalso
          apply fibWord_no_bb (ne_of_lt hab) k
          refine ⟨(fibWord a b k).take m, (fibWord a b k).drop (m + 2), ?_⟩
          have hd : (fibWord a b k).drop m = b :: b :: (fibWord a b k).drop (m + 2) := by
            rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hm1, hhead, hb']
          calc (fibWord a b k).take m ++ [b, b] ++ (fibWord a b k).drop (m + 2)
              = (fibWord a b k).take m ++ (b :: b :: (fibWord a b k).drop (m + 2)) := by simp
            _ = (fibWord a b k).take m ++ (fibWord a b k).drop m := by rw [← hd]
            _ = fibWord a b k := List.take_append_drop m _
      rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hm1, hhead, hnext]
      exact le_of_isPrefix ⟨_, rfl⟩
  have hexp2 : IsExplicitAt (fibWord a b k) (Nat.fib k - 1) := by
    rw [isExplicitAt_iff_min_with_head (by rw [hlen_k]; omega)]
    intro m hm hhead
    have hdrop1 : (fibWord a b k).drop (Nat.fib k - 1) = [a] := by
      have : Nat.fib k - 1 = (Nat.fib k - 2) + 1 := by omega
      rw [this, ← List.drop_drop, hdrop2]; rfl
    rw [hdrop1, List.drop_eq_getElem_cons hm, hhead, hget1]
    exact le_of_isPrefix ⟨_, rfl⟩
  simpa [hget2, hget1] using lexParse_fibWord_four_of_lt_fibG hk (ne_of_lt hab) hFG hexp1 hexp2

/-- **Lemma 17 (`lemFourFactorsOddN`, `main.tex:798`)**: For odd `k ≥ 7` and `b < a`, the
lex-parse of `F_k` is `[F_{k-2}, F_k[f_{k-2}+1..f_k-2], a, b]` (4 phrases). -/
theorem lexParse_fibWord_odd_gt {α : Type*} [LinearOrder α] {a b : α} (hba : b < a)
    {k : ℕ} (hk : 7 ≤ k) (hodd : ¬Even k) :
    lexParse (fibWord a b k) =
      [fibWord a b (k - 2),
       ((fibWord a b k).drop (Nat.fib (k - 2))).take (Nat.fib (k - 1) - 2),
       [a], [b]] := by
  have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
  have hlen2 : 2 ≤ Nat.fib k := fibWord_two_le_length (by omega)
  have heven3 : Even (k - 3) := by
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd; exact ⟨m - 1, by omega⟩
  have hFG := (fibWord_vs_fibG_order (a := a) (b := b) (k := k - 3) (by omega)
    (ne_of_gt hba)).2.2.2.2 heven3 hba
  have hdrop2 : (fibWord a b k).drop (Nat.fib k - 2) = [a, b] := by
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b k (by omega)
    simpa [hodd] using h2
  have hget2 : (fibWord a b k)[Nat.fib k - 2]'(by rw [hlen_k]; omega) = a := by
    have := List.drop_eq_getElem_cons (l := fibWord a b k) (i :=
      Nat.fib k - 2) (by rw [hlen_k]; omega)
    rw [hdrop2] at this; exact (List.cons.inj this).1.symm
  have hget1 : (fibWord a b k)[Nat.fib k - 1]'(by rw [hlen_k]; omega) = b := by
    have hdrop1 : (fibWord a b k).drop (Nat.fib k - 1) = [b] := by
      have : Nat.fib k - 1 = (Nat.fib k - 2) + 1 := by omega
      rw [this, ← List.drop_drop, hdrop2]; rfl
    have := List.drop_eq_getElem_cons (l := fibWord a b k) (i :=
      Nat.fib k - 1) (by rw [hlen_k]; omega)
    rw [hdrop1] at this; exact (List.cons.inj this).1.symm
  have hexp1 : IsExplicitAt (fibWord a b k) (Nat.fib k - 2) := by
    rw [isExplicitAt_iff_min_with_head (by rw [hlen_k]; omega)]
    intro m hm hhead
    rw [hdrop2]
    rw [hget2] at hhead
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hlast | hm1
    · exfalso
      have hm_eq : m = Nat.fib k - 1 := by rw [hlen_k] at hlast; omega
      subst hm_eq
      exact ne_of_gt hba (hhead.symm.trans hget1)
    · rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hm1, hhead]
      rcases (isBinary_fibWord a b k).mem _ (List.getElem_mem hm1) with ha' | hb'
      · rw [ha']; exact le_of_lt (List.Lex.cons (List.Lex.rel hba))
      · rw [hb']; exact le_of_isPrefix ⟨_, rfl⟩
  have hexp2 : IsExplicitAt (fibWord a b k) (Nat.fib k - 1) := by
    rw [isExplicitAt_iff_min_with_head (by rw [hlen_k]; omega)]
    intro m hm hhead
    have hdrop1 : (fibWord a b k).drop (Nat.fib k - 1) = [b] := by
      have : Nat.fib k - 1 = (Nat.fib k - 2) + 1 := by omega
      rw [this, ← List.drop_drop, hdrop2]; rfl
    rw [hdrop1, List.drop_eq_getElem_cons hm, hhead, hget1]
    exact le_of_isPrefix ⟨_, rfl⟩
  simpa [hget2,
    hget1] using lexParse_fibWord_four_of_lt_fibG (by omega) (ne_of_gt hba) hFG hexp1 hexp2

/-! ## Critical Suffixes: Lemmas 14 and 15 -/

/-- The suffix `suf_i = F_{i+1}` from Section 5 of `arXiv:2402.19223`. -/
def aoSuf {α : Type*} (a b : α) (i : ℕ) : List α :=
  fibWord a b (i + 1)

/-- The suffix `suf'_i = G_{i+2}` from Section 5 of `arXiv:2402.19223`. -/
def aoSufPrime {α : Type*} (a b : α) (i : ℕ) : List α :=
  fibG a b (i + 2)

theorem aoSuf_eq {α : Type*} (a b : α) (i : ℕ) : aoSuf a b i = fibWord a b (i + 1) := by
  simp [aoSuf]

theorem aoSufPrime_eq {α : Type*} (a b : α) (i : ℕ) : aoSufPrime a b i = fibG a b (i + 2) := by
  simp [aoSufPrime]

/-- **Lemma 14 (`lem:suf-suf`, `main.tex:680`)**: For `3 ≤ i`, `i + 2 ≤ k`, and `Even (k - i - 1)`:
`suf_i` and `suf'_i` are suffixes of `F_k`, `suf_i` is a prefix of `suf'_i`, and
`suf'_i = suf_i · G_i` (which equals `suf_i · suf'_{i-2}` for `i ≥ 4`). -/
theorem aoSuf_properties {α : Type*} (a b : α) {i k : ℕ} (hi : 3 ≤ i) (hik : i + 2 ≤ k)
    (hpar : Even (k - (i + 1))) :
    aoSuf a b i <:+ fibWord a b k ∧
    aoSufPrime a b i <:+ fibWord a b k ∧
    aoSuf a b i <+: aoSufPrime a b i ∧
    aoSufPrime a b i = aoSuf a b i ++ fibG a b i := by
  have hsuf1 : fibWord a b (i + 1) <:+ fibWord a b k :=
    fibWord_suffix_of_even_diff a b (by omega) (by omega) hpar
  have hfact : fibG a b (i + 2) = fibWord a b (i + 1) ++ fibG a b i := by
    simpa [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega] using
      fibG_eq_fibWord_append_fibG_sub a b (k := i + 2) (by omega)
  have hsuf2 : fibG a b (i + 2) <:+ fibWord a b k := by
    obtain ⟨d, hd⟩ := hpar
    have hstep : fibWord a b (i + 3) <:+ fibWord a b k :=
      fibWord_suffix_of_even_diff a b (by omega) (by omega) ⟨d - 1, by omega⟩
    have hG_suf : fibG a b (i + 2) <:+ fibWord a b (i + 3) := by
      have := fibWord_eq_fibWord_append_fibG a b (k := i + 3) (by omega)
      simp only [show i + 3 - 2 = i + 1 by omega, show i + 3 - 1 = i + 2 by omega] at this
      exact ⟨fibWord a b (i + 1), this.symm⟩
    exact hG_suf.trans hstep
  refine ⟨by rw [aoSuf_eq]; exact hsuf1, by rw [aoSufPrime_eq]; exact hsuf2, ?_, ?_⟩
  · rw [aoSuf_eq, aoSufPrime_eq, hfact]; exact List.prefix_append _ _
  · rw [aoSuf_eq, aoSufPrime_eq]; exact hfact

/-- **Unified Lemma 15 (`lem:ao-critical-suffix`, `main.tex:701`)**: Whenever `3 ≤ i`, `i + 2 ≤ k`,
`Even (k - (i + 1))`, and `G_i < F_i`, the previous suffix of `suf'_i` in `F_k` is `suf_i`.
This single proof via `fibWord_occ_sigma_aligned` covers both Case (a) (odd `k`, even `i ≥ 4`,
`a < b`) and Case (d) (even `k`, odd `i ≥ 3`, `b < a`). -/
theorem isPrevSuffix_aoSufPrime_aoSuf {α : Type*} [LinearOrder α] {a b : α} (hab : a ≠ b)
    {i k : ℕ} (hi : 3 ≤ i) (hik : i + 2 ≤ k) (hpar : Even (k - (i + 1)))
    (hGlt : fibG a b i < fibWord a b i) :
    IsPrevSuffix (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) (Nat.fib k - Nat.fib (i + 1)) := by
  have ⟨hsuf1, hsuf2, hpref, hfact⟩ := aoSuf_properties a b hi hik hpar
  rw [aoSuf_eq] at hsuf1 hpref hfact
  rw [aoSufPrime_eq] at hsuf2 hpref hfact
  have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
  have hlen_i2 : Nat.fib (i + 2) ≤ Nat.fib k := Nat.fib_mono hik
  have hlen_i1_lt : Nat.fib (i + 1) < Nat.fib (i + 2) := by
    have h := fib_sub_two_add' (k := i + 2) (by omega)
    have hpos : 0 < Nat.fib i := Nat.fib_pos.mpr (by omega)
    rw [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega] at h
    omega
  have hdrop_i1 : (fibWord a b k).drop (Nat.fib k - Nat.fib (i + 1)) = fibWord a b (i + 1) := by
    obtain ⟨p, hp⟩ := hsuf1
    have hplen : p.length = Nat.fib k - Nat.fib (i + 1) := by
      have := congrArg List.length hp
      simp only [List.length_append, length_fibWord] at this; omega
    rw [← hp, ← hplen, List.drop_left]
  have hdrop_i2 : (fibWord a b k).drop (Nat.fib k - Nat.fib (i + 2)) = fibG a b (i + 2) := by
    obtain ⟨p, hp⟩ := hsuf2
    have hlg : (fibG a b (i + 2)).length = Nat.fib (i + 2) := length_fibG a b (by omega)
    have hplen : p.length = Nat.fib k - Nat.fib (i + 2) := by
      have := congrArg List.length hp
      simp only [List.length_append, length_fibWord, hlg] at this; omega
    rw [← hp, ← hplen, List.drop_left]
  refine ⟨by rw [hlen_k]; have := Nat.fib_pos.mpr (show 0 < i + 1 by omega); omega, ?_, ?_⟩
  · rw [hdrop_i1, hdrop_i2]
    have hlg : (fibG a b (i + 2)).length = Nat.fib (i + 2) := length_fibG a b (by omega)
    exact lt_of_proper_prefix hpref (by rw [length_fibWord, hlg]; exact hlen_i1_lt)
  · intro m hm hmlt
    rw [hdrop_i1]
    rw [hdrop_i2] at hmlt
    by_contra hgt
    push Not at hgt
    have hpref_m : fibWord a b (i + 1) <+: (fibWord a b k).drop m :=
      isPrefix_of_prefix_of_le_of_le (List.prefix_refl _) hpref (le_of_lt hgt) (le_of_lt hmlt)
    have hocc_m : IsOccAt (fibWord a b (i + 1)) (fibWord a b k) m :=
      ⟨by have := hpref_m.length_le; rw [List.length_drop] at this; omega, hpref_m⟩
    -- Pull back `m` to a `σ^{i-1}`-block boundary in `F_{k - i + 1}`!
    obtain ⟨j, hj, hm_eq, hpref_σ⟩ := fibWord_occ_sigma_aligned hab hi (by omega) hocc_m
    let w := fibWord a b (k - i + 1)
    have hFk_σ : fibWord a b k = (fibMorphism a b)^[i - 1] w := by
      have := fibMorphism_iterate_fibWord hab (i - 1) (k := k - i + 1) (by omega)
      simpa [w, show k - i + 1 + (i - 1) = k by omega] using this.symm
    have hdrop_m : (fibWord a b k).drop m = (fibMorphism a b)^[i - 1] (w.drop j) := by
      have hsplit : fibWord a b k =
          (fibMorphism a b)^[i - 1] (w.take j) ++ (fibMorphism a b)^[i - 1] (w.drop j) := by
        rw [hFk_σ, ← fibMorphism_iterate_append', List.take_append_drop]
      rw [hsplit, hm_eq, List.drop_left]
    have hσa : (fibMorphism a b)^[i - 1] [a] = fibWord a b (i + 1) := by
      rw [← fibWord_two a b, fibMorphism_iterate_fibWord hab (i - 1) (by omega)]
      congr 1; omega
    have hσb : (fibMorphism a b)^[i - 1] [b] = fibWord a b i := by
      rw [← fibWord_one a b, fibMorphism_iterate_fibWord hab (i - 1) (by omega)]
      congr 1; omega
    -- Case-split on the suffix `w.drop j`!
    cases hwd : w.drop j with
    | nil =>
      rw [hdrop_m, hwd] at hgt
      have hnil : (fibMorphism a b)^[i - 1] ([] : List α) = [] := by
        induction (i -
          1) with | zero => rfl | succ t iht => simp [Function.iterate_succ_apply', iht]
      rw [hnil] at hgt
      exact not_lt_of_ge (le_of_isPrefix List.nil_prefix) hgt
    | cons c cs =>
      have hc_bin : c = a ∨ c = b :=
        (isBinary_fibWord a b (k - i + 1)).mem c (List.mem_of_mem_drop (by rw [hwd]; simp))
      rcases hc_bin with hc | hc
      · rw [hc] at hwd
        cases cs with
        | nil =>
          rw [hwd, hσa] at hdrop_m
          rw [hdrop_m] at hgt
          exact lt_irrefl _ hgt
        | cons d ds =>
          have hd_bin : d = a ∨ d = b :=
            (isBinary_fibWord a b (k - i + 1)).mem d (List.mem_of_mem_drop (by rw [hwd]; simp))
          have hstep : (fibMorphism a b)^[i - 1] (a :: d :: ds) =
              fibWord a b (i + 1) ++ ((fibMorphism a b)^[i - 1] [d] ++
                (fibMorphism a b)^[i - 1] ds) := by
            have h1 : a :: d :: ds = [a] ++ ([d] ++ ds) := rfl
            rw [h1, fibMorphism_iterate_append', fibMorphism_iterate_append', hσa]
          have hFi_pref : fibWord a b i <+: (fibMorphism a b)^[i - 1] [d] := by
            rcases hd_bin with hd | hd
            · rw [hd, hσa]; exact fibWord_prefix_succ a b (by omega)
            · rw [hd, hσb]
          obtain ⟨t, ht⟩ := hFi_pref
          rw [hwd, hstep, ← ht, List.append_assoc] at hdrop_m
          rw [hdrop_m, hfact, append_lt_append_left_iff] at hmlt
          have hlen_eq : (fibG a b i).length = (fibWord a b i).length := by
            rw [length_fibG a b hi, length_fibWord]
          have hlt' : fibG a b i < fibWord a b i ++ (t ++ (fibMorphism a b)^[i - 1] ds) := by
            simpa using append_lt_append_of_lt_eq_len hGlt hlen_eq [] _
          exact not_lt_of_gt hlt' hmlt
      · rw [hc] at hwd
        cases cs with
        | nil =>
          rw [hwd, hσb] at hdrop_m
          have hle := hpref_m.length_le
          rw [hdrop_m, length_fibWord, length_fibWord] at hle
          have hlt_f : Nat.fib i < Nat.fib (i + 1) := by
            have h := fib_sub_two_add' (k := i + 1) (by omega)
            have hp : 0 < Nat.fib (i - 1) := Nat.fib_pos.mpr (by omega)
            rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at h
            omega
          omega
        | cons d ds =>
          have hd_bin : d = a ∨ d = b :=
            (isBinary_fibWord a b (k - i + 1)).mem d (List.mem_of_mem_drop (by rw [hwd]; simp))
          rcases hd_bin with hd | hd
          · rw [hd] at hwd
            have hstep : (fibMorphism a b)^[i - 1] (b :: a :: ds) =
                fibG a b (i + 2) ++ (fibMorphism a b)^[i - 1] ds := by
              have h1 : b :: a :: ds = ([b] ++ [a]) ++ ds := rfl
              rw [h1, fibMorphism_iterate_append', fibMorphism_iterate_append', hσb, hσa,
                fibG_of_ge_three a b (by omega)]
              simp [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega]
            rw [hwd, hstep] at hdrop_m
            rw [hdrop_m] at hmlt
            exact not_lt_of_ge (le_of_isPrefix ⟨_, rfl⟩) hmlt
          · rw [hd] at hwd
            exfalso
            apply fibWord_no_bb hab (k - i + 1)
            refine ⟨w.take j, ds, ?_⟩
            calc w.take j ++ [b, b] ++ ds = w.take j ++ (b :: b :: ds) := by simp
              _ = w.take j ++ w.drop j := by rw [← hwd]
              _ = w := List.take_append_drop j w

/-- **Lemma 15 (`lem:ao-critical-suffix`, `main.tex:701`)**: For odd `k ≥ 7`, `a < b`, and even
`i` with `4 ≤ i ≤ k - 3`, the previous suffix of `suf'_i` in `F_k` is `suf_i`. -/
theorem ao_critical_suffix_odd {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {i k : ℕ} (hk : 7 ≤ k) (hodd : ¬Even k) (hi : 4 ≤ i) (hik : i ≤ k - 3) (heven : Even i) :
    IsPrevSuffix (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) (Nat.fib k - Nat.fib (i + 1)) := by
  have hGlt := (fibWord_vs_fibG_order (a := a) (b := b) (k := i) (by omega)
    (ne_of_lt hab)).2.1 heven hab
  have hpar : Even (k - (i + 1)) := by
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd
    obtain ⟨r, rfl⟩ := heven
    exact ⟨m - r, by omega⟩
  exact isPrevSuffix_aoSufPrime_aoSuf (ne_of_lt hab) (by omega) (by omega) hpar hGlt

/-! ## Logarithmic Lex-Parse: Lemmas 16 and 18 (Cases (a) and (d)) -/

/-- Descending sequence `F_m, F_{m-2}, ..., F_5` for odd `m` (empty for `m < 5`). -/
def descendingOddFib {α : Type*} (a b : α) (m : ℕ) : List (List α) :=
  if 5 ≤ m then fibWord a b m :: descendingOddFib a b (m - 2) else []

/-- Descending sequence `F_m, F_{m-2}, ..., F_4` for even `m` (empty for `m < 4`). -/
def descendingEvenFib {α : Type*} (a b : α) (m : ℕ) : List (List α) :=
  if 4 ≤ m then fibWord a b m :: descendingEvenFib a b (m - 2) else []

theorem descendingOddFib_of_lt {α : Type*} (a b : α) {m : ℕ} (hm : m < 5) :
    descendingOddFib a b m = [] := by
  rw [descendingOddFib]; simp [not_le.mpr hm]

theorem descendingOddFib_of_ge {α : Type*} (a b : α) {m : ℕ} (hm : 5 ≤ m) :
    descendingOddFib a b m = fibWord a b m :: descendingOddFib a b (m - 2) := by
  rw [descendingOddFib]; simp [hm]

theorem descendingEvenFib_of_lt {α : Type*} (a b : α) {m : ℕ} (hm : m < 4) :
    descendingEvenFib a b m = [] := by
  rw [descendingEvenFib]; simp [not_le.mpr hm]

theorem descendingEvenFib_of_ge {α : Type*} (a b : α) {m : ℕ} (hm : 4 ≤ m) :
    descendingEvenFib a b m = fibWord a b m :: descendingEvenFib a b (m - 2) := by
  rw [descendingEvenFib]; simp [hm]

theorem length_descendingOddFib {α : Type*} (a b : α) :
    ∀ m, ¬Even m → (descendingOddFib a b m).length = (m - 3) / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hodd
    by_cases hm : 5 ≤ m
    · rw [descendingOddFib_of_ge a b hm, List.length_cons, ih (m - 2) (by omega) (by
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd; intro ⟨t, ht⟩; omega)]
      omega
    · rw [descendingOddFib_of_lt a b (by omega), List.length_nil]
      obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd; omega

theorem length_descendingEvenFib {α : Type*} (a b : α) :
    ∀ m, Even m → (descendingEvenFib a b m).length = (m - 2) / 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hev
    by_cases hm : 4 ≤ m
    · rw [descendingEvenFib_of_ge a b hm, List.length_cons, ih (m - 2) (by omega) (by
        obtain ⟨r, rfl⟩ := hev; exact ⟨r - 1, by omega⟩)]
      omega
    · rw [descendingEvenFib_of_lt a b (by omega), List.length_nil]
      obtain ⟨r, rfl⟩ := hev; omega

/-- Shared Phrase 1 for logarithmic cases (a) and (d): whenever `G_{k-3} < F_{k-3}`, the
first phrase of `F_k` (`k ≥ 6`) has length `f_{k-1} - 2`. -/
private theorem lexStep_fibWord_zero_log {α : Type*} [LinearOrder α] {a b : α}
    {k : ℕ} (hk : 6 ≤ k) (hab : a ≠ b) (hGF : fibG a b (k - 3) < fibWord a b (k - 3)) :
    lexStep (fibWord a b k) 0 = Nat.fib (k - 1) - 2 := by
  have hfib_k := fib_sub_two_add' (k := k) (by omega)
  have hfib_k1 := fib_sub_two_add' (k := k - 1) (by omega)
  rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega] at hfib_k1
  have hlen3 : 2 ≤ Nat.fib (k - 3) := fibWord_two_le_length (by omega)
  have hlen2 : 2 ≤ Nat.fib (k - 2) := fibWord_two_le_length (by omega)
  have hF_split : fibWord a b k =
      fibWord a b (k - 2) ++ fibWord a b (k - 3) ++ fibWord a b (k - 2) := by
    rw [fibWord_succ_succ a b (by omega), fibWord_succ_succ a b (by omega),
      show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega]
  have hG_split : fibG a b (k - 1) = fibWord a b (k - 2) ++ fibG a b (k - 3) := by
    simpa [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega] using
      fibG_eq_fibWord_append_fibG_sub a b (k := k - 1) (by omega)
  have hlt1 : fibWord a b (k - 2) < fibG a b (k - 1) :=
    lt_of_proper_prefix (by rw [hG_split]; exact List.prefix_append _ _)
      (by rw [length_fibWord, length_fibG a b (by omega)]; omega)
  have hlt2 : fibG a b (k - 1) < fibWord a b k := by
    rw [hG_split, hF_split, List.append_assoc, append_lt_append_left_iff]
    have hlen_eq : (fibG a b (k - 3)).length = (fibWord a b (k - 3)).length := by
      rw [length_fibG a b (by omega), length_fibWord]
    simpa using append_lt_append_of_lt_eq_len hGF hlen_eq [] (fibWord a b (k - 2))
  have hprev0 : IsPrevSuffix (fibWord a b k) 0 (Nat.fib (k - 2)) := by
    refine ⟨by rw [length_fibWord]; omega, ?_, fun m hm hmlt ↦ ?_⟩
    · rw [List.drop_zero, fibWord_drop_fib_sub_two a b (by omega)]; exact hlt2
    · rw [List.drop_zero] at hmlt
      rw [fibWord_drop_fib_sub_two a b (by omega)]
      by_contra hgt; push Not at hgt
      have hpref := isPrefix_of_prefix_of_le_of_le
        (by rw [hG_split]; exact List.prefix_append _ _)
        (fibWord_prefix_le a b (by omega) (by omega)) (le_of_lt hgt) (le_of_lt hmlt)
      have hocc : IsOccAt (fibWord a b (k - 2)) (fibWord a b k) m :=
        ⟨by have := hpref.length_le; rw [List.length_drop] at this; omega, hpref⟩
      have hmem := mem_occPositions.mpr hocc
      rw [occPositions_fibWord_sub_two hab hk] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact lt_irrefl _ hmlt
      · rw [fibWord_drop_fib_sub_two a b (by omega)] at hgt; exact lt_irrefl _ hgt
      · rw [fibWord_drop_fib_sub_one a b (by omega)] at hgt; exact not_lt_of_gt hlt1 hgt
  have hlcp0 : lexLcp (fibWord a b k) 0 = Nat.fib (k - 1) - 2 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [length_fibWord]; omega) hprev0, List.drop_zero,
      fibWord_drop_fib_sub_two a b (by omega), hF_split, List.append_assoc, hG_split,
      lcpLen_append_left_eq, length_fibWord]
    have ⟨hpr, hFe, hGe⟩ := fibWord_fibG_split a b (k - 3) (by omega)
    have hlg : (fibG a b (k - 3)).length = Nat.fib (k - 3) := length_fibG a b (by omega)
    let p := dropLast2 (fibWord a b (k - 3))
    have hp_len : p.length = Nat.fib (k - 3) - 2 := by simp [p]
    have hF3 : fibWord a b (k - 3) = p ++ (fibWord a b (k - 3)).drop (Nat.fib (k - 3) - 2) := by
      simp [p, dropLast2_eq_take]
    have hG3 : fibG a b (k - 3) = p ++ (fibG a b (k - 3)).drop (Nat.fib (k - 3) - 2) := by
      simp only [p, hpr, dropLast2_eq_take, hlg, List.take_append_drop]
    have hlcp_t : List.lcpLen (fibWord a b (k - 3) ++ fibWord a b (k - 2)) (fibG a b (k - 3)) =
        Nat.fib (k - 3) - 2 := by
      rw [hF3, hG3, List.append_assoc, lcpLen_append_left_eq, hp_len, hFe, hGe]
      split_ifs <;> simp [List.lcpLen_cons_cons, hab, hab.symm]
    rw [hlcp_t]; omega
  rw [lexStep_eq_max, hlcp0, max_eq_right (by omega)]

/-- Shared Phrase 2 for logarithmic cases (`k ≥ 8`, both odd `a < b` and even `b < a`):
the previous suffix of `F_k.drop (f_{k-1} - 2)` is `F_k.drop (f_{k-1} + f_{k-3} - 2)`. -/
private theorem lexStep_fibWord_second_log {α : Type*} [LinearOrder α] {a b : α}
    {k : ℕ} (hk : 8 ≤ k) (hab : a ≠ b) (hGF : fibG a b (k - 3) < fibWord a b (k - 3)) :
    lexStep (fibWord a b k) (Nat.fib (k - 1) - 2) = 2 + Nat.fib (k - 4) ∧
    ((fibWord a b k).drop (Nat.fib (k - 1) - 2)).take (2 + Nat.fib (k - 4)) =
      (if Even k then [a, b] else [b, a]) ++ fibWord a b (k - 4) := by
  have hfib_k := fib_sub_two_add' (k := k) (by omega)
  have hfib_k1 := fib_sub_two_add' (k := k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add' (k := k - 2) (by omega)
  have hfib_k3 := fib_sub_two_add' (k := k - 3) (by omega)
  rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega] at hfib_k1
  rw [show k - 2 - 2 = k - 4 by omega, show k - 2 - 1 = k - 3 by omega] at hfib_k2
  rw [show k - 3 - 2 = k - 5 by omega, show k - 3 - 1 = k - 4 by omega] at hfib_k3
  have hlen4 : 2 ≤ Nat.fib (k - 4) := fibWord_two_le_length (by omega)
  have hlen5 : 2 ≤ Nat.fib (k - 5) := fibWord_two_le_length (by omega)
  let tag : List α := if Even k then [a, b] else [b, a]
  let anti : List α := if Even k then [b, a] else [a, b]
  have htag_ne : tag ≠ anti := by
    simp only [tag, anti]; split_ifs <;> simp [hab, hab.symm]
  have hpar_sub : ∀ r ≤ k, Even (k - r) ↔ (if Even r then Even k else ¬Even k) := by
    intro r hr
    by_cases hre : Even r
    · simp only [hre, ↓reduceIte]
      obtain ⟨t, rfl⟩ := hre
      constructor
      · rintro ⟨s, hs⟩; exact ⟨s + t, by omega⟩
      · rintro ⟨s, hs⟩; exact ⟨s - t, by omega⟩
    · simp only [hre, ↓reduceIte]
      obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hre
      constructor
      · rintro ⟨s, hs⟩ ⟨u, hu⟩; omega
      · intro hkodd; obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hkodd; exact ⟨u - t, by omega⟩
  have hlast2_same : ∀ r, r ∈ [k - 4, k - 2] →
      (fibWord a b r).drop (Nat.fib r - 2) = anti := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hr3 : 3 ≤ r := by rcases hr with rfl | rfl <;> omega
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b r hr3
    rw [h2]
    have hpe : Even r ↔ Even k := by
      rcases hr with rfl | rfl
      · simpa [show Even 4 by decide] using hpar_sub 4 (by omega)
      · simpa [show Even 2 by decide] using hpar_sub 2 (by omega)
    simp only [anti, hpe]
  have hlast2_opp : ∀ r, r ∈ [k - 3, k - 1] →
      (fibWord a b r).drop (Nat.fib r - 2) = tag := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hr3 : 3 ≤ r := by rcases hr with rfl | rfl <;> omega
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b r hr3
    rw [h2]
    have hpe : Even r ↔ ¬Even k := by
      rcases hr with rfl | rfl
      · simpa [show ¬Even 3 by decide] using hpar_sub 3 (by omega)
      · simpa [show ¬Even 1 by decide] using hpar_sub 1 (by omega)
    simp only [tag, hpe]
    by_cases he : Even k <;> simp [he]
  -- Helper: compute the 2 characters preceding position `pos` when `F_k` splits as `P ++ F_r ++ S`.
  have hpre2_prefix : ∀ r, 3 ≤ r → r ≤ k →
      ((fibWord a b k).drop (Nat.fib r - 2)).take 2 = (fibWord a b r).drop (Nat.fib r - 2) := by
    intro r hr hrk
    obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega) hrk
    have hrlen : 2 ≤ Nat.fib r := fibWord_two_le_length hr
    rw [← ht, List.drop_append_of_le_length (by rw [length_fibWord]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, length_fibWord]; omega),
      List.take_of_length_le (by rw [List.length_drop, length_fibWord]; omega)]
  have hdrop_p1 : (fibWord a b k).drop (Nat.fib (k - 1) - 2) = tag ++ fibWord a b (k - 2) := by
    rw [fibWord_succ_succ a b (by omega),
      List.drop_append_of_le_length (by rw [length_fibWord]; omega),
      hlast2_opp (k - 1) (by simp)]
  have hdrop_p2 : (fibWord a b k).drop (Nat.fib (k - 1) + Nat.fib (k - 3) - 2) =
      tag ++ fibWord a b (k - 4) := by
    have hF : fibWord a b k =
      (fibWord a b (k - 1) ++ fibWord a b (k - 3)) ++ fibWord a b (k - 4) := by
      rw [fibWord_succ_succ a b (by omega), fibWord_succ_succ a b (k := k - 2) (by omega),
        show k - 2 - 1 = k - 3 by omega, show k - 2 - 2 = k - 4 by omega, List.append_assoc]
    rw [hF, List.drop_append_of_le_length (by simp), List.drop_append,
      List.drop_eq_nil_of_le (by rw [length_fibWord]; omega), List.nil_append, length_fibWord,
      show Nat.fib (k - 1) + Nat.fib (k - 3) - 2 - Nat.fib (k - 1) = Nat.fib (k - 3) - 2 by omega,
      hlast2_opp (k - 3) (by simp)]
  have hdrop_q3 : (fibWord a b k).drop (Nat.fib (k - 3) - 2) =
      tag ++ fibWord a b (k - 4) ++ fibWord a b (k - 3) ++ fibWord a b (k - 2) := by
    have hF : fibWord a b k = fibWord a b (k - 3) ++
        (fibWord a b (k - 4) ++ fibWord a b (k - 3) ++ fibWord a b (k - 2)) := by
      have h1 : fibWord a b (k - 1) = fibWord a b (k - 2) ++ fibWord a b (k - 3) := by
        rw [fibWord_succ_succ a b (by omega), show k - 1 - 1 = k - 2 by omega,
          show k - 1 - 2 = k - 3 by omega]
      have h2 : fibWord a b (k - 2) = fibWord a b (k - 3) ++ fibWord a b (k - 4) := by
        rw [fibWord_succ_succ a b (by omega), show k - 2 - 1 = k - 3 by omega,
          show k - 2 - 2 = k - 4 by omega]
      rw [fibWord_succ_succ a b (by omega), h1, h2]
      simp [List.append_assoc]
    rw [hF, List.drop_append_of_le_length (by rw [length_fibWord]; omega),
      hlast2_opp (k - 3) (by simp)]
    simp [List.append_assoc]
  have hprev : IsPrevSuffix (fibWord a b k) (Nat.fib (k - 1) - 2)
      (Nat.fib (k - 1) + Nat.fib (k - 3) - 2) := by
    refine ⟨by rw [length_fibWord]; omega, ?_, fun m hm hmlt ↦ ?_⟩
    · rw [hdrop_p1, hdrop_p2, append_lt_append_left_iff]
      exact lt_of_proper_prefix (fibWord_prefix_le a b (by omega) (by omega))
        (by rw [length_fibWord, length_fibWord]; omega)
    · rw [hdrop_p2]
      rw [hdrop_p1] at hmlt
      by_contra hgt; push Not at hgt
      have hpref_tag : tag ++ fibWord a b (k - 4) <+: tag ++ fibWord a b (k - 2) := by
        obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ k - 4) (by omega : k - 4 ≤ k - 2)
        exact ⟨t, by rw [List.append_assoc, ht]⟩
      have hpref := isPrefix_of_prefix_of_le_of_le (List.prefix_refl _) hpref_tag
        (le_of_lt hgt) (le_of_lt hmlt)
      have htag_len : tag.length = 2 := by simp only [tag]; split_ifs <;> rfl
      have hocc4 : IsOccAt (fibWord a b (k - 4)) (fibWord a b k) (m + 2) := by
        obtain ⟨t, ht⟩ := hpref
        refine ⟨?_, ?_⟩
        · have hlen := congrArg List.length ht
          simp only [List.length_append, List.length_drop, length_fibWord, htag_len] at hlen ⊢
          rw [length_fibWord] at hm
          omega
        · rw [← List.drop_drop, ← ht, List.append_assoc, ← htag_len, List.drop_left]
          exact List.prefix_append _ _
      have hmem := mem_occPositions.mpr hocc4
      rw [occPositions_fibWord_sub_four hab hk] at hmem
      have htake_m : ((fibWord a b k).drop m).take 2 = tag := by
        obtain ⟨t, ht⟩ := hpref
        rw [← ht, List.append_assoc, ← htag_len, List.take_left]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · omega
      · have hm_eq : m = Nat.fib (k - 4) - 2 := by omega
        rw [hm_eq, hpre2_prefix (k - 4) (by omega) (by omega), hlast2_same (k -
          4) (by simp)] at htake_m
        exact htag_ne htake_m.symm
      · have hm_eq : m = Nat.fib (k - 3) - 2 := by omega
        rw [hm_eq, hdrop_q3] at hmlt
        have hF2 : fibWord a b (k - 2) = fibWord a b (k - 4) ++ fibG a b (k - 3) := by
          simpa [show k - 2 - 2 = k - 4 by omega, show k - 2 - 1 = k - 3 by omega] using
            fibWord_eq_fibWord_append_fibG a b (k := k - 2) (by omega)
        conv at hmlt => rhs; rw [hF2]
        rw [List.append_assoc, List.append_assoc, append_lt_append_left_iff,
          append_lt_append_left_iff] at hmlt
        have hlt_q3 : fibG a b (k - 3) < fibWord a b (k - 3) ++ fibWord a b (k - 2) := by
          have hle_eq : (fibG a b (k - 3)).length = (fibWord a b (k - 3)).length := by
            rw [length_fibG a b (by omega), length_fibWord]
          simpa using append_lt_append_of_lt_eq_len hGF hle_eq [] (fibWord a b (k - 2))
        exact not_lt_of_gt hlt_q3 hmlt
      · have hm_eq : m = Nat.fib (k - 2) - 2 := by omega
        rw [hm_eq, hpre2_prefix (k - 2) (by omega) (by omega), hlast2_same (k -
          2) (by simp)] at htake_m
        exact htag_ne htake_m.symm
      · have hm_eq : m = Nat.fib (k - 2) + Nat.fib (k - 4) - 2 := by omega
        have hF : fibWord a b k = (fibWord a b (k - 2) ++ fibWord a b (k - 4)) ++
            (fibWord a b (k - 5) ++ fibWord a b (k - 2)) := by
          have h1 : fibWord a b (k - 1) = fibWord a b (k - 2) ++ fibWord a b (k - 3) := by
            rw [fibWord_succ_succ a b (by omega), show k - 1 - 1 = k - 2 by omega,
              show k - 1 - 2 = k - 3 by omega]
          have h3 : fibWord a b (k - 3) = fibWord a b (k - 4) ++ fibWord a b (k - 5) := by
            rw [fibWord_succ_succ a b (by omega), show k - 3 - 1 = k - 4 by omega,
              show k - 3 - 2 = k - 5 by omega]
          rw [fibWord_succ_succ a b (by omega), h1, h3]
          simp [List.append_assoc]
        have htk : ((fibWord a b k).drop m).take 2 = anti := by
          rw [hm_eq, hF, List.drop_append_of_le_length (by simp), List.drop_append,
            List.drop_eq_nil_of_le (by rw [length_fibWord]; omega), List.nil_append, length_fibWord,
            show Nat.fib (k - 2) + Nat.fib (k - 4) - 2 - Nat.fib (k - 2) =
              Nat.fib (k - 4) - 2 by omega,
            hlast2_same (k - 4) (by simp),
            List.take_append_of_le_length (by simp only [anti]; split_ifs <;> simp),
            List.take_of_length_le (by simp only [anti]; split_ifs <;> simp)]
        exact htag_ne (htake_m.symm.trans htk)
      · have hm_eq : m = Nat.fib (k - 1) - 2 := by omega
        rw [hm_eq, hdrop_p1] at hmlt; exact lt_irrefl _ hmlt
      · have hm_eq : m = Nat.fib (k - 1) + Nat.fib (k - 4) - 2 := by omega
        have hF : fibWord a b k = (fibWord a b (k - 1) ++ fibWord a b (k - 4)) ++
            (fibWord a b (k - 5) ++ fibWord a b (k - 4)) := by
          have h2 : fibWord a b (k - 2) = fibWord a b (k - 3) ++ fibWord a b (k - 4) := by
            rw [fibWord_succ_succ a b (by omega), show k - 2 - 1 = k - 3 by omega,
              show k - 2 - 2 = k - 4 by omega]
          have h3 : fibWord a b (k - 3) = fibWord a b (k - 4) ++ fibWord a b (k - 5) := by
            rw [fibWord_succ_succ a b (by omega), show k - 3 - 1 = k - 4 by omega,
              show k - 3 - 2 = k - 5 by omega]
          rw [fibWord_succ_succ a b (by omega), h2, h3]
          simp [List.append_assoc]
        have htk : ((fibWord a b k).drop m).take 2 = anti := by
          rw [hm_eq, hF, List.drop_append_of_le_length (by simp), List.drop_append,
            List.drop_eq_nil_of_le (by rw [length_fibWord]; omega), List.nil_append, length_fibWord,
            show Nat.fib (k - 1) + Nat.fib (k - 4) - 2 - Nat.fib (k - 1) =
              Nat.fib (k - 4) - 2 by omega,
            hlast2_same (k - 4) (by simp),
            List.take_append_of_le_length (by simp only [anti]; split_ifs <;> simp),
            List.take_of_length_le (by simp only [anti]; split_ifs <;> simp)]
        exact htag_ne (htake_m.symm.trans htk)
      · have hm_eq : m = Nat.fib (k - 1) + Nat.fib (k - 3) - 2 := by omega
        rw [hm_eq, hdrop_p2] at hgt; exact lt_irrefl _ hgt
  have hlcp : lexLcp (fibWord a b k) (Nat.fib (k - 1) - 2) = 2 + Nat.fib (k - 4) := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [length_fibWord]; omega) hprev, hdrop_p1, hdrop_p2,
      lcpLen_append_left_eq]
    have htag_len : tag.length = 2 := by simp only [tag]; split_ifs <;> rfl
    obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ k - 4) (by omega : k - 4 ≤ k - 2)
    rw [htag_len, ← ht]
    have h := lcpLen_append_left_eq (fibWord a b (k - 4)) t []
    simp only [List.append_nil, List.lcpLen_nil_right, Nat.add_zero, length_fibWord] at h
    rw [h]
  refine ⟨by rw [lexStep_eq_max, hlcp, max_eq_right (by omega)], ?_⟩
  rw [hdrop_p1]
  have htag_len : tag.length = 2 := by simp only [tag]; split_ifs <;> rfl
  obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ k - 4) (by omega : k - 4 ≤ k - 2)
  rw [← ht, ← List.append_assoc,
    show 2 + Nat.fib (k - 4) = (tag ++ fibWord a b (k - 4)).length by simp [htag_len],
    List.take_left]

/-- Descending tail induction for `lexParseFrom (fibWord a b k)` starting at `suf'_i = G_{i+2}`. -/
private theorem lexParseFrom_aoSufPrime_odd {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 7 ≤ k) (hodd : ¬Even k) :
    ∀ i, 2 ≤ i → i ≤ k - 3 → Even i →
      lexParseFrom (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) =
        descendingOddFib a b (i + 1) ++ [[a], [a], [b]] := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hik hev
    have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
    by_cases hi4 : 4 ≤ i
    · have hprev := ao_critical_suffix_odd hab hk hodd hi4 hik hev
      have hfib_i2 := fib_sub_two_add' (k := i + 2) (by omega)
      rw [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega] at hfib_i2
      have hlen_i2 : Nat.fib (i + 2) ≤ Nat.fib k := Nat.fib_mono (by omega)
      have hlen_i1 : 2 ≤ Nat.fib (i + 1) := fibWord_two_le_length (by omega)
      have hpar : Even (k - (i + 1)) := by
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd
        obtain ⟨r, rfl⟩ := hev; exact ⟨m - r, by omega⟩
      have ⟨hsuf1, hsuf2, hpref, hfact⟩ := aoSuf_properties a b (by omega) (by omega) hpar
      rw [aoSuf_eq] at hsuf1 hpref hfact; rw [aoSufPrime_eq] at hsuf2 hpref hfact
      have hdrop_i1 : (fibWord a b k).drop (Nat.fib k - Nat.fib (i + 1)) = fibWord a b (i + 1) := by
        obtain ⟨p, hp⟩ := hsuf1
        have hpl : p.length = Nat.fib k - Nat.fib (i + 1) := by
          have := congrArg List.length hp; simp only [List.length_append,
            length_fibWord] at this; omega
        rw [← hp, ← hpl, List.drop_left]
      have hdrop_i2 : (fibWord a b k).drop (Nat.fib k - Nat.fib (i + 2)) = fibG a b (i + 2) := by
        obtain ⟨p, hp⟩ := hsuf2
        have hlg : (fibG a b (i + 2)).length = Nat.fib (i + 2) := length_fibG a b (by omega)
        have hpl : p.length = Nat.fib k - Nat.fib (i + 2) := by
          have := congrArg List.length hp
          simp only [List.length_append, length_fibWord, hlg] at this; omega
        rw [← hp, ← hpl, List.drop_left]
      have hlcp : lexLcp (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) = Nat.fib (i + 1) := by
        rw [lexLcp_eq_of_isPrevSuffix (by rw [hlen_k]; omega) hprev, hdrop_i2, hdrop_i1, hfact]
        have h := lcpLen_append_left_eq (fibWord a b (i + 1)) (fibG a b i) []
        simpa [length_fibWord] using h
      have hstep : lexStep (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) = Nat.fib (i + 1) := by
        rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]
      have htake : ((fibWord a b k).drop (Nat.fib k - Nat.fib (i + 2))).take (Nat.fib (i + 1)) =
          fibWord a b (i + 1) := by
        rw [hdrop_i2, hfact, ← length_fibWord a b (i + 1), List.take_left]
      have hnext_pos : Nat.fib k - Nat.fib (i + 2) + Nat.fib (i + 1) =
          Nat.fib k - Nat.fib ((i - 2) + 2) := by
        rw [show i - 2 + 2 = i by omega]; omega
      have hev2 : Even (i - 2) := by obtain ⟨r, rfl⟩ := hev; exact ⟨r - 1, by omega⟩
      rw [lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep, htake, hnext_pos,
        ih (i - 2) (by omega) (by omega) (by omega) hev2]
      conv_rhs => rw [descendingOddFib_of_ge a b (by omega), show i + 1 - 2 = i - 2 + 1 by omega]
      rfl
    · -- Base case `i = 2`: remaining suffix is `aab` (last 3 characters of odd `F_k`)!
      have hi2 : i = 2 := by obtain ⟨r, rfl⟩ := hev; omega
      subst hi2
      rw [descendingOddFib_of_lt a b (by omega), List.nil_append]
      have hfib4 : Nat.fib (2 + 2) = 3 := by decide
      rw [hfib4]
      have hlen3 : 3 ≤ Nat.fib k := by
        have h := Nat.fib_mono (show 4 ≤ k by omega)
        have h4 : Nat.fib 4 = 3 := by decide
        omega
      obtain ⟨u, hu⟩ := fibWord_odd_ends_with_aab a b (by omega) hodd
      have hulen : u.length = Nat.fib k - 3 := by
        have := congrArg List.length hu; simp only [List.length_append, List.length_cons,
          List.length_nil, length_fibWord] at this; omega
      have hdrop3 : (fibWord a b k).drop (Nat.fib k - 3) = [a, a, b] := by
        rw [hu, ← hulen, List.drop_left]
      have hdrop2 : (fibWord a b k).drop (Nat.fib k - 2) = [a, b] := by
        rw [show Nat.fib k - 2 = (Nat.fib k - 3) + 1 by omega, ← List.drop_drop, hdrop3]; rfl
      have hdrop1 : (fibWord a b k).drop (Nat.fib k - 1) = [b] := by
        rw [show Nat.fib k - 1 = (Nat.fib k - 3) + 2 by omega, ← List.drop_drop, hdrop3]; rfl
      have hget3 : (fibWord a b k)[Nat.fib k - 3]'(by rw [hlen_k]; omega) = a := by
        have := List.drop_eq_getElem_cons (l := fibWord a b k) (i :=
          Nat.fib k - 3) (by rw [hlen_k]; omega)
        rw [hdrop3] at this; exact (List.cons.inj this).1.symm
      have hget2 : (fibWord a b k)[Nat.fib k - 2]'(by rw [hlen_k]; omega) = a := by
        have := List.drop_eq_getElem_cons (l := fibWord a b k) (i :=
          Nat.fib k - 2) (by rw [hlen_k]; omega)
        rw [hdrop2] at this; exact (List.cons.inj this).1.symm
      -- `aab` is the lexicographically smallest suffix of `F_k` (since no `aaa` and ends in `aab`)!
      have hmin3 : ∀ m < (fibWord a b k).length,
          (fibWord a b k).drop (Nat.fib k - 3) ≤ (fibWord a b k).drop m := by
        intro m hm
        rw [hdrop3]
        rcases lt_or_ge m (Nat.fib k - 3) with hmlt | hmge
        · rw [List.drop_eq_getElem_cons hm]
          rcases (isBinary_fibWord a b k).mem _ (List.getElem_mem hm) with ha1 | hb1
          · rw [ha1]
            have hm1 : m + 1 < (fibWord a b k).length := by rw [hlen_k]; omega
            rw [List.drop_eq_getElem_cons hm1]
            rcases (isBinary_fibWord a b k).mem _ (List.getElem_mem hm1) with ha2 | hb2
            · rw [ha2]
              have hm2 : m + 2 < (fibWord a b k).length := by rw [hlen_k]; omega
              rw [List.drop_eq_getElem_cons hm2]
              rcases (isBinary_fibWord a b k).mem _ (List.getElem_mem hm2) with ha3 | hb3
              · exfalso
                apply fibWord_no_aaa (ne_of_lt hab) k
                refine ⟨(fibWord a b k).take m, (fibWord a b k).drop (m + 3), ?_⟩
                have hd : (fibWord a b k).drop m = a :: a :: a :: (fibWord a b k).drop (m + 3) := by
                  rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hm1,
                    List.drop_eq_getElem_cons hm2, ha1, ha2, ha3]
                calc (fibWord a b k).take m ++ [a, a, a] ++ (fibWord a b k).drop (m + 3)
                    = (fibWord a b k).take m ++ (a :: a :: a :: (fibWord a b k).drop (m + 3)) := by
                      simp
                  _ = (fibWord a b k).take m ++ (fibWord a b k).drop m := by rw [← hd]
                  _ = fibWord a b k := List.take_append_drop m _
              · rw [hb3]; exact le_of_isPrefix ⟨_, rfl⟩
            · rw [hb2]; exact le_of_lt (List.Lex.cons (List.Lex.rel hab))
          · rw [hb1]; exact le_of_lt (List.Lex.rel hab)
        · rcases eq_or_lt_of_le hmge with rfl | hgt1
          · rw [hdrop3]
          · rcases eq_or_lt_of_le (show Nat.fib k - 2 ≤ m by omega) with rfl | hgt2
            · rw [hdrop2]; exact le_of_lt (List.Lex.cons (List.Lex.rel hab))
            · have hm_eq : m = Nat.fib k - 1 := by rw [hlen_k] at hm; omega
              rw [hm_eq, hdrop1]; exact le_of_lt (List.Lex.rel hab)
      have hlcp3 : lexLcp (fibWord a b k) (Nat.fib k - 3) = 0 :=
        lexLcp_eq_zero_of_min (by rw [hlen_k]; omega) hmin3
      -- At `f_k - 2` (`ab`): `aab < ab`, and `lcpLen ab aab = 1` (actually any suffix `< ab` starts
      -- with `aa`, so `lcpLen = 1`!).
      have hlcp2 : lexLcp (fibWord a b k) (Nat.fib k - 2) = 1 := by
        have hlt_32 : (fibWord a b k).drop (Nat.fib k - 3) < (fibWord a b k).drop (Nat.fib k -
          2) := by
          rw [hdrop3, hdrop2]; exact List.Lex.cons (List.Lex.rel hab)
        obtain ⟨j, hj⟩ : ∃ j, prevSuffixPos (fibWord a b k) (Nat.fib k - 2) = some j := by
          cases hpr : prevSuffixPos (fibWord a b k) (Nat.fib k - 2) with
          | none =>
            exact absurd ((prevSuffixPos_eq_none_iff (by rw [hlen_k]; omega)).mp hpr _
              (by rw [hlen_k]; omega)) (not_le_of_gt hlt_32)
          | some j => exact ⟨j, rfl⟩
        have hprev := (prevSuffixPos_eq_some_iff (by rw [hlen_k]; omega)).mp hj
        rw [lexLcp_eq_of_isPrevSuffix (by rw [hlen_k]; omega) hprev, hdrop2]
        have hle_j : [a, a, b] ≤ (fibWord a b k).drop j := hdrop3 ▸ hprev.max_lt _
          (by rw [hlen_k]; omega) hlt_32
        have hlt_j : (fibWord a b k).drop j < [a, b] := hdrop2 ▸ hprev.drop_lt
        have hpref_a : [a] <+: (fibWord a b k).drop j :=
          isPrefix_of_prefix_of_le_of_le ⟨[a, b], rfl⟩ ⟨[b], rfl⟩ hle_j (le_of_lt hlt_j)
        obtain ⟨t, ht⟩ := hpref_a
        rw [← ht, List.singleton_append] at hle_j hlt_j ⊢
        cases t with
        | nil =>
          have hj_len := congrArg List.length ht
          simp only [List.length_append, List.length_singleton, List.length_nil,
            List.length_drop, hlen_k] at hj_len
          have hj_eq : j = Nat.fib k - 1 := by omega
          rw [hj_eq, hdrop1] at ht; simp [ne_of_lt hab] at ht
        | cons c cs =>
          have hc_eq : c = a := by
            rcases (isBinary_fibWord a b k).mem c (List.mem_of_mem_drop (by rw [← ht]; simp)) with
              rfl | rfl
            · rfl
            · exact absurd hlt_j (not_lt_of_ge (le_of_isPrefix ⟨cs, rfl⟩))
          rw [hc_eq, List.lcpLen_cons_cons_self, List.lcpLen_cons_cons]
          simp [ne_of_gt hab]
      -- At `f_k - 1` (`[b]`): explicit since `[b]` is the smallest suffix starting with `b`!
      have hexp1 : IsExplicitAt (fibWord a b k) (Nat.fib k - 1) := by
        rw [isExplicitAt_iff_min_with_head (by rw [hlen_k]; omega)]
        intro m hm hhead
        have hget1 : (fibWord a b k)[Nat.fib k - 1]'(by rw [hlen_k]; omega) = b := by
          have := List.drop_eq_getElem_cons (l := fibWord a b k) (i := Nat.fib k - 1)
            (by rw [hlen_k]; omega)
          rw [hdrop1] at this; exact (List.cons.inj this).1.symm
        rw [hdrop1, List.drop_eq_getElem_cons hm, hhead, hget1]
        exact le_of_isPrefix ⟨_, rfl⟩
      have hstep3 : lexStep (fibWord a b k) (Nat.fib k - 3) = 1 := by
        rw [lexStep_eq_max, hlcp3]; rfl
      have hstep2 : lexStep (fibWord a b k) (Nat.fib k - 2) = 1 := by
        rw [lexStep_eq_max, hlcp2]; rfl
      have hstep1 : lexStep (fibWord a b k) (Nat.fib k - 1) = 1 := by
        rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp1).2]; rfl
      rw [lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep3, hdrop3,
        show Nat.fib k - 3 + 1 = Nat.fib k - 2 by omega,
        lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep2, hdrop2,
        show Nat.fib k - 2 + 1 = Nat.fib k - 1 by omega,
        lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep1, hdrop1,
        show Nat.fib k - 1 + 1 = Nat.fib k by omega,
        lexParseFrom_of_ge (by rw [hlen_k])]
      rfl

/-- **Lemma 16 (`lemLogFactorsOddN`, `main.tex:755`)**: For odd `k ≥ 7` and `a < b`, the
lex-parse of `F_k` is `F_k[1..f_{k-1}-2], baF_{k-4}, F_{k-4}, F_{k-6}, ..., F_5, a, a, b`
(with empty descending tail at `k = 7`), having `⌈k/2⌉ + 1` phrases. -/
theorem lexParse_fibWord_odd_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 7 ≤ k) (hodd : ¬Even k) :
    lexParse (fibWord a b k) =
      [(fibWord a b k).take (Nat.fib (k - 1) - 2), [b, a] ++ fibWord a b (k - 4)] ++
        descendingOddFib a b (k - 4) ++ [[a], [a], [b]] := by
  have hfib_k := fib_sub_two_add' (k := k) (by omega)
  have hfib_k1 := fib_sub_two_add' (k := k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add' (k := k - 2) (by omega)
  rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega] at hfib_k1
  rw [show k - 2 - 2 = k - 4 by omega, show k - 2 - 1 = k - 3 by omega] at hfib_k2
  have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
  have heven3 : Even (k - 3) := by
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd; exact ⟨m - 1, by omega⟩
  have hGF := (fibWord_vs_fibG_order (a := a) (b := b) (k := k - 3) (by omega)
    (ne_of_lt hab)).2.1 heven3 hab
  have hstep0 := lexStep_fibWord_zero_log (by omega) (ne_of_lt hab) hGF
  have hstep1_take : lexStep (fibWord a b k) (Nat.fib (k - 1) - 2) = 2 + Nat.fib (k - 4) ∧
      ((fibWord a b k).drop (Nat.fib (k - 1) - 2)).take (2 + Nat.fib (k - 4)) =
        [b, a] ++ fibWord a b (k - 4) := by
    rcases eq_or_lt_of_le hk with rfl | hk8
    · -- Base case `k = 7`: `F_7 = [a, b, a, a, b, a, b, a, a, b, a, a, b]` (length 13).
      have hF7 : fibWord a b 7 = [a, b, a, a, b, a, b, a, a, b, a, a, b] := by
        rw [fibWord_add_three a b 4, fibWord_add_three a b 3, fibWord_add_three a b 2,
          fibWord_add_three a b 1, fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
      have hF3 : fibWord a b 3 = [a, b] := by
        rw [fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
      have hprev7 : IsPrevSuffix (fibWord a b 7) 6 9 := by
        rw [hF7]
        refine ⟨by simp, by exact List.Lex.cons (List.Lex.cons (List.Lex.cons
          (List.Lex.cons List.Lex.nil))), fun m hm hmlt ↦ ?_⟩
        simp only [List.length_cons, List.length_nil] at hm
        interval_cases m <;>
          simp only [List.drop_zero, List.drop_succ_cons] at hmlt ⊢ <;>
          try exact le_rfl
        · exact le_of_lt (List.Lex.rel hab)
        · exact absurd hmlt (not_lt_of_ge (le_of_lt (List.Lex.cons (List.Lex.cons (List.Lex.cons
            (List.Lex.cons (List.Lex.cons (List.Lex.rel hab))))))))
        · exact le_of_lt (List.Lex.rel hab)
        · exact le_of_lt (List.Lex.rel hab)
        · exact absurd hmlt (not_lt_of_ge (le_of_lt (List.Lex.cons (List.Lex.cons
            (List.Lex.rel hab)))))
        · exact le_of_lt (List.Lex.rel hab)
        · exact absurd hmlt (lt_irrefl _)
        · exact le_of_lt (List.Lex.rel hab)
        · exact le_of_lt (List.Lex.rel hab)
        · exact le_of_lt (List.Lex.rel hab)
        · exact le_of_lt (List.Lex.rel hab)
        · exact le_of_lt (List.Lex.cons List.Lex.nil)
      have hlcp7 : lexLcp (fibWord a b 7) 6 = 4 := by
        rw [lexLcp_eq_of_isPrevSuffix (by rw [hF7]; simp) hprev7, hF7]
        simp [List.lcpLen_cons_cons_self]
      have hfib6 : Nat.fib (7 - 1) - 2 = 6 := by decide
      have hfib3 : 2 + Nat.fib (7 - 4) = 4 := by decide
      rw [hfib6, hfib3, lexStep_eq_max, hlcp7]
      refine ⟨by decide, ?_⟩
      rw [hF7, hF3]; rfl
    · simpa [hodd] using lexStep_fibWord_second_log hk8 (ne_of_lt hab) hGF
  have htail := lexParseFrom_aoSufPrime_odd hab hk hodd (k - 5) (by omega) (by omega)
    (by obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd; exact ⟨m - 2, by omega⟩)
  have hpos_eq : Nat.fib (k - 1) - 2 + (2 + Nat.fib (k - 4)) = Nat.fib k - Nat.fib (k - 5 + 2) := by
    rw [show k - 5 + 2 = k - 3 by omega]
    have := fibWord_two_le_length (k := k - 1) (by omega)
    omega
  have hpos_lt0 : 0 < (fibWord a b k).length := by
    rw [hlen_k]; have := fibWord_two_le_length (k := k) (by omega); omega
  have hpos_lt1 : Nat.fib (k - 1) - 2 < (fibWord a b k).length := by
    rw [hlen_k]; have := fibWord_two_le_length (k := k - 1) (by omega); omega
  rw [lexParse_eq_from_zero, lexParseFrom_of_lt hpos_lt0, hstep0, List.drop_zero, Nat.zero_add,
    lexParseFrom_of_lt hpos_lt1, hstep1_take.1, hstep1_take.2, hpos_eq, htail,
    show k - 5 + 1 = k - 4 by omega]
  simp

/-- Descending tail induction for `lexParseFrom (fibWord a b k)` (even `k ≥ 6`, `b < a`)
starting at `suf'_i = G_{i+2}`. -/
theorem lexParseFrom_aoSufPrime_even {α : Type*} [LinearOrder α] {a b : α} (hba : b < a)
    {k : ℕ} (hk : 6 ≤ k) (heven : Even k) :
    ∀ i, 1 ≤ i → i ≤ k - 3 → ¬Even i →
      lexParseFrom (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) =
        descendingEvenFib a b (i + 1) ++ [[b], [a]] := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hik hodd_i
    have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
    by_cases hi3 : 3 ≤ i
    · have hGlt := (fibWord_vs_fibG_order (a := a) (b := b) (k := i) hi3
        (ne_of_gt hba)).2.2.1 hodd_i hba
      have hpar : Even (k - (i + 1)) := by
        obtain ⟨m, rfl⟩ := heven
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd_i
        exact ⟨m - r - 1, by omega⟩
      have hprev := isPrevSuffix_aoSufPrime_aoSuf (ne_of_gt hba) hi3 (by omega) hpar hGlt
      have hfib_i2 := fib_sub_two_add' (k := i + 2) (by omega)
      rw [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega] at hfib_i2
      have hlen_i2 : Nat.fib (i + 2) ≤ Nat.fib k := Nat.fib_mono (by omega)
      have hlen_i1 : 2 ≤ Nat.fib (i + 1) := fibWord_two_le_length (by omega)
      have ⟨hsuf1, hsuf2, hpref, hfact⟩ := aoSuf_properties a b hi3 (by omega) hpar
      rw [aoSuf_eq] at hsuf1 hpref hfact; rw [aoSufPrime_eq] at hsuf2 hpref hfact
      have hdrop_i1 : (fibWord a b k).drop (Nat.fib k - Nat.fib (i + 1)) = fibWord a b (i + 1) := by
        obtain ⟨p, hp⟩ := hsuf1
        have hpl : p.length = Nat.fib k - Nat.fib (i + 1) := by
          have := congrArg List.length hp; simp only [List.length_append,
            length_fibWord] at this; omega
        rw [← hp, ← hpl, List.drop_left]
      have hdrop_i2 : (fibWord a b k).drop (Nat.fib k - Nat.fib (i + 2)) = fibG a b (i + 2) := by
        obtain ⟨p, hp⟩ := hsuf2
        have hlg : (fibG a b (i + 2)).length = Nat.fib (i + 2) := length_fibG a b (by omega)
        have hpl : p.length = Nat.fib k - Nat.fib (i + 2) := by
          have := congrArg List.length hp
          simp only [List.length_append, length_fibWord, hlg] at this; omega
        rw [← hp, ← hpl, List.drop_left]
      have hlcp : lexLcp (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) = Nat.fib (i + 1) := by
        rw [lexLcp_eq_of_isPrevSuffix (by rw [hlen_k]; omega) hprev, hdrop_i2, hdrop_i1, hfact]
        have h := lcpLen_append_left_eq (fibWord a b (i + 1)) (fibG a b i) []
        simpa [length_fibWord] using h
      have hstep : lexStep (fibWord a b k) (Nat.fib k - Nat.fib (i + 2)) = Nat.fib (i + 1) := by
        rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]
      have htake : ((fibWord a b k).drop (Nat.fib k - Nat.fib (i + 2))).take (Nat.fib (i + 1)) =
          fibWord a b (i + 1) := by
        rw [hdrop_i2, hfact, ← length_fibWord a b (i + 1), List.take_left]
      have hnext_pos : Nat.fib k - Nat.fib (i + 2) + Nat.fib (i + 1) =
          Nat.fib k - Nat.fib ((i - 2) + 2) := by
        rw [show i - 2 + 2 = i by omega]; omega
      have hodd2 : ¬Even (i - 2) := by
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd_i; intro ⟨t, ht⟩; omega
      rw [lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep, htake, hnext_pos,
        ih (i - 2) (by omega) (by omega) (by omega) hodd2]
      conv_rhs => rw [descendingEvenFib_of_ge a b (by omega), show i + 1 - 2 = i - 2 + 1 by omega]
      rfl
    · -- Base case `i = 1`: remaining suffix is `[b, a]` (last 2 characters of even `F_k`)!
      have hi1 : i = 1 := by obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd_i; omega
      subst hi1
      rw [descendingEvenFib_of_lt a b (by omega), List.nil_append]
      have hfib3 : Nat.fib (1 + 2) = 2 := by decide
      rw [hfib3]
      have hlen2 : 2 ≤ Nat.fib k := fibWord_two_le_length (by omega)
      have hdrop2 : (fibWord a b k).drop (Nat.fib k - 2) = [b, a] := by
        have ⟨_, h2, _⟩ := fibWord_fibG_split a b k (by omega)
        simpa [heven] using h2
      have hdrop1 : (fibWord a b k).drop (Nat.fib k - 1) = [a] := by
        rw [show Nat.fib k - 1 = (Nat.fib k - 2) + 1 by omega, ← List.drop_drop, hdrop2]; rfl
      have hget2 : (fibWord a b k)[Nat.fib k - 2]'(by rw [hlen_k]; omega) = b := by
        have := List.drop_eq_getElem_cons (l := fibWord a b k) (i := Nat.fib k - 2)
          (by rw [hlen_k]; omega)
        rw [hdrop2] at this; exact (List.cons.inj this).1.symm
      have hget1 : (fibWord a b k)[Nat.fib k - 1]'(by rw [hlen_k]; omega) = a := by
        have := List.drop_eq_getElem_cons (l := fibWord a b k) (i := Nat.fib k - 1)
          (by rw [hlen_k]; omega)
        rw [hdrop1] at this; exact (List.cons.inj this).1.symm
      -- `[b, a]` is the smallest suffix of `F_k` under `b < a` (no `bb`, ends with `ba`)!
      have hexp2 : IsExplicitAt (fibWord a b k) (Nat.fib k - 2) := by
        rw [isExplicitAt_iff_min_with_head (by rw [hlen_k]; omega)]
        intro m hm hhead
        rw [hdrop2]; rw [hget2] at hhead
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hlast | hm1
        · exfalso
          have hm_eq : m = Nat.fib k - 1 := by rw [hlen_k] at hlast; omega
          subst hm_eq; exact ne_of_gt hba (hget1.symm.trans hhead)
        · have hnext : (fibWord a b k)[m + 1]'hm1 = a := by
            rcases (isBinary_fibWord a b k).mem _ (List.getElem_mem hm1) with ha' | hb'
            · exact ha'
            · exfalso
              apply fibWord_no_bb (ne_of_gt hba) k
              refine ⟨(fibWord a b k).take m, (fibWord a b k).drop (m + 2), ?_⟩
              have hd : (fibWord a b k).drop m = b :: b :: (fibWord a b k).drop (m + 2) := by
                rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hm1, hhead, hb']
              calc (fibWord a b k).take m ++ [b, b] ++ (fibWord a b k).drop (m + 2)
                  = (fibWord a b k).take m ++ (b :: b :: (fibWord a b k).drop (m + 2)) := by simp
                _ = (fibWord a b k).take m ++ (fibWord a b k).drop m := by rw [← hd]
                _ = fibWord a b k := List.take_append_drop m _
          rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hm1, hhead, hnext]
          exact le_of_isPrefix ⟨_, rfl⟩
      -- `[a]` is the smallest suffix starting with `a` (prefix of every `a`-suffix)!
      have hexp1 : IsExplicitAt (fibWord a b k) (Nat.fib k - 1) := by
        rw [isExplicitAt_iff_min_with_head (by rw [hlen_k]; omega)]
        intro m hm hhead
        rw [hdrop1, List.drop_eq_getElem_cons hm, hhead, hget1]
        exact le_of_isPrefix ⟨_, rfl⟩
      have hstep2 : lexStep (fibWord a b k) (Nat.fib k - 2) = 1 := by
        rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp2).2]; rfl
      have hstep1 : lexStep (fibWord a b k) (Nat.fib k - 1) = 1 := by
        rw [lexStep_eq_max, (isExplicitAt_iff.mp hexp1).2]; rfl
      rw [lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep2, hdrop2,
        show Nat.fib k - 2 + 1 = Nat.fib k - 1 by omega,
        lexParseFrom_of_lt (by rw [hlen_k]; omega), hstep1, hdrop1,
        show Nat.fib k - 1 + 1 = Nat.fib k by omega,
        lexParseFrom_of_ge (by rw [hlen_k])]
      rfl

/-- **Repaired Lemma 18 (`lemLogFactorsEvenN`, `main.tex:806`)**: For even `k ≥ 6` and `b < a`,
the lex-parse of `F_k` is `F_k[1..f_{k-1}-2], abF_{k-4}, F_{k-4}, F_{k-6}, ..., F_4, b, a`
(with descending tail terminating at `F_4`, empty for `k = 6`), having `k / 2 + 1 = ⌈k/2⌉ + 1`
phrases. -/
theorem lexParse_fibWord_even_gt {α : Type*} [LinearOrder α] {a b : α} (hba : b < a)
    {k : ℕ} (hk : 6 ≤ k) (heven : Even k) :
    lexParse (fibWord a b k) =
      [(fibWord a b k).take (Nat.fib (k - 1) - 2), [a, b] ++ fibWord a b (k - 4)] ++
        descendingEvenFib a b (k - 4) ++ [[b], [a]] := by
  have hfib_k := fib_sub_two_add' (k := k) (by omega)
  have hfib_k1 := fib_sub_two_add' (k := k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add' (k := k - 2) (by omega)
  rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega] at hfib_k1
  rw [show k - 2 - 2 = k - 4 by omega, show k - 2 - 1 = k - 3 by omega] at hfib_k2
  have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
  have hodd3 : ¬Even (k - 3) := by
    obtain ⟨m, rfl⟩ := heven; intro ⟨t, ht⟩; omega
  have hGF := (fibWord_vs_fibG_order (a := a) (b := b) (k := k - 3) (by omega)
    (ne_of_gt hba)).2.2.1 hodd3 hba
  have hstep0 := lexStep_fibWord_zero_log hk (ne_of_gt hba) hGF
  have hstep1_take : lexStep (fibWord a b k) (Nat.fib (k - 1) - 2) = 2 + Nat.fib (k - 4) ∧
      ((fibWord a b k).drop (Nat.fib (k - 1) - 2)).take (2 + Nat.fib (k - 4)) =
        [a, b] ++ fibWord a b (k - 4) := by
    rcases eq_or_lt_of_le hk with rfl | hk7
    · -- Base case `k = 6`: `F_6 = [a, b, a, a, b, a, b, a]` (length 8).
      have hF6 : fibWord a b 6 = [a, b, a, a, b, a, b, a] := by
        rw [fibWord_add_three a b 3, fibWord_add_three a b 2, fibWord_add_three a b 1,
          fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
      have hprev6 : IsPrevSuffix (fibWord a b 6) 3 5 := by
        rw [hF6]
        refine ⟨by simp, by exact List.Lex.cons (List.Lex.cons (List.Lex.cons List.Lex.nil)),
          fun m hm hmlt ↦ ?_⟩
        simp only [List.length_cons, List.length_nil] at hm
        interval_cases m <;>
          simp only [List.drop_zero, List.drop_succ_cons] at hmlt ⊢ <;>
          try exact le_rfl
        · exact absurd hmlt (not_lt_of_ge (le_of_lt (List.Lex.cons (List.Lex.cons (List.Lex.cons
            (List.Lex.rel hba))))))
        · exact le_of_lt (List.Lex.rel hba)
        · exact absurd hmlt (not_lt_of_ge (le_of_lt (List.Lex.cons (List.Lex.rel hba))))
        · exact absurd hmlt (lt_irrefl _)
        · exact le_of_lt (List.Lex.rel hba)
        · exact le_of_lt (List.Lex.rel hba)
        · exact le_of_lt (List.Lex.cons List.Lex.nil)
      have hlcp6 : lexLcp (fibWord a b 6) 3 = 3 := by
        rw [lexLcp_eq_of_isPrevSuffix (by rw [hF6]; simp) hprev6, hF6]
        simp [List.lcpLen_cons_cons_self]
      have hfib5 : Nat.fib (6 - 1) - 2 = 3 := by decide
      have hfib2 : 2 + Nat.fib (6 - 4) = 3 := by decide
      rw [hfib5, hfib2, lexStep_eq_max, hlcp6]
      refine ⟨by decide, ?_⟩
      rw [hF6, fibWord_two]; rfl
    · have hk8 : 8 ≤ k := by obtain ⟨m, rfl⟩ := heven; omega
      simpa [heven] using lexStep_fibWord_second_log hk8 (ne_of_gt hba) hGF
  have htail := lexParseFrom_aoSufPrime_even hba hk heven (k - 5) (by omega) (by omega)
    (by obtain ⟨m, rfl⟩ := heven; intro ⟨t, ht⟩; omega)
  have hpos_eq : Nat.fib (k - 1) - 2 + (2 + Nat.fib (k - 4)) = Nat.fib k - Nat.fib (k - 5 + 2) := by
    rw [show k - 5 + 2 = k - 3 by omega]
    have := fibWord_two_le_length (k := k - 1) (by omega)
    omega
  have hpos_lt0 : 0 < (fibWord a b k).length := by
    rw [hlen_k]; have := fibWord_two_le_length (k := k) (by omega); omega
  have hpos_lt1 : Nat.fib (k - 1) - 2 < (fibWord a b k).length := by
    rw [hlen_k]; have := fibWord_two_le_length (k := k - 1) (by omega); omega
  rw [lexParse_eq_from_zero, lexParseFrom_of_lt hpos_lt0, hstep0, List.drop_zero, Nat.zero_add,
    lexParseFrom_of_lt hpos_lt1, hstep1_take.1, hstep1_take.2, hpos_eq, htail,
    show k - 5 + 1 = k - 4 by omega]
  simp

/-- **Counterexample to literal Lemma 18 (`main.tex:806-812`) at `k = 8`**: the literal `F_6`-ended
phrase list `F_8[1..f_7-2], abF_4, b, a` has only 4 phrases (concatenated length `18 ≠ 21 = f_8`),
whereas the true lex-parse of `F_8` under `b < a` has 5 phrases (ending the descending tail at
`F_4`). -/
theorem lexParse_fibWord_eight_ne_literal_lemma18 {α : Type*} [LinearOrder α] {a b : α}
    (hba : b < a) :
    lexParse (fibWord a b 8) ≠
      [(fibWord a b 8).take (Nat.fib 7 - 2), [a, b] ++ fibWord a b 4, [b], [a]] := by
  have htrue := lexParse_fibWord_even_gt hba (k := 8) (by omega) ⟨4, rfl⟩
  rw [htrue]
  intro hEq
  have hlen := congrArg List.length hEq
  simp only [List.length_append, List.length_cons, List.length_nil,
    show 8 - 4 = 4 by decide, descendingEvenFib_of_ge a b (m := 4) le_rfl,
    descendingEvenFib_of_lt a b (m := 2) (by omega)] at hlen
  omega

/-! ## Theorem 4: Exact Lex-Parse Size of Fibonacci Words Under Both Orderings -/

/-- **Theorem 4 (`thmAOLowerBound`, `main.tex:613`)**: For any `k ≥ 6` and distinct `a, b : α`:
- (a) `k` odd and `a < b`: `v(F_k) = (k + 1) / 2 + 1` (`= ⌈k/2⌉ + 1`);
- (b) `k` odd and `b < a`: `v(F_k) = 4`;
- (c) `k` even and `a < b`: `v(F_k) = 4`;
- (d) `k` even and `b < a`: `v(F_k) = (k + 1) / 2 + 1` (`= ⌈k/2⌉ + 1`). -/
theorem lexParseSize_fibWord_cases {α : Type*} [LinearOrder α] {a b : α} {k : ℕ} (hk : 6 ≤ k) :
    (¬Even k → a < b → lexParseSize (fibWord a b k) = (k + 1) / 2 + 1) ∧
    (¬Even k → b < a → lexParseSize (fibWord a b k) = 4) ∧
    (Even k → a < b → lexParseSize (fibWord a b k) = 4) ∧
    (Even k → b < a → lexParseSize (fibWord a b k) = (k + 1) / 2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hodd hab
    have hk7 : 7 ≤ k := by obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd; omega
    rw [lexParseSize_eq_length, lexParse_fibWord_odd_lt hab hk7 hodd]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [length_descendingOddFib a b (k - 4) (by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd; intro ⟨t, ht⟩; omega)]
    omega
  · intro hodd hba
    have hk7 : 7 ≤ k := by obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hodd; omega
    rw [lexParseSize_eq_length, lexParse_fibWord_odd_gt hba hk7 hodd]; rfl
  · intro hev hab
    rw [lexParseSize_eq_length, lexParse_fibWord_even_lt hab hk hev]; rfl
  · intro hev hba
    rw [lexParseSize_eq_length, lexParse_fibWord_even_gt hba hk hev]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [length_descendingEvenFib a b (k - 4) (by obtain ⟨m, rfl⟩ := hev; exact ⟨m - 2, by omega⟩)]
    obtain ⟨r, rfl⟩ := hev
    omega

end Papers.arxiv_2402_19223

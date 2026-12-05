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

public import Papers.arxiv_2402_19223.LyndonFib
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Edit Sensitivity Lower Bounds: Suffix Order and `maxsuf` of `T_{2k}`

This module proves the suffix-order and largest-suffix machinery from Section 4 of
*Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`) under standard Lean
axioms:

- Suffix-order preservation (`append_replicate_min_drop_lt_iff`, `append_sentinel_drop_lt_iff`)
  and **Lemma 10 (`lem:significant-suf-order`, `main.tex:471`)**: `suffixArray_editedFibSub`.
- Substrings `subX`, `subY`, `subZ` (`main.tex:483–487`) and **Observation 1
  (`obs:significant-substr`, `main.tex:489`)**.
- **Corollary 1 (`coro:right-ref`, `main.tex:509`)**: `isPrevSuffix_subZ`, `lexStep_subZ`.
- Top-two suffix characterization of `F_{2k}` (Köppl–I 2015, proved from scratch via `σ²`) and
  **Lemma 11 (`lem:maxsuf`, `main.tex:518`)**: `maxsuf_editedFibSub`.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Lexicographic Order and Suffix-Preservation Helpers -/

private theorem append_lt_append_left_iff'' {α : Type*} [LinearOrder α] :
    ∀ (u x y : List α), u ++ x < u ++ y ↔ x < y
  | [], _, _ => Iff.rfl
  | c :: us, x, y => by
    simp only [List.cons_append]
    have hcons : (c :: (us ++ x) < c :: (us ++ y)) ↔ (us ++ x < us ++ y) := by
      constructor
      · intro h; cases h with | rel hlt => exact absurd hlt (lt_irrefl _) | cons h => exact h
      · exact List.Lex.cons
    rw [hcons]
    exact append_lt_append_left_iff'' us x y

private theorem lcpLen_append_left_eq'' {α : Type*} [DecidableEq α] :
    ∀ (u x y : List α), List.lcpLen (u ++ x) (u ++ y) = u.length + List.lcpLen x y
  | [], x, y => by simp
  | c :: us, x, y => by
    simp only [List.cons_append, List.lcpLen_cons_cons_self, List.length_cons,
      lcpLen_append_left_eq'' us x y]
    omega

private theorem isPrefix_of_prefix_of_le_of_le'' {α : Type*} [LinearOrder α] {u x y z : List α}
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

private theorem fib_sub_two_add''' {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  conv_lhs => rw [h1]
  rw [Nat.fib_add_two, h2]

theorem replicate_lt_append_replicate {α : Type*} [LinearOrder α] {a : α} :
    ∀ (m : ℕ) {r : List α}, r ≠ [] → (∀ c ∈ r, a ≤ c) →
      List.replicate m a < r ++ List.replicate m a
  | 0, r, hr, _ => by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hr
    simp only [List.replicate_zero, List.append_nil]; exact List.Lex.nil
  | m + 1, r, hr, hge => by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hr
    rw [List.replicate_succ, List.cons_append]
    rcases lt_or_eq_of_le (hge c (List.mem_cons_self ..)) with hlt | rfl
    · exact List.Lex.rel hlt
    · apply List.Lex.cons
      have hrep : a :: List.replicate m a = [a] ++ List.replicate m a := rfl
      rw [hrep, ← List.append_assoc]
      exact replicate_lt_append_replicate m (by simp) fun x hx ↦ by
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hge x (List.mem_cons_of_mem a h1)
        · exact le_rfl

/-- Appending `m` copies of a minimum symbol `a` (`∀ c ∈ w, a ≤ c`) preserves the relative
lexicographic order of all nonempty suffixes of `w`. -/
theorem append_replicate_min_drop_lt_iff {α : Type*} [LinearOrder α] {a : α} {w : List α}
    (hmin : ∀ c ∈ w, a ≤ c) (m : ℕ) {p q : ℕ} (hp : p < w.length) (hq : q < w.length) :
    (w ++ List.replicate m a).drop p < (w ++ List.replicate m a).drop q ↔ w.drop p < w.drop q := by
  have hfwd : ∀ {p q : ℕ}, p < w.length → q < w.length → w.drop p < w.drop q →
      (w ++ List.replicate m a).drop p < (w ++ List.replicate m a).drop q := by
    intro p q hp hq hlt
    rw [List.drop_append_of_le_length (le_of_lt hp), List.drop_append_of_le_length (le_of_lt hq)]
    by_cases hpref : w.drop p <+: w.drop q
    · obtain ⟨r, hr⟩ := hpref
      have hr_ne : r ≠ [] := by
        intro h0; subst h0; rw [List.append_nil] at hr
        rw [hr] at hlt; exact lt_irrefl _ hlt
      have hr_ge : ∀ c ∈ r, a ≤ c := fun c hc ↦
        hmin c (List.mem_of_mem_drop (by rw [← hr]; exact List.mem_append_right _ hc))
      rw [← hr, List.append_assoc, append_lt_append_left_iff'']
      exact replicate_lt_append_replicate m hr_ne hr_ge
    · exact append_lt_of_lt_not_prefix hlt hpref le_rfl _ _
  refine ⟨fun hlt ↦ ?_, hfwd hp hq⟩
  rcases lt_trichotomy (w.drop p) (w.drop q) with h | heq | h
  · exact h
  · rw [List.drop_append_of_le_length (le_of_lt hp),
      List.drop_append_of_le_length (le_of_lt hq), heq] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (hfwd hq hp h)) (lt_irrefl _)

/-- Appending a strict sentinel suffix `s :: t` (`∀ c ∈ w, s < c`) preserves the relative
lexicographic order of all nonempty suffixes of `w`. -/
theorem append_sentinel_drop_lt_iff {α : Type*} [LinearOrder α] {s : α} {w t : List α}
    (hmin : ∀ c ∈ w, s < c) {p q : ℕ} (hp : p < w.length) (hq : q < w.length) :
    (w ++ s :: t).drop p < (w ++ s :: t).drop q ↔ w.drop p < w.drop q := by
  have hfwd : ∀ {p q : ℕ}, p < w.length → q < w.length → w.drop p < w.drop q →
      (w ++ s :: t).drop p < (w ++ s :: t).drop q := by
    intro p q hp hq hlt
    rw [List.drop_append_of_le_length (le_of_lt hp), List.drop_append_of_le_length (le_of_lt hq)]
    by_cases hpref : w.drop p <+: w.drop q
    · obtain ⟨r, hr⟩ := hpref
      have hr_ne : r ≠ [] := by
        intro h0; subst h0; rw [List.append_nil] at hr
        rw [hr] at hlt; exact lt_irrefl _ hlt
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hr_ne
      have hsc : s < c := hmin c (List.mem_of_mem_drop (by rw [← hr]; simp))
      rw [← hr, List.append_assoc, append_lt_append_left_iff'', List.cons_append]
      exact List.Lex.rel hsc
    · exact append_lt_of_lt_not_prefix hlt hpref le_rfl _ _
  refine ⟨fun hlt ↦ ?_, hfwd hp hq⟩
  rcases lt_trichotomy (w.drop p) (w.drop q) with h | heq | h
  · exact h
  · rw [List.drop_append_of_le_length (le_of_lt hp),
      List.drop_append_of_le_length (le_of_lt hq), heq] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (hfwd hq hp h)) (lt_irrefl _)

theorem min_a_dropLast2_fibWord {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    (m : ℕ) : ∀ c ∈ dropLast2 (fibWord a b m), a ≤ c := fun c hc ↦ by
  have hmem : c ∈ fibWord a b m := by
    rw [dropLast2_eq_take] at hc; exact List.mem_of_mem_take hc
  rcases (isBinary_fibWord a b m).mem c hmem with rfl | rfl
  · exact le_rfl
  · exact le_of_lt hab

/-! ## Lemma 10: Initial Entries of `SA_{T_{2k}}` -/

theorem length_editedFibSub {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    (editedFibSub a b k).length = Nat.fib k := by
  have h2 : 2 ≤ Nat.fib k := fibWord_two_le_length hk
  simp only [editedFibSub_eq, List.length_append, length_dropLast2, length_fibWord,
    List.length_cons, List.length_nil]
  omega

theorem isBinary_editedFibSub {α : Type*} (a b : α) (k : ℕ) :
    IsBinary a b (editedFibSub a b k) := by
  refine ⟨fun c hc ↦ ?_⟩
  rw [editedFibSub_eq, List.mem_append] at hc
  rcases hc with h1 | h2
  · rw [dropLast2_eq_take] at h1
    exact (isBinary_fibWord a b k).mem c (List.mem_of_mem_take h1)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl <;> exact Or.inl rfl

/-- **Lemma 10 (`lem:significant-suf-order`, `main.tex:471`)**: For `k ≥ 2` and `a < b`, the first
`k + 1` entries of `suffixArray (editedFibSub a b (2 * k))` (0-based) are:
- `SA[0] = f_{2k} - 1` (`[a]`),
- `SA[1] = f_{2k} - 2` (`[a, a]`),
- `SA[r] = f_{2k} - f_{2r-1} - 1` for `2 ≤ r ≤ k` (`sigSuf (r - 2) ++ [a, a]`). -/
theorem suffixArray_editedFibSub {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 2 ≤ k) :
    let T := editedFibSub a b (2 * k)
    have hlen : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
    have h3 : 3 ≤ Nat.fib (2 * k) := by have := fib_two_mul_ge_add_one k hk; omega
    (suffixArray T)[0]'(by rw [(isSuffixArray_suffixArray T).length_eq, hlen]; omega) =
        Nat.fib (2 * k) - 1 ∧
    (suffixArray T)[1]'(by rw [(isSuffixArray_suffixArray T).length_eq, hlen]; omega) =
        Nat.fib (2 * k) - 2 ∧
    ∀ r (_ : 2 ≤ r) (hrk : r ≤ k),
      (suffixArray T)[r]'(by
        rw [(isSuffixArray_suffixArray T).length_eq, hlen]
        have := fib_two_mul_ge_add_one k hk
        omega) = Nat.fib (2 * k) - Nat.fib (2 * r - 1) - 1 := by
  intro T hlen h3
  let w := dropLast2 (fibWord a b (2 * k))
  have hw_len : w.length = Nat.fib (2 * k) - 2 := by simp [w]
  have hT_eq : T = w ++ List.replicate 2 a := by simp [T, w, editedFibSub_eq]
  have hmin : ∀ c ∈ w, a ≤ c := min_a_dropLast2_fibWord hab (2 * k)
  have hT_last1 : T.drop (Nat.fib (2 * k) - 1) = [a] := by
    rw [hT_eq, List.drop_append, List.drop_eq_nil_of_le (by rw [hw_len]; omega), List.nil_append,
      hw_len, show Nat.fib (2 * k) - 1 - (Nat.fib (2 * k) - 2) = 1 by omega]; rfl
  have hT_last2 : T.drop (Nat.fib (2 * k) - 2) = [a, a] := by
    rw [hT_eq, List.drop_append, List.drop_eq_nil_of_le (by rw [hw_len]), List.nil_append,
      hw_len, Nat.sub_self]; rfl
  have hT_lt_w : ∀ p < w.length, [a, a] < T.drop p := by
    intro p hp
    rw [hT_eq, List.drop_append_of_le_length (le_of_lt hp)]
    have hne : w.drop p ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    exact replicate_lt_append_replicate 2 hne fun c hc ↦ hmin c (List.mem_of_mem_drop hc)
  have ⟨hsig_eq, hsig_least⟩ := dropLast2_fibWord_even_sigSuf_spec hab hk
  let tailPs := (List.range (k - 1)).map (fun j ↦ Nat.fib (2 * k) - Nat.fib (2 * j + 3) - 1)
  let ps := [Nat.fib (2 * k) - 1, Nat.fib (2 * k) - 2] ++ tailPs
  have htail_lt_w : ∀ p ∈ tailPs, p < w.length := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hj
    have h2j : 2 ≤ Nat.fib (2 * j + 3) := fibWord_two_le_length (by omega)
    have hmono : Nat.fib (2 * j + 3) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
    omega
  have hmem : ∀ p ∈ ps, p < T.length := by
    intro p hp
    simp only [ps, List.cons_append, List.nil_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp'
    · omega
    · omega
    · have := htail_lt_w p hp'; omega
  have hsorted_tail : tailPs.Pairwise (fun i j ↦ T.drop i < T.drop j) := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt ↦ ?_
    rw [List.mem_range] at hj₁ hj₂
    have hp1 := htail_lt_w _ (List.mem_map.mpr ⟨j₁, List.mem_range.mpr hj₁, rfl⟩)
    have hp2 := htail_lt_w _ (List.mem_map.mpr ⟨j₂, List.mem_range.mpr hj₂, rfl⟩)
    rw [hT_eq, append_replicate_min_drop_lt_iff hmin 2 hp1 hp2,
      hsig_eq j₁ (by omega), hsig_eq j₂ (by omega)]
    exact sigSuf_lt_of_lt hab hlt
  have hsorted : ps.Pairwise (fun i j ↦ T.drop i < T.drop j) := by
    simp only [ps, List.cons_append, List.nil_append, List.pairwise_cons]
    refine ⟨?_, ?_, hsorted_tail⟩
    · intro q hq
      rw [hT_last1]
      rcases List.mem_cons.mp hq with rfl | hq'
      · rw [hT_last2]; exact List.Lex.cons List.Lex.nil
      · exact lt_trans (List.Lex.cons List.Lex.nil) (hT_lt_w q (htail_lt_w q hq'))
    · intro q hq
      rw [hT_last2]; exact hT_lt_w q (htail_lt_w q hq)
  have hleast : ∀ q < T.length, q ∉ ps → ∀ p ∈ ps, T.drop p < T.drop q := by
    intro q hq hqn p hp
    have hq_w : q < w.length := by
      have hne1 : q ≠ Nat.fib (2 * k) - 1 := fun h ↦ hqn (by simp [ps, h])
      have hne2 : q ≠ Nat.fib (2 * k) - 2 := fun h ↦ hqn (by simp [ps, h])
      omega
    have hqn_tail : ∀ t ≤ k - 2, q ≠ Nat.fib (2 * k) - Nat.fib (2 * t + 3) - 1 := fun t ht hEq ↦
      hqn (by
        simp only [ps, tailPs, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨t, by omega, hEq.symm⟩)
    simp only [ps, List.cons_append, List.nil_append, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp'
    · rw [hT_last1]; exact lt_trans (List.Lex.cons List.Lex.nil) (hT_lt_w q hq_w)
    · rw [hT_last2]; exact hT_lt_w q hq_w
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
      rw [List.mem_range] at hj
      have hp_w := htail_lt_w _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      rw [hT_eq, append_replicate_min_drop_lt_iff hmin 2 hp_w hq_w, hsig_eq j (by omega)]
      have hgt := hsig_least q hq_w hqn_tail
      rcases eq_or_lt_of_le (show j ≤ k - 2 by omega) with rfl | hlt
      · exact hgt
      · exact lt_trans (sigSuf_lt_of_lt hab hlt) hgt
  obtain ⟨rest, hrest⟩ := prefix_suffixArray_of_initial_chain hmem hsorted hleast
  have hlen_ps : ps.length = k + 1 := by simp [ps, tailPs]; omega
  have hget_sa : ∀ i (hi : i < ps.length) (hi' : i < (suffixArray T).length),
      (suffixArray T)[i]'hi' = ps[i]'hi := by
    intro i hi hi'
    have hq := congrArg (fun l ↦ l[i]?) hrest
    rw [List.getElem?_eq_getElem hi', List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi] at hq
    exact Option.some.inj hq.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hget_sa 0 (by rw [hlen_ps]; omega)]; rfl
  · rw [hget_sa 1 (by rw [hlen_ps]; omega)]; rfl
  · intro r hr2 hrk
    rw [hget_sa r (by rw [hlen_ps]; omega)]
    have hge : ([Nat.fib (2 * k) - 1, Nat.fib (2 * k) - 2]).length ≤ r := by simp; omega
    have hget_r : ps[r]'(by rw [hlen_ps]; omega) = tailPs[r - 2]'(by simp [tailPs]; omega) := by
      simp only [ps]; rw [List.getElem_append_right hge]; simp
    rw [hget_r]; simp [tailPs, show 2 * (r - 2) + 3 = 2 * r - 1 by omega]

/-! ## Structural Properties of `T_{2k}`, Observation 1, and Corollary 1 -/

/-- For `k ≥ 3`, `F_{2k}` ends with `[b, a, b, a]`. -/
theorem fibWord_even_ends_with_baba {α : Type*} (a b : α) :
    ∀ k, 3 ≤ k → [b, a, b, a] <:+ fibWord a b (2 * k)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by
    have hF6 : fibWord a b 6 = [a, b, a, a, b, a, b, a] := by
      rw [fibWord_add_three a b 3, fibWord_add_three a b 2, fibWord_add_three a b 1,
        fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
    exact ⟨[a, b, a, a], by rw [hF6]; rfl⟩
  | k + 4, _ => by
    have ih := fibWord_even_ends_with_baba a b (k + 3) (by omega)
    have hstep : fibWord a b (2 * (k + 4)) =
        fibWord a b (2 * (k + 4) - 1) ++ fibWord a b (2 * (k + 3)) := by
      rw [fibWord_succ_succ a b (by omega), show 2 * (k + 4) - 2 = 2 * (k + 3) by omega]
    rw [hstep]; exact ih.trans (List.suffix_append _ _)

/-- For `k ≥ 3`, `T_{2k}` ends with `[b, a, a, a]`. -/
theorem editedFibSub_ends_with_baaa {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    [b, a, a, a] <:+ editedFibSub a b (2 * k) := by
  obtain ⟨u, hu⟩ := fibWord_even_ends_with_baba a b k hk
  have h1 : fibWord a b (2 * k) = (u ++ [b, a]) ++ [b, a] := by rw [← hu]; simp [List.append_assoc]
  have hd : dropLast2 (fibWord a b (2 * k)) = u ++ [b, a] := by
    rw [dropLast2_eq_take, h1, List.length_append, List.length_cons, List.length_singleton,
      Nat.add_sub_cancel, List.take_left]
  exact ⟨u, by rw [editedFibSub_eq, hd]; simp [List.append_assoc]⟩

/-- `T_m` contains no `[b, b]` for any `m` (`a ≠ b`). -/
theorem editedFibSub_no_bb {α : Type*} {a b : α} (hab : a ≠ b) (m : ℕ) :
    ¬([b, b] <:+: editedFibSub a b m) := by
  rintro ⟨u, v, huv⟩
  rw [editedFibSub_eq] at huv
  have hlen_u : u.length + 2 ≤ (dropLast2 (fibWord a b m)).length := by
    by_contra hgt; push Not at hgt
    have hidx : (dropLast2 (fibWord a b m)).length ≤ u.length + 1 := by omega
    have hL : (u ++ [b, b] ++ v)[u.length + 1]? = some b := by
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp [show u.length + 1 - u.length = 1 by omega]
    have hR : (dropLast2 (fibWord a b m) ++ [a, a])[u.length + 1]? =
        ([a, a])[u.length + 1 - (dropLast2 (fibWord a b m)).length]? :=
      List.getElem?_append_right hidx
    have hget : some b = ([a, a])[u.length + 1 - (dropLast2 (fibWord a b m)).length]? := by
      rw [← hL, huv, hR]
    rcases (show u.length + 1 - (dropLast2 (fibWord a b m)).length = 0 ∨
        u.length + 1 - (dropLast2 (fibWord a b m)).length = 1 ∨
        2 ≤ u.length + 1 - (dropLast2 (fibWord a b m)).length by omega) with h0 | h1' | h2
    · rw [h0] at hget; simp at hget; exact hab hget.symm
    · rw [h1'] at hget; simp at hget; exact hab hget.symm
    · rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)] at hget
      simp at hget
  apply fibWord_no_bb hab m
  have htk := congrArg (List.take (dropLast2 (fibWord a b m)).length) huv
  rw [List.take_left] at htk
  have hbb_pref : u ++ [b, b] <+: dropLast2 (fibWord a b m) := by
    rw [← htk, List.take_append, List.take_of_length_le (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    exact List.prefix_append _ _
  obtain ⟨r, hr⟩ := hbb_pref
  have htake_drop := List.take_append_drop ((fibWord a b m).length - 2) (fibWord a b m)
  rw [← dropLast2_eq_take, ← hr, List.append_assoc] at htake_drop
  exact ⟨u, r ++ (fibWord a b m).drop ((fibWord a b m).length - 2),
    by simpa [List.append_assoc] using htake_drop⟩

/-- For `k ≥ 3` and `a ≠ b`, `[a, a, a]` occurs in `T_{2k}` ONLY at position `f_{2k} - 3`. -/
theorem editedFibSub_aaa_unique {α : Type*} {a b : α} (hab : a ≠ b) {k p : ℕ} (hk : 3 ≤ k)
    (hocc : IsOccAt [a, a, a] (editedFibSub a b (2 * k)) p) :
    p = Nat.fib (2 * k) - 3 := by
  have hlenT := length_editedFibSub a b (by omega : 3 ≤ 2 * k)
  have h3 : 3 ≤ Nat.fib (2 * k) := by have := fib_two_mul_ge_add_one k (by omega); omega
  rcases lt_or_eq_of_le (show p ≤ Nat.fib (2 * k) - 3 by
    have := hocc.1; rw [hlenT] at this; simp at this; omega) with hlt | rfl
  · exfalso
    have hne : p ≠ Nat.fib (2 * k) - 4 := by
      intro hp4
      obtain ⟨u, hu⟩ := editedFibSub_ends_with_baaa a b hk
      have hulen : u.length = Nat.fib (2 * k) - 4 := by
        have := congrArg List.length hu; simp [hlenT] at this; omega
      have hdrop : (editedFibSub a b (2 * k)).drop p = [b, a, a, a] := by
        rw [hp4, ← hu, ← hulen, List.drop_left]
      obtain ⟨t, ht⟩ := hocc.2
      rw [hdrop] at ht
      exact hab (List.cons.inj ht).1
    have hle5 : p + 3 ≤ Nat.fib (2 * k) - 2 := by omega
    apply fibWord_no_aaa hab (2 * k)
    have hpref_w : [a, a, a] <+: (dropLast2 (fibWord a b (2 * k))).drop p := by
      obtain ⟨t, ht⟩ := hocc.2
      rw [editedFibSub_eq, List.drop_append_of_le_length (by simp; omega)] at ht
      have htk := congrArg (List.take 3) ht
      rw [List.take_left' (by simp), List.take_append_of_le_length (by
        rw [List.length_drop, length_dropLast2, length_fibWord]; omega)] at htk
      rw [htk]; exact List.take_prefix _ _
    obtain ⟨r, hr⟩ := hpref_w
    have hsplit : fibWord a b (2 * k) =
        (dropLast2 (fibWord a b (2 * k))).take p ++ [a, a, a] ++
          (r ++ (fibWord a b (2 * k)).drop (Nat.fib (2 * k) - 2)) := by
      have h1 := List.take_append_drop p (dropLast2 (fibWord a b (2 * k)))
      rw [← hr] at h1
      have h2 := List.take_append_drop (Nat.fib (2 * k) - 2) (fibWord a b (2 * k))
      rw [← length_fibWord a b (2 * k), ← dropLast2_eq_take, ← h1] at h2
      simpa [List.append_assoc] using h2.symm
    exact ⟨_, _, hsplit.symm⟩
  · rfl

/-- For `r ≥ 1`, `b :: F_{2r}` is a suffix of `F_{2r+2}` (since `F_{2r+1}` ends with `b`). -/
private theorem cons_b_fibWord_even_suffix_step {α : Type*} (a b : α) {r : ℕ} (hr : 1 ≤ r) :
    b :: fibWord a b (2 * r) <:+ fibWord a b (2 * r + 2) := by
  have hodd_end : [b] <:+ fibWord a b (2 * r + 1) := by
    have hodd : ¬Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * r + 1) (by omega)
    have hlen2 : 2 ≤ Nat.fib (2 * r + 1) := fibWord_two_le_length (by omega)
    have hd1 : (fibWord a b (2 * r + 1)).drop (Nat.fib (2 * r + 1) - 1) = [b] := by
      rw [show Nat.fib (2 * r + 1) - 1 = (Nat.fib (2 * r + 1) - 2) + 1 by omega,
        ← List.drop_drop, h2]
      simp [hodd]
    exact ⟨(fibWord a b (2 * r + 1)).take (Nat.fib (2 * r + 1) - 1),
      by rw [← hd1, List.take_append_drop]⟩
  obtain ⟨u, hu⟩ := hodd_end
  have hstep : fibWord a b (2 * r + 2) = fibWord a b (2 * r + 1) ++ fibWord a b (2 * r) := by
    rw [fibWord_succ_succ a b (by omega), show 2 * r + 2 - 1 = 2 * r + 1 by omega,
      show 2 * r + 2 - 2 = 2 * r by omega]
  exact ⟨u, by rw [hstep, ← hu]; simp [List.append_assoc]⟩

/-- For `1 ≤ r < k`, `b :: F_{2r}` is a suffix of `F_{2k}`. -/
theorem cons_b_fibWord_even_suffix {α : Type*} (a b : α) {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    b :: fibWord a b (2 * r) <:+ fibWord a b (2 * k) := by
  have h1 := cons_b_fibWord_even_suffix_step a b hr
  have h2 := fibWord_suffix_of_even_diff a b (j := 2 * r + 2) (k := 2 * k) (by omega) (by omega)
    ⟨k - r - 1, by omega⟩
  exact h1.trans h2

/-- Any nonempty image under `lyndonMorphism a b` ends with `b`. -/
private theorem lyndonMorphism_ends_with_b {α : Type*} [DecidableEq α] (a b : α) {w : List α}
    (hw : w ≠ []) : [b] <:+ lyndonMorphism a b w := by
  have huc : w.dropLast ++ [w.getLast hw] = w := List.dropLast_append_getLast hw
  rw [← huc, lyndonMorphism_append, lyndonMorphism_cons, lyndonMorphism_nil, List.append_nil]
  split_ifs
  · exact ⟨lyndonMorphism a b w.dropLast ++ [a, a], by simp [List.append_assoc]⟩
  · exact ⟨lyndonMorphism a b w.dropLast ++ [a], by simp [List.append_assoc]⟩

/-- Every `φ^m(a)` (`m ≥ 1`) ends with `b`. -/
private theorem phiPowA_ends_with_b {α : Type*} [DecidableEq α] (a b : α) {m : ℕ} (hm : 1 ≤ m) :
    [b] <:+ phiPowA a b m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  rw [phiPowA_succ]
  have hne : phiPowA a b j ≠ [] := by
    induction j with
    | zero => simp [phiPowA_zero]
    | succ t ih => rw [phiPowA_succ]; exact lyndonMorphism_ne_nil ih
  exact lyndonMorphism_ends_with_b a b hne

private theorem phiPowA_eq_iterate {α : Type*} [DecidableEq α] (a b : α) :
    ∀ j, phiPowA a b j = (lyndonMorphism a b)^[j] [a]
  | 0 => phiPowA_zero a b
  | j + 1 => by rw [phiPowA_succ, phiPowA_eq_iterate a b j, Function.iterate_succ_apply']

/-- For `k ≥ 3` and `i ≤ k - 2`, `b :: sigSuf i` occurs at 0-based position `f_{2k} - f_{2i+3} - 2`
in `F''_{2k}`. -/
theorem dropLast2_fibWord_even_drop_b_sigSuf {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 3 ≤ k) (hi : i ≤ k - 2) :
    (dropLast2 (fibWord a b (2 * k))).drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      b :: sigSuf a b i := by
  have hflat := dropLast2_fibWord_even_eq_flatten (ne_of_lt hab) (k := k) (by omega)
  have hlen_w : (dropLast2 (fibWord a b (2 * k))).length = Nat.fib (2 * k) - 2 := by simp
  have hlen_sig := length_sigSuf (ne_of_lt hab) i
  have h2i : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hmono13 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add''' (k := 2 * k) (by omega)
  have h2k2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  suffices hsuf : b :: sigSuf a b i <:+ dropLast2 (fibWord a b (2 * k)) by
    obtain ⟨p, hp⟩ := hsuf
    have hpl : p.length = Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2 := by
      have := congrArg List.length hp
      simp only [List.length_append, List.length_cons, hlen_w, hlen_sig] at this
      omega
    rw [← hp, ← hpl, List.drop_left]
  rcases eq_or_lt_of_le hi with rfl | hilt
  · -- `i = k - 2`: `(lyndonFibPrefix a b (k - 2)).flatten` ends in `b`!
    have hpref_b : [b] <:+ (lyndonFibPrefix a b (k - 2)).flatten := by
      have hmap : ∀ L : List (List α),
          (L.map (lyndonMorphism a b)).flatten = lyndonMorphism a b L.flatten := by
        intro L; induction L with
        | nil => simp
        | cons u us ih => simp [lyndonMorphism_append, ih]
      rw [show k - 2 = (k - 3) + 1 by omega, lyndonFibPrefix_succ_eq_cons_map, List.flatten_cons,
        hmap]
      by_cases hnil : (lyndonFibPrefix a b (k - 3)).flatten = []
      · rw [hnil, lyndonMorphism_nil, List.append_nil]; exact ⟨[a], rfl⟩
      · exact (lyndonMorphism_ends_with_b a b hnil).trans (List.suffix_append _ _)
    obtain ⟨u, hu⟩ := hpref_b
    rw [hflat, List.flatten_append, ← sigSuf_eq_flatten, ← hu]
    exact ⟨u, by simp [List.append_assoc]⟩
  · -- `i < k - 2`: preceded by `phiPowA (i + 1)` (`i + 1 ≥ 1`), which ends in `b`!
    have hdesc_suf : sigSuf a b (i + 1) <:+ dropLast2 (fibWord a b (2 * k)) := by
      have ⟨hsig_eq, _⟩ := dropLast2_fibWord_even_sigSuf_spec hab (k := k) (by omega)
      exact ⟨(dropLast2 (fibWord a b (2 * k))).take
          (Nat.fib (2 * k) - Nat.fib (2 * (i + 1) + 3) - 1),
        by rw [← hsig_eq (i + 1) (by omega), List.take_append_drop]⟩
    obtain ⟨u, hu⟩ := phiPowA_ends_with_b a b (m := i + 1) (by omega)
    have hsig1 : sigSuf a b (i + 1) = u ++ (b :: sigSuf a b i) := by
      rw [sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons, ← sigSuf_eq_flatten, ← hu]
      simp [List.append_assoc]
    have hsub : b :: sigSuf a b i <:+ sigSuf a b (i + 1) := ⟨u, hsig1.symm⟩
    exact hsub.trans hdesc_suf

/-- The suffix `X_i = T_{2k}[f_{2k} - f_{2i+4} ..]` (`1`-based) from `main.tex:484`. -/
def subX {α : Type*} (a b : α) (k i : ℕ) : List α :=
  (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1)

/-- The substring `Y_i = T_{2k}[f_{2k} - f_{2i+4} .. f_{2k} - f_{2i+3} - 2]` (`1`-based)
from `main.tex:485`, of length `f_{2i+2} - 1`. -/
def subY {α : Type*} (a b : α) (k i : ℕ) : List α :=
  (subX a b k i).take (Nat.fib (2 * i + 2) - 1)

/-- The suffix `Z_i = T_{2k}[f_{2k} - f_{2i+3} - 1 ..]` (`1`-based) from `main.tex:486`. -/
def subZ {α : Type*} (a b : α) (k i : ℕ) : List α :=
  (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2)

theorem subX_eq {α : Type*} (a b : α) (k i : ℕ) :
    subX a b k i = (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1) := by
  simp [subX]

theorem subY_eq {α : Type*} (a b : α) (k i : ℕ) :
    subY a b k i = (subX a b k i).take (Nat.fib (2 * i + 2) - 1) := by
  simp [subY]

theorem subZ_eq {α : Type*} (a b : α) (k i : ℕ) :
    subZ a b k i = (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) := by
  simp [subZ]

/-- **Observation 1 (`obs:significant-substr`, `main.tex:489`)**:
For `k ≥ 3` and `i ≤ k - 2`, `Z_i = b · φ^i(a) ··· φ^0(a) · aa`. -/
theorem subZ_eq_cons_sigSuf {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 3 ≤ k) (hi : i ≤ k - 2) :
    subZ a b k i = b :: sigSuf a b i ++ [a, a] := by
  have h2i : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hmono13 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add''' (k := 2 * k) (by omega)
  have h2k2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  rw [subZ, editedFibSub_eq, List.drop_append_of_le_length (by simp; omega),
    dropLast2_fibWord_even_drop_b_sigSuf hab hk hi]

theorem subX_eq_cons_editedFibSub {α : Type*} (a b : α) {k i : ℕ} (hi : 1 ≤ i) (hik : i + 3 ≤ k) :
    subX a b k i = b :: editedFibSub a b (2 * i + 4) := by
  obtain ⟨u, hu⟩ := cons_b_fibWord_even_suffix a b (r := i + 2) (k := k) (by omega) (by omega)
  rw [show 2 * (i + 2) = 2 * i + 4 by omega] at hu
  have h2i4 : 2 ≤ Nat.fib (2 * i + 4) := fibWord_two_le_length (by omega)
  have hlen_u : u.length = Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1 := by
    have := congrArg List.length hu; simp only [List.length_append, List.length_cons,
      length_fibWord] at this
    have hmono : Nat.fib (2 * i + 4) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
    have hfib_k := fib_sub_two_add''' (k := 2 * k) (by omega)
    have h1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
    omega
  have hT_eq : editedFibSub a b (2 * k) = u ++ (b :: editedFibSub a b (2 * i + 4)) := by
    have hd2 : dropLast2 (fibWord a b (2 * k)) =
        u ++ (b :: dropLast2 (fibWord a b (2 * i + 4))) := by
      rw [dropLast2_eq_take, ← hu, List.take_append, List.take_of_length_le (by
        simp only [List.length_append, List.length_cons, length_fibWord]; omega)]
      congr 1
      have hsub : (u ++ b :: fibWord a b (2 * i + 4)).length - 2 - u.length =
          Nat.fib (2 * i + 4) - 1 := by
        simp only [List.length_append, List.length_cons, length_fibWord]; omega
      rw [hsub, show Nat.fib (2 * i + 4) - 1 = (Nat.fib (2 * i + 4) - 2) + 1 by omega,
        List.take_succ_cons, dropLast2_eq_take, length_fibWord]
    rw [editedFibSub_eq, editedFibSub_eq, hd2, List.append_assoc, List.cons_append]
  rw [subX, hT_eq, ← hlen_u, List.drop_left]

theorem subY_eq_cons_dropLast2 {α : Type*} (a b : α) {k i : ℕ} (hi : 1 ≤ i) (hik : i + 3 ≤ k) :
    subY a b k i = b :: dropLast2 (fibWord a b (2 * i + 2)) := by
  have h2i2 : 2 ≤ Nat.fib (2 * i + 2) := fibWord_two_le_length (by omega)
  have h2i4 : 2 ≤ Nat.fib (2 * i + 4) := fibWord_two_le_length (by omega)
  have hpref : fibWord a b (2 * i + 2) <+: dropLast2 (fibWord a b (2 * i + 4)) := by
    obtain ⟨t, ht⟩ := fibWord_prefix_le a b (j := 2 * i + 2) (k := 2 * i + 4) (by omega) (by omega)
    have hfib := fib_sub_two_add''' (k := 2 * i + 4) (by omega)
    have hfib1 := fib_sub_two_add''' (k := 2 * i + 3) (by omega)
    rw [show 2 * i + 4 - 2 = 2 * i + 2 by omega, show 2 * i + 4 - 1 = 2 * i + 3 by omega] at hfib
    rw [show 2 * i + 3 - 2 = 2 * i + 1 by omega, show 2 * i + 3 - 1 = 2 * i + 2 by omega] at hfib1
    have hpos : 2 ≤ Nat.fib (2 * i + 1) := fibWord_two_le_length (by omega)
    rw [dropLast2_eq_take, length_fibWord, ← ht, List.take_append,
      List.take_of_length_le (by rw [length_fibWord]; omega)]
    exact List.prefix_append _ _
  obtain ⟨t, ht⟩ := hpref
  rw [subY, subX_eq_cons_editedFibSub a b hi hik, editedFibSub_eq, ← ht, List.append_assoc,
    show Nat.fib (2 * i + 2) - 1 = (Nat.fib (2 * i + 2) - 2) + 1 by omega, List.take_succ_cons,
    List.take_append_of_le_length (by rw [length_fibWord]; omega), dropLast2_eq_take,
    length_fibWord]

theorem subX_eq_subY_append_subZ {α : Type*} (a b : α) {k i : ℕ} (hi : 1 ≤ i) (hik : i + 3 ≤ k) :
    subX a b k i = subY a b k i ++ subZ a b k i := by
  have hfib := fib_sub_two_add''' (k := 2 * i + 4) (by omega)
  rw [show 2 * i + 4 - 2 = 2 * i + 2 by omega, show 2 * i + 4 - 1 = 2 * i + 3 by omega] at hfib
  have h2i2 : 2 ≤ Nat.fib (2 * i + 2) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 4) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add''' (k := 2 * k) (by omega)
  have h1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  conv_lhs => rw [← List.take_append_drop (Nat.fib (2 * i + 2) - 1) (subX a b k i)]
  rw [subY, subZ]
  congr 1
  rw [subX, List.drop_drop,
    show Nat.fib (2 * k) - Nat.fib (2 * i + 4) - 1 + (Nat.fib (2 * i + 2) - 1) =
      Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2 by omega]

/-- Strengthened Lemma 8: `sigSuf (i - 1) ++ [a, b]` is a prefix of `φ^i(a)` for every `i ≥ 1`. -/
theorem sigSuf_append_ab_prefix_phiPowA {α : Type*} [DecidableEq α] (a b : α) :
    ∀ i, 1 ≤ i → sigSuf a b (i - 1) ++ [a, b] <+: phiPowA a b i
  | 0, hi => by omega
  | 1, _ => by
    simp only [Nat.sub_self, sigSuf_eq_flatten, phiPowADesc_zero, List.flatten_singleton,
      phiPowA_succ, phiPowA_zero, lyndonMorphism_cons, lyndonMorphism_nil, ↓reduceIte,
      List.append_nil]
    exact List.prefix_refl _
  | i + 2, _ => by
    have ih := sigSuf_append_ab_prefix_phiPowA a b (i + 1) (by omega)
    rw [show i + 1 - 1 = i by omega] at ih
    obtain ⟨x, hx⟩ := ih
    have hstep : phiPowA a b (i + 2) =
        phiPowA a b (i + 1) ++ phiPowA a b (i + 1) ++ (lyndonMorphism a b)^[i + 1] [b] := by
      rw [phiPowA_succ_inner, show ([a, a, b] : List α) = ([a] ++ [a]) ++ [b] by rfl,
        lyndonMorphism_iterate_append, lyndonMorphism_iterate_append, ← phiPowA_eq_iterate]
    rw [show i + 2 - 1 = i + 1 by omega, sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons,
      ← sigSuf_eq_flatten, hstep, ← hx]
    exact ⟨x ++ (lyndonMorphism a b)^[i + 1] [b], by simp [List.append_assoc]⟩

/-- **Corollary 1 (`coro:right-ref`, `main.tex:509`)**: For `k ≥ 3`, `1 ≤ i ≤ k - 2`, and `a < b`,
the previous suffix of `Z_i` in `T_{2k}` is `Z_{i-1}` (with LCP `f_{2i+1} + 1 = |Z_{i-1}| - 1`). -/
theorem isPrevSuffix_subZ {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 2) :
    IsPrevSuffix (editedFibSub a b (2 * k))
      (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2)
      (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) := by
  let T := editedFibSub a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have h2i1 : 2 ≤ Nat.fib (2 * i + 1) := fibWord_two_le_length (by omega)
  have h2i3 : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hmono13 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add''' (k := 2 * k) (by omega)
  have h2k2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hZi : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      b :: sigSuf a b i ++ [a, a] := subZ_eq_cons_sigSuf hab hk hik
  have hZi1 : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) =
      b :: sigSuf a b (i - 1) ++ [a, a] := by
    have h := subZ_eq_cons_sigSuf hab hk (i := i - 1) (by omega)
    simpa [subZ, show 2 * (i - 1) + 3 = 2 * i + 1 by omega] using h
  have hsa := isSuffixArray_suffixArray T
  have ⟨_, _, hSA_r⟩ := suffixArray_editedFibSub hab (k := k) (by omega)
  have hSA_i1 : (suffixArray T)[i + 1]'(by
      rw [hsa.length_eq, hlenT]; have := fib_two_mul_ge_add_one k (by omega); omega) =
      Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 1 := by
    have h := hSA_r (i + 1) (by omega) (by omega)
    simpa [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using h
  have hSA_i2 : (suffixArray T)[i + 2]'(by
      rw [hsa.length_eq, hlenT]; have := fib_two_mul_ge_add_one k (by omega); omega) =
      Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1 := by
    have h := hSA_r (i + 2) (by omega) (by omega)
    simpa [show 2 * (i + 2) - 1 = 2 * i + 3 by omega] using h
  have hlt_tail : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 1) <
      T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1) := by
    rw [← hSA_i1, ← hSA_i2]
    exact hsa.drop_lt_drop (by omega) (by
      rw [hsa.length_eq, hlenT]; have := fib_two_mul_ge_add_one k (by omega); omega)
  have hdrop_i : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      b :: T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1) := by
    have h1 := @List.drop_drop _ 1 (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) T
    rw [show Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2 + 1 =
      Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1 by omega] at h1
    rw [← h1, hZi]; rfl
  have hdrop_i1 : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) =
      b :: T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 1) := by
    have h1 := @List.drop_drop _ 1 (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) T
    rw [show Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2 + 1 =
      Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 1 by omega] at h1
    rw [← h1, hZi1]; rfl
  refine ⟨by rw [hlenT]; omega, by rw [hdrop_i, hdrop_i1]; exact List.Lex.cons hlt_tail, ?_⟩
  intro m hm hmlt
  by_contra hgt; push Not at hgt
  rw [hdrop_i] at hmlt
  rw [hdrop_i1] at hgt
  have hm_b : T[m]'hm = b := by
    rw [List.drop_eq_getElem_cons hm] at hmlt hgt
    rcases (isBinary_editedFibSub a b (2 * k)).mem _ (List.getElem_mem hm) with ha | hb
    · rw [ha] at hgt; exact absurd hgt (not_lt_of_gt (List.Lex.rel hab))
    · exact hb
  have hm1_lt : m + 1 < T.length := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hlast | hlt
    · exfalso
      change m.succ = T.length at hlast
      obtain ⟨u, hu⟩ := editedFibSub_ends_with_baaa a b hk
      change u ++ [b, a, a, a] = T at hu
      have hulen : u.length = T.length - 4 := by
        have := congrArg List.length hu; simp at this; omega
      have hdrop1 : T.drop (T.length - 1) = [a] := by
        have hdrop4 : T.drop (T.length - 4) = [b, a, a, a] := by
          rw [← hulen, ← hu, List.drop_left]
        rw [show T.length - 1 = (T.length - 4) + 3 by rw [hlenT]; omega, ← List.drop_drop, hdrop4]
        rfl
      have hget := List.drop_eq_getElem_cons (l := T) (i := m) hm
      have hdrop_m : T.drop m = [a] := by rw [show m = T.length - 1 by omega]; exact hdrop1
      rw [hdrop_m] at hget
      exact ne_of_lt hab ((List.cons.inj hget).1.trans hm_b)
    · exact hlt
  rw [List.drop_eq_getElem_cons hm, hm_b] at hmlt hgt
  have hlt1 : T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 1) < T.drop (m + 1) := by
    cases hgt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
  have hlt2 : T.drop (m + 1) < T.drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 1) := by
    cases hmlt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
  obtain ⟨r, hr, hsr⟩ := hsa.exists_getElem_eq hm1_lt
  have h1 : i + 1 < r := (hsa.lt_iff_drop_lt (by
    rw [hsa.length_eq, hlenT]; have := fib_two_mul_ge_add_one k (by omega); omega) hr).mpr
    (by rw [hSA_i1, hsr]; exact hlt1)
  have h2 : r < i + 2 := (hsa.lt_iff_drop_lt hr (by
    rw [hsa.length_eq, hlenT]; have := fib_two_mul_ge_add_one k (by omega); omega)).mpr
    (by rw [hsr, hSA_i2]; exact hlt2)
  omega

theorem lexStep_subZ {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k i : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k - 2) :
    lexStep (editedFibSub a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      Nat.fib (2 * i + 1) + 1 := by
  have hlenT : (editedFibSub a b (2 * k)).length = Nat.fib (2 * k) :=
    length_editedFibSub a b (by omega)
  have h2i1 : 2 ≤ Nat.fib (2 * i + 1) := fibWord_two_le_length (by omega)
  have h2i3 : 2 ≤ Nat.fib (2 * i + 3) := fibWord_two_le_length (by omega)
  have hmono : Nat.fib (2 * i + 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hmono13 : Nat.fib (2 * i + 1) ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega)
  have hfib_k := fib_sub_two_add''' (k := 2 * k) (by omega)
  have h2k2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hprev := isPrevSuffix_subZ hab hk hi1 hik
  have hlcp : lexLcp (editedFibSub a b (2 * k)) (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      Nat.fib (2 * i + 1) + 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by rw [hlenT]; omega) hprev]
    have hZi := subZ_eq_cons_sigSuf hab hk hik
    have hZi1 : (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - Nat.fib (2 * i + 1) - 2) =
        b :: sigSuf a b (i - 1) ++ [a, a] := by
      have h := subZ_eq_cons_sigSuf hab hk (i := i - 1) (by omega)
      simpa [subZ, show 2 * (i - 1) + 3 = 2 * i + 1 by omega] using h
    rw [show (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k) - Nat.fib (2 * i + 3) - 2) =
      b :: sigSuf a b i ++ [a, a] from hZi, hZi1]
    have hpref : sigSuf a b (i - 1) ++ [a, b] <+: sigSuf a b i := by
      have h1 := sigSuf_append_ab_prefix_phiPowA a b i hi1
      have h2 : phiPowA a b i <+: sigSuf a b i := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [sigSuf_eq_flatten, phiPowADesc_succ, List.flatten_cons]
        exact List.prefix_append _ _
      exact h1.trans h2
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.cons_append, List.cons_append, List.lcpLen_cons_cons_self,
      List.append_assoc, List.append_assoc, lcpLen_append_left_eq'',
      length_sigSuf (ne_of_lt hab), show 2 * (i - 1) + 3 = 2 * i + 1 by omega]
    simp only [List.cons_append, List.nil_append, List.lcpLen_cons_cons_self, List.lcpLen_cons_cons,
      ne_of_gt hab, ↓reduceIte]
    omega
  rw [lexStep_eq_max, hlcp, max_eq_right (by omega)]

/-! ## Köppl–I (2015) Top-Two Suffixes of `F_{2k}` and Lemma 11 (`maxsuf`) -/

private theorem fibMorphism_two_append {α : Type*} [DecidableEq α] (a b : α) (u v : List α) :
    (fibMorphism a b)^[2] (u ++ v) = (fibMorphism a b)^[2] u ++ (fibMorphism a b)^[2] v := by
  simp [Function.iterate_succ_apply', fibMorphism_append]

private theorem fibMorphism_two_cons' {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (c : α) (hc : c = a ∨ c = b) (w : List α) :
    (fibMorphism a b)^[2] (c :: w) =
      (if c = a then [a, b, a] else [a, b]) ++ (fibMorphism a b)^[2] w := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rcases hc with rfl | rfl <;> simp [fibMorphism_cons, hab.symm]

/-- On binary words where every `b` is followed by `a`, `σ²` is strictly order-preserving
(`a < b`). -/
private theorem fibMorphism_two_lt_of_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ {u v : List α}, IsBinary a b u → IsBinary a b v →
      (∀ p (hp : p < v.length), v[p] = b → ∃ hp1 : p + 1 < v.length, v[p + 1] = a) →
      u < v → (fibMorphism a b)^[2] u < (fibMorphism a b)^[2] v
  | [], [], _, _, _, hlt => absurd hlt (lt_irrefl _)
  | [], c :: ys, _, hv, _, _ => by
    rw [show (fibMorphism a b)^[2] ([] : List α) = [] by simp,
      fibMorphism_two_cons' (ne_of_lt hab) c (hv.mem c (List.mem_cons_self ..))]
    split_ifs <;> exact List.Lex.nil
  | _ :: _, [], _, _, _, hlt => by cases hlt
  | c₁ :: xs, c₂ :: ys, hu, hv, hv_ba, hlt => by
    have hc₁ := hu.mem c₁ (List.mem_cons_self ..)
    have hc₂ := hv.mem c₂ (List.mem_cons_self ..)
    rw [fibMorphism_two_cons' (ne_of_lt hab) c₁ hc₁ xs,
      fibMorphism_two_cons' (ne_of_lt hab) c₂ hc₂ ys]
    cases hlt with
    | rel h12 =>
      have h1 : c₁ = a := by
        rcases hc₁ with h | h
        · exact h
        · rcases hc₂ with h2 | h2
          · rw [h, h2] at h12; exact absurd (lt_trans hab h12) (lt_irrefl _)
          · rw [h, h2] at h12; exact absurd h12 (lt_irrefl _)
      have h2 : c₂ = b := by
        rcases hc₂ with h2 | h2
        · rw [h1, h2] at h12; exact absurd h12 (lt_irrefl _)
        · exact h2
      obtain ⟨hy_pos, hya⟩ := hv_ba 0 (by simp) (by simpa using h2)
      obtain ⟨y0, ys', hy_eq⟩ := List.exists_cons_of_ne_nil (l := ys) (by
        intro h0; subst h0; simp at hy_pos)
      have hy0 : y0 = a := by simpa [hy_eq] using hya
      rw [hy0] at hy_eq
      simp only [h1, h2, ↓reduceIte, ne_of_gt hab, hy_eq,
        fibMorphism_two_cons' (ne_of_lt hab) a (Or.inl rfl) ys', List.cons_append, List.nil_append]
      cases xs with
      | nil =>
        rw [show (fibMorphism a b)^[2] ([] : List α) = [] by simp]
        exact List.Lex.cons (List.Lex.cons (List.Lex.cons List.Lex.nil))
      | cons x0 xs' =>
        have hx0 := hu.mem x0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [fibMorphism_two_cons' (ne_of_lt hab) x0 hx0 xs']
        split_ifs <;>
          exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel hab)))
    | cons htail =>
      rw [append_lt_append_left_iff'']
      exact fibMorphism_two_lt_of_lt hab
        ⟨fun c hc ↦ hu.mem c (List.mem_cons_of_mem _ hc)⟩
        ⟨fun c hc ↦ hv.mem c (List.mem_cons_of_mem _ hc)⟩
        (fun p hp hpb ↦ by
          obtain ⟨hp1, hpa⟩ := hv_ba (p + 1) (by simp; omega) (by simpa using hpb)
          exact ⟨by simp at hp1; omega, by simpa using hpa⟩) htail

private theorem drop_fibMorphism_two {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ (w : List α), IsBinary a b w → ∀ (i : ℕ), i < ((fibMorphism a b)^[2] w).length →
      (∃ j < w.length, ((fibMorphism a b)^[2] w).drop i = (fibMorphism a b)^[2] (w.drop j)) ∨
      (∃ j, ∃ hj : j < w.length, w[j]'hj = a ∧
        (((fibMorphism a b)^[2] w).drop i = [b, a] ++ (fibMorphism a b)^[2] (w.drop (j + 1)) ∨
         ((fibMorphism a b)^[2] w).drop i = [a] ++ (fibMorphism a b)^[2] (w.drop (j + 1)))) ∨
      (∃ j, ∃ hj : j < w.length, w[j]'hj = b ∧
        ((fibMorphism a b)^[2] w).drop i = [b] ++ (fibMorphism a b)^[2] (w.drop (j + 1)) ∧
        i = ((fibMorphism a b)^[2] (w.take j)).length + 1)
  | [], _, i, hi => by simp at hi
  | c :: ws, hw, i, hi => by
    have hc := hw.mem c (List.mem_cons_self ..)
    have hws : IsBinary a b ws := ⟨fun x hx ↦ hw.mem x (List.mem_cons_of_mem c hx)⟩
    rcases hc with hca | hcb
    · rw [hca] at hi ⊢
      have hcons := fibMorphism_two_cons' hab a (Or.inl rfl) ws
      simp only [↓reduceIte, List.cons_append, List.nil_append] at hcons
      rw [hcons] at hi ⊢
      match i with
      | 0 => exact Or.inl ⟨0, by simp, by simp [hcons]⟩
      | 1 => exact Or.inr (Or.inl ⟨0, by simp, rfl, Or.inl (by simp)⟩)
      | 2 => exact Or.inr (Or.inl ⟨0, by simp, rfl, Or.inr (by simp)⟩)
      | i' + 3 =>
        have hi' : i' < ((fibMorphism a b)^[2] ws).length := by
          simp only [List.length_cons] at hi; omega
        rcases drop_fibMorphism_two hab ws hws i' hi' with ⟨j, hj, heq⟩ | ⟨j, hj, hja, heq⟩ |
            ⟨j, hj, hjb, heq, hieq⟩
        · exact Or.inl ⟨j + 1, by simp; omega, by simpa using heq⟩
        · exact Or.inr (Or.inl ⟨j + 1, by simp; omega, by simpa using hja, by simpa using heq⟩)
        · refine Or.inr (Or.inr ⟨j + 1, by simp; omega, by simpa using hjb, by simpa using heq, ?_⟩)
          have htk := fibMorphism_two_cons' hab a (Or.inl rfl) (ws.take j)
          simp only [↓reduceIte, List.cons_append, List.nil_append] at htk
          rw [List.take_succ_cons, htk]
          simp only [List.length_cons]
          omega
    · rw [hcb] at hi ⊢
      have hcons := fibMorphism_two_cons' hab b (Or.inr rfl) ws
      simp only [hab.symm, ↓reduceIte, List.cons_append, List.nil_append] at hcons
      rw [hcons] at hi ⊢
      match i with
      | 0 => exact Or.inl ⟨0, by simp, by simp [hcons]⟩
      | 1 => exact Or.inr (Or.inr ⟨0, by simp, rfl, by simp, by simp⟩)
      | i' + 2 =>
        have hi' : i' < ((fibMorphism a b)^[2] ws).length := by
          simp only [List.length_cons] at hi; omega
        rcases drop_fibMorphism_two hab ws hws i' hi' with ⟨j, hj, heq⟩ | ⟨j, hj, hja, heq⟩ |
            ⟨j, hj, hjb, heq, hieq⟩
        · exact Or.inl ⟨j + 1, by simp; omega, by simpa using heq⟩
        · exact Or.inr (Or.inl ⟨j + 1, by simp; omega, by simpa using hja, by simpa using heq⟩)
        · refine Or.inr (Or.inr ⟨j + 1, by simp; omega, by simpa using hjb, by simpa using heq, ?_⟩)
          have htk := fibMorphism_two_cons' hab b (Or.inr rfl) (ws.take j)
          simp only [hab.symm, ↓reduceIte, List.cons_append, List.nil_append] at htk
          rw [List.take_succ_cons, htk]
          simp only [List.length_cons]
          omega

/-- **Köppl–I (2015)** top-two suffix characterization of `F_{2k}` (`k ≥ 3`, `a < b`):
the lexicographically largest suffix of `F_{2k}` starts at 0-based `f_{2k-1} - 1` and the
second largest starts at 0-based `f_{2k-3} - 1`. -/
theorem fibWord_even_top_two_suffixes {α : Type*} [LinearOrder α] {a b : α} (hab : a < b) :
    ∀ k, 3 ≤ k →
      (fibWord a b (2 * k)).drop (Nat.fib (2 * k - 3) - 1) <
        (fibWord a b (2 * k)).drop (Nat.fib (2 * k - 1) - 1) ∧
      (∀ i < (fibWord a b (2 * k)).length,
        i ≠ Nat.fib (2 * k - 1) - 1 → i ≠ Nat.fib (2 * k - 3) - 1 →
        (fibWord a b (2 * k)).drop i < (fibWord a b (2 * k)).drop (Nat.fib (2 * k - 3) - 1))
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by
    have hF6 : fibWord a b 6 = [a, b, a, a, b, a, b, a] := by
      rw [fibWord_add_three a b 3, fibWord_add_three a b 2, fibWord_add_three a b 1,
        fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
    have hf3 : Nat.fib (2 * 3 - 3) - 1 = 1 := by decide
    have hf5 : Nat.fib (2 * 3 - 1) - 1 = 4 := by decide
    rw [show 2 * 3 = 6 by decide, hF6, hf3, hf5]
    refine ⟨List.Lex.cons (List.Lex.cons (List.Lex.rel hab)), fun i hi hne4 hne1 ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [List.drop_zero, List.drop_succ_cons]
    · exact List.Lex.rel hab
    · exact absurd rfl hne1
    · exact List.Lex.rel hab
    · exact List.Lex.rel hab
    · exact absurd rfl hne4
    · exact List.Lex.rel hab
    · exact List.Lex.cons (List.Lex.cons List.Lex.nil)
    · exact List.Lex.rel hab
  | k + 4, _ => by
    have ⟨ih_lt, ih_all⟩ := fibWord_even_top_two_suffixes hab (k + 3) (by omega)
    let w := fibWord a b (2 * (k + 3))
    let F := fibWord a b (2 * (k + 4))
    have hF_σ : F = (fibMorphism a b)^[2] w := by
      have h := fibMorphism_iterate_fibWord (ne_of_lt hab) 2 (k := 2 * (k + 3)) (by omega)
      simpa [F, w, show 2 * (k + 3) + 2 = 2 * (k + 4) by omega] using h.symm
    have hw_ba : ∀ p (hp : p < w.length), w[p] = b → ∃ hp1 : p + 1 < w.length, w[p + 1] = a := by
      intro p hp hpb
      have hp1 : p + 1 < w.length := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with hlast | hlt
        · exfalso
          obtain ⟨u, hu⟩ := fibWord_even_ends_with_baba a b (k + 3) (by omega)
          change u ++ [b, a, b, a] = w at hu
          have hw4 : 4 ≤ w.length := by
            have := congrArg List.length hu; simp at this; omega
          have hulen : u.length = w.length - 4 := by
            have := congrArg List.length hu; simp at this; omega
          have hdrop1 : w.drop (w.length - 1) = [a] := by
            have h4 : w.drop (w.length - 4) = [b, a, b, a] := by rw [← hulen, ← hu, List.drop_left]
            rw [show w.length - 1 = (w.length - 4) + 3 by omega, ← List.drop_drop, h4]; rfl
          have hget := List.drop_eq_getElem_cons (l := w) (i := p) hp
          have hdp : w.drop p = [a] := by rw [show p = w.length - 1 by omega]; exact hdrop1
          rw [hdp] at hget
          exact ne_of_lt hab ((List.cons.inj hget).1.trans hpb)
        · exact hlt
      refine ⟨hp1, ?_⟩
      rcases (isBinary_fibWord a b (2 * (k + 3))).mem _ (List.getElem_mem hp1) with ha | hb
      · exact ha
      · exfalso
        apply fibWord_no_bb (ne_of_lt hab) (2 * (k + 3))
        refine ⟨w.take p, w.drop (p + 2), ?_⟩
        have hd : w.drop p = b :: b :: w.drop (p + 2) := by
          rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hp1, hpb, hb]
        calc w.take p ++ [b, b] ++ w.drop (p + 2)
            = w.take p ++ (b :: b :: w.drop (p + 2)) := by simp
          _ = w.take p ++ w.drop p := by rw [← hd]
          _ = w := List.take_append_drop p w
    have hpos_lift : ∀ r (hr : 3 ≤ r) (hrl : r < 2 * (k + 3)), ¬Even r →
        ((fibMorphism a b)^[2] (w.take (Nat.fib r - 1))).length + 1 = Nat.fib (r + 2) - 1 ∧
        w[Nat.fib r - 1]'(by
          rw [length_fibWord]; have := Nat.fib_mono (le_of_lt hrl)
          have := fibWord_two_le_length hr; omega) = b ∧
        F.drop (Nat.fib (r + 2) - 1) = [b] ++ (fibMorphism a b)^[2] (w.drop (Nat.fib r)) := by
      intro r hr hrl hrodd
      have h2r : 2 ≤ Nat.fib r := fibWord_two_le_length hr
      have h2r2 : 2 ≤ Nat.fib (r + 2) := fibWord_two_le_length (by omega)
      obtain ⟨t, ht⟩ :=
        fibWord_prefix_le a b (j := r) (k := 2 * (k + 3)) (by omega) (le_of_lt hrl)
      change fibWord a b r ++ t = w at ht
      have ⟨_, hFr_end, _⟩ := fibWord_fibG_split a b r hr
      have hFr_b : fibWord a b r = dropLast1 (fibWord a b r) ++ [b] := by
        have hd1 : (fibWord a b r).drop (Nat.fib r - 1) = [b] := by
          rw [show Nat.fib r - 1 = (Nat.fib r - 2) + 1 by omega, ← List.drop_drop, hFr_end]
          simp [hrodd]
        rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
      have hw_take : w.take (Nat.fib r - 1) = dropLast1 (fibWord a b r) := by
        rw [← ht, List.take_append_of_le_length (by rw [length_fibWord]; omega),
          dropLast1_eq_take, length_fibWord]
      have hw_len_σ : ((fibMorphism a b)^[2] (dropLast1 (fibWord a b r))).length =
          Nat.fib (r + 2) - 2 := by
        have h1 := fibMorphism_iterate_fibWord (ne_of_lt hab) 2 (k := r) (by omega)
        have h2 : (fibMorphism a b)^[2] (fibWord a b r) =
            (fibMorphism a b)^[2] (dropLast1 (fibWord a b r)) ++ [a, b] := by
          conv_lhs => rw [hFr_b]
          rw [fibMorphism_two_append, fibMorphism_two_cons' (ne_of_lt hab) b (Or.inr rfl) []]
          simp [(ne_of_lt hab).symm]
        rw [h1] at h2
        have hl := congrArg List.length h2
        simp only [length_fibWord, List.length_append, List.length_cons, List.length_nil] at hl
        omega
      have hwb : w[Nat.fib r - 1]'(by
          rw [length_fibWord]; have := Nat.fib_mono (le_of_lt hrl); omega) = b := by
        have hsplit : w = dropLast1 (fibWord a b r) ++ (b :: t) := by
          rw [← ht]; conv_lhs => rw [hFr_b]
          rw [List.append_assoc]; rfl
        have hd : w.drop (Nat.fib r - 1) = b :: t := by
          rw [hsplit, show Nat.fib r - 1 = (dropLast1 (fibWord a b r)).length by simp,
            List.drop_left]
        have hg := List.drop_eq_getElem_cons (l := w) (i := Nat.fib r - 1) (by
          rw [length_fibWord]; have := Nat.fib_mono (le_of_lt hrl); omega)
        rw [hd] at hg; exact (List.cons.inj hg).1.symm
      have hdrop_eq : F.drop (Nat.fib (r + 2) - 1) =
          [b] ++ (fibMorphism a b)^[2] (w.drop (Nat.fib r)) := by
        have hw_sp : w = dropLast1 (fibWord a b r) ++ [b] ++ w.drop (Nat.fib r) := by
          have ht_eq : w.drop (Nat.fib r) = t := by
            rw [← ht, ← length_fibWord a b r, List.drop_left]
          rw [ht_eq, ← ht]; conv_lhs => rw [hFr_b]
        conv_lhs =>
          rw [hF_σ, hw_sp, fibMorphism_two_append, fibMorphism_two_append,
            fibMorphism_two_cons' (ne_of_lt hab) b (Or.inr rfl) [],
            show (fibMorphism a b)^[2] ([] : List α) = [] by simp]
        simp only [(ne_of_lt hab).symm, ↓reduceIte, List.append_nil, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [show Nat.fib (r + 2) - 1 =
            ((fibMorphism a b)^[2] (dropLast1 (fibWord a b r))).length + 1 by omega,
          ← List.drop_drop, List.drop_left]; rfl
      exact ⟨by rw [hw_take, hw_len_σ]; omega, hwb, hdrop_eq⟩
    have hlift1 := hpos_lift (2 * (k + 3) - 1) (by omega) (by omega) (by intro ⟨t, ht⟩; omega)
    have hlift2 := hpos_lift (2 * (k + 3) - 3) (by omega) (by omega) (by intro ⟨t, ht⟩; omega)
    rw [show 2 * (k + 3) - 1 + 2 = 2 * (k + 4) - 1 by omega] at hlift1
    rw [show 2 * (k + 3) - 3 + 2 = 2 * (k + 4) - 3 by omega] at hlift2
    have hlt_w_tails : w.drop (Nat.fib (2 * (k + 3) - 3)) < w.drop (Nat.fib (2 * (k + 3) - 1)) := by
      have h1 := List.drop_eq_getElem_cons (l := w) (i := Nat.fib (2 * (k + 3) - 3) - 1)
        (by rw [length_fibWord]
            have := Nat.fib_mono (show 2 * (k + 3) - 3 ≤ 2 * (k + 3) by omega)
            have := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega); omega)
      have h2 := List.drop_eq_getElem_cons (l := w) (i := Nat.fib (2 * (k + 3) - 1) - 1)
        (by rw [length_fibWord]
            have := Nat.fib_mono (show 2 * (k + 3) - 1 ≤ 2 * (k + 3) by omega)
            have := fibWord_two_le_length (k := 2 * (k + 3) - 1) (by omega); omega)
      rw [hlift2.2.1, show Nat.fib (2 * (k + 3) - 3) - 1 + 1 = Nat.fib (2 * (k + 3) - 3) by
        have := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega); omega] at h1
      rw [hlift1.2.1, show Nat.fib (2 * (k + 3) - 1) - 1 + 1 = Nat.fib (2 * (k + 3) - 1) by
        have := fibWord_two_le_length (k := 2 * (k + 3) - 1) (by omega); omega] at h2
      change w.drop _ < w.drop _ at ih_lt
      rw [h1, h2] at ih_lt
      cases ih_lt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
    have hbin_drop : ∀ p, IsBinary a b (w.drop p) := fun p ↦
      ⟨fun c hc ↦ (isBinary_fibWord a b (2 * (k + 3))).mem c (List.mem_of_mem_drop hc)⟩
    have hba_drop : ∀ q p (hp : p < (w.drop q).length), (w.drop q)[p] = b →
        ∃ hp1 : p + 1 < (w.drop q).length, (w.drop q)[p + 1] = a := by
      intro q p hp hpb
      have hp' : q + p < w.length := by simp at hp; omega
      obtain ⟨hp1, hpa⟩ := hw_ba (q + p) hp' (by simpa [List.getElem_drop] using hpb)
      exact ⟨by simp; omega, by simpa [List.getElem_drop, Nat.add_assoc] using hpa⟩
    refine ⟨?_, fun i hi hne1 hne2 ↦ ?_⟩
    · change F.drop _ < F.drop _
      rw [hlift2.2.2, hlift1.2.2, append_lt_append_left_iff'']
      exact fibMorphism_two_lt_of_lt hab (hbin_drop _) (hbin_drop _) (hba_drop _) hlt_w_tails
    · have hF_baba : [b, a, b, a] <+: F.drop (Nat.fib (2 * (k + 4) - 3) - 1) := by
        rw [hlift2.2.2]
        have hpos : Nat.fib (2 * (k + 3) - 3) < w.length := by
          have := hw_ba (Nat.fib (2 * (k + 3) - 3) - 1) (by
            rw [length_fibWord]
            have := Nat.fib_mono (show 2 * (k + 3) - 3 ≤ 2 * (k + 3) by omega)
            have := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega); omega) hlift2.2.1
          have h2 := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega)
          rcases this with ⟨hp1, _⟩; omega
        have hwa : w[Nat.fib (2 * (k + 3) - 3)]'hpos = a := by
          have := hw_ba (Nat.fib (2 * (k + 3) - 3) - 1) (by
            rw [length_fibWord]
            have := Nat.fib_mono (show 2 * (k + 3) - 3 ≤ 2 * (k + 3) by omega)
            have := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega); omega) hlift2.2.1
          have h2 := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega)
          rcases this with ⟨_, hpa⟩
          simpa [show Nat.fib (2 * (k + 3) - 3) - 1 + 1 = Nat.fib (2 * (k + 3) - 3) by omega]
            using hpa
        rw [List.drop_eq_getElem_cons hpos, hwa,
          fibMorphism_two_cons' (ne_of_lt hab) a (Or.inl rfl)]
        simp only [↓reduceIte]
        exact ⟨_, rfl⟩
      obtain ⟨rest_baba, hrest_baba⟩ := hF_baba
      change F.drop i < F.drop (Nat.fib (2 * (k + 4) - 3) - 1)
      have hi' : i < ((fibMorphism a b)^[2] w).length := by rw [← hF_σ]; exact hi
      rcases drop_fibMorphism_two (ne_of_lt hab) w (isBinary_fibWord a b _) i hi' with
          ⟨j, hj, heq⟩ | ⟨j, hj, _, heq⟩ | ⟨j, hj, hjb, heq, hieq⟩
      · rw [hF_σ, heq, ← hF_σ, ← hrest_baba]
        rw [List.drop_eq_getElem_cons hj, fibMorphism_two_cons' (ne_of_lt hab) _
          ((isBinary_fibWord a b _).mem _ (List.getElem_mem hj))]
        split_ifs <;> exact List.Lex.rel hab
      · rw [hF_σ]
        rcases heq with hba_eq | ha_eq
        · rw [hba_eq, ← hF_σ, ← hrest_baba]
          cases hwd : w.drop (j + 1) with
          | nil =>
            rw [show (fibMorphism a b)^[2] ([] : List α) = [] by simp]
            exact List.Lex.cons (List.Lex.cons List.Lex.nil)
          | cons c cs =>
            have hc := (isBinary_fibWord a b _).mem c (List.mem_of_mem_drop (by rw [hwd]; simp))
            rw [fibMorphism_two_cons' (ne_of_lt hab) c hc cs]
            split_ifs <;> exact List.Lex.cons (List.Lex.cons (List.Lex.rel hab))
        · rw [ha_eq, ← hF_σ, ← hrest_baba]; exact List.Lex.rel hab
      · have hj_ne1 : j ≠ Nat.fib (2 * (k + 3) - 1) - 1 := by
          intro hjeq; subst hjeq; exact hne1 (hieq.trans hlift1.1)
        have hj_ne2 : j ≠ Nat.fib (2 * (k + 3) - 3) - 1 := by
          intro hjeq; subst hjeq; exact hne2 (hieq.trans hlift2.1)
        have hj_lt : w.drop j < w.drop (Nat.fib (2 * (k + 3) - 3) - 1) :=
          ih_all j hj hj_ne1 hj_ne2
        have hj_tail_lt : w.drop (j + 1) < w.drop (Nat.fib (2 * (k + 3) - 3)) := by
          have h1 := List.drop_eq_getElem_cons (l := w) (i := j) hj
          have h2 := List.drop_eq_getElem_cons (l := w) (i := Nat.fib (2 * (k + 3) - 3) - 1)
            (by rw [length_fibWord]
                have := Nat.fib_mono (show 2 * (k + 3) - 3 ≤ 2 * (k + 3) by omega)
                have := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega); omega)
          rw [hjb] at h1
          rw [hlift2.2.1, show Nat.fib (2 * (k + 3) - 3) - 1 + 1 = Nat.fib (2 * (k + 3) - 3) by
            have := fibWord_two_le_length (k := 2 * (k + 3) - 3) (by omega); omega] at h2
          rw [h1, h2] at hj_lt
          cases hj_lt with | rel h => exact absurd h (lt_irrefl _) | cons h => exact h
        rw [hF_σ, heq, ← hF_σ, hlift2.2.2, append_lt_append_left_iff'']
        exact fibMorphism_two_lt_of_lt hab (hbin_drop _) (hbin_drop _) (hba_drop _) hj_tail_lt

/-- **Lemma 11 (`lem:maxsuf`, `main.tex:518`)**: For `k ≥ 3` and `a < b`, the lexicographically
largest suffix of `T_{2k}` is `T_{2k}.drop (f_{2k-3} - 1)` (1-based `T_{2k}[f_{2k-3}..]`). -/
theorem maxsuf_editedFibSub {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ i < (editedFibSub a b (2 * k)).length,
      (editedFibSub a b (2 * k)).drop i ≤
        (editedFibSub a b (2 * k)).drop (Nat.fib (2 * k - 3) - 1) := by
  let F := fibWord a b (2 * k)
  let T := editedFibSub a b (2 * k)
  have hlenF : F.length = Nat.fib (2 * k) := length_fibWord a b (2 * k)
  have hlenT : T.length = Nat.fib (2 * k) := length_editedFibSub a b (by omega)
  have h3 : 3 ≤ Nat.fib (2 * k) := by have := fib_two_mul_ge_add_one k (by omega); omega
  have h2_3 : 2 ≤ Nat.fib (2 * k - 3) := fibWord_two_le_length (by omega)
  have h2_1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have hmono1 : Nat.fib (2 * k - 1) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
  have hmono3 : Nat.fib (2 * k - 3) ≤ Nat.fib (2 * k - 1) := Nat.fib_mono (by omega)
  have hT_le_F : ∀ p < Nat.fib (2 * k), T.drop p ≤ F.drop p := by
    intro p hp
    have hF_eq : F = dropLast2 F ++ [b, a] := by
      have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega)
      have hev : Even (2 * k) := ⟨k, by omega⟩
      rw [dropLast2_eq_take, hlenF,
        ← show F.drop (Nat.fib (2 * k) - 2) = [b, a] by simpa [hev] using h2,
        List.take_append_drop]
    rcases lt_or_ge p (Nat.fib (2 * k) - 2) with hplt | hpge
    · rw [show T = dropLast2 F ++ [a, a] from editedFibSub_eq a b (2 * k),
        List.drop_append_of_le_length (by simp; omega)]
      conv_rhs => rw [hF_eq, List.drop_append_of_le_length (by simp; omega)]
      exact le_of_lt ((append_lt_append_left_iff'' _ [a, a] [b, a]).mpr (List.Lex.rel hab))
    · rcases eq_or_lt_of_le hpge with rfl | hpgt
      · rw [show T = dropLast2 F ++ [a, a] from editedFibSub_eq a b (2 * k),
          List.drop_append, List.drop_eq_nil_of_le (by rw [length_dropLast2, hlenF]),
          List.nil_append, length_dropLast2, hlenF, Nat.sub_self, List.drop_zero]
        conv_rhs =>
          rw [hF_eq, List.drop_append, List.drop_eq_nil_of_le (by rw [length_dropLast2, hlenF]),
            List.nil_append, length_dropLast2, hlenF, Nat.sub_self, List.drop_zero]
        exact le_of_lt (List.Lex.rel hab)
      · have hp1 : p = Nat.fib (2 * k) - 1 := by omega
        subst hp1
        have hT1 : T.drop (Nat.fib (2 * k) - 1) = [a] := by
          rw [show T = dropLast2 F ++ [a, a] from editedFibSub_eq a b (2 * k),
            List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
            length_dropLast2, hlenF,
            show Nat.fib (2 * k) - 1 - (Nat.fib (2 * k) - 2) = 1 by omega]; rfl
        have hF1 : F.drop (Nat.fib (2 * k) - 1) = [a] := by
          conv_lhs => rw [hF_eq]
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
            length_dropLast2, hlenF,
            show Nat.fib (2 * k) - 1 - (Nat.fib (2 * k) - 2) = 1 by omega]; rfl
        rw [hT1, hF1]
  rcases eq_or_lt_of_le hk with rfl | hk4
  · have hT6 : T = [a, b, a, a, b, a, a, a] := by
      have hF6 : fibWord a b 6 = [a, b, a, a, b, a, b, a] := by
        rw [fibWord_add_three a b 3, fibWord_add_three a b 2, fibWord_add_three a b 1,
          fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
      simp [T, editedFibSub_eq, dropLast2_eq_take, hF6]
    have hf3 : Nat.fib (2 * 3 - 3) - 1 = 1 := by decide
    intro i hi
    change i < T.length at hi
    change T.drop i ≤ T.drop (Nat.fib (2 * 3 - 3) - 1)
    rw [hT6] at hi ⊢
    rw [hf3]
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [List.drop_zero, List.drop_succ_cons]
    · exact le_of_lt (List.Lex.rel hab)
    · exact le_rfl
    · exact le_of_lt (List.Lex.rel hab)
    · exact le_of_lt (List.Lex.rel hab)
    · exact le_of_lt (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel hab))))
    · exact le_of_lt (List.Lex.rel hab)
    · exact le_of_lt (List.Lex.rel hab)
    · exact le_of_lt (List.Lex.rel hab)
  have hfib_k := fib_sub_two_add''' (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add''' (k := 2 * k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add''' (k := 2 * k - 2) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega, show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  rw [show 2 * k - 2 - 2 = 2 * k - 4 by omega, show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hfib_k2
  have h2_4 : 2 ≤ Nat.fib (2 * k - 4) := fibWord_two_le_length (by omega)
  have hT_top_flip : T.drop (Nat.fib (2 * k - 1) - 1) < T.drop (Nat.fib (2 * k - 3) - 1) := by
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
        rw [show Nat.fib r - 1 = (Nat.fib r - 2) + 1 by omega, ← List.drop_drop, h2]; simp [hrodd]
      rw [dropLast1_eq_take, length_fibWord, ← hd1, List.take_append_drop]
    have ⟨hd2_eq, _, hGe⟩ := fibWord_fibG_split a b (2 * k - 2) (by omega)
    have hev2 : Even (2 * k - 2) := ⟨k - 1, by omega⟩
    have hG_eq : fibG a b (2 * k - 2) = dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] := by
      have hlg : (fibG a b (2 * k - 2)).length = Nat.fib (2 * k - 2) := length_fibG a b (by omega)
      rw [hd2_eq, dropLast2_eq_take, hlg,
        ← show (fibG a b (2 * k - 2)).drop (Nat.fib (2 * k - 2) - 2) = [a, b]
          by simpa [hev2] using hGe, List.take_append_drop]
    have hT_p1 : T.drop (Nat.fib (2 * k - 1) - 1) =
        [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, a] := by
      have hdF : dropLast2 F = fibWord a b (2 * k - 1) ++ dropLast2 (fibWord a b (2 * k - 2)) := by
        rw [dropLast2_eq_take, hF_dec1, List.length_append, length_fibWord, length_fibWord,
          List.take_append, List.take_of_length_le (by rw [length_fibWord]; omega),
          length_fibWord, show Nat.fib (2 * k - 1) + Nat.fib (2 * k - 2) - 2 - Nat.fib (2 * k - 1) =
            Nat.fib (2 * k - 2) - 2 by omega, dropLast2_eq_take, length_fibWord]
      rw [show T = dropLast2 F ++ [a, a] from editedFibSub_eq a b (2 * k), hdF,
        hodd_b (2 * k - 1) (by omega) (by intro ⟨t, ht⟩; omega)]
      simp only [List.append_assoc]
      rw [show Nat.fib (2 * k - 1) - 1 = (dropLast1 (fibWord a b (2 * k - 1))).length by simp,
        List.drop_left]
    have hT_p3 : [b] ++ dropLast2 (fibWord a b (2 * k - 2)) ++ [a, b] <+:
        T.drop (Nat.fib (2 * k - 3) - 1) := by
      have hprefF : fibWord a b (2 * k - 3) ++ fibG a b (2 * k - 2) <+: dropLast2 F := by
        have hlg : (fibG a b (2 * k - 2)).length = Nat.fib (2 * k - 2) := length_fibG a b (by omega)
        rw [dropLast2_eq_take, hlenF, hF_dec2, List.take_append, List.take_of_length_le (by
          rw [List.length_append, length_fibWord, hlg]; omega)]
        exact List.prefix_append _ _
      obtain ⟨r, hr⟩ := hprefF
      rw [show T = dropLast2 F ++ [a, a] from editedFibSub_eq a b (2 * k), ← hr,
        hodd_b (2 * k - 3) (by omega) (by intro ⟨t, ht⟩; omega), hG_eq]
      simp only [List.append_assoc]
      rw [show Nat.fib (2 * k - 3) - 1 = (dropLast1 (fibWord a b (2 * k - 3))).length by simp,
        List.drop_left]
      exact ⟨r ++ [a, a], by simp [List.append_assoc]⟩
    obtain ⟨r, hr⟩ := hT_p3
    rw [hT_p1, ← hr]
    simp only [List.append_assoc]
    rw [append_lt_append_left_iff'', append_lt_append_left_iff'']
    exact List.Lex.cons (List.Lex.rel hab)
  intro i hi
  rw [hlenT] at hi
  rcases eq_or_ne i (Nat.fib (2 * k - 3) - 1) with rfl | hne3
  · exact le_rfl
  rcases eq_or_ne i (Nat.fib (2 * k - 1) - 1) with rfl | hne1
  · exact le_of_lt hT_top_flip
  have hF_lt : F.drop i < F.drop (Nat.fib (2 * k - 3) - 1) :=
    (fibWord_even_top_two_suffixes hab k (by omega)).2 i (by rw [hlenF]; exact hi) hne1 hne3
  by_contra hgt; push Not at hgt
  let L := Nat.fib (2 * k) - Nat.fib (2 * k - 3) - 1
  have hL_pos : 1 + Nat.fib (2 * k - 4) + Nat.fib (2 * k - 2) ≤ L := by
    have h5 : 2 ≤ Nat.fib (2 * k - 5) := fibWord_two_le_length (by omega)
    have hfib_k3 := fib_sub_two_add''' (k := 2 * k - 3) (by omega)
    rw [show 2 * k - 3 - 2 = 2 * k - 5 by omega,
      show 2 * k - 3 - 1 = 2 * k - 4 by omega] at hfib_k3
    omega
  have hT3_pref :
      (F.drop (Nat.fib (2 * k - 3) - 1)).take L <+: T.drop (Nat.fib (2 * k - 3) - 1) := by
    have h1 : (F.drop (Nat.fib (2 * k - 3) - 1)).take L =
        (dropLast2 F).drop (Nat.fib (2 * k - 3) - 1) := by
      rw [dropLast2_eq_take, List.drop_take, hlenF]
      congr 1; omega
    rw [h1, show T = dropLast2 F ++ [a, a] from editedFibSub_eq a b (2 * k),
      List.drop_append_of_le_length (by simp; omega)]
    exact List.prefix_append _ _
  have hF3_pref :
      (F.drop (Nat.fib (2 * k - 3) - 1)).take L <+: F.drop (Nat.fib (2 * k - 3) - 1) :=
    List.take_prefix _ _
  have hFi_pref : (F.drop (Nat.fib (2 * k - 3) - 1)).take L <+: F.drop i :=
    isPrefix_of_prefix_of_le_of_le'' hT3_pref hF3_pref (le_trans (le_of_lt hgt) (hT_le_F i hi))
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
    rw [List.length_take, List.length_drop, List.length_drop, hlenF] at hl
    omega
  have h5_3 : 5 ≤ Nat.fib (2 * k - 3) := by
    have hmono5 := Nat.fib_mono (show 5 ≤ 2 * k - 3 by omega)
    have hf5 : Nat.fib 5 = 5 := by decide
    omega
  have hmem := mem_occPositions.mpr hocc
  rw [occPositions_fibWord_sub_two (ne_of_lt hab) (by omega)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

end Papers.arxiv_2402_19223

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

public import Papers.arxiv_2402_19223.AlphabetOrdering
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Padded Fibonacci Words and `AOS(v, n) ∈ Ω(log n)`

This module extends `Papers.arxiv_2402_19223.AlphabetOrdering` from Fibonacci lengths `f_{2k}` to
arbitrary string lengths `n ≥ 11` by prepending runs `b^m` (`m ≥ 3`) to even Fibonacci words
`F_{2k}`:

- `lexParseSize_cons_b_fibWord_even_lt`: `v(b · F_{2k}) = 4` for `a < b`, `k ≥ 3`.
- `lexParseSize_replicate_b_fibWord_even_lt`: `v(b^m · F_{2k}) = 5` for `a < b`, `k ≥ 3`, `m ≥ 3`.
- `lexParseSize_replicate_b_fibWord_even_gt`: `v(b^m · F_{2k}) = k + 3` for `b < a`, `k ≥ 3`,
  `m ≥ 3`.
- `dualLinearOrder`: reversed linear order on an alphabet `α`.
- `aos_isBigO_log_lower`: **Section 5 lower bound (`main.tex:610`)** — `Real.log =O[atTop] aos α`
  (`AOS(v, n) ∈ Ω(log n)`) for every nontrivial linearly ordered alphabet `α`.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Filter Asymptotics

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

private theorem lt_of_proper_prefix' {α : Type*} [LinearOrder α] {u v : List α}
    (hpref : u <+: v) (hlt : u.length < v.length) : u < v := by
  obtain ⟨t, rfl⟩ := hpref
  have hne : t ≠ [] := by intro h; subst h; simp at hlt
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hnil : ([] : List α) < c :: cs := List.Lex.nil
  simpa using (append_lt_append_left_iff' u [] (c :: cs)).mpr hnil

private theorem le_of_isPrefix' {α : Type*} [LinearOrder α] {u v : List α} (h : u <+: v) :
    u ≤ v := by
  rcases eq_or_lt_of_le h.length_le with heq | hlt
  · obtain ⟨t, rfl⟩ := h
    have ht : t = [] := by
      simp only [List.length_append, Nat.left_eq_add, List.length_eq_zero_iff] at heq
      exact heq
    subst ht; simp
  · exact le_of_lt (lt_of_proper_prefix' h hlt)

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

private theorem lcpLen_append_left_eq' {α : Type*} [DecidableEq α] :
    ∀ (u x y : List α), List.lcpLen (u ++ x) (u ++ y) = u.length + List.lcpLen x y
  | [], x, y => by simp
  | c :: us, x, y => by
    simp only [List.cons_append, List.lcpLen_cons_cons_self, List.length_cons,
      lcpLen_append_left_eq' us x y]
    omega

private theorem fib_sub_two_add'' {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  conv_lhs => rw [h1]
  rw [Nat.fib_add_two, h2]

/-! ## Padded Fibonacci Words `b^m · F_{2k}` -/

/-- Prepending a single `b` to `F_{2k}` (`k ≥ 3`, `a < b`) still gives a 4-phrase lex-parse. -/
theorem lexParseSize_cons_b_fibWord_even_lt {α : Type*} [LinearOrder α] {a b : α} (hab : a < b)
    {k : ℕ} (hk : 3 ≤ k) :
    lexParseSize (b :: fibWord a b (2 * k)) = 4 := by
  let F := fibWord a b (2 * k)
  let u := b :: F
  have h2k : 6 ≤ 2 * k := by omega
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hfib := fib_sub_two_add'' (k := 2 * k) (by omega)
  have hlen_F : F.length = Nat.fib (2 * k) := length_fibWord a b (2 * k)
  have hlen2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hlen1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have hF_split : F = fibWord a b (2 * k - 1) ++ fibWord a b (2 * k - 2) :=
    fibWord_succ_succ a b (by omega)
  have hodd1 : ¬Even (2 * k - 1) := by intro ⟨t, ht⟩; omega
  have hF1_last : (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 2) = [a, b] := by
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k - 1) (by omega)
    simpa [hodd1] using h2
  have hu_at_prev : u.drop (Nat.fib (2 * k - 1)) = b :: fibWord a b (2 * k - 2) := by
    have hF_drop : F.drop (Nat.fib (2 * k - 1) - 1) = b :: fibWord a b (2 * k - 2) := by
      rw [hF_split, List.drop_append_of_le_length (by rw [length_fibWord]; omega)]
      have h1 : (fibWord a b (2 * k - 1)).drop (Nat.fib (2 * k - 1) - 1) = [b] := by
        rw [show Nat.fib (2 * k - 1) - 1 = (Nat.fib (2 * k - 1) - 2) + 1 by omega,
          ← List.drop_drop, hF1_last]; rfl
      rw [h1]; rfl
    have hsucc : Nat.fib (2 * k - 1) = (Nat.fib (2 * k - 1) - 1) + 1 := by omega
    rw [hsucc]
    exact hF_drop
  have hprev0 : IsPrevSuffix u 0 (Nat.fib (2 * k - 1)) := by
    refine ⟨by simp [u, hlen_F]; omega, ?_, fun m hm hmlt ↦ ?_⟩
    · rw [List.drop_zero, hu_at_prev]
      exact List.Lex.cons (lt_of_proper_prefix' (fibWord_prefix_le a b (by omega) (by omega))
        (by rw [length_fibWord, length_fibWord]; omega))
    · rw [List.drop_zero] at hmlt
      rw [hu_at_prev]
      by_contra hgt; push Not at hgt
      have hpref := isPrefix_of_prefix_of_le_of_le' (List.prefix_refl _)
        (List.cons_prefix_cons.mpr ⟨rfl, fibWord_prefix_le a b (by omega) (by omega)⟩)
        (le_of_lt hgt) (le_of_lt hmlt)
      cases m with
      | zero => exact lt_irrefl _ hmlt
      | succ m' =>
        simp only [u, List.drop_succ_cons] at hpref hmlt hgt
        have hm'_lt : m' < F.length := by simp [u] at hm; omega
        have hocc_F : IsOccAt (fibWord a b (2 * k - 2)) F (m' + 1) := by
          obtain ⟨t, ht⟩ := hpref
          refine ⟨?_, ?_⟩
          · have hlen := congrArg List.length ht
            simp only [List.length_cons, List.length_append, List.length_drop,
              length_fibWord, hlen_F] at hlen ⊢
            rw [hlen_F] at hm'_lt
            omega
          · rw [← List.drop_drop, ← ht]; simp
        have hmem := mem_occPositions.mpr hocc_F
        rw [occPositions_fibWord_sub_two (ne_of_lt hab) h2k] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1 | h2
        · omega
        · have hm'_eq : m' = Nat.fib (2 * k - 2) - 1 := by omega
          have heven2 : Even (2 * k - 2) := ⟨k - 1, by omega⟩
          have hF2_last : (fibWord a b (2 * k - 2)).drop (Nat.fib (2 * k - 2) - 2) = [b, a] := by
            have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k - 2) (by omega)
            simpa [heven2] using h2
          have hF_m' : F[m']'hm'_lt = a := by
            obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ 2 * k - 2)
              (by omega : 2 * k - 2 ≤ 2 * k)
            have hd1 : (fibWord a b (2 * k - 2)).drop m' = [a] := by
              rw [hm'_eq, show Nat.fib (2 * k - 2) - 1 = (Nat.fib (2 * k - 2) - 2) + 1 by omega,
                ← List.drop_drop, hF2_last]; rfl
            have hget := List.drop_eq_getElem_cons (l := fibWord a b (2 * k - 2)) (i := m')
              (by rw [length_fibWord]; omega)
            rw [hd1] at hget
            have ha_eq : (fibWord a b (2 * k - 2))[m']'(by rw [length_fibWord]; omega) = a :=
              (List.cons.inj hget).1.symm
            have : F[m']'hm'_lt =
              (fibWord a b (2 * k - 2) ++ t)[m']'(by rw [ht]; exact hm'_lt) := by
              congr 1; exact ht.symm
            rw [this, List.getElem_append_left (by rw [length_fibWord]; omega), ha_eq]
          obtain ⟨t, ht⟩ := hpref
          rw [List.drop_eq_getElem_cons hm'_lt, hF_m'] at ht
          exact ne_of_lt hab (List.cons.inj ht).1.symm
        · have hm'_eq : m' = Nat.fib (2 * k - 1) - 1 := by omega
          have hu_eq : F.drop m' = b :: fibWord a b (2 * k - 2) := by
            have hsucc : Nat.fib (2 * k - 1) = (Nat.fib (2 * k - 1) - 1) + 1 := by omega
            rw [hsucc] at hu_at_prev
            rw [hm'_eq]
            exact hu_at_prev
          rw [hu_eq] at hgt; exact lt_irrefl _ hgt
  have hlcp0 : lexLcp u 0 = 1 + Nat.fib (2 * k - 2) := by
    rw [lexLcp_eq_of_isPrevSuffix (by simp [u]) hprev0, List.drop_zero, hu_at_prev]
    simp only [u, List.lcpLen_cons_cons_self]
    obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ 2 * k - 2)
      (by omega : 2 * k - 2 ≤ 2 * k)
    change (fibWord a b (2 * k)).lcpLen (fibWord a b (2 * k - 2)) + 1 = 1 + Nat.fib (2 * k - 2)
    rw [← ht]
    have h := lcpLen_append_left_eq' (fibWord a b (2 * k - 2)) t []
    simp only [List.append_nil, List.lcpLen_nil_right, Nat.add_zero, length_fibWord] at h
    rw [h]; omega
  have hstep0 : lexStep u 0 = 1 + Nat.fib (2 * k - 2) := by
    rw [lexStep_eq_max, hlcp0, max_eq_right (by omega)]
  have hu_gt_a : ∀ r (hr : r < F.length), F[r] = a → F.drop r < u := by
    intro r hr ha
    rw [List.drop_eq_getElem_cons hr, ha]; exact List.Lex.rel hab
  have hu_gt_ba : F.drop (Nat.fib (2 * k) - 2) < u := by
    have hdrop2 : F.drop (Nat.fib (2 * k) - 2) = [b, a] := by
      have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega); simpa [hev] using h2
    rw [hdrop2]
    have hF_a : [a] <+: F := by
      rw [← fibWord_two a b]; exact fibWord_prefix_le a b le_rfl (by omega)
    obtain ⟨t, ht⟩ := hF_a
    have ht_ne : t ≠ [] := by
      intro h0; subst h0; have := congrArg List.length ht; simp [hlen_F] at this; omega
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil ht_ne
    simp only [u, ← ht, List.singleton_append]
    exact List.Lex.cons (List.Lex.cons List.Lex.nil)
  have hlcp_eq_F : ∀ r, (hr : r < F.length) → (F.drop r < u) →
      lexLcp u (r + 1) = lexLcp F r := by
    intro r hr hru
    have hr' : r + 1 < u.length := by simp [u]; omega
    cases hpr : prevSuffixPos F r with
    | none =>
      have hmin := (prevSuffixPos_eq_none_iff hr).mp hpr
      rw [lexLcp_eq_zero_of_min hr hmin]
      refine lexLcp_eq_zero_of_min hr' fun m hm ↦ ?_
      cases m with
      | zero => simpa [u] using le_of_lt hru
      | succ m' => simpa [u] using hmin m' (by simp [u] at hm; omega)
    | some j =>
      have hprev := (prevSuffixPos_eq_some_iff hr).mp hpr
      rw [lexLcp_eq_of_isPrevSuffix hr hprev]
      have hprev_u : IsPrevSuffix u (r + 1) (j + 1) := by
        refine ⟨by simp only [u, List.length_cons, Nat.add_lt_add_iff_right]; exact hprev.lt_length,
          by simpa [u] using hprev.drop_lt, fun m hm hlt ↦ ?_⟩
        cases m with
        | zero => exact absurd hlt (not_lt_of_gt (by simpa [u] using hru))
        | succ m' =>
          simpa [u] using hprev.max_lt m' (by simp [u] at hm; omega) (by simpa [u] using hlt)
      rw [lexLcp_eq_of_isPrevSuffix hr' hprev_u]; simp [u]
  have hF_parse : lexParse F =
      [fibWord a b (2 * k - 2),
       (F.drop (Nat.fib (2 * k - 2))).take (Nat.fib (2 * k - 1) - 2), [b], [a]] :=
    lexParse_fibWord_even_lt hab h2k hev
  have hstep_F0 : lexStep F 0 = Nat.fib (2 * k - 2) := by
    rw [lexParse_eq_from_zero, lexParseFrom_of_lt (by rw [hlen_F]; omega)] at hF_parse
    have h1 := congrArg List.length (List.cons.inj hF_parse).1
    simp only [List.drop_zero, List.length_take, hlen_F, length_fibWord] at h1
    have hrem := lexStep_le_remaining (w := F) (i := 0) (by rw [hlen_F]; omega)
    rw [hlen_F] at hrem; omega
  have hF_from1 : lexParseFrom F (Nat.fib (2 * k - 2)) =
      [(F.drop (Nat.fib (2 * k - 2))).take (Nat.fib (2 * k - 1) - 2), [b], [a]] := by
    rw [lexParse_eq_from_zero, lexParseFrom_of_lt (by rw [hlen_F]; omega), hstep_F0,
      Nat.zero_add] at hF_parse
    exact (List.cons.inj hF_parse).2
  have hstep_F1 : lexStep F (Nat.fib (2 * k - 2)) = Nat.fib (2 * k - 1) - 2 := by
    rw [lexParseFrom_of_lt (by rw [hlen_F]; omega)] at hF_from1
    have h1 := congrArg List.length (List.cons.inj hF_from1).1
    simp only [List.length_take, List.length_drop, hlen_F] at h1
    have hrem := lexStep_le_remaining (w := F) (i := Nat.fib (2 * k - 2)) (by rw [hlen_F]; omega)
    rw [hlen_F] at hrem; omega
  have hF_from2 : lexParseFrom F (Nat.fib (2 * k) - 2) = [[b], [a]] := by
    rw [lexParseFrom_of_lt (by rw [hlen_F]; omega), hstep_F1,
      show Nat.fib (2 * k - 2) + (Nat.fib (2 * k - 1) - 2) =
        Nat.fib (2 * k) - 2 by omega] at hF_from1
    exact (List.cons.inj hF_from1).2
  have hstep_F2 : lexStep F (Nat.fib (2 * k) - 2) = 1 := by
    rw [lexParseFrom_of_lt (by rw [hlen_F]; omega)] at hF_from2
    have h1 := congrArg List.length (List.cons.inj hF_from2).1
    simp only [List.length_take, List.length_drop, List.length_singleton, hlen_F] at h1
    have hrem := lexStep_le_remaining (w := F) (i := Nat.fib (2 * k) - 2) (by rw [hlen_F]; omega)
    rw [hlen_F] at hrem; omega
  have hstep_F3 : lexStep F (Nat.fib (2 * k) - 1) = 1 := by
    have hrem := lexStep_le_remaining (w := F) (i := Nat.fib (2 * k) - 1) (by rw [hlen_F]; omega)
    have h1 := one_le_lexStep F (Nat.fib (2 * k) - 1)
    rw [hlen_F] at hrem; omega
  have hFa_mid : F[Nat.fib (2 * k - 2)]'(by rw [hlen_F]; omega) = a := by
    have hdrop := fibWord_drop_fib_sub_two a b (k := 2 * k) (by omega)
    have hG_a : [a] <+: fibG a b (2 * k - 1) := by
      rw [fibG_eq_fibWord_append_fibG_sub a b (by omega), ← fibWord_two a b]
      exact (fibWord_prefix_le a b le_rfl (by omega)).trans (List.prefix_append _ _)
    obtain ⟨t, ht⟩ := hG_a
    have hget := List.drop_eq_getElem_cons (l := F) (i := Nat.fib (2 * k - 2))
      (by rw [hlen_F]; omega)
    rw [hdrop, ← ht] at hget
    exact (List.cons.inj hget).1.symm
  have hFa_end : F[Nat.fib (2 * k) - 1]'(by rw [hlen_F]; omega) = a := by
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega)
    have hdrop1 : F.drop (Nat.fib (2 * k) - 1) = [a] := by
      rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 2) + 1 by omega, ← List.drop_drop, h2]
      simp [hev]
    have hget := List.drop_eq_getElem_cons (l := F) (i := Nat.fib (2 * k) - 1)
      (by rw [hlen_F]; omega)
    rw [hdrop1] at hget; exact (List.cons.inj hget).1.symm
  have hstep_u1 : lexStep u (Nat.fib (2 * k - 2) + 1) = Nat.fib (2 * k - 1) - 2 := by
    rw [lexStep_eq_max,
      hlcp_eq_F _ (by rw [hlen_F]; omega) (hu_gt_a _ (by rw [hlen_F]; omega) hFa_mid),
      ← lexStep_eq_max, hstep_F1]
  have hstep_u2 : lexStep u (Nat.fib (2 * k) - 2 + 1) = 1 := by
    rw [lexStep_eq_max, hlcp_eq_F _ (by rw [hlen_F]; omega) hu_gt_ba, ← lexStep_eq_max, hstep_F2]
  have hstep_u3 : lexStep u (Nat.fib (2 * k) - 1 + 1) = 1 := by
    rw [lexStep_eq_max,
      hlcp_eq_F _ (by rw [hlen_F]; omega) (hu_gt_a _ (by rw [hlen_F]; omega) hFa_end),
      ← lexStep_eq_max, hstep_F3]
  have hu_len : u.length = Nat.fib (2 * k) + 1 := by simp [u, hlen_F]
  rw [lexParseSize_eq_length, lexParse_eq_from_zero,
    lexParseFrom_of_lt (by omega : 0 < u.length), hstep0, Nat.zero_add,
    show 1 + Nat.fib (2 * k - 2) = Nat.fib (2 * k - 2) + 1 by omega,
    lexParseFrom_of_lt (by omega : Nat.fib (2 * k - 2) + 1 < u.length), hstep_u1,
    show Nat.fib (2 * k - 2) + 1 + (Nat.fib (2 * k - 1) - 2) = Nat.fib (2 * k) - 2 + 1 by omega,
    lexParseFrom_of_lt (by omega : Nat.fib (2 * k) - 2 + 1 < u.length), hstep_u2,
    show Nat.fib (2 * k) - 2 + 1 + 1 = Nat.fib (2 * k) - 1 + 1 by omega,
    lexParseFrom_of_lt (by omega : Nat.fib (2 * k) - 1 + 1 < u.length), hstep_u3,
    show Nat.fib (2 * k) - 1 + 1 + 1 = u.length by omega,
    lexParseFrom_of_ge le_rfl]
  rfl

/-- For `m ≥ 3`, `k ≥ 3`, and `a < b`, `v(b^m · F_{2k}) = 5`. -/
theorem lexParseSize_replicate_b_fibWord_even_lt {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m) :
    lexParseSize (List.replicate m b ++ fibWord a b (2 * k)) = 5 := by
  have hhead : ∀ c ∈ (fibWord a b (2 * k)).head?, c < b := by
    intro c hc
    have hne := fibWord_ne_nil a b (k := 2 * k) (by omega)
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have hx_eq : x = a := by
      have := fibWord_getElem_zero a b (k := 2 * k) (by omega)
      simpa [hx] using this
    rw [hx, hx_eq] at hc; simp only [List.head?_cons, Option.mem_some_iff] at hc
    rw [← hc]; exact hab
  have hmax : ∀ c ∈ fibWord a b (2 * k), c ≤ b := fun c hc ↦ by
    rcases (isBinary_fibWord a b (2 * k)).mem c hc with rfl | rfl
    · exact le_of_lt hab
    · exact le_rfl
  rw [lexParseSize_eq_length, lexParse_replicate_append_ge_three hm hhead hmax
    (fibWord_no_bb (ne_of_lt hab) (2 * k)) (fibWord_ne_nil a b (by omega)),
    List.length_cons, ← lexParseSize_eq_length, lexParseSize_cons_b_fibWord_even_lt hab hk]

/-- For `m ≥ 3`, `k ≥ 3`, and `b < a`, prepending `b^m` to `F_{2k}` adds exactly two leading
phrases `[b], b^{m-1}` and preserves the entire lex-parse of `F_{2k}`, giving `k + 3` phrases. -/
theorem lexParseSize_replicate_b_fibWord_even_gt {α : Type*} [LinearOrder α] {a b : α}
    (hba : b < a) {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m) :
    lexParseSize (List.replicate m b ++ fibWord a b (2 * k)) = k + 3 := by
  let F := fibWord a b (2 * k)
  let u := List.replicate m b ++ F
  have h2k : 6 ≤ 2 * k := by omega
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hlen_F : F.length = Nat.fib (2 * k) := length_fibWord a b (2 * k)
  have hlen_u : u.length = m + F.length := by simp [u]
  have hF_ne : F ≠ [] := fibWord_ne_nil a b (by omega)
  obtain ⟨f0, fs, hF_cons⟩ := List.exists_cons_of_ne_nil hF_ne
  have hf0 : f0 = a := by
    have := fibWord_getElem_zero a b (k := 2 * k) (by omega)
    simpa [F, hF_cons] using this
  rw [hf0] at hF_cons
  have hu_drop_le : ∀ j ≤ m, u.drop j = List.replicate (m - j) b ++ F := fun j hj ↦ by
    simp only [u, List.drop_append_of_le_length (by simp; omega : j ≤ (List.replicate m b).length),
      List.drop_replicate]
  have hu_drop_ge : ∀ r, u.drop (m + r) = F.drop r := fun r ↦ by
    have hrep : (List.replicate m b).drop (m + r) = [] := List.drop_eq_nil_of_le (by simp)
    simp only [u, List.drop_append, List.length_replicate, hrep, List.nil_append,
      Nat.add_sub_cancel_left]
  have hdrop2_F : F.drop (Nat.fib (2 * k) - 2) = [b, a] := by
    have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k) (by omega); simpa [hev] using h2
  have hdrop1_F : F.drop (Nat.fib (2 * k) - 1) = [a] := by
    have hlen2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
    rw [show Nat.fib (2 * k) - 1 = (Nat.fib (2 * k) - 2) + 1 by omega, ← List.drop_drop, hdrop2_F]
    rfl
  have hmin_F : ∀ s < F.length, [b, a] ≤ F.drop s := by
    intro s hs
    rw [List.drop_eq_getElem_cons hs]
    rcases (isBinary_fibWord a b (2 * k)).mem _ (List.getElem_mem hs) with ha' | hb'
    · rw [ha']; exact le_of_lt (List.Lex.rel hba)
    · rw [hb']
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with hlast | hs1
      · exfalso
        have hs_eq : s = Nat.fib (2 * k) - 1 := by rw [hlen_F] at hlast; omega
        subst hs_eq
        have hget := List.drop_eq_getElem_cons (l := F) (i := Nat.fib (2 * k) - 1) hs
        rw [hdrop1_F] at hget
        exact ne_of_lt hba (hb'.symm.trans (List.cons.inj hget).1.symm)
      · rw [List.drop_eq_getElem_cons hs1]
        rcases (isBinary_fibWord a b (2 * k)).mem _ (List.getElem_mem hs1) with ha1 | hb1
        · rw [ha1]; exact le_of_isPrefix' ⟨_, rfl⟩
        · exfalso
          apply fibWord_no_bb (ne_of_gt hba) (2 * k)
          refine ⟨F.take s, F.drop (s + 2), ?_⟩
          have hd : F.drop s = b :: b :: F.drop (s + 2) := by
            rw [List.drop_eq_getElem_cons hs, List.drop_eq_getElem_cons hs1, hb', hb1]
          calc F.take s ++ [b, b] ++ F.drop (s + 2) = F.take s ++ (b :: b :: F.drop (s + 2)) := by
                simp
            _ = F.take s ++ F.drop s := by rw [← hd]
            _ = F := List.take_append_drop s F
  have hbb_lt_F : ∀ j, j < m - 1 → ∀ r < F.length, u.drop j < F.drop r := by
    intro j hj r hr
    have hdj : u.drop j = b :: b :: (List.replicate (m - j - 2) b ++ F) := by
      rw [hu_drop_le j (by omega)]
      have h2 : m - j = 2 + (m - j - 2) := by omega
      conv_lhs => rw [h2]
      rw [List.replicate_add, List.replicate_succ, List.replicate_one, List.append_assoc,
        List.cons_append, List.singleton_append]
    rw [hdj]
    exact lt_of_lt_of_le (List.Lex.cons (List.Lex.rel hba)) (hmin_F r hr)
  have hprefix_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ m - 1 → u.drop j₁ < u.drop j₂ := by
    intro j₁ j₂ h12 h2m
    rw [hu_drop_le j₁ (by omega), hu_drop_le j₂ (by omega)]
    have hsplit : m - j₁ = (m - j₂) + (j₂ - j₁) := by omega
    rw [hsplit, List.replicate_add, List.append_assoc]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₂ - j₁ ≠ 0)
    rw [hd, List.replicate_succ]
    induction (m - j₂) with
    | zero => simpa [hF_cons] using List.Lex.rel hba
    | succ t ih => exact List.Lex.cons ih
  have hlcp0 : lexLcp u 0 = 0 := by
    refine lexLcp_eq_zero_of_min (by omega) fun j hj ↦ ?_
    rcases lt_or_ge j m with hjm | hjm
    · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
      · exact le_rfl
      · exact le_of_lt (hprefix_mono 0 j hjpos (by omega))
    · rw [show j = m + (j - m) by omega, hu_drop_ge]
      exact le_of_lt (hbb_lt_F 0 (by omega) (j - m) (by omega))
  have hstep0 : lexStep u 0 = 1 := by rw [lexStep_eq_max, hlcp0]; rfl
  have hprev1 : IsPrevSuffix u 1 0 := by
    refine ⟨by omega, hprefix_mono 0 1 (by omega) (by omega), fun j hj hlt ↦ ?_⟩
    rcases lt_or_ge j m with hjm | hjm
    · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
      · exact le_rfl
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjpos) with rfl | hj1
        · exact absurd hlt (lt_irrefl _)
        · exact absurd hlt (not_lt_of_gt (hprefix_mono 1 j hj1 (by omega)))
    · rw [show j = m + (j - m) by omega, hu_drop_ge] at hlt
      exact absurd hlt (not_lt_of_gt (hbb_lt_F 1 (by omega) (j - m) (by omega)))
  have hlcp1 : lexLcp u 1 = m - 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by omega) hprev1, hu_drop_le 1 (by omega),
      hu_drop_le 0 (by omega), Nat.sub_zero]
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs =>
      arg 2
      rw [hm1, List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
    rw [hF_cons, lcpLen_append_left_eq', List.length_replicate, List.lcpLen_cons_cons]
    simp [ne_of_gt hba]
  have hstep1 : lexStep u 1 = m - 1 := by rw [lexStep_eq_max, hlcp1, max_eq_right (by omega)]
  have hstep_shift : ∀ r (hr : r < F.length),
      ((F[r] = a ∧
          ∀ j (hj : prevSuffixPos F r = some j),
            F[j]'(((prevSuffixPos_eq_some_iff hr).mp hj).lt_length) = a) ∨
        r = Nat.fib (2 * k) - 2 ∨ r = Nat.fib (2 * k) - 1) →
      lexStep u (m + r) = lexStep F r := by
    intro r hr hcase
    have hrm : m + r < u.length := by omega
    rcases hcase with ⟨hFa, hprev_a⟩ | rfl | rfl
    · cases hpr : prevSuffixPos F r with
      | none =>
        exfalso
        have hmin := (prevSuffixPos_eq_none_iff hr).mp hpr (Nat.fib (2 * k) - 2)
          (by rw [hlen_F]; have := fibWord_two_le_length (k := 2 * k) (by omega); omega)
        rw [hdrop2_F, List.drop_eq_getElem_cons hr, hFa] at hmin
        exact not_lt_of_ge hmin (List.Lex.rel hba)
      | some j =>
        have hprev := (prevSuffixPos_eq_some_iff hr).mp hpr
        have hFj := hprev_a j hpr
        have hj_lt := hprev.lt_length
        rw [lexStep_eq_max, lexStep_eq_max, lexLcp_eq_of_isPrevSuffix hr hprev]
        have hprev_u : IsPrevSuffix u (m + r) (m + j) := by
          refine ⟨by omega, by rw [hu_drop_ge, hu_drop_ge]; exact hprev.drop_lt,
            fun t ht hlt ↦ ?_⟩
          rcases lt_or_ge t m with htm | htm
          · rw [hu_drop_ge, List.drop_eq_getElem_cons hj_lt, hFj, hu_drop_le t (by omega)]
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - t ≠ 0)
            rw [hd, List.replicate_succ, List.cons_append]
            exact le_of_lt (List.Lex.rel hba)
          · rw [show t = m + (t - m) by omega, hu_drop_ge] at hlt ⊢
            rw [hu_drop_ge] at hlt ⊢
            exact hprev.max_lt (t - m) (by omega) hlt
        rw [lexLcp_eq_of_isPrevSuffix hrm hprev_u, hu_drop_ge, hu_drop_ge]
    · have hlen2 : 2 ≤ Nat.fib (2 * k) := fibWord_two_le_length (by omega)
      have hprev_u : IsPrevSuffix u (m + (Nat.fib (2 * k) - 2)) (m - 2) := by
        refine ⟨by omega, ?_, fun t ht hlt ↦ ?_⟩
        · rw [hu_drop_ge]; exact hbb_lt_F (m - 2) (by omega) _ hr
        · rcases lt_or_ge t (m - 1) with htm | htm
          · rcases eq_or_lt_of_le (show t ≤ m - 2 by omega) with rfl | htlt
            · exact le_rfl
            · exact le_of_lt (hprefix_mono t (m - 2) htlt (by omega))
          · exfalso
            rcases eq_or_lt_of_le htm with rfl | htm'
            · rw [hu_drop_le (m - 1) (by omega), show m - (m - 1) = 1 by omega,
                List.replicate_one, List.singleton_append, hF_cons, hu_drop_ge, hdrop2_F] at hlt
              exact not_lt_of_ge (le_of_isPrefix' (u := [b, a]) (v := b :: a :: fs) ⟨fs, rfl⟩) hlt
            · rw [show t = m + (t - m) by omega, hu_drop_ge, hu_drop_ge, hdrop2_F] at hlt
              exact not_lt_of_ge (hmin_F (t - m) (by omega)) hlt
      have hlcp_u : lexLcp u (m + (Nat.fib (2 * k) - 2)) = 1 := by
        rw [lexLcp_eq_of_isPrevSuffix hrm hprev_u, hu_drop_ge, hdrop2_F,
          hu_drop_le (m - 2) (by omega), show m - (m - 2) = 2 by omega]
        simp [List.lcpLen_cons_cons_self, List.lcpLen_cons_cons, ne_of_gt hba]
      have hlcp_F : lexLcp F (Nat.fib (2 * k) - 2) = 0 :=
        lexLcp_eq_zero_of_min hr fun s hs ↦ by rw [hdrop2_F]; exact hmin_F s hs
      rw [lexStep_eq_max, lexStep_eq_max, hlcp_u, hlcp_F]; rfl
    · have h1 := lexStep_le_remaining hrm
      have h2 := one_le_lexStep u (m + (Nat.fib (2 * k) - 1))
      have h3 := lexStep_le_remaining hr
      have h4 := one_le_lexStep F (Nat.fib (2 * k) - 1)
      omega
  have hstep_a_of_lt : ∀ r (hr : r < F.length), F[r] = a → r < Nat.fib (2 * k) - 1 →
      lexStep u (m + r) = lexStep F r := by
    intro r hr hFa hr_lt
    apply hstep_shift r hr; left
    refine ⟨hFa, fun j hj ↦ ?_⟩
    have hprev := (prevSuffixPos_eq_some_iff hr).mp hj
    have hlast_lt : F.drop (Nat.fib (2 * k) - 1) < F.drop r := by
      rw [hdrop1_F, List.drop_eq_getElem_cons hr, hFa]
      have hne : F.drop (r + 1) ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [hlen_F] at this; omega
      obtain ⟨c, cs, hcc⟩ := List.exists_cons_of_ne_nil hne
      rw [hcc]; exact List.Lex.cons List.Lex.nil
    have hle := hprev.max_lt (Nat.fib (2 * k) - 1)
      (by rw [hlen_F]; have := fibWord_two_le_length (k := 2 * k) (by omega); omega) hlast_lt
    rw [hdrop1_F, List.drop_eq_getElem_cons hprev.lt_length] at hle
    rcases (isBinary_fibWord a b (2 * k)).mem _ (List.getElem_mem hprev.lt_length) with ha | hb
    · exact ha
    · rw [hb] at hle; exact absurd hle (not_le_of_gt (List.Lex.rel hba))
  have htail_u : ∀ i, 1 ≤ i → i ≤ 2 * k - 3 → ¬Even i →
      lexParseFrom u (m + (Nat.fib (2 * k) - Nat.fib (i + 2))) =
        lexParseFrom F (Nat.fib (2 * k) - Nat.fib (i + 2)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hik hodd_i
      have hlen_i2 : Nat.fib (i + 2) ≤ Nat.fib (2 * k) := Nat.fib_mono (by omega)
      have hpos_i2 : 2 ≤ Nat.fib (i + 2) := fibWord_two_le_length (by omega)
      have hr : Nat.fib (2 * k) - Nat.fib (i + 2) < F.length := by rw [hlen_F]; omega
      by_cases hi3 : 3 ≤ i
      · have hpar : Even (2 * k - (i + 1)) := by
          obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd_i; exact ⟨k - r - 1, by omega⟩
        have ⟨_, hsuf2, _, _⟩ := aoSuf_properties a b hi3 (by omega) hpar
        rw [aoSufPrime_eq] at hsuf2
        have hdrop_i2 : F.drop (Nat.fib (2 * k) - Nat.fib (i + 2)) = fibG a b (i + 2) := by
          obtain ⟨p, hp⟩ := hsuf2
          have hlg : (fibG a b (i + 2)).length = Nat.fib (i + 2) := length_fibG a b (by omega)
          have hpl : p.length = Nat.fib (2 * k) - Nat.fib (i + 2) := by
            have := congrArg List.length hp
            simp only [List.length_append, length_fibWord, hlg] at this; omega
          change (fibWord a b (2 * k)).drop _ = _
          rw [← hp, ← hpl, List.drop_left]
        have hGa : [a] <+: fibG a b (i + 2) := by
          rw [fibG_eq_fibWord_append_fibG_sub a b (by omega), ← fibWord_two a b]
          exact (fibWord_prefix_le a b le_rfl (by omega)).trans (List.prefix_append _ _)
        obtain ⟨t, ht⟩ := hGa
        have hgeta : F[Nat.fib (2 * k) - Nat.fib (i + 2)]'hr = a := by
          have hg := List.drop_eq_getElem_cons (l := F) (i := Nat.fib (2 * k) - Nat.fib (i + 2)) hr
          rw [hdrop_i2, ← ht] at hg; exact (List.cons.inj hg).1.symm
        have hst := hstep_a_of_lt _ hr hgeta (by omega)
        have hF_from : lexParseFrom F (Nat.fib (2 * k) - Nat.fib (i + 2)) =
            descendingEvenFib a b (i + 1) ++ [[b], [a]] :=
          lexParseFrom_aoSufPrime_even hba h2k hev i hi hik hodd_i
        rw [lexParseFrom_of_lt hr, descendingEvenFib_of_ge a b (by omega),
          List.cons_append] at hF_from
        have hstep_F : lexStep F (Nat.fib (2 * k) - Nat.fib (i + 2)) = Nat.fib (i + 1) := by
          have h1 := congrArg List.length (List.cons.inj hF_from).1
          simp only [List.length_take, List.length_drop, length_fibWord, hlen_F] at h1
          have hrem := lexStep_le_remaining hr
          rw [hlen_F] at hrem; omega
        have hfib_i2 := fib_sub_two_add'' (k := i + 2) (by omega)
        rw [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega] at hfib_i2
        rw [lexParseFrom_of_lt (by omega : m + (Nat.fib (2 * k) - Nat.fib (i + 2)) < u.length),
          lexParseFrom_of_lt hr, hst, hu_drop_ge, Nat.add_assoc, hstep_F,
          show Nat.fib (2 * k) - Nat.fib (i + 2) + Nat.fib (i + 1) = Nat.fib (2 * k) - Nat.fib i
            by omega,
          show i = (i - 2) + 2 by omega]
        congr 1
        exact ih (i - 2) (by omega) (by omega) (by omega) (by
          obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd_i; intro ⟨t, ht⟩; omega)
      · have hi1 : i = 1 := by obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hodd_i; omega
        subst hi1
        have hfib3 : Nat.fib (1 + 2) = 2 := by decide
        rw [hfib3] at hr ⊢
        have hst2 := hstep_shift _ hr (Or.inr (Or.inl rfl))
        have hr1 : Nat.fib (2 * k) - 1 < F.length := by rw [hlen_F]; omega
        have hst1 := hstep_shift _ hr1 (Or.inr (Or.inr rfl))
        have hF_from : lexParseFrom F (Nat.fib (2 * k) - Nat.fib (1 + 2)) =
            descendingEvenFib a b (1 + 1) ++ [[b], [a]] :=
          lexParseFrom_aoSufPrime_even hba h2k hev 1 le_rfl (by omega) (by decide)
        rw [hfib3, descendingEvenFib_of_lt a b (by omega), List.nil_append,
          lexParseFrom_of_lt hr] at hF_from
        have hstep_F2 : lexStep F (Nat.fib (2 * k) - 2) = 1 := by
          have h1 := congrArg List.length (List.cons.inj hF_from).1
          simp only [List.length_take, List.length_drop, List.length_singleton, hlen_F] at h1
          have hrem := lexStep_le_remaining hr
          rw [hlen_F] at hrem; omega
        have hstep_F1 : lexStep F (Nat.fib (2 * k) - 1) = 1 := by
          have hrem := lexStep_le_remaining hr1; have h1 := one_le_lexStep F (Nat.fib (2 * k) - 1)
          rw [hlen_F] at hrem; omega
        rw [lexParseFrom_of_lt (by omega), lexParseFrom_of_lt hr, hst2, hstep_F2, hu_drop_ge,
          show m + (Nat.fib (2 * k) - 2) + 1 = m + (Nat.fib (2 * k) - 1) by omega,
          show Nat.fib (2 * k) - 2 + 1 = Nat.fib (2 * k) - 1 by omega,
          lexParseFrom_of_lt (by omega), lexParseFrom_of_lt hr1, hst1, hstep_F1, hu_drop_ge,
          show m + (Nat.fib (2 * k) - 1) + 1 = u.length by omega,
          show Nat.fib (2 * k) - 1 + 1 = F.length by rw [hlen_F]; omega,
          lexParseFrom_of_ge le_rfl, lexParseFrom_of_ge le_rfl]
  have hF_parse : lexParse F =
      [F.take (Nat.fib (2 * k - 1) - 2), [a, b] ++ fibWord a b (2 * k - 4)] ++
        descendingEvenFib a b (2 * k - 4) ++ [[b], [a]] :=
    lexParse_fibWord_even_gt hba h2k hev
  have hfib_k := fib_sub_two_add'' (k := 2 * k) (by omega)
  have hfib_k1 := fib_sub_two_add'' (k := 2 * k - 1) (by omega)
  have hfib_k2 := fib_sub_two_add'' (k := 2 * k - 2) (by omega)
  rw [show 2 * k - 1 - 2 = 2 * k - 3 by omega,
    show 2 * k - 1 - 1 = 2 * k - 2 by omega] at hfib_k1
  rw [show 2 * k - 2 - 2 = 2 * k - 4 by omega,
    show 2 * k - 2 - 1 = 2 * k - 3 by omega] at hfib_k2
  have hlen_2k1 : 2 ≤ Nat.fib (2 * k - 1) := fibWord_two_le_length (by omega)
  have hlen_2k2 : 2 ≤ Nat.fib (2 * k - 2) := fibWord_two_le_length (by omega)
  have hhr0 : 0 < F.length := by rw [hlen_F]; omega
  have hhr1 : Nat.fib (2 * k - 1) - 2 < F.length := by rw [hlen_F]; omega
  have hstep_F0 : lexStep F 0 = Nat.fib (2 * k - 1) - 2 := by
    rw [lexParse_eq_from_zero, lexParseFrom_of_lt hhr0] at hF_parse
    have h1 := congrArg List.length (List.cons.inj hF_parse).1
    simp only [List.drop_zero, List.length_take, hlen_F] at h1
    have hrem := lexStep_le_remaining hhr0; rw [hlen_F] at hrem; omega
  have hstep_F1 : lexStep F (Nat.fib (2 * k - 1) - 2) = 2 + Nat.fib (2 * k - 4) := by
    rw [lexParse_eq_from_zero, lexParseFrom_of_lt hhr0, hstep_F0, Nat.zero_add,
      lexParseFrom_of_lt hhr1] at hF_parse
    have h2 := (List.cons.inj hF_parse).2
    have h1 := congrArg List.length (List.cons.inj h2).1
    simp only [List.length_take, List.length_drop, List.length_append, List.length_cons,
      List.length_nil, length_fibWord, hlen_F] at h1
    have hrem := lexStep_le_remaining hhr1; rw [hlen_F] at hrem; omega
  have hst0 : lexStep u (m + 0) = lexStep F 0 :=
    hstep_a_of_lt 0 hhr0 (fibWord_getElem_zero a b (by omega)) (by omega)
  have hst1 : lexStep u (m + (Nat.fib (2 * k - 1) - 2)) = lexStep F (Nat.fib (2 * k - 1) - 2) := by
    have hodd1 : ¬Even (2 * k - 1) := by intro ⟨t, ht⟩; omega
    have hd : F.drop (Nat.fib (2 * k - 1) - 2) = [a, b] ++ fibWord a b (2 * k - 2) := by
      change (fibWord a b (2 * k)).drop _ = _
      rw [fibWord_succ_succ a b (by omega),
        List.drop_append_of_le_length (by rw [length_fibWord]; omega)]
      have ⟨_, h2, _⟩ := fibWord_fibG_split a b (2 * k - 1) (by omega)
      simp [h2, hodd1]
    have hgeta : F[Nat.fib (2 * k - 1) - 2]'hhr1 = a := by
      have hg := List.drop_eq_getElem_cons (l := F) (i := Nat.fib (2 * k - 1) - 2) hhr1
      rw [hd] at hg; exact (List.cons.inj hg).1.symm
    exact hstep_a_of_lt _ hhr1 hgeta (by omega)
  have hparse_m : lexParseFrom u m = lexParse F := by
    have hm_lt0 : m + 0 < u.length := by omega
    have hm_lt1 : m + (Nat.fib (2 * k - 1) - 2) < u.length := by omega
    rw [show m = m + 0 by omega, lexParseFrom_of_lt hm_lt0, lexParse_eq_from_zero,
      lexParseFrom_of_lt hhr0, hst0, hstep_F0, hu_drop_ge,
      show m + 0 + (Nat.fib (2 * k - 1) - 2) = m + (Nat.fib (2 * k - 1) - 2) by omega,
      Nat.zero_add,
      lexParseFrom_of_lt hm_lt1, lexParseFrom_of_lt hhr1, hst1, hstep_F1, hu_drop_ge,
      Nat.add_assoc,
      show Nat.fib (2 * k - 1) - 2 + (2 + Nat.fib (2 * k - 4)) =
        Nat.fib (2 * k) - Nat.fib (2 * k - 5 + 2) by
        rw [show 2 * k - 5 + 2 = 2 * k - 3 by omega]; omega]
    congr 2
    exact htail_u (2 * k - 5) (by omega) (by omega) (by intro ⟨t, ht⟩; omega)
  rw [lexParseSize_eq_length, lexParse_eq_from_zero,
    lexParseFrom_of_lt (by omega : 0 < u.length), hstep0, Nat.zero_add,
    lexParseFrom_of_lt (by omega : 1 < u.length), hstep1, show 1 + (m - 1) = m by omega, hparse_m,
    List.length_cons, List.length_cons, ← lexParseSize_eq_length]
  have hsz := (lexParseSize_fibWord_cases (a := a) (b := b) h2k).2.2.2 hev hba
  rw [hsz]; omega

/-! ## Reversed Alphabet Order and `AOS(v, n) ∈ Ω(log n)` -/

private theorem fib_le_two_pow : ∀ n, Nat.fib n ≤ 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [Nat.fib_add_two, pow_succ', pow_succ']
    have h1 := fib_le_two_pow n
    have h2 := fib_le_two_pow (n + 1)
    have hmono : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Section 5 lower bound (`main.tex:610`)**: For any nontrivial linearly ordered alphabet `α`,
`AOS(v, n) ∈ Ω(log n)` (`Real.log =O[atTop] aos α`). -/
theorem aos_isBigO_log_lower (α : Type*) [LinearOrder α] [Nontrivial α] :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] aos α := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  obtain ⟨a, b, hab⟩ : ∃ a b : α, a < b := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h⟩
    · exact ⟨y, x, h⟩
  let lo₁ : LinearOrder α := ‹LinearOrder α›
  let lo₂ : LinearOrder α := @OrderDual.instLinearOrder α lo₁
  have hba₂ : @LT.lt α lo₂.toLT b a := hab
  refine IsBigO.of_bound (10 * Real.log 2) ?_
  filter_upwards [eventually_ge_atTop 11] with n hn
  have hex_k : ∃ k, 3 ≤ k ∧ Nat.fib (2 * k) + 3 ≤ n ∧ n < Nat.fib (2 * (k + 1)) + 3 := by
    have hbase : Nat.fib (2 * 3) + 3 ≤ n := by
      have : Nat.fib (2 * 3) = 8 := by decide
      omega
    have hub : ∃ k, 3 ≤ k ∧ n < Nat.fib (2 * (k + 1)) + 3 := by
      refine ⟨n + 3, by omega, ?_⟩
      have hgt := fib_gt_sub_three (2 * (n + 4) - 3)
      rw [show 2 * (n + 4) - 3 + 3 = 2 * (n + 3 + 1) by omega] at hgt
      omega
    let k := Nat.find hub
    have hk_spec := Nat.find_spec hub
    refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
    rcases eq_or_lt_of_le hk_spec.1 with hk3 | hkgt
    · rw [show k = 3 from hk3.symm]; exact hbase
    · have hprev := Nat.find_min hub (show k - 1 < k by omega)
      push Not at hprev
      have := hprev (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
  obtain ⟨k, hk3, hlo, hhi⟩ := hex_k
  let m := n - Nat.fib (2 * k)
  have hm3 : 3 ≤ m := by omega
  let w := List.replicate m b ++ fibWord a b (2 * k)
  have hw_len : w.length = n := by simp [w, m]; omega
  have hv1 : @lexParseSize α lo₁ w = 5 :=
    @lexParseSize_replicate_b_fibWord_even_lt α lo₁ a b hab k m hk3 hm3
  have hv2 : @lexParseSize α lo₂ w = k + 3 :=
    @lexParseSize_replicate_b_fibWord_even_gt α lo₂ a b hba₂ k m hk3 hm3
  have haos_ge : ((k + 3 : ℕ) : ℝ) / 5 ≤ aos α n := by
    have h := le_aos_of_mem (w := w) lo₁ lo₂ hw_len
    rw [hv1, hv2] at h
    exact_mod_cast h
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (aos_nonneg α n)]
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (2 * k + 3) := by
    have hfib_le := fib_le_two_pow (2 * (k + 1))
    have hpow_ge : 3 ≤ 2 ^ (2 * (k + 1)) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnat : n ≤ 2 ^ (2 * k + 3) := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, pow_succ']
      omega
    exact_mod_cast hnat
  have hlog_le : Real.log (n : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * k + 3)) :=
          Real.log_le_log (by positivity) hn_le_pow
      _ = ((2 * k + 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * k + 3)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlin : ((2 * k + 3 : ℕ) : ℝ) ≤ 2 * ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
  calc Real.log (n : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) * Real.log 2 := hlog_le
    _ ≤ (2 * ((k + 3 : ℕ) : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hlin (le_of_lt hlog2_pos)
    _ = (10 * Real.log 2) * (((k + 3 : ℕ) : ℝ) / 5) := by ring
    _ ≤ (10 * Real.log 2) * aos α n := mul_le_mul_of_nonneg_left haos_ge (by positivity)

end Papers.arxiv_2402_19223

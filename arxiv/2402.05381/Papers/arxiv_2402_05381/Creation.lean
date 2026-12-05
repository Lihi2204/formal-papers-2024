module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie Simpson, "Palindromic Periodicities",
   arXiv:2402.05381, https://arxiv.org/abs/2402.05381. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05381.Preliminaries

/-!
# Palindromic Periodicities: Creations

This module formalizes Section 2 of Jamie Simpson's *Palindromic Periodicities*
(`arXiv:2402.05381`): ways in which palindromic periodicities arise from periodic palindromes,
shared prefixes of suffix-shifted periodic words and their reversals, and pairs of intersecting
palindromes.

## Main declarations

- `isPalindromicPeriodicityWith_of_palindrome_hasPeriod`,
  `isPalindromicPeriodicityAt_of_palindrome_hasPeriod`,
  `isPalindromicPeriodicityOfPeriod_of_palindrome_hasPeriod`,
  `palindrome_hasPeriod_two_mul_add_one`: periodic palindromes are palindromic periodicities, with
  explicit offset `w.length % p + 1` and period `p`.
- `IsPrefixOfSuffixPeriodic`, `isPrefixOfSuffixPeriodic_def`, `isPrefixOfSuffixPeriodic_iff`,
  `isPrefixOfSuffixPeriodic_iff_infSlice`, `theorem_2_2_short_counterexample`,
  `isPalindromicPeriodicityWith_of_prefix_periodic_reverse`,
  `isPalindromicPeriodicityOfPeriod_of_prefix_periodic_reverse`: prefixes of suffix-shifted
  periodic words `u' u^ω` and `v' v^ω` (`v = u.reverse`), including the length bound `|u| ≤ |w|`
  and short counterexample.
- `isPalindromicPeriodicityWith_union_ordered`,
  `isPalindromicPeriodicityOfPeriod_union_containing_centers`: unions of intersecting palindromes
  containing each other's centers.
- `hasPeriod_one_of_consecutive_half_centers`,
  `hasPeriod_two_not_one_consecutive_int_centers_witness`: period-`1` vs period-`2` behavior for
  consecutive half-integer and integer palindromic centers.
- `corollary_2_5_counterexamples`, `isPalindromicPeriodicityOfPeriod_nested_left`,
  `isPalindromicPeriodicityOfPeriod_nested_right`: repaired nested-palindrome corollaries and
  counterexamples to the swapped period formulas and boundary typos.
- `isPalindromicPeriodicityOfPeriod_union_not_both_centers`,
  `isPalindromicPeriodicityOfPeriod_union_intersecting`: unions of intersecting palindromes when
  at least one center is outside the other palindrome, and unified arbitrary-order statement.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.05381`, Section 2,
compiled lines 168–251):
- Lines 171–181 (Theorem 2.1) — `isPalindromicPeriodicityWith_of_palindrome_hasPeriod`,
  `isPalindromicPeriodicityOfPeriod_of_palindrome_hasPeriod`,
  `palindrome_hasPeriod_two_mul_add_one`, and parity factor lemmas.
- Lines 182–187 (Theorem 2.2) — `IsPrefixOfSuffixPeriodic`, `theorem_2_2_short_counterexample`,
  `isPalindromicPeriodicityWith_of_prefix_periodic_reverse`,
  `isPalindromicPeriodicityOfPeriod_of_prefix_periodic_reverse`.
- Lines 193–222 (Theorem 2.3) —
  `isPalindromicPeriodicityWith_union_containing_centers`,
  `isPalindromicPeriodicityOfPeriod_union_containing_centers`.
- Line 226 (Remark 2.4) — `hasPeriod_one_of_consecutive_half_centers`,
  `hasPeriod_two_not_one_consecutive_int_centers_witness`.
- Lines 230–238 (Corollary 2.5) — `corollary_2_5_counterexamples`,
  `isPalindromicPeriodicityOfPeriod_nested_left`,
  `isPalindromicPeriodicityOfPeriod_nested_right`.
- Lines 243–250 (Theorem 2.6) — `isPalindromicPeriodicityOfPeriod_union_not_both_centers`,
  `isPalindromicPeriodicityOfPeriod_union_intersecting`.

## Formalization Notes

- **Theorem 2.2 (lines 182–187)**: omits the length hypothesis `|u| ≤ |w|` required for a
  palindromic periodicity of period `|u|`. As witnessed by `theorem_2_2_short_counterexample`,
  `w = [0]` is a prefix of `u^ω` and `(u.reverse)^ω` for `u = [0, 1, 2, 0]` (`|u| = 4`), yet is
  not a palindromic periodicity of period `4`. Adding `|u| ≤ |w|` repairs the theorem
  (`isPalindromicPeriodicityOfPeriod_of_prefix_periodic_reverse`).
- **Corollary 2.5 (lines 230–238)**:
  (1) Part (a) (`c₁ < c₂`) states period `n - l - 2k` and slice `w[k+1..n-k]`, and part (b)
  (`c₂ < c₁`) states period `2k + l - n` and slice `w[n+1-n-l..k-l]`; the two periods are
  swapped (`c₁ < c₂ ↔ n < 2k + l` gives `2k + l - n > 0`, whereas `c₂ < c₁ ↔ 2k + l < n` gives
  `n - l - 2k > 0`), and `w[n+1-n-l..k-l]` contains typographical errors for `w[n+1-k-l..k+l]`.
  (2) When `c₁ < c₂`, the nested palindrome `w[k+1..n-k]` has length `n - 2k < l`, so it is
  shorter than `w[k+1..k+l]` and cannot yield period `2k + l - n` (for `w = [0,1,0,1,0,1,0]`,
  `k = 3`, `l = 3`, `w[4..4]` has length `1 < 2`, witnessed by `corollary_2_5_counterexamples`);
  the repaired conclusion holds on the symmetric nested palindrome `w[n+1-k-l..k+l]` and on
  `w[k+1..k+l]` (`isPalindromicPeriodicityOfPeriod_nested_right`), while `w[k+1..n-k]` holds
  when `c₂ < c₁` (`isPalindromicPeriodicityOfPeriod_nested_left`).
-/

@[expose] public section

namespace Papers.arxiv_2402_05381

section PeriodicPalindrome

variable {α : Type*}

private lemma isPalindromicPeriodicityWith_of_hasPeriod_sum_mod {w : List α} {twoR per : ℕ}
    (h1 : 1 ≤ twoR) (h2 : twoR ≤ per) (hper : List.HasBoundedPeriod w per)
    (hsym : ∀ (i j : ℕ) (hi : i < per) (hj : j < per),
      ((i : ℤ) + (j : ℤ)) % (per : ℤ) = ((twoR : ℤ) - 2) % (per : ℤ) →
      w[i]'(hi.trans_le hper.le_length) = w[j]'(hj.trans_le hper.le_length)) :
    IsPalindromicPeriodicityWith w twoR per := by
  have hlen : per ≤ w.length := hper.le_length
  rw [isPalindromicPeriodicityWith_iff]
  refine ⟨h1, h2, hlen, ?_, ?_, hper⟩
  · rw [List.palindrome_iff_forall_getElem]
    have hplen : (w.take (twoR - 1)).length = twoR - 1 := List.length_take_of_le (by omega)
    intro i hi
    rw [hplen] at hi
    simp only [hplen, List.getElem_take]
    refine hsym i (twoR - 2 - i) (by omega) (by omega) ?_
    rw [show (i : ℤ) + ((twoR - 2 - i : ℕ) : ℤ) = (twoR : ℤ) - 2 by omega]
  · rw [List.palindrome_iff_forall_getElem]
    have hslen : ((w.drop (twoR - 1)).take (per - (twoR - 1))).length = per - (twoR - 1) := by
      simp only [List.length_take, List.length_drop]; omega
    intro i hi
    rw [hslen] at hi
    simp only [hslen, List.getElem_take, List.getElem_drop]
    have heq := hsym (twoR - 1 + i) (per - 1 - i) (by omega) (by omega) ?_
    · convert heq using 2; omega
    · rw [show ((twoR - 1 + i : ℕ) : ℤ) + ((per - 1 - i : ℕ) : ℤ) =
          ((twoR : ℤ) - 2) + 1 * (per : ℤ) by omega, Int.add_mul_emod_self_right]

/-- A palindrome `w` with period `p` satisfies `IsPalindromicPeriodicityWith` with explicit
normalized offset `w.length % p + 1` and period `p`. -/
theorem isPalindromicPeriodicityWith_of_palindrome_hasPeriod {w : List α} {p : ℕ}
    (hpal : w.Palindrome) (hper : List.HasBoundedPeriod w p) :
    IsPalindromicPeriodicityWith w (w.length % p + 1) p := by
  have hp_pos : 0 < p := hper.pos
  have hp_len : p ≤ w.length := hper.le_length
  have hlt_mod : w.length % p < p := Nat.mod_lt w.length hp_pos
  refine isPalindromicPeriodicityWith_of_hasPeriod_sum_mod (by omega) (by omega) hper
    fun i j hi hj hmod ↦ ?_
  have h1 : w[i] = w[w.length - 1 - i] := hpal.getElem_eq_sub (i := i) (by omega)
  have hmod_mir : (w.length - 1 - i) % p = j % p := by
    have hdiv_w : (w.length / p) * p + w.length % p = w.length := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hdiv_z : ((w.length / p : ℕ) : ℤ) * (p : ℤ) + ((w.length % p : ℕ) : ℤ) =
        (w.length : ℤ) := by exact_mod_cast hdiv_w
    have htwoR_z : (((w.length % p + 1 : ℕ) : ℤ) - 2) % (p : ℤ) =
        ((w.length : ℤ) - 1) % (p : ℤ) := by
      rw [show ((w.length % p + 1 : ℕ) : ℤ) - 2 =
          ((w.length : ℤ) - 1) + (-((w.length / p : ℕ) : ℤ)) * (p : ℤ) by
          rw [Nat.cast_add, Nat.cast_one]; linarith,
        Int.add_mul_emod_self_right]
    rw [htwoR_z] at hmod
    have hsub_z : (((w.length - 1 - i : ℕ) : ℤ) - (j : ℤ)) % (p : ℤ) = 0 := by
      have h0 : ((w.length - 1 - i : ℕ) : ℤ) - (j : ℤ) =
          (w.length : ℤ) - 1 - ((i : ℤ) + (j : ℤ)) := by omega
      rw [h0, Int.sub_emod, hmod, ← Int.sub_emod, sub_self, Int.zero_emod]
    have heq_z : ((w.length - 1 - i : ℕ) : ℤ) % (p : ℤ) = (j : ℤ) % (p : ℤ) := by
      rw [← Int.sub_add_cancel ((w.length - 1 - i : ℕ) : ℤ) (j : ℤ), Int.add_emod, hsub_z,
        zero_add, Int.emod_emod]
    exact_mod_cast heq_z
  exact h1.trans (hper.getElem_eq_of_mod_eq (by omega) (by omega) hmod_mir)

/-- Every periodic palindrome `w` of period `p` satisfies `IsPalindromicPeriodicityAt` at the
global doubled center `w.length + 1`. -/
theorem isPalindromicPeriodicityAt_of_palindrome_hasPeriod {w : List α} {p : ℕ}
    (hpal : w.Palindrome) (hper : List.HasBoundedPeriod w p) :
    IsPalindromicPeriodicityAt w ((w.length : ℤ) + 1) p := by
  rw [isPalindromicPeriodicityAt_iff, normalizeOffset_def]
  have hp_pos : 0 < p := hper.pos
  simp only [Nat.ne_of_gt hp_pos, ↓reduceIte]
  have hmod : (((w.length : ℤ) + 1 - 1) % (p : ℤ)).toNat + 1 = w.length % p + 1 := by
    rw [show (w.length : ℤ) + 1 - 1 = (w.length : ℤ) by omega, ← Int.natCast_mod,
      Int.toNat_natCast]
  rw [hmod]
  exact isPalindromicPeriodicityWith_of_palindrome_hasPeriod hpal hper

/-- Every palindrome `w` having period `p` is a palindromic periodicity of period `p`. -/
theorem isPalindromicPeriodicityOfPeriod_of_palindrome_hasPeriod {w : List α} {p : ℕ}
    (hpal : w.Palindrome) (hper : List.HasBoundedPeriod w p) :
    IsPalindromicPeriodicityOfPeriod w p :=
  isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith.mpr
    ⟨w.length % p + 1, isPalindromicPeriodicityWith_of_palindrome_hasPeriod hpal hper⟩

/-- Even-length periodic palindrome factor: when `Even w.length`, `w.Palindrome`,
`List.HasBoundedPeriod w p`, and `2 * p + 1 ≤ w.length`, the length-`p` factor immediately
following the center is a palindrome. -/
theorem palindrome_hasPeriod_even_length_factor {w : List α} {p : ℕ}
    (hpal : w.Palindrome) (hper : List.HasBoundedPeriod w p) (heven : Even w.length)
    (hlen : 2 * p + 1 ≤ w.length) :
    ((w.drop (w.length / 2)).take p).Palindrome := by
  rcases heven with ⟨m, hm⟩
  have hmw : w.length = 2 * m := by omega
  have htake_len : ((w.drop (w.length / 2)).take p).length = p := by
    simp only [List.length_take, List.length_drop]; omega
  rw [List.palindrome_iff_forall_getElem]
  intro i hi
  rw [htake_len] at hi
  simp only [htake_len, List.getElem_take, List.getElem_drop]
  have h1 : w[w.length / 2 + i] = w[m - 1 - i] := by
    convert hpal.getElem_eq_sub (i := w.length / 2 + i) (by omega) using 2; omega
  have h2 : w[m - 1 - i] = w[m - 1 - i + p] := hper.getElem_eq_add (by omega)
  convert h1.trans h2 using 2; omega

/-- Odd-length, odd-period palindrome factor: when `Odd w.length` and `Odd p` with
`2 * p + 1 ≤ w.length`, the centered length-`p` factor of a palindrome `w` is a palindrome. -/
theorem palindrome_hasPeriod_odd_odd_factor {w : List α} {p : ℕ}
    (hpal : w.Palindrome) (hoddw : Odd w.length) (hoddp : Odd p)
    (hlen : 2 * p + 1 ≤ w.length) :
    ((w.drop ((w.length - p) / 2)).take p).Palindrome := by
  rcases hoddw with ⟨m, hm⟩
  rcases hoddp with ⟨k, hk⟩
  have htake_len : ((w.drop ((w.length - p) / 2)).take p).length = p := by
    simp only [List.length_take, List.length_drop]; omega
  rw [List.palindrome_iff_forall_getElem]
  intro i hi
  rw [htake_len] at hi
  simp only [htake_len, List.getElem_take, List.getElem_drop]
  convert hpal.getElem_eq_sub (i := (w.length - p) / 2 + i) (by omega) using 2
  omega

/-- Odd-length, even-period palindrome factor: when `Odd w.length` and `Even p` with
`2 * p + 1 ≤ w.length`, the centered length-`(p - 1)` factor of a palindrome `w` is a palindrome.
-/
theorem palindrome_hasPeriod_odd_even_factor {w : List α} {p : ℕ}
    (hpal : w.Palindrome) (hoddw : Odd w.length) (hevenp : Even p)
    (hlen : 2 * p + 1 ≤ w.length) :
    ((w.drop ((w.length - p + 1) / 2)).take (p - 1)).Palindrome := by
  rcases hoddw with ⟨m, hm⟩
  rcases hevenp with ⟨k, hk⟩
  have htake_len : ((w.drop ((w.length - p + 1) / 2)).take (p - 1)).length = p - 1 := by
    simp only [List.length_take, List.length_drop]; omega
  rw [List.palindrome_iff_forall_getElem]
  intro i hi
  rw [htake_len] at hi
  simp only [htake_len, List.getElem_take, List.getElem_drop]
  convert hpal.getElem_eq_sub (i := (w.length - p + 1) / 2 + i) (by omega) using 2
  omega

private lemma isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop {w : List α}
    {per start : ℕ} (hper : List.HasBoundedPeriod w per) (hbound : start + per ≤ w.length)
    (hpal : ∃ p s : List α, p.Palindrome ∧ s.Palindrome ∧
      p ++ s = (w.drop start).take per) :
    IsPalindromicPeriodicityOfPeriod w per := by
  rcases hpal with ⟨p, s, hp, hs, hps⟩
  have hps_len : (p ++ s).length = per := by
    rw [hps]; simp only [List.length_take, List.length_drop]; omega
  have hps_ne : p ++ s ≠ [] := by
    intro h0; rw [h0, List.length_nil] at hps_len; have := hper.pos; omega
  let off := (per - start % per) % per
  refine ⟨p, s, hps_len, hps_ne, hper.le_length, hp, hs, off, ?_⟩
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [List.getElem_infSlice, List.periodicWord_def]
  have hmod_lt : (off + i) % per < per := Nat.mod_lt _ hper.pos
  have hmod_lt' : (off + i) % (p ++ s).length < (p ++ s).length :=
    Nat.mod_lt _ (List.length_pos_of_ne_nil hps_ne)
  have htake_lt : (off + i) % per < ((w.drop start).take per).length := by
    simp only [List.length_take, List.length_drop]; omega
  have hget : (p ++ s)[(off + i) % (p ++ s).length]'hmod_lt' =
      w[start + (off + i) % per]'(by omega) := by
    have heq := congrArg (fun l : List α ↦ l[(off + i) % per]?) hps
    rw [List.getElem?_eq_getElem (by rw [hps_len]; exact hmod_lt),
      List.getElem?_eq_getElem htake_lt, Option.some.injEq,
      List.getElem_take, List.getElem_drop] at heq
    convert heq using 2
    rw [hps_len]
  rw [hget]
  refine hper.getElem_eq_of_mod_eq hi (by omega) ?_
  have hs_lt : start % per < per := Nat.mod_lt start hper.pos
  dsimp only [off]
  have h1 : (start + ((per - start % per) % per + i) % per) % per =
      (start + ((per - start % per) % per + i)) % per := Nat.add_mod_mod _ _ _
  have h2 : (start + ((per - start % per) % per + i)) % per =
      ((start + (per - start % per) % per) % per + i % per) % per := by
    rw [← Nat.add_assoc, Nat.add_mod]
  have h3 : (start + (per - start % per) % per) % per =
      (start + (per - start % per)) % per := Nat.add_mod_mod _ _ _
  have h4 : (start + (per - start % per)) % per = 0 := by
    have hdiv := Nat.div_add_mod start per
    rw [Nat.mul_comm] at hdiv
    rw [show start + (per - start % per) = (start / per + 1) * per by
      rw [Nat.add_one_mul]; omega, Nat.mul_mod_left]
  rw [h1, h2, h3, h4, Nat.zero_add, Nat.mod_mod]

/-- A palindrome `w` with period `p` and `2 * p + 1 ≤ w.length` is a palindromic periodicity of
period `p`. -/
theorem palindrome_hasPeriod_two_mul_add_one {w : List α} {p : ℕ}
    (hpal : w.Palindrome) (hper : List.HasBoundedPeriod w p) (hlen : 2 * p + 1 ≤ w.length) :
    IsPalindromicPeriodicityOfPeriod w p := by
  have hp_pos : 0 < p := hper.pos
  rcases Nat.even_or_odd w.length with hevenw | hoddw
  · rcases hevenw with ⟨m, hm⟩
    have hdiv : w.length / 2 = m := by omega
    exact isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper (by rw [hdiv]; omega)
      ⟨(w.drop (w.length / 2)).take p, [],
        palindrome_hasPeriod_even_length_factor hpal hper ⟨m, hm⟩ hlen,
        List.Palindrome.nil, List.append_nil _⟩
  · rcases Nat.even_or_odd p with hevenp | hoddp
    · rcases hoddw with ⟨m, hm⟩
      rcases hevenp with ⟨k, hk⟩
      let start := (w.length - p + 1) / 2
      have hstart : start = m - k + 1 := by dsimp only [start]; omega
      let s := (w.drop start).take (p - 1)
      let t := [w[start + (p - 1)]'(by omega)]
      have hs : s.Palindrome :=
        palindrome_hasPeriod_odd_even_factor hpal ⟨m, hm⟩ ⟨k, hk⟩ hlen
      have hst : s ++ t = (w.drop start).take p := by
        have hp_eq : (p - 1) + 1 = p := by omega
        conv_rhs => rw [← hp_eq, List.take_add]
        congr 1
        have h1 : start + (p - 1) < w.length := by omega
        rw [List.drop_drop, List.take_one, List.drop_eq_getElem_cons h1, List.head?_cons,
          Option.toList_some]
      exact isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper (by omega)
        ⟨s, t, hs, List.Palindrome.singleton _, hst⟩
    · rcases hoddw with ⟨m, hm⟩
      rcases hoddp with ⟨k, hk⟩
      have hdiv : (w.length - p) / 2 = m - k := by omega
      exact isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper (by omega)
        ⟨(w.drop ((w.length - p) / 2)).take p, [],
          palindrome_hasPeriod_odd_odd_factor hpal ⟨m, hm⟩ ⟨k, hk⟩ hlen,
          List.Palindrome.nil, List.append_nil _⟩

end PeriodicPalindrome

section ReverseShiftPeriodic

variable {α : Type*}

/-- Predicate asserting that `u'` is a suffix of `u` and `w` is a prefix of `u' u^ω`. -/
def IsPrefixOfSuffixPeriodic (w u u' : List α) (hu : u ≠ []) : Prop :=
  u' <:+ u ∧
    ∀ i (hi : i < w.length),
      w[i] = if h : i < u'.length then u'[i] else List.periodicWord u hu (i - u'.length)

lemma isPrefixOfSuffixPeriodic_def (w u u' : List α) (hu : u ≠ []) :
    IsPrefixOfSuffixPeriodic w u u' hu =
      (u' <:+ u ∧
        ∀ i (hi : i < w.length),
          w[i] = if h : i < u'.length then u'[i] else List.periodicWord u hu (i - u'.length)) :=
  rfl

@[simp, grind =] lemma isPrefixOfSuffixPeriodic_iff {w u u' : List α} {hu : u ≠ []} :
    IsPrefixOfSuffixPeriodic w u u' hu ↔
      u' <:+ u ∧
        ∀ i (hi : i < w.length),
          w[i] = if h : i < u'.length then u'[i] else List.periodicWord u hu (i - u'.length) :=
  Iff.rfl

/-- Equivalence between `IsPrefixOfSuffixPeriodic w u u' hu` and slice representation inside
`u^ω` starting at offset `u.length - u'.length`. -/
theorem isPrefixOfSuffixPeriodic_iff_infSlice {w u u' : List α} {hu : u ≠ []} :
    IsPrefixOfSuffixPeriodic w u u' hu ↔
      u' <:+ u ∧ w = List.infSlice (List.periodicWord u hu) (u.length - u'.length) w.length := by
  rw [isPrefixOfSuffixPeriodic_iff]
  refine and_congr_right fun hsuf ↦ ?_
  rcases hsuf with ⟨l, hl⟩
  have hl_len : l.length = u.length - u'.length := by
    have := congrArg List.length hl
    simp only [List.length_append] at this
    omega
  have hu'_le : u'.length ≤ u.length := by
    have := congrArg List.length hl
    simp only [List.length_append] at this
    omega
  constructor
  · intro hforall
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_infSlice]
    have hwi := hforall i hi₁
    by_cases hiu' : i < u'.length
    · simp only [hiu', ↓reduceDIte] at hwi
      rw [hwi, List.periodicWord_of_lt _ _ (by omega)]
      have hget := congrArg (fun t : List α ↦ t[u.length - u'.length + i]?) hl
      have hlt₁ : u.length - u'.length + i < (l ++ u').length := by
        simp only [List.length_append]; omega
      have hlt₂ : u.length - u'.length + i < u.length := by omega
      rw [List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂, Option.some.injEq,
        List.getElem_append_right (by omega)] at hget
      convert hget using 2
      omega
    · simp only [hiu', ↓reduceDIte] at hwi
      rw [hwi]
      have hsum : u.length - u'.length + i = (i - u'.length) + u.length := by omega
      rw [hsum, List.periodicWord_add_length]
  · intro hinf i hi
    have hget := congrArg (fun t : List α ↦ t[i]?) hinf
    have hi₂ : i <
        (List.infSlice (List.periodicWord u hu) (u.length - u'.length) w.length).length := by
      simp only [List.length_infSlice]; exact hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂, Option.some.injEq,
      List.getElem_infSlice] at hget
    rw [hget]
    by_cases hiu' : i < u'.length
    · simp only [hiu', ↓reduceDIte]
      rw [List.periodicWord_of_lt _ _ (by omega)]
      have hgetu := congrArg (fun t : List α ↦ t[u.length - u'.length + i]?) hl
      have hlt₁ : u.length - u'.length + i < (l ++ u').length := by
        simp only [List.length_append]; omega
      have hlt₂ : u.length - u'.length + i < u.length := by omega
      rw [List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂, Option.some.injEq,
        List.getElem_append_right (by omega)] at hgetu
      simp only [show u.length - u'.length + i - l.length = i by omega] at hgetu
      exact hgetu.symm
    · simp only [hiu', ↓reduceDIte]
      have hsum : u.length - u'.length + i = (i - u'.length) + u.length := by omega
      rw [hsum, List.periodicWord_add_length]

/-- Counterexample showing that the length condition `u.length ≤ w.length` is necessary:
`w = [0]` is a prefix of `u^ω` and `(u.reverse)^ω` for `u = [0, 1, 2, 0]` (`|u| = 4`), yet
`¬ IsPalindromicPeriodicityOfPeriod w u.length` since `w.length = 1 < 4`. -/
lemma theorem_2_2_short_counterexample :
    let u : List (Fin 3) := [0, 1, 2, 0]
    let v : List (Fin 3) := u.reverse
    let u' : List (Fin 3) := []
    let v' : List (Fin 3) := []
    let w : List (Fin 3) := [0]
    ∀ (hu : u ≠ []) (hv : v ≠ []),
      IsPrefixOfSuffixPeriodic w u u' hu ∧
        IsPrefixOfSuffixPeriodic w v v' hv ∧
        ¬ IsPalindromicPeriodicityOfPeriod w u.length := by
  intro u v u' v' w hu hv
  refine ⟨?_, ?_, ?_⟩
  · rw [isPrefixOfSuffixPeriodic_iff]
    refine ⟨⟨u, by simp [u']⟩, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by simp [w] at hi; omega
    subst hi0
    simp only [u', List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
      List.periodicWord_def]
    rfl
  · rw [isPrefixOfSuffixPeriodic_iff]
    refine ⟨⟨v, by simp [v']⟩, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by simp [w] at hi; omega
    subst hi0
    simp only [v', List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
      List.periodicWord_def]
    rfl
  · rw [isPalindromicPeriodicityOfPeriod_iff]
    rintro ⟨p, s, hps, _, hlen, _⟩
    simp [w, u] at hlen

/-- Repaired version of the reverse-shift prefix theorem with explicit `twoR`: if `u ≠ []`,
`v = u.reverse`, `u.length ≤ w.length`, `w` is a prefix of `u' u^ω`, and `w` is a prefix of
`v' v^ω`, then `w` satisfies `IsPalindromicPeriodicityWith` at `twoR = normalizeOffset
(1 - (u.length - u'.length : ℤ) - (v.length - v'.length : ℤ)) u.length` with period `u.length`.
-/
theorem isPalindromicPeriodicityWith_of_prefix_periodic_reverse {w u v u' v' : List α}
    (hu : u ≠ []) (hv : v = u.reverse) (hv_ne : v ≠ []) (hlen : u.length ≤ w.length)
    (hpu : IsPrefixOfSuffixPeriodic w u u' hu) (hpv : IsPrefixOfSuffixPeriodic w v v' hv_ne) :
    IsPalindromicPeriodicityWith w
      (normalizeOffset (1 - ((u.length - u'.length : ℕ) : ℤ) -
        ((v.length - v'.length : ℕ) : ℤ)) u.length)
      u.length := by
  rw [isPrefixOfSuffixPeriodic_iff_infSlice] at hpu hpv
  rcases hpu with ⟨hsuf_u, hwu⟩
  rcases hpv with ⟨hsuf_v, hwv⟩
  set n := u.length
  set a := n - u'.length
  set b := v.length - v'.length
  have hn_pos : 0 < n := List.length_pos_of_ne_nil hu
  have hv_len : v.length = n := by rw [hv, List.length_reverse]
  have hper_w : List.HasBoundedPeriod w n := by
    refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hn_pos, hlen, fun i hi ↦ ?_⟩
    have hi₁ : i < w.length := by omega
    have hi₂ : i + n < w.length := hi
    have hget1 := congrArg (fun t : List α ↦ t[i]?) hwu
    have hget2 := congrArg (fun t : List α ↦ t[i + n]?) hwu
    have hi₁' : i < (List.infSlice (List.periodicWord u hu) a w.length).length := by
      simp only [List.length_infSlice]; exact hi₁
    have hi₂' : i + n < (List.infSlice (List.periodicWord u hu) a w.length).length := by
      simp only [List.length_infSlice]; exact hi₂
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₁', Option.some.injEq,
      List.getElem_infSlice] at hget1
    rw [List.getElem?_eq_getElem hi₂, List.getElem?_eq_getElem hi₂', Option.some.injEq,
      List.getElem_infSlice] at hget2
    rw [hget1, hget2, show a + (i + n) = (a + i) + n by omega, List.periodicWord_add_length]
  let twoR := normalizeOffset (1 - (a : ℤ) - (b : ℤ)) n
  have htwoR_1 : 1 ≤ twoR := normalizeOffset_pos hn_pos
  have htwoR_2 : twoR ≤ n := normalizeOffset_le hn_pos
  refine isPalindromicPeriodicityWith_of_hasPeriod_sum_mod htwoR_1 htwoR_2 hper_w
    fun i j hi hj hmod ↦ ?_
  have hw_i : w[i]'(by omega) = v[(b + i) % n]'(Nat.mod_lt _ hn_pos |>.trans_eq hv_len.symm) := by
    have hget := congrArg (fun t : List α ↦ t[i]?) hwv
    have hi' : i < (List.infSlice (List.periodicWord v hv_ne) b w.length).length := by
      simp only [List.length_infSlice]; omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi', Option.some.injEq,
      List.getElem_infSlice, List.periodicWord_def] at hget
    simpa only [hv_len] using hget
  have hw_j : w[j]'(by omega) = u[(a + j) % n]'(Nat.mod_lt _ hn_pos) := by
    have hget := congrArg (fun t : List α ↦ t[j]?) hwu
    have hj' : j < (List.infSlice (List.periodicWord u hu) a w.length).length := by
      simp only [List.length_infSlice]; omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj', Option.some.injEq,
      List.getElem_infSlice, List.periodicWord_def] at hget
    exact hget
  have hv_get : v[(b + i) % n]'(Nat.mod_lt _ hn_pos |>.trans_eq hv_len.symm) =
      u[n - 1 - (b + i) % n]'(by omega) := by
    have heq := List.getElem_reverse (l := u) (i := (b + i) % n)
      (by simp only [List.length_reverse]; exact Nat.mod_lt _ hn_pos)
    simpa only [← hv] using heq
  have hmod_twoR : ((twoR : ℤ) - 2) % (n : ℤ) = (-1 - (a : ℤ) - (b : ℤ)) % (n : ℤ) := by
    have hn_mod := normalizeOffset_mod (twoR := 1 - (a : ℤ) - (b : ℤ)) hn_pos
    have hsub := congrArg (fun x : ℤ ↦ (x - 2) % (n : ℤ)) hn_mod
    simpa only [twoR, Int.emod_sub_emod,
      show (1 : ℤ) - (a : ℤ) - (b : ℤ) - 2 = -1 - (a : ℤ) - (b : ℤ) by omega] using hsub
  have hidx_eq : (a + j) % n = n - 1 - (b + i) % n := by
    rw [hmod_twoR] at hmod
    have hb_lt : (b + i) % n < n := Nat.mod_lt (b + i) hn_pos
    have hb_div : (b + i) / n * n + (b + i) % n = b + i := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hb_z : (((b + i) / n : ℕ) : ℤ) * (n : ℤ) + (((b + i) % n : ℕ) : ℤ) =
        (b : ℤ) + (i : ℤ) := by exact_mod_cast hb_div
    have hmul : (-(1 + (((b + i) / n : ℕ) : ℤ))) * (n : ℤ) =
        -(n : ℤ) - (((b + i) / n : ℕ) : ℤ) * (n : ℤ) := by ring
    have hsub_z : (((a + j : ℕ) : ℤ) - ((n - 1 - (b + i) % n : ℕ) : ℤ)) % (n : ℤ) = 0 := by
      have hdiff : ((a + j : ℕ) : ℤ) - ((n - 1 - (b + i) % n : ℕ) : ℤ) =
          ((i : ℤ) + (j : ℤ)) + ((a : ℤ) + (b : ℤ) + 1) +
            (-(1 + (((b + i) / n : ℕ) : ℤ))) * (n : ℤ) := by
        rw [hmul]; omega
      rw [hdiff, Int.add_mul_emod_self_right, Int.add_emod, hmod, ← Int.add_emod,
        show -1 - (a : ℤ) - (b : ℤ) + ((a : ℤ) + (b : ℤ) + 1) = 0 by omega, Int.zero_emod]
    have heq_z : ((a + j : ℕ) : ℤ) % (n : ℤ) = ((n - 1 - (b + i) % n : ℕ) : ℤ) % (n : ℤ) := by
      rw [← Int.sub_add_cancel ((a + j : ℕ) : ℤ) ((n - 1 - (b + i) % n : ℕ) : ℤ),
        Int.add_emod, hsub_z, zero_add, Int.emod_emod]
    have hnat : (a + j) % n = (n - 1 - (b + i) % n) % n := by exact_mod_cast heq_z
    rwa [Nat.mod_eq_of_lt (show n - 1 - (b + i) % n < n by omega)] at hnat
  rw [hw_i, hv_get, hw_j]
  congr 1
  exact hidx_eq.symm

/-- Repaired reverse-shift prefix theorem: if `u ≠ []`, `v = u.reverse`, `u.length ≤ w.length`,
`w` is a prefix of `u' u^ω`, and `w` is a prefix of `v' v^ω`, then `w` is a palindromic periodicity
of period `u.length`. -/
theorem isPalindromicPeriodicityOfPeriod_of_prefix_periodic_reverse {w u v u' v' : List α}
    (hu : u ≠ []) (hv : v = u.reverse) (hv_ne : v ≠ []) (hlen : u.length ≤ w.length)
    (hpu : IsPrefixOfSuffixPeriodic w u u' hu) (hpv : IsPrefixOfSuffixPeriodic w v v' hv_ne) :
    IsPalindromicPeriodicityOfPeriod w u.length :=
  isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith.mpr
    ⟨_, isPalindromicPeriodicityWith_of_prefix_periodic_reverse hu hv hv_ne hlen hpu hpv⟩

end ReverseShiftPeriodic

section IntersectingPalindromes

variable {α : Type*}

private lemma isPalindromicPeriodicityOfPeriod_reverse {w : List α} {per : ℕ}
    (h : IsPalindromicPeriodicityOfPeriod w per) :
    IsPalindromicPeriodicityOfPeriod w.reverse per := by
  rw [isPalindromicPeriodicityOfPeriod_iff] at h ⊢
  rcases h with ⟨p, s, hlen, hne, hper_le, hp, hs, off, hw⟩
  have hsp_len : (s ++ p).length = per := by
    simpa only [List.length_append, Nat.add_comm] using hlen
  have hsp_ne : s ++ p ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    simp only [List.length_append, List.length_nil] at hl
    have := List.length_pos_of_ne_nil hne
    simp only [List.length_append] at this
    omega
  have hper_pos : 0 < per := by rw [← hsp_len]; exact List.length_pos_of_ne_nil hsp_ne
  let r := (off + w.length - 1) % per
  let off' := per - 1 - r
  refine ⟨s, p, hsp_len, hsp_ne,
    by simpa only [List.length_reverse] using hper_le, hs, hp, off', ?_⟩
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi_w : i < w.length := by simpa only [List.length_reverse] using hi₁
  rw [List.getElem_reverse, List.getElem_infSlice, List.periodicWord_def]
  have hget := congrArg (fun t : List α ↦ t[w.length - 1 - i]?) hw
  have hmir : w.length - 1 - i < w.length := by omega
  have hmir' : w.length - 1 - i <
      (List.infSlice (List.periodicWord (p ++ s) hne) off w.length).length := by
    simp only [List.length_infSlice]; exact hmir
  rw [List.getElem?_eq_getElem hmir, List.getElem?_eq_getElem hmir', Option.some.injEq,
    List.getElem_infSlice, List.periodicWord_def] at hget
  rw [hget]
  have hrev_ps : (p ++ s).reverse = s ++ p := by
    rw [List.reverse_append, hp.reverse_eq, hs.reverse_eq]
  have hidx_sp : (off' + i) % (s ++ p).length < (p ++ s).reverse.length := by
    rw [hrev_ps]; exact Nat.mod_lt _ (by rw [hsp_len]; exact hper_pos)
  have hget_rev := List.getElem_reverse (l := p ++ s) (i := (off' + i) % (s ++ p).length) hidx_sp
  simp only [hrev_ps] at hget_rev
  rw [hget_rev]
  congr 1
  rw [hlen, hsp_len]
  have hr_lt : r < per := Nat.mod_lt _ hper_pos
  have hmod_lt : (off' + i) % per < per := Nat.mod_lt _ hper_pos
  have hsum_z : (((per - 1 - (off' + i) % per : ℕ) : ℤ) % (per : ℤ)) =
      (((off + (w.length - 1 - i) : ℕ) : ℤ) % (per : ℤ)) := by
    have hmod_cast : (((off' + i) % per : ℕ) : ℤ) = ((off' + i : ℕ) : ℤ) % (per : ℤ) := by
      rw [Int.natCast_mod]
    have h1 : ((per - 1 - (off' + i) % per : ℕ) : ℤ) % (per : ℤ) =
        ((per : ℤ) - 1 - (((off' + i : ℕ) : ℤ) % (per : ℤ))) % (per : ℤ) := by
      congr 1; omega
    have h2 : ((per : ℤ) - 1 - (((off' + i : ℕ) : ℤ) % (per : ℤ))) % (per : ℤ) =
        ((per : ℤ) - 1 - ((off' + i : ℕ) : ℤ)) % (per : ℤ) := by
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have h3 : ((per : ℤ) - 1 - ((off' + i : ℕ) : ℤ)) % (per : ℤ) =
        ((r : ℤ) - (i : ℤ)) % (per : ℤ) := by
      congr 1; dsimp only [off']; omega
    have hr_cast : (r : ℤ) = ((off + w.length - 1 : ℕ) : ℤ) % (per : ℤ) := by
      dsimp only [r]; rw [Int.natCast_mod]
    have h4 : ((r : ℤ) - (i : ℤ)) % (per : ℤ) =
        ((off + (w.length - 1 - i) : ℕ) : ℤ) % (per : ℤ) := by
      rw [hr_cast, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      congr 1
      have : 1 ≤ w.length := by omega
      omega
    exact h1.trans (h2.trans (h3.trans h4))
  have hmod_nat : (per - 1 - (off' + i) % per) % per = (off + (w.length - 1 - i)) % per := by
    omega
  rw [Nat.mod_eq_of_lt (show per - 1 - (off' + i) % per < per by omega)] at hmod_nat
  exact hmod_nat.symm

private lemma isPalindromicPeriodicityOfPeriod_of_infix {u v : List α} {per : ℕ}
    (h : IsPalindromicPeriodicityOfPeriod u per) (huv : v <:+: u) (hlen : per ≤ v.length) :
    IsPalindromicPeriodicityOfPeriod v per := by
  rw [isPalindromicPeriodicityOfPeriod_iff] at h ⊢
  rcases h with ⟨p, s, hlen_ps, hne, _, hp, hs, off, hu⟩
  rcases huv with ⟨l₁, l₂, hl⟩
  refine ⟨p, s, hlen_ps, hne, hlen, hp, hs, off + l₁.length, ?_⟩
  have hv_eq : v = (u.drop l₁.length).take v.length := by
    rw [← hl, List.append_assoc, List.drop_left, List.take_left]
  have hv_len : l₁.length + v.length ≤ u.length := by
    have := congrArg List.length hl
    simp only [List.length_append] at this
    omega
  conv_lhs =>
    rw [hv_eq, hu, List.infSlice_drop, List.infSlice_take,
      Nat.min_eq_left (by omega : v.length ≤ u.length - l₁.length)]

/-- Unified ordered intersecting-palindromes theorem: if `a₁ < b₁`, `a₂ < b₂`, `b₂ ≤ w.length`,
`a₁ ≤ a₂ ≤ b₁ ≤ b₂`, `(w.drop a₁).take (b₁ - a₁)` and `(w.drop a₂).take (b₂ - a₂)` are
palindromes, and `a₁ + 1 + b₁ < a₂ + 1 + b₂`, then `(w.drop a₁).take (b₂ - a₁)` satisfies
`IsPalindromicPeriodicityWith` with period `per = (a₂ + b₂) - (a₁ + b₁)` and offset
`(b₁ - a₁) % per + 1`. -/
theorem isPalindromicPeriodicityWith_union_ordered {w : List α} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) (hb₂ : b₂ ≤ w.length)
    (ha₁₂ : a₁ ≤ a₂) (ha₂b₁ : a₂ ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    (hP₁ : ((w.drop a₁).take (b₁ - a₁)).Palindrome)
    (hP₂ : ((w.drop a₂).take (b₂ - a₂)).Palindrome)
    (hc : (a₁ : ℤ) + 1 + (b₁ : ℤ) < (a₂ : ℤ) + 1 + (b₂ : ℤ)) :
    IsPalindromicPeriodicityWith ((w.drop a₁).take (b₂ - a₁))
      ((b₁ - a₁) % ((a₂ + b₂) - (a₁ + b₁)) + 1) ((a₂ + b₂) - (a₁ + b₁)) := by
  let u := (w.drop a₁).take (b₂ - a₁)
  let per := (a₂ + b₂) - (a₁ + b₁)
  let r := (b₁ - a₁) % per
  change IsPalindromicPeriodicityWith u (r + 1) per
  have hu_len : u.length = b₂ - a₁ := by
    simp only [u, List.length_take, List.length_drop]; omega
  have hper_pos : 0 < per := by dsimp only [per]; omega
  have hper_le_u : per ≤ u.length := by dsimp only [per]; rw [hu_len]; omega
  have hu_get : ∀ i (hi : i < b₂ - a₁),
      u[i]'(by rw [hu_len]; exact hi) = w[a₁ + i]'(by omega) := fun i hi ↦ by
    simp only [u, List.getElem_take, List.getElem_drop]
  have hper_u : List.HasBoundedPeriod u per := by
    refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hper_pos, hper_le_u, fun i hi ↦ ?_⟩
    rw [hu_len] at hi
    have hi_b₁ : a₁ + i < b₁ := by dsimp only [per] at hi; omega
    have h1 := getElem_eq_of_palindrome_slice hP₁ (i := a₁ + i) (by omega) hi_b₁ (by omega)
    have h2 := getElem_eq_of_palindrome_slice hP₂ (i := a₁ + b₁ - 1 - (a₁ + i))
      (by dsimp only [per] at hi; omega) (by dsimp only [per] at hi; omega) hb₂
    rw [hu_get i (by omega), hu_get (i + per) (by omega)]
    convert h1.trans h2 using 2
    dsimp only [per]
    omega
  have hr_lt : r < per := Nat.mod_lt (b₁ - a₁) hper_pos
  have hr_sub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
  rw [isPalindromicPeriodicityWith_iff, hr_sub]
  refine ⟨by omega, by omega, hper_le_u, ?_, ?_, hper_u⟩
  · have htake_len : (u.take r).length = r := by
      simp only [List.length_take, hu_len]; omega
    rw [List.palindrome_iff_forall_getElem]
    intro i hi
    rw [htake_len] at hi
    simp only [htake_len, List.getElem_take]
    by_cases hle : per ≤ b₁ - a₁
    · have hq : 1 ≤ (b₁ - a₁) / per := Nat.div_pos hle hper_pos
      have hdiv : per * ((b₁ - a₁) / per) + r = b₁ - a₁ := Nat.div_add_mod (b₁ - a₁) per
      have hm_lt : b₁ - a₁ - 1 - i < b₁ - a₁ := by omega
      have hpal := getElem_eq_of_palindrome_slice hP₁ (i := a₁ + i) (by omega) (by omega) (by omega)
      have hmod : (b₁ - a₁ - 1 - i) % per = (r - 1 - i) % per := by
        rw [show b₁ - a₁ - 1 - i = (r - 1 - i) + ((b₁ - a₁) / per) * per by
          rw [Nat.mul_comm] at hdiv; omega, Nat.add_mul_mod_self_right]
      have hper_eq := hper_u.getElem_eq_of_mod_eq
        (i := b₁ - a₁ - 1 - i) (j := r - 1 - i) (by rw [hu_len]; omega) (by rw [hu_len]; omega)
        hmod
      rw [hu_get i (by omega)]
      have hpal' : w[a₁ + i]'(by omega) = u[b₁ - a₁ - 1 - i]'(by rw [hu_len]; omega) := by
        rw [hu_get (b₁ - a₁ - 1 - i) (by omega)]
        convert hpal using 2
        omega
      exact hpal'.trans hper_eq
    · have hr_eq : r = b₁ - a₁ := Nat.mod_eq_of_lt (by omega)
      have hpal := getElem_eq_of_palindrome_slice hP₁ (i := a₁ + i) (by omega) (by omega) (by omega)
      rw [hu_get i (by omega), hu_get (r - 1 - i) (by omega)]
      convert hpal using 2
      omega
  · have hslen : ((u.drop r).take (per - r)).length = per - r := by
      simp only [List.length_take, List.length_drop, hu_len]; omega
    rw [List.palindrome_iff_forall_getElem]
    intro i hi
    rw [hslen] at hi
    simp only [hslen, List.getElem_take, List.getElem_drop]
    by_cases hle : per ≤ b₁ - a₁
    · have hq : 1 ≤ (b₁ - a₁) / per := Nat.div_pos hle hper_pos
      have hdiv : per * ((b₁ - a₁) / per) + r = b₁ - a₁ := Nat.div_add_mod (b₁ - a₁) per
      have hm_lt : b₁ - a₁ - 1 - (r + i) < b₁ - a₁ := by omega
      have hpal := getElem_eq_of_palindrome_slice hP₁ (i := a₁ + (r + i)) (by omega) (by omega)
        (by omega)
      have hmod : (b₁ - a₁ - 1 - (r + i)) % per = (r + (per - r - 1 - i)) % per := by
        rw [show b₁ - a₁ - 1 - (r + i) =
            (r + (per - r - 1 - i)) + ((b₁ - a₁) / per - 1) * per by
          have hmul_sub : ((b₁ - a₁) / per - 1) * per + per = ((b₁ - a₁) / per) * per := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
          rw [Nat.mul_comm] at hdiv
          omega,
          Nat.add_mul_mod_self_right]
      have hper_eq := hper_u.getElem_eq_of_mod_eq
        (i := b₁ - a₁ - 1 - (r + i)) (j := r + (per - r - 1 - i))
        (by rw [hu_len]; omega) (by rw [hu_len]; omega) hmod
      rw [hu_get (r + i) (by omega)]
      have hpal' : w[a₁ + (r + i)]'(by omega) =
          u[b₁ - a₁ - 1 - (r + i)]'(by rw [hu_len]; omega) := by
        rw [hu_get (b₁ - a₁ - 1 - (r + i)) (by omega)]
        convert hpal using 2
        omega
      exact hpal'.trans hper_eq
    · have hr_eq : r = b₁ - a₁ := Nat.mod_eq_of_lt (by omega)
      have h1 : a₂ ≤ a₁ + (r + i) := by omega
      have h2 : a₁ + (r + i) < b₂ := by dsimp only [per] at hi; omega
      have hpal := getElem_eq_of_palindrome_slice hP₂ (i := a₁ + (r + i)) h1 h2 hb₂
      rw [hu_get (r + i) (by omega), hu_get (r + (per - r - 1 - i)) (by omega)]
      convert hpal using 2
      dsimp only [per]
      omega

private lemma palindrome_centered_sub {w : List α} {a b s l : ℕ}
    (hpal : ((w.drop a).take (b - a)).Palindrome)
    (hsl : s + l ≤ b) (hb : b ≤ w.length) (hsym : 2 * s + l = a + b) :
    ((w.drop s).take l).Palindrome := by
  rw [List.palindrome_iff_forall_getElem]
  have hlen : ((w.drop s).take l).length = l := by
    simp only [List.length_take, List.length_drop]; omega
  intro i hi
  rw [hlen] at hi
  simp only [hlen, List.getElem_take, List.getElem_drop]
  have heq := getElem_eq_of_palindrome_slice hpal (i := s + i) (by omega) (by omega) hb
  convert heq using 2
  omega

private lemma take_drop_append_take_drop {w : List α} {a₁ b₂ s l₁ l₂ : ℕ}
    (ha₁s : a₁ ≤ s) (hsl : s + (l₁ + l₂) ≤ b₂) :
    (w.drop s).take l₁ ++ (w.drop (s + l₁)).take l₂ =
      (((w.drop a₁).take (b₂ - a₁)).drop (s - a₁)).take (l₁ + l₂) := by
  symm
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.add_sub_cancel' ha₁s,
    Nat.min_eq_left (by omega : l₁ + l₂ ≤ b₂ - a₁ - (s - a₁)),
    List.take_add, List.drop_drop]

/-- Intersecting palindromes containing each other's centers: their union
`(w.drop a₁).take (b₂ - a₁)` is a palindromic periodicity of period `(a₂ + b₂) - (a₁ + b₁)`. -/
theorem isPalindromicPeriodicityOfPeriod_union_containing_centers {w : List α} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) (hb₂ : b₂ ≤ w.length) (ha₁₂ : a₁ ≤ a₂) (hb₁₂ : b₁ ≤ b₂)
    (hP₁ : ((w.drop a₁).take (b₁ - a₁)).Palindrome)
    (hP₂ : ((w.drop a₂).take (b₂ - a₂)).Palindrome)
    (hc : (a₁ : ℤ) + 1 + (b₁ : ℤ) < (a₂ : ℤ) + 1 + (b₂ : ℤ))
    (hc₁_in : FactorContainsCenter (a₂ + 1) b₂ ((a₁ : ℤ) + 1 + (b₁ : ℤ)))
    (hc₂_in : FactorContainsCenter (a₁ + 1) b₁ ((a₂ : ℤ) + 1 + (b₂ : ℤ))) :
    IsPalindromicPeriodicityOfPeriod ((w.drop a₁).take (b₂ - a₁)) ((a₂ + b₂) - (a₁ + b₁)) := by
  rw [factorContainsCenter_iff] at hc₁_in hc₂_in
  have ha₂b₁ : a₂ ≤ b₁ := by omega
  let per := (a₂ + b₂) - (a₁ + b₁)
  let u := (w.drop a₁).take (b₂ - a₁)
  have hu_len : u.length = b₂ - a₁ := by
    simp only [u, List.length_take, List.length_drop]; omega
  have hper_u : List.HasBoundedPeriod u per :=
    (isPalindromicPeriodicityWith_union_ordered ha₁ ha₂ hb₂ ha₁₂ ha₂b₁ hb₁₂ hP₁ hP₂ hc).hasPeriod
  by_cases hper1 : per = 1
  · refine isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper_u (start := 0)
      (by rw [hu_len]; omega) ?_
    refine ⟨(u.drop 0).take 1, [], ?_, List.Palindrome.nil, ?_⟩
    · rw [List.drop_zero]
      exact List.palindrome_of_length_le_one (List.length_take_le 1 u)
    · rw [List.append_nil]
      change (u.drop 0).take 1 = (u.drop 0).take per
      rw [hper1]
  · have hper2 : 2 ≤ per := by have := hper_u.pos; omega
    rcases Nat.even_or_odd (a₁ + b₁) with ⟨m, hm⟩ | ⟨m, hm⟩
    · let s := (w.drop (m - 1)).take 2
      let t := (w.drop (m + 1)).take (per - 2)
      have hs : s.Palindrome := palindrome_centered_sub hP₁ (by omega) (by omega) (by omega)
      have ht : t.Palindrome := palindrome_centered_sub hP₂ (by omega) hb₂ (by omega)
      have hst : s ++ t = (u.drop (m - 1 - a₁)).take per := by
        have hsum : 2 + (per - 2) = per := by omega
        have heq := take_drop_append_take_drop (w := w) (a₁ := a₁) (b₂ := b₂)
          (s := m - 1) (l₁ := 2) (l₂ := per - 2) (by omega) (by omega)
        rwa [hsum, show m - 1 + 2 = m + 1 by omega] at heq
      exact isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper_u (by rw [hu_len]; omega)
        ⟨s, t, hs, ht, hst⟩
    · let s := (w.drop m).take 1
      let t := (w.drop (m + 1)).take (per - 1)
      have hs : s.Palindrome :=
        List.palindrome_of_length_le_one ((List.length_take_le 1 _))
      have ht : t.Palindrome := palindrome_centered_sub hP₂ (by omega) hb₂ (by omega)
      have hst : s ++ t = (u.drop (m - a₁)).take per := by
        have hsum : 1 + (per - 1) = per := by omega
        have heq := take_drop_append_take_drop (w := w) (a₁ := a₁) (b₂ := b₂)
          (s := m) (l₁ := 1) (l₂ := per - 1) (by omega) (by omega)
        rwa [hsum] at heq
      exact isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper_u (by rw [hu_len]; omega)
        ⟨s, t, hs, ht, hst⟩

/-- Consecutive half-integer centers `m - 1/2` (`twoC₁ = 2 * m - 1`) and `m + 1/2`
(`twoC₂ = 2 * m + 1`) force period `1` (in addition to period `2`) on the union of two
intersecting palindromes containing each other's centers. -/
theorem hasPeriod_one_of_consecutive_half_centers {w : List α} {a₁ b₁ a₂ b₂ m : ℕ}
    (hm : 1 ≤ m) (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) (hb₂ : b₂ ≤ w.length)
    (ha₁₂ : a₁ ≤ a₂) (hb₁₂ : b₁ ≤ b₂)
    (hP₁ : ((w.drop a₁).take (b₁ - a₁)).Palindrome)
    (hP₂ : ((w.drop a₂).take (b₂ - a₂)).Palindrome)
    (htwoC₁ : (a₁ : ℤ) + 1 + (b₁ : ℤ) = 2 * (m : ℤ) - 1)
    (htwoC₂ : (a₂ : ℤ) + 1 + (b₂ : ℤ) = 2 * (m : ℤ) + 1)
    (hc₁_in : FactorContainsCenter (a₂ + 1) b₂ ((a₁ : ℤ) + 1 + (b₁ : ℤ)))
    (hc₂_in : FactorContainsCenter (a₁ + 1) b₁ ((a₂ : ℤ) + 1 + (b₂ : ℤ))) :
    List.HasBoundedPeriod ((w.drop a₁).take (b₂ - a₁)) 1 := by
  have h2_eq : (a₂ + b₂) - (a₁ + b₁) = 2 := by omega
  have hpal2 : IsPalindromicPeriodicityOfPeriod ((w.drop a₁).take (b₂ - a₁)) 2 := by
    rw [← h2_eq]
    exact isPalindromicPeriodicityOfPeriod_union_containing_centers ha₁ ha₂ hb₂ ha₁₂ hb₁₂
      hP₁ hP₂ (by omega) hc₁_in hc₂_in
  rw [factorContainsCenter_iff] at hc₁_in hc₂_in
  obtain ⟨twoR, hper2⟩ :=
    isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith.mp hpal2
  let u := (w.drop a₁).take (b₂ - a₁)
  have hu2 : List.HasBoundedPeriod u 2 := hper2.hasPeriod
  change List.HasBoundedPeriod u 1
  have hu_len : u.length = b₂ - a₁ := by simp only [u, List.length_take, List.length_drop]; omega
  have hb₁_ge : m + 1 ≤ b₁ := by omega
  have ha₁_le : a₁ ≤ m - 3 := by omega
  have hm3 : 3 ≤ m := by omega
  have hlen_ge : 2 ≤ u.length := by rw [hu_len]; omega
  have hk_lt : m - 2 - a₁ + 1 < u.length := by rw [hu_len]; omega
  have heq_consec : u[m - 2 - a₁]'(by omega) = u[m - 2 - a₁ + 1]'hk_lt := by
    simp only [u, List.getElem_take, List.getElem_drop]
    have hpal := getElem_eq_of_palindrome_slice hP₁ (i := m - 2) (by omega) (by omega) (by omega)
    convert hpal using 2 <;> omega
  have heq01 : u[0]'(by omega) = u[1]'(by omega) := by
    have h0 := hu2.getElem_eq_of_mod_eq (i := m - 2 - a₁) (j := (m - 2 - a₁) % 2)
      (by omega) (Nat.mod_lt _ (by omega) |>.trans_le hlen_ge) (by rw [Nat.mod_mod])
    have h1 := hu2.getElem_eq_of_mod_eq (i := m - 2 - a₁ + 1) (j := (m - 2 - a₁ + 1) % 2)
      hk_lt (Nat.mod_lt _ (by omega) |>.trans_le hlen_ge) (by rw [Nat.mod_mod])
    have h_pair := h0.symm.trans (heq_consec.trans h1)
    have hmod : (m - 2 - a₁) % 2 = 0 ∨ (m - 2 - a₁) % 2 = 1 := by omega
    rcases hmod with hm0 | hm1
    · have hm1' : (m - 2 - a₁ + 1) % 2 = 1 := by omega
      simpa only [hm0, hm1'] using h_pair
    · have hm1' : (m - 2 - a₁ + 1) % 2 = 0 := by omega
      simpa only [hm1, hm1'] using h_pair.symm
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨by omega, by omega, fun i hi ↦ ?_⟩
  have hwi := hu2.getElem_eq_mod i (by omega)
  have hwi1 := hu2.getElem_eq_mod (i + 1) hi
  change u[i]'(by omega) = u[i + 1]'hi
  rw [hwi, hwi1]
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have h1' : (i + 1) % 2 = 1 := by omega
    simp only [h0, h1']
    exact heq01
  · have h0' : (i + 1) % 2 = 0 := by omega
    simp only [h1, h0']
    exact heq01.symm

/-- Witness that consecutive integer centers (`c₁ = 2`, `c₂ = 3`, i.e., `twoC₁ = 4`, `twoC₂ = 6`)
need only give period `2` and not period `1`: in `w = [0, 1, 0, 1, 0]`, `P₁ = (w.drop 0).take 3` and
`P₂ = (w.drop 1).take 3` have union `[0, 1, 0, 1]`, which has period `2` and not `1`. -/
lemma hasPeriod_two_not_one_consecutive_int_centers_witness :
    let w : List (Fin 2) := [0, 1, 0, 1, 0]
    let u := (w.drop 0).take 4
    ((w.drop 0).take 3).Palindrome ∧ ((w.drop 1).take 3).Palindrome ∧
      FactorContainsCenter 2 4 4 ∧ FactorContainsCenter 1 3 6 ∧
      List.HasBoundedPeriod u 2 ∧ ¬ List.HasBoundedPeriod u 1 := by
  simp only [factorContainsCenter_iff]
  decide

/-- Counterexamples demonstrating the swapped period formulas and boundary typos in the
nested-palindrome corollary: on `w = [0, 1, 0, 1, 0, 1, 0]` (`n = 7`),
(1) for `k = 3, l = 3` (`twoC₁ = 8 < twoC₂ = 10`), `(n : ℤ) - l - 2 * k < 0` and
`(w.drop k).take (n - 2 * k)` has length `1 < 2`, so it is not a palindromic periodicity of
period `Int.natAbs (twoC₂ - twoC₁) = 2`;
(2) for `k = 1, l = 3` (`twoC₂ = 6 < twoC₁ = 8`), `(2 * (k : ℤ) + l) - n < 0` and the
printed boundary `(n : ℤ) + 1 - n - l ≤ 0`. -/
lemma corollary_2_5_counterexamples :
    let w : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0]
    let n := w.length
    (w.Palindrome ∧ ((w.drop 3).take 3).Palindrome ∧
      FactorContainsCenter 4 6 (1 + (n : ℤ)) ∧
      FactorContainsCenter 1 7 (2 * (3 : ℤ) + 3 + 1) ∧
      (1 + (n : ℤ) < 2 * (3 : ℤ) + 3 + 1) ∧
      ((n : ℤ) - 3 - 2 * 3 < 0) ∧
      ((w.drop 3).take (n - 2 * 3)).length < 2 ∧
      ¬ IsPalindromicPeriodicityOfPeriod ((w.drop 3).take (n - 2 * 3))
        (Int.natAbs ((2 * (3 : ℤ) + 3 + 1) - (1 + (n : ℤ))))) ∧
    (w.Palindrome ∧ ((w.drop 1).take 3).Palindrome ∧
      FactorContainsCenter 2 4 (1 + (n : ℤ)) ∧
      FactorContainsCenter 1 7 (2 * (1 : ℤ) + 3 + 1) ∧
      (2 * (1 : ℤ) + 3 + 1 < 1 + (n : ℤ)) ∧
      ((2 * (1 : ℤ) + 3) - (n : ℤ) < 0) ∧
      ((n : ℤ) + 1 - (n : ℤ) - 3 ≤ 0)) := by
  simp only [factorContainsCenter_iff]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  rw [isPalindromicPeriodicityOfPeriod_iff]
  rintro ⟨p, s, hps, _, hlen, _⟩
  simp at hlen

/-- Repaired nested-palindrome corollary (left-shifted case `c₂ < c₁`, i.e. `2 * k + l < n`):
`(w.drop k).take (n - 2 * k)` is a palindromic periodicity of period `n - l - 2 * k`. -/
theorem isPalindromicPeriodicityOfPeriod_nested_left {w : List α} {n k l : ℕ}
    (hw_len : w.length = n) (hpal : w.Palindrome) (hk : 1 ≤ k) (hkl : k + l < n) (hl : 1 ≤ l)
    (hpal_sub : ((w.drop k).take l).Palindrome)
    (hc_lo : 2 * (k + 1) ≤ 1 + n) (hc_hi : 1 + n ≤ 2 * (k + l))
    (hlt : 2 * k + l < n) :
    IsPalindromicPeriodicityOfPeriod ((w.drop k).take (n - 2 * k)) (n - l - 2 * k) := by
  have hpal_nest : ((w.drop k).take ((n - k) - k)).Palindrome := by
    rw [List.palindrome_iff_forall_getElem]
    have hslen : ((w.drop k).take ((n - k) - k)).length = (n - k) - k := by
      simp only [List.length_take, List.length_drop]; omega
    intro i hi
    rw [hslen] at hi
    simp only [hslen, List.getElem_take, List.getElem_drop]
    convert hpal.getElem_eq_sub (i := k + i) (by omega) using 2
    omega
  have h := isPalindromicPeriodicityOfPeriod_union_containing_centers
    (w := w) (a₁ := k) (b₁ := k + l) (a₂ := k) (b₂ := n - k)
    (by omega) (by omega) (by omega) le_rfl (by omega)
    (by simpa only [Nat.add_sub_cancel_left] using hpal_sub) hpal_nest
    (by omega)
    (factorContainsCenter_iff.mpr ⟨by omega, by omega⟩)
    (factorContainsCenter_iff.mpr ⟨by omega, by omega⟩)
  rw [show (n - k) - k = n - 2 * k by omega,
    show (k + (n - k)) - (k + (k + l)) = n - l - 2 * k by omega] at h
  exact h

/-- Repaired nested-palindrome corollary (right-shifted case `c₁ < c₂`, i.e. `n < 2 * k + l`):
both the symmetric nested palindrome `(w.drop (n - k - l)).take (2 * k + 2 * l - n)` and the
original factor `(w.drop k).take l` are palindromic periodicities of period `2 * k + l - n`. -/
theorem isPalindromicPeriodicityOfPeriod_nested_right {w : List α} {n k l : ℕ}
    (hw_len : w.length = n) (hpal : w.Palindrome) (hk : 1 ≤ k) (hkl : k + l < n) (hl : 1 ≤ l)
    (hpal_sub : ((w.drop k).take l).Palindrome)
    (hc_lo : 2 * (k + 1) ≤ 1 + n) (hc_hi : 1 + n ≤ 2 * (k + l))
    (hlt : n < 2 * k + l) :
    IsPalindromicPeriodicityOfPeriod ((w.drop (n - k - l)).take (2 * k + 2 * l - n))
        (2 * k + l - n) ∧
      IsPalindromicPeriodicityOfPeriod ((w.drop k).take l) (2 * k + l - n) := by
  have hpal_mid : ((w.drop (n - k - l)).take ((k + l) - (n - k - l))).Palindrome := by
    rw [List.palindrome_iff_forall_getElem]
    have hslen : ((w.drop (n - k - l)).take ((k + l) - (n - k - l))).length =
        (k + l) - (n - k - l) := by
      simp only [List.length_take, List.length_drop]; omega
    intro i hi
    rw [hslen] at hi
    simp only [hslen, List.getElem_take, List.getElem_drop]
    convert hpal.getElem_eq_sub (i := (n - k - l) + i) (by omega) using 2
    omega
  have h := isPalindromicPeriodicityOfPeriod_union_containing_centers
    (w := w) (a₁ := n - k - l) (b₁ := k + l) (a₂ := k) (b₂ := k + l)
    (by omega) (by omega) (by omega) (by omega) le_rfl hpal_mid
    (by simpa only [Nat.add_sub_cancel_left] using hpal_sub)
    (by omega)
    (factorContainsCenter_iff.mpr ⟨by omega, by omega⟩)
    (factorContainsCenter_iff.mpr ⟨by omega, by omega⟩)
  rw [show (k + l) - (n - k - l) = 2 * k + 2 * l - n by omega,
    show (k + (k + l)) - ((n - k - l) + (k + l)) = 2 * k + l - n by omega] at h
  have hsub_infix : (w.drop k).take l <:+: (w.drop (n - k - l)).take (2 * k + 2 * l - n) := by
    refine ⟨((w.drop (n - k - l)).take (2 * k + l - n)), [], ?_⟩
    rw [List.append_nil]
    have h1 : (w.drop (n - k - l)).take (2 * k + 2 * l - n) =
        (w.drop (n - k - l)).take ((2 * k + l - n) + l) := by
      congr 1; omega
    rw [h1, List.take_add, List.drop_drop, show n - k - l + (2 * k + l - n) = k by omega]
  have hper_le_l : 2 * k + l - n ≤ ((w.drop k).take l).length := by
    simp only [List.length_take, List.length_drop]; omega
  exact ⟨h, isPalindromicPeriodicityOfPeriod_of_infix h hsub_infix hper_le_l⟩

/-- Intersecting palindromes when at least one does not contain the other's center (ordered case
`twoC₁ < twoC₂`): their union `(w.drop a₁).take (b₂ - a₁)` is a palindromic periodicity of period
`(a₂ + b₂) - (a₁ + b₁)`. -/
theorem isPalindromicPeriodicityOfPeriod_union_not_both_centers {w : List α} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) (hb₂ : b₂ ≤ w.length)
    (ha₁₂ : a₁ ≤ a₂) (ha₂b₁ : a₂ ≤ b₁) (hb₁₂ : b₁ ≤ b₂)
    (hP₁ : ((w.drop a₁).take (b₁ - a₁)).Palindrome)
    (hP₂ : ((w.drop a₂).take (b₂ - a₂)).Palindrome)
    (hc : (a₁ : ℤ) + 1 + (b₁ : ℤ) < (a₂ : ℤ) + 1 + (b₂ : ℤ))
    (hnot : ¬ FactorContainsCenter (a₁ + 1) b₁ ((a₂ : ℤ) + 1 + (b₂ : ℤ)) ∨
      ¬ FactorContainsCenter (a₂ + 1) b₂ ((a₁ : ℤ) + 1 + (b₁ : ℤ))) :
    IsPalindromicPeriodicityOfPeriod ((w.drop a₁).take (b₂ - a₁)) ((a₂ + b₂) - (a₁ + b₁)) := by
  let u := (w.drop a₁).take (b₂ - a₁)
  let per := (a₂ + b₂) - (a₁ + b₁)
  let x := ((w.drop a₂).take (b₁ - a₂)).reverse
  have hu_len : u.length = b₂ - a₁ := by
    simp only [u, List.length_take, List.length_drop]; omega
  have hx_len : x.length = b₁ - a₂ := by
    simp only [x, List.length_reverse, List.length_take, List.length_drop]; omega
  have hP₁_split : (w.drop a₁).take (b₁ - a₁) =
      (w.drop a₁).take (a₂ - a₁) ++ (w.drop a₂).take (b₁ - a₂) := by
    rw [show b₁ - a₁ = (a₂ - a₁) + (b₁ - a₂) by omega, List.take_add, List.drop_drop,
      Nat.add_sub_cancel' ha₁₂]
  have hP₂_split : (w.drop a₂).take (b₂ - a₂) =
      (w.drop a₂).take (b₁ - a₂) ++ (w.drop b₁).take (b₂ - b₁) := by
    rw [show b₂ - a₂ = (b₁ - a₂) + (b₂ - b₁) by omega, List.take_add, List.drop_drop,
      Nat.add_sub_cancel' ha₂b₁]
  have hx_pref_P₁ : x <+: (w.drop a₁).take (b₁ - a₁) := by
    have hsuf : (w.drop a₂).take (b₁ - a₂) <:+ (w.drop a₁).take (b₁ - a₁) :=
      ⟨(w.drop a₁).take (a₂ - a₁), hP₁_split.symm⟩
    have hrev := hsuf.reverse
    rwa [hP₁.reverse_eq] at hrev
  have hx_suff_P₂ : x <:+ (w.drop a₂).take (b₂ - a₂) := by
    have hpref : (w.drop a₂).take (b₁ - a₂) <+: (w.drop a₂).take (b₂ - a₂) :=
      ⟨(w.drop b₁).take (b₂ - b₁), hP₂_split.symm⟩
    have hrev := hpref.reverse
    rwa [hP₂.reverse_eq] at hrev
  have hx_pref : x <+: u := by
    refine hx_pref_P₁.trans ⟨(w.drop b₁).take (b₂ - b₁), ?_⟩
    dsimp only [u]
    rw [show b₂ - a₁ = (b₁ - a₁) + (b₂ - b₁) by omega, List.take_add, List.drop_drop,
      Nat.add_sub_cancel' (ha₁₂.trans ha₂b₁)]
  have hx_suff : x <:+ u := by
    refine hx_suff_P₂.trans ⟨(w.drop a₁).take (a₂ - a₁), ?_⟩
    dsimp only [u]
    rw [show b₂ - a₁ = (a₂ - a₁) + (b₂ - a₂) by omega, List.take_add, List.drop_drop,
      Nat.add_sub_cancel' ha₁₂]
  have hper_u : List.HasBoundedPeriod u per := by
    have hb := border_hasPeriod hx_pref hx_suff (by rw [hx_len, hu_len]; omega)
    rwa [hu_len, hx_len, show b₂ - a₁ - (b₁ - a₂) = per by omega] at hb
  rcases hnot with h1 | h2
  · rw [factorContainsCenter_iff, not_and_or] at h1
    have hle2 : 2 * b₁ ≤ a₂ + b₂ := by omega
    let p := (w.drop a₁).take (b₁ - a₁)
    let s := (w.drop b₁).take (a₂ + b₂ - 2 * b₁)
    have hs : s.Palindrome := palindrome_centered_sub hP₂ (by omega) hb₂ (by omega)
    have hps : p ++ s = (u.drop 0).take per := by
      have hsum : (b₁ - a₁) + (a₂ + b₂ - 2 * b₁) = per := by omega
      have heq := take_drop_append_take_drop (w := w) (a₁ := a₁) (b₂ := b₂)
        (s := a₁) (l₁ := b₁ - a₁) (l₂ := a₂ + b₂ - 2 * b₁) le_rfl (by omega)
      rw [Nat.sub_self, Nat.add_sub_cancel' (le_of_lt ha₁), hsum] at heq
      exact heq
    exact isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper_u (by rw [hu_len]; omega)
      ⟨p, s, hP₁, hs, hps⟩
  · rw [factorContainsCenter_iff, not_and_or] at h2
    have hlt1 : a₁ + b₁ < 2 * a₂ := by omega
    let p := (w.drop (a₁ + b₁ - a₂)).take (2 * a₂ - (a₁ + b₁))
    let s := (w.drop a₂).take (b₂ - a₂)
    have hp : p.Palindrome := palindrome_centered_sub hP₁ (by omega) (by omega) (by omega)
    have hps : p ++ s = (u.drop (b₁ - a₂)).take per := by
      have hsum : (2 * a₂ - (a₁ + b₁)) + (b₂ - a₂) = per := by omega
      have hsub1 : (a₁ + b₁ - a₂) + (2 * a₂ - (a₁ + b₁)) = a₂ := by omega
      have hsub2 : a₁ + b₁ - a₂ - a₁ = b₁ - a₂ := by omega
      have heq := take_drop_append_take_drop (w := w) (a₁ := a₁) (b₂ := b₂)
        (s := a₁ + b₁ - a₂) (l₁ := 2 * a₂ - (a₁ + b₁)) (l₂ := b₂ - a₂) (by omega) (by omega)
      rwa [hsub1, hsub2, hsum] at heq
    exact isPalindromicPeriodicityOfPeriod_of_hasPeriod_take_drop hper_u (by rw [hu_len]; omega)
      ⟨p, s, hp, hP₂, hps⟩

/-- Unified intersecting-palindromes theorem for arbitrary order (`twoC₁ ≠ twoC₂`): if two
palindromes `(w.drop a₁).take (b₁ - a₁)` and `(w.drop a₂).take (b₂ - a₂)` intersect
(`max a₁ a₂ ≤ min b₁ b₂`), neither is a proper sub-interval of the other
(`(a₁ ≤ a₂ ∧ b₁ ≤ b₂) ∨ (a₂ ≤ a₁ ∧ b₂ ≤ b₁)`), and their centers are distinct, then their union
`(w.drop (min a₁ a₂)).take (max b₁ b₂ - min a₁ a₂)` is a palindromic periodicity of period
`Int.natAbs (((a₂ : ℤ) + 1 + b₂) - ((a₁ : ℤ) + 1 + b₁))`. -/
theorem isPalindromicPeriodicityOfPeriod_union_intersecting {w : List α} {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) (hb₁ : b₁ ≤ w.length) (hb₂ : b₂ ≤ w.length)
    (hinter : max a₁ a₂ ≤ min b₁ b₂)
    (hnonnest : (a₁ ≤ a₂ ∧ b₁ ≤ b₂) ∨ (a₂ ≤ a₁ ∧ b₂ ≤ b₁))
    (hP₁ : ((w.drop a₁).take (b₁ - a₁)).Palindrome)
    (hP₂ : ((w.drop a₂).take (b₂ - a₂)).Palindrome)
    (hc_ne : (a₁ : ℤ) + 1 + (b₁ : ℤ) ≠ (a₂ : ℤ) + 1 + (b₂ : ℤ)) :
    IsPalindromicPeriodicityOfPeriod ((w.drop (min a₁ a₂)).take (max b₁ b₂ - min a₁ a₂))
      (Int.natAbs (((a₂ : ℤ) + 1 + (b₂ : ℤ)) - ((a₁ : ℤ) + 1 + (b₁ : ℤ)))) := by
  rcases hnonnest with ⟨ha₁₂, hb₁₂⟩ | ⟨ha₂₁, hb₂₁⟩
  · have ha₂b₁ : a₂ ≤ b₁ := by omega
    have hc : (a₁ : ℤ) + 1 + (b₁ : ℤ) < (a₂ : ℤ) + 1 + (b₂ : ℤ) := by omega
    have hmin : min a₁ a₂ = a₁ := Nat.min_eq_left ha₁₂
    have hmax : max b₁ b₂ = b₂ := Nat.max_eq_right hb₁₂
    have hper : Int.natAbs (((a₂ : ℤ) + 1 + (b₂ : ℤ)) - ((a₁ : ℤ) + 1 + (b₁ : ℤ))) =
        (a₂ + b₂) - (a₁ + b₁) := by omega
    rw [hmin, hmax, hper]
    exact isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith.mpr
      ⟨_, isPalindromicPeriodicityWith_union_ordered
        ha₁ ha₂ hb₂ ha₁₂ ha₂b₁ hb₁₂ hP₁ hP₂ hc⟩
  · have ha₁b₂ : a₁ ≤ b₂ := by omega
    have hc : (a₂ : ℤ) + 1 + (b₂ : ℤ) < (a₁ : ℤ) + 1 + (b₁ : ℤ) := by omega
    have hmin : min a₁ a₂ = a₂ := Nat.min_eq_right ha₂₁
    have hmax : max b₁ b₂ = b₁ := Nat.max_eq_left hb₂₁
    have hper : Int.natAbs (((a₂ : ℤ) + 1 + (b₂ : ℤ)) - ((a₁ : ℤ) + 1 + (b₁ : ℤ))) =
        (a₁ + b₁) - (a₂ + b₂) := by omega
    rw [hmin, hmax, hper]
    exact isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith.mpr
      ⟨_, isPalindromicPeriodicityWith_union_ordered
        ha₂ ha₁ hb₁ ha₂₁ ha₁b₂ hb₂₁ hP₂ hP₁ hc⟩

end IntersectingPalindromes

end Papers.arxiv_2402_05381

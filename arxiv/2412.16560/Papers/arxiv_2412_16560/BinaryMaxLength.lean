module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.BinaryWords

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Words: `a^2 b a^2`-Reduction and Maximum Length Bound

Formalization of Appendix A.3, Lemma `lem-h-binary-un1mv`, and Theorem `thm-maxlenu-binary`
(Eq. `eq-maxlenu-binary`) of Philippe Schnoebelen and Isa Vialard, "On the piecewise complexity
of words" (`arXiv:2412.16560`).

## Main results

* `getElem_rVector_un1mv_shift` (Appendix Lemma A.3) and `minimalityIndex_aabaa`
  (Lemma `lem-h-binary-un1mv`): `ρ(u a² b a² v) = ρ(u a³ b³ ṽ)`.
* `length_le_piecewiseComplexity_bool`, `length_le_piecewiseComplexity_binary`,
  `exists_bool_word_attaining_maxlen`, and `exists_binary_word_attaining_maxlen`
  (Theorem `thm-maxlenu-binary`, Eq. `eq-maxlenu-binary`):
  `|u| ≤ ⌊h(u)² / 4⌋ + h(u) - 1`, and the bound is tight for every `h ≥ 1`.
-/

public section

namespace Papers.arxiv_2412_16560

universe u

section AppendixA3

/-- Appendix Lemma A.3 (L1808, with critical index `K = |u| + 2` 0-indexed, i.e., `|u| + 3`
1-indexed): for `w = u ++ [a, a, !a, a, a] ++ v` and `w' = u ++ [a, a, a, !a, !a, !a] ++ ṽ`,
`r'_{i+1}(w') = r_i(w)` for all `|u| + 2 ≤ i < |w|`. -/
theorem getElem_rVector_un1mv_shift (u v : List Bool) (a : Bool)
    {i : ℕ} (hi_lo : u.length + 2 ≤ i)
    (hi_hi : i < (u ++ [a, a, !a, a, a] ++ v).length) :
    (rVector (u ++ [a, a, a, !a, !a, !a] ++ flipWord v))[i + 1]'(by
        simp at hi_hi ⊢; omega) =
      (rVector (u ++ [a, a, !a, a, a] ++ v))[i]'(by simpa using hi_hi) := by
  set b := !a
  have hba : b ≠ a := by cases a <;> decide
  have hab : a ≠ b := hba.symm
  set q := min (rightDistLetter u a + 1) (rightDistLetter u b)
  have hraa : rightDistLetter (u ++ [a, a]) a = rightDistLetter u a + 2 :=
    rightDistLetter_append_replicate_self u a 2
  have hrab2 : rightDistLetter (u ++ [a, a]) b = q :=
    rightDistLetter_append_replicate_not u a (x := 2) (by omega)
  have hraaa : rightDistLetter (u ++ [a, a, a]) a = rightDistLetter u a + 3 :=
    rightDistLetter_append_replicate_self u a 3
  have hraab : rightDistLetter (u ++ [a, a, a]) b = q :=
    rightDistLetter_append_replicate_not u a (x := 3) (by omega)
  have hq_le : q ≤ rightDistLetter u a + 1 := min_le_left _ _
  have hwa : rightDistLetter (u ++ [a, a, b]) a = q + 1 := by
    have h1 : u ++ [a, a, b] = (u ++ [a, a]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_of_ne _ hab, hrab2, hraa]; omega
  have hwb : rightDistLetter (u ++ [a, a, b]) b = q + 1 := by
    have h1 : u ++ [a, a, b] = (u ++ [a, a]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_self, hrab2]
  have hw2a : rightDistLetter (u ++ [a, a, b, a]) a = q + 2 := by
    have h1 : u ++ [a, a, b, a] = (u ++ [a, a, b]) ++ [a] := by simp
    rw [h1, rightDistLetter_concat_self, hwa]
  have hw2b : rightDistLetter (u ++ [a, a, b, a]) b = q + 1 := by
    have h1 : u ++ [a, a, b, a] = (u ++ [a, a, b]) ++ [a] := by simp
    rw [h1, rightDistLetter_concat_of_ne _ hba, hwa, hwb]; omega
  have hw3a : rightDistLetter (u ++ [a, a, b, a, a]) a = q + 3 := by
    have h1 : u ++ [a, a, b, a, a] = (u ++ [a, a, b, a]) ++ [a] := by simp
    rw [h1, rightDistLetter_concat_self, hw2a]
  have hw3b : rightDistLetter (u ++ [a, a, b, a, a]) b = q + 1 := by
    have h1 : u ++ [a, a, b, a, a] = (u ++ [a, a, b, a]) ++ [a] := by simp
    rw [h1, rightDistLetter_concat_of_ne _ hba, hw2a, hw2b]; omega
  have hpa1 : rightDistLetter (u ++ [a, a, a, b]) a = q + 1 := by
    have h1 : u ++ [a, a, a, b] = (u ++ [a, a, a]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_of_ne _ hab, hraab, hraaa]; omega
  have hpb1 : rightDistLetter (u ++ [a, a, a, b]) b = q + 1 := by
    have h1 : u ++ [a, a, a, b] = (u ++ [a, a, a]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_self, hraab]
  have hpa2 : rightDistLetter (u ++ [a, a, a, b, b]) a = q + 1 := by
    have h1 : u ++ [a, a, a, b, b] = (u ++ [a, a, a, b]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_of_ne _ hab, hpb1, hpa1]; omega
  have hpb2 : rightDistLetter (u ++ [a, a, a, b, b]) b = q + 2 := by
    have h1 : u ++ [a, a, a, b, b] = (u ++ [a, a, a, b]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_self, hpb1]
  have hpa3 : rightDistLetter (u ++ [a, a, a, b, b, b]) a = q + 1 := by
    have h1 : u ++ [a, a, a, b, b, b] = (u ++ [a, a, a, b, b]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_of_ne _ hab, hpb2, hpa2]; omega
  have hpb3 : rightDistLetter (u ++ [a, a, a, b, b, b]) b = q + 3 := by
    have h1 : u ++ [a, a, a, b, b, b] = (u ++ [a, a, a, b, b]) ++ [b] := by simp
    rw [h1, rightDistLetter_concat_self, hpb2]
  rw [getElem_rVector, getElem_rVector]
  by_cases hi2 : i = u.length + 2
  · subst hi2
    have ht1 : (u ++ [a, a, a, b, b, b] ++ flipWord v).take (u.length + 2 + 1) =
        u ++ [a, a, a] := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 2 + 1 - u.length = 3 := by omega
      simp [this]
    have ht2 : (u ++ [a, a, b, a, a] ++ v).take (u.length + 2) = u ++ [a, a] := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 2 - u.length = 2 := by omega
      simp [this]
    have hg1 : (u ++ [a, a, a, b, b, b] ++ flipWord v)[u.length + 2 + 1]'(by simp; omega) = b := by
      simp [List.append_assoc, Nat.add_assoc]
    have hg2 : (u ++ [a, a, b, a, a] ++ v)[u.length + 2]'(by simp) = b := by
      simp [List.append_assoc]
    rw [ht1, ht2, hg1, hg2, hraab, hrab2]
  · by_cases hi3 : i = u.length + 3
    · subst hi3
      have ht1 : (u ++ [a, a, a, b, b, b] ++ flipWord v).take (u.length + 3 + 1) =
          u ++ [a, a, a, b] := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
        have : u.length + 3 + 1 - u.length = 4 := by omega
        simp [this]
      have ht2 : (u ++ [a, a, b, a, a] ++ v).take (u.length + 3) = u ++ [a, a, b] := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
        have : u.length + 3 - u.length = 3 := by omega
        simp [this]
      have hg1 :
          (u ++ [a, a, a, b, b, b] ++ flipWord v)[u.length + 3 + 1]'(by simp; omega) = b := by
        simp [List.append_assoc, Nat.add_assoc]
      have hg2 : (u ++ [a, a, b, a, a] ++ v)[u.length + 3]'(by simp) = a := by
        simp [List.append_assoc]
      rw [ht1, ht2, hg1, hg2, hpb1, hwa]
    · by_cases hi4 : i = u.length + 4
      · subst hi4
        have ht1 : (u ++ [a, a, a, b, b, b] ++ flipWord v).take (u.length + 4 + 1) =
            u ++ [a, a, a, b, b] := by
          rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
          have : u.length + 4 + 1 - u.length = 5 := by omega
          simp [this]
        have ht2 : (u ++ [a, a, b, a, a] ++ v).take (u.length + 4) = u ++ [a, a, b, a] := by
          rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
          have : u.length + 4 - u.length = 4 := by omega
          simp [this]
        have hg1 :
            (u ++ [a, a, a, b, b, b] ++ flipWord v)[u.length + 4 + 1]'(by simp; omega) = b := by
          simp [List.append_assoc, Nat.add_assoc]
        have hg2 : (u ++ [a, a, b, a, a] ++ v)[u.length + 4]'(by simp) = a := by
          simp [List.append_assoc]
        rw [ht1, ht2, hg1, hg2, hpb2, hw2a]
      · set j := i - (u.length + 5)
        have hj_lt : j < v.length := by simp at hi_hi; omega
        have hlock : ∀ c : Bool,
            rightDistLetter (u ++ [a, a, a, b, b, b]) (!c) =
              rightDistLetter (u ++ [a, a, b, a, a]) c := by
          intro c
          by_cases hca : c = a
          · subst c; exact hpb3.trans hw3a.symm
          · have hc_eq : c = b := by cases a <;> cases c <;> simp_all [b]
            subst c
            have hnb : (!b) = a := by simp [b]
            rw [hnb, hpa3, hw3b]
        have ht1 : (u ++ [a, a, a, b, b, b] ++ flipWord v).take (i + 1) =
            (u ++ [a, a, a, b, b, b]) ++ flipWord (v.take j) := by
          rw [List.take_append, List.take_of_length_le (by simp; omega)]
          have : i + 1 - (u ++ [a, a, a, b, b, b]).length = j := by simp; omega
          rw [this, take_flipWord]
        have ht2 : (u ++ [a, a, b, a, a] ++ v).take i =
            (u ++ [a, a, b, a, a]) ++ v.take j := by
          rw [List.take_append, List.take_of_length_le (by simp; omega)]
          have : i - (u ++ [a, a, b, a, a]).length = j := by simp; omega
          rw [this]
        have hg1 : (u ++ [a, a, a, b, b, b] ++ flipWord v)[i + 1]'(by
            simp at hi_hi ⊢; omega) = !(v[j]'hj_lt) := by
          rw [List.getElem_append_right (by simp; omega)]
          have hidx : i + 1 - (u ++ [a, a, a, b, b, b]).length = j := by simp; omega
          simp only [hidx, getElem_flipWord]
        have hg2 : (u ++ [a, a, b, a, a] ++ v)[i]'(by simpa using hi_hi) = v[j]'hj_lt := by
          rw [List.getElem_append_right (by simp; omega)]
          congr 1; simp [j]
        rw [ht1, ht2, hg1, hg2]
        exact rightDistLetter_flip_lockstep hlock (v.take j) (v[j]'hj_lt)

/-- Lemma `lem-h-binary-un1mv` (over `Bool`):
`ρ(u ++ [a, a, !a, a, a] ++ v) = ρ(u ++ [a, a, a, !a, !a, !a] ++ flipWord v)`. -/
theorem minimalityIndex_aabaa_bool (u v : List Bool) (a : Bool) :
    minimalityIndex (u ++ [a, a, !a, a, a] ++ v) =
      minimalityIndex (u ++ [a, a, a, !a, !a, !a] ++ flipWord v) := by
  set b := !a
  set w := u ++ [a, a, b, a, a] ++ v
  set w' := u ++ [a, a, a, b, b, b] ++ flipWord v
  have hw_ne : w ≠ [] := by simp [w]
  have hw'_ne : w' ≠ [] := by simp [w']
  have hw_len : w.length = u.length + 5 + v.length := by simp [w]; omega
  have hw'_len : w'.length = u.length + 6 + v.length := by simp [w']; omega
  have hr_pref : ∀ i (hi : i < u.length + 2),
      (rVector w')[i]'(by rw [length_rVector]; omega) =
        (rVector w)[i]'(by rw [length_rVector]; omega) := by
    intro i hi
    rw [getElem_rVector, getElem_rVector]
    have h1 : w'.take i = (u ++ [a, a]).take i := by
      have hw'_eq : w' = (u ++ [a, a]) ++ ([a, b, b, b] ++ flipWord v) := by
        simp [w', List.append_assoc]
      rw [hw'_eq, List.take_append_of_le_length (by simp; omega)]
    have h2 : w.take i = (u ++ [a, a]).take i := by
      have hw_eq : w = (u ++ [a, a]) ++ ([b, a, a] ++ v) := by simp [w, List.append_assoc]
      rw [hw_eq, List.take_append_of_le_length (by simp; omega)]
    have g1 : w'[i]'(by omega) = (u ++ [a, a])[i]'(by simp; omega) := by
      have hw'_eq : w' = (u ++ [a, a]) ++ ([a, b, b, b] ++ flipWord v) := by
        simp [w', List.append_assoc]
      simp only [hw'_eq]; exact List.getElem_append_left (by simp; omega)
    have g2 : w[i]'(by omega) = (u ++ [a, a])[i]'(by simp; omega) := by
      have hw_eq : w = (u ++ [a, a]) ++ ([b, a, a] ++ v) := by simp [w, List.append_assoc]
      simp only [hw_eq]; exact List.getElem_append_left (by simp; omega)
    rw [h1, h2, g1, g2]
  have hrev_w : w.reverse = v.reverse ++ [a, a, b, a, a] ++ u.reverse := by
    simp [w, List.reverse_append, List.append_assoc]
  have hrev_w' : flipWord w'.reverse = v.reverse ++ [a, a, a, b, b, b] ++ flipWord u.reverse := by
    simp [w', b, List.reverse_append, reverse_flipWord, List.append_assoc]
  have hl_pref : ∀ i (hi : i ≤ u.length + 2),
      (lVector w')[i]'(by rw [length_lVector]; omega) =
        (lVector w)[i]'(by rw [length_lVector]; omega) := by
    intro i hi
    have hj_lo : v.reverse.length + 2 ≤ w.length - 1 - i := by simp [w]; omega
    have hj_hi : w.length - 1 - i < (v.reverse ++ [a, a, b, a, a] ++ u.reverse).length := by
      simp [w]; omega
    have hr := getElem_rVector_un1mv_shift v.reverse u.reverse a hj_lo hj_hi
    have hleft : (lVector w')[i]'(by rw [length_lVector]; omega) =
        (rVector (v.reverse ++ [a, a, a, b, b, b] ++ flipWord u.reverse))[w.length - 1 - i + 1]'(by
          rw [length_rVector]; simp [hw_len]; omega) := by
      rw [getElem_lVector, getElem_rVector, leftDistLetter_eq_rightDistLetter_reverse,
        ← rightDistLetter_flipWord]
      have htake : (flipWord w'.reverse).take (w.length - 1 - i + 1) =
          flipWord (w'.drop (i + 1)).reverse := by
        rw [take_flipWord, List.take_reverse]
        congr 3; omega
      have hget : (flipWord w'.reverse)[w.length - 1 - i + 1]'(by
          rw [hrev_w']; simp [hw_len]; omega) = !(w'[i]'(by omega)) := by
        rw [getElem_flipWord, List.getElem_reverse]
        congr 2; omega
      simp only [← hrev_w']
      rw [htake, hget]
    have hright : (lVector w)[i]'(by rw [length_lVector]; omega) =
        (rVector (v.reverse ++ [a, a, b, a, a] ++ u.reverse))[w.length - 1 - i]'(by
          rw [length_rVector]; simp [hw_len]; omega) := by
      rw [getElem_lVector, getElem_rVector, leftDistLetter_eq_rightDistLetter_reverse]
      simp only [← hrev_w]
      congr 1
      · rw [List.take_reverse]; congr 2; omega
      · rw [List.getElem_reverse]; congr 1; omega
    rw [hleft, hright, hr]
  have hl_suff : ∀ i (hi_lo : u.length + 3 ≤ i) (hi_hi : i < w.length),
      (lVector w')[i + 1]'(by rw [length_lVector]; omega) =
        (lVector w)[i]'(by rw [length_lVector]; exact hi_hi) := by
    intro i hi_lo hi_hi
    rw [getElem_lVector, getElem_lVector]
    have hw'_eq : w' = (u ++ [a, a, a, b]) ++ flipWord ([a, a] ++ v) := by
      simp [w', b, List.append_assoc]
    have hw_eq : w = (u ++ [a, a, b]) ++ ([a, a] ++ v) := by
      simp [w, List.append_assoc]
    have hd1 : w'.drop (i + 1 + 1) = flipWord (w.drop (i + 1)) := by
      conv_lhs => rw [hw'_eq, List.drop_append]
      conv_rhs => rw [hw_eq, List.drop_append]
      have hnil1 : (u ++ [a, a, a, b]).drop (i + 1 + 1) = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      have hnil2 : (u ++ [a, a, b]).drop (i + 1) = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      rw [hnil1, hnil2, List.nil_append, List.nil_append]
      have hidx : i + 1 + 1 - (u ++ [a, a, a, b]).length = i + 1 - (u ++ [a, a, b]).length := by
        simp
      rw [hidx, drop_flipWord]
    have hg1 : w'[i + 1]'(by omega) = !(w[i]'hi_hi) := by
      simp only [hw'_eq, hw_eq]
      rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      have hidx : i + 1 - (u ++ [a, a, a, b]).length = i - (u ++ [a, a, b]).length := by
        simp
      simp only [hidx, getElem_flipWord]
    rw [hd1, hg1, leftDistLetter_flipWord]
  have hmid_w'_2 : (rVector w')[u.length + 2]'(by rw [length_rVector]; omega) +
      (lVector w')[u.length + 2]'(by rw [length_lVector]; omega) =
      (rVector w')[u.length + 1]'(by rw [length_rVector]; omega) +
      (lVector w')[u.length + 1]'(by rw [length_lVector]; omega) := by
    rw [getElem_rVector, getElem_lVector, getElem_rVector, getElem_lVector]
    have ht2 : w'.take (u.length + 2) = (u ++ [a]) ++ [a] := by
      have hw'_eq : w' = u ++ ([a, a, a, b, b, b] ++ flipWord v) := by simp [w', List.append_assoc]
      rw [hw'_eq, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 2 - u.length = 2 := by omega
      simp [this]
    have ht1 : w'.take (u.length + 1) = u ++ [a] := by
      have hw'_eq : w' = u ++ ([a, a, a, b, b, b] ++ flipWord v) := by simp [w', List.append_assoc]
      rw [hw'_eq, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 1 - u.length = 1 := by omega
      simp [this]
    have hd2 : w'.drop (u.length + 2 + 1) = [b, b, b] ++ flipWord v := by
      have hw'_eq : w' = (u ++ [a, a, a]) ++ ([b, b, b] ++ flipWord v) := by
        simp [w', List.append_assoc]
      rw [hw'_eq, List.drop_append, List.drop_eq_nil_of_le (by simp)]
      simp
    have hd1 : w'.drop (u.length + 1 + 1) = a :: ([b, b, b] ++ flipWord v) := by
      have hw'_eq : w' = (u ++ [a, a]) ++ (a :: ([b, b, b] ++ flipWord v)) := by
        simp [w', List.append_assoc]
      rw [hw'_eq, List.drop_append, List.drop_eq_nil_of_le (by simp)]
      simp
    have hg2 : w'[u.length + 2]'(by omega) = a := by
      simp [w', List.append_assoc]
    have hg1 : w'[u.length + 1]'(by omega) = a := by
      simp [w', List.append_assoc]
    rw [ht2, ht1, hd2, hd1, hg2, hg1, rightDistLetter_concat_self, leftDistLetter_cons_self]
    omega
  have hmid_w'_3 : (rVector w')[u.length + 3]'(by rw [length_rVector]; omega) +
      (lVector w')[u.length + 3]'(by rw [length_lVector]; omega) =
      (rVector w')[u.length + 4]'(by rw [length_rVector]; omega) +
      (lVector w')[u.length + 4]'(by rw [length_lVector]; omega) := by
    rw [getElem_rVector, getElem_lVector, getElem_rVector, getElem_lVector]
    have ht3 : w'.take (u.length + 3) = u ++ [a, a, a] := by
      have hw'_eq : w' = u ++ ([a, a, a, b, b, b] ++ flipWord v) := by simp [w', List.append_assoc]
      rw [hw'_eq, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 3 - u.length = 3 := by omega
      simp [this]
    have ht4 : w'.take (u.length + 4) = (u ++ [a, a, a]) ++ [b] := by
      have hw'_eq : w' = u ++ ([a, a, a, b, b, b] ++ flipWord v) := by simp [w', List.append_assoc]
      rw [hw'_eq, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 4 - u.length = 4 := by omega
      simp [this]
    have hd3 : w'.drop (u.length + 3 + 1) = b :: ([b] ++ flipWord v) := by
      have hw'_eq : w' = (u ++ [a, a, a, b]) ++ (b :: ([b] ++ flipWord v)) := by
        simp [w', List.append_assoc]
      rw [hw'_eq, List.drop_append, List.drop_eq_nil_of_le (by simp)]
      simp
    have hd4 : w'.drop (u.length + 4 + 1) = [b] ++ flipWord v := by
      have hw'_eq : w' = (u ++ [a, a, a, b, b]) ++ ([b] ++ flipWord v) := by
        simp [w', List.append_assoc]
      rw [hw'_eq, List.drop_append, List.drop_eq_nil_of_le (by simp)]
      simp
    have hg3 : w'[u.length + 3]'(by omega) = b := by
      simp [w', List.append_assoc]
    have hg4 : w'[u.length + 4]'(by omega) = b := by
      simp [w', List.append_assoc]
    rw [ht3, ht4, hd3, hd4, hg3, hg4, rightDistLetter_concat_self, leftDistLetter_cons_self]
    omega
  have hmid_w_dom : (rVector w)[u.length + 2]'(by rw [length_rVector]; omega) ≤
      (rVector w')[u.length + 2]'(by rw [length_rVector]; omega) := by
    rw [getElem_rVector, getElem_rVector]
    have ht_w : w.take (u.length + 2) = u ++ [a, a] := by
      have hw_eq : w = u ++ ([a, a, b, a, a] ++ v) := by simp [w, List.append_assoc]
      rw [hw_eq, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 2 - u.length = 2 := by omega
      simp [this]
    have ht_w' : w'.take (u.length + 2) = u ++ [a, a] := by
      have hw'_eq : w' = u ++ ([a, a, a, b, b, b] ++ flipWord v) := by simp [w', List.append_assoc]
      rw [hw'_eq, List.take_append, List.take_of_length_le (by omega)]
      have : u.length + 2 - u.length = 2 := by omega
      simp [this]
    have hg_w : w[u.length + 2]'(by omega) = b := by
      simp [w, List.append_assoc]
    have hg_w' : w'[u.length + 2]'(by omega) = a := by
      simp [w', List.append_assoc]
    rw [ht_w, ht_w', hg_w, hg_w']
    change rightDistLetter (u ++ List.replicate 2 a) (!a) ≤
      rightDistLetter (u ++ List.replicate 2 a) a
    rw [rightDistLetter_append_replicate_not u a (x := 2) (by omega),
      rightDistLetter_append_replicate_self u a 2]
    have : min (rightDistLetter u a + 1) (rightDistLetter u (!a)) ≤ rightDistLetter u a + 1 :=
      min_le_left _ _
    omega
  rw [minimalityIndex_eq_sup_rVector_lVector hw_ne, minimalityIndex_eq_sup_rVector_lVector hw'_ne]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
    by_cases hlt : idx.1 < u.length + 2
    · have hle := Finset.le_sup' (f := fun i : Fin w'.length ↦
        (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
        (Finset.mem_univ ⟨idx.1, by omega⟩)
      dsimp only at hle
      rw [hr_pref idx.1 hlt, hl_pref idx.1 (by omega)] at hle
      exact hle
    · by_cases heq2 : idx.1 = u.length + 2
      · have hle := Finset.le_sup' (f := fun i : Fin w'.length ↦
          (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
          (Finset.mem_univ ⟨u.length + 2, by omega⟩)
        have hl2 := hl_pref (u.length + 2) le_rfl
        dsimp only at hle
        simp only [heq2]
        omega
      · have hge3 : u.length + 3 ≤ idx.1 := by omega
        have hle := Finset.le_sup' (f := fun i : Fin w'.length ↦
          (rVector w')[i.1]'(by simp) + (lVector w')[i.1]'(by simp) + 1)
          (Finset.mem_univ ⟨idx.1 + 1, by have := idx.2; omega⟩)
        have hr_s : (rVector w')[idx.1 + 1]'(by rw [length_rVector]; have := idx.2; omega) =
            (rVector w)[idx.1]'(by rw [length_rVector]; exact idx.2) :=
          getElem_rVector_un1mv_shift u v a (by omega) idx.2
        have hl_s := hl_suff idx.1 hge3 idx.2
        dsimp only at hle
        omega
  · refine Finset.sup'_le _ _ fun idx _ ↦ ?_
    by_cases hlt : idx.1 < u.length + 2
    · have hle := Finset.le_sup' (f := fun i : Fin w.length ↦
        (rVector w)[i.1]'(by simp) + (lVector w)[i.1]'(by simp) + 1)
        (Finset.mem_univ ⟨idx.1, by omega⟩)
      dsimp only at hle
      rw [hr_pref idx.1 hlt, hl_pref idx.1 (by omega)]
      exact hle
    · by_cases heq2 : idx.1 = u.length + 2
      · have hle := Finset.le_sup' (f := fun i : Fin w.length ↦
          (rVector w)[i.1]'(by simp) + (lVector w)[i.1]'(by simp) + 1)
          (Finset.mem_univ ⟨u.length + 1, by omega⟩)
        have hr1 := hr_pref (u.length + 1) (by omega)
        have hl1 := hl_pref (u.length + 1) (by omega)
        dsimp only at hle
        simp only [heq2]
        omega
      · by_cases heq3 : idx.1 = u.length + 3
        · have hle := Finset.le_sup' (f := fun i : Fin w.length ↦
            (rVector w)[i.1]'(by simp) + (lVector w)[i.1]'(by simp) + 1)
            (Finset.mem_univ ⟨u.length + 3, by omega⟩)
          have hr4 : (rVector w')[u.length + 4]'(by rw [length_rVector]; omega) =
              (rVector w)[u.length + 3]'(by rw [length_rVector]; omega) :=
            getElem_rVector_un1mv_shift u v a (i := u.length + 3) (by omega)
              (by change u.length + 3 < w.length; omega)
          have hl4 : (lVector w')[u.length + 4]'(by rw [length_lVector]; omega) =
              (lVector w)[u.length + 3]'(by rw [length_lVector]; omega) :=
            hl_suff (u.length + 3) le_rfl (by omega)
          dsimp only at hle
          simp only [heq3]
          omega
        · set j := idx.1 - 1
          have hj_ge : u.length + 3 ≤ j := by omega
          have hj_lt : j < w.length := by have := idx.2; omega
          have hj_eq : j + 1 = idx.1 := by omega
          have hle := Finset.le_sup' (f := fun i : Fin w.length ↦
            (rVector w)[i.1]'(by simp) + (lVector w)[i.1]'(by simp) + 1)
            (Finset.mem_univ ⟨j, hj_lt⟩)
          have hr_s : (rVector w')[j + 1]'(by rw [length_rVector]; omega) =
              (rVector w)[j]'(by rw [length_rVector]; exact hj_lt) :=
            getElem_rVector_un1mv_shift u v a (by omega) hj_lt
          have hl_s := hl_suff j hj_ge hj_lt
          dsimp only at hle
          simp only [← hj_eq]
          omega

/-- Lemma `lem-h-binary-un1mv` (general 2-letter alphabet `A = {a, b}`):
`ρ(u ++ [a, a, b, a, a] ++ v) = ρ(u ++ [a, a, a, b, b, b] ++ v.map swap)`. -/
theorem minimalityIndex_aabaa {A : Type u} [DecidableEq A] {a b : A} (hab : a ≠ b)
    (hbin : ∀ c : A, c = a ∨ c = b) (u v : List A) :
    minimalityIndex (u ++ [a, a, b, a, a] ++ v) =
      minimalityIndex (u ++ [a, a, a, b, b, b] ++ v.map fun c ↦ if c = a then b else a) := by
  let f : Bool → A := fun c ↦ if c then b else a
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f, hab.symm]
  let g : A → Bool := fun c ↦ decide (c = b)
  have hfg : ∀ x : A, f (g x) = x := by
    intro x
    rcases hbin x with rfl | rfl <;> simp [f, g, hab]
  have hswap : ∀ x : A, f (!(g x)) = if x = a then b else a := by
    intro x
    rcases hbin x with rfl | rfl <;> simp [f, g, hab, hab.symm]
  have hu_eq : (u.map g).map f = u := by simp [List.map_map, Function.comp_def, hfg]
  have hv_eq : (v.map g).map f = v := by simp [List.map_map, Function.comp_def, hfg]
  have hv_flip : (flipWord (v.map g)).map f = v.map fun c ↦ if c = a then b else a := by
    rw [flipWord_eq_map]
    simp [List.map_map, Function.comp_def, hswap]
  have hbool := minimalityIndex_aabaa_bool (u.map g) (v.map g) false
  have h1 : (u.map g ++ [false, false, !false, false, false] ++ v.map g).map f =
      u ++ [a, a, b, a, a] ++ v := by
    simp [hu_eq, hv_eq, f]
  have h2 : (u.map g ++ [false, false, false, !false, !false, !false] ++
      flipWord (v.map g)).map f =
      u ++ [a, a, a, b, b, b] ++ v.map fun c ↦ if c = a then b else a := by
    simp [hu_eq, hv_flip, f]
  rw [← h1, ← h2, minimalityIndex_map_injective hf, minimalityIndex_map_injective hf]
  exact hbool

end AppendixA3

section BinaryMaxLength

/-- Upper bound for a list of positive block lengths `ns` with all interior blocks `≥ 2`. -/
private theorem sum_le_bound_of_interior_ge2 (start : Bool) (ns : List ℕ)
    (hpos : ∀ j (hj : j < ns.length), 1 ≤ ns[j])
    (hge2 : ∀ j (hj : j < ns.length), 0 < j → j + 1 < ns.length → 2 ≤ ns[j]) :
    let h := piecewiseComplexity (altBlocks start ns)
    ns.sum ≤ h ^ 2 / 4 + h - 1 := by
  dsimp only
  rw [piecewiseComplexity_bool]
  rcases Nat.lt_or_ge ns.length 2 with hlt | hge
  · cases ns with
    | nil => simp
    | cons n tl =>
      cases tl with
      | nil =>
        simp only [altBlocks_cons, altBlocks_nil, List.append_nil, minimalityIndex_replicate,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
      | cons _ _ => simp at hlt
  · rw [minimalityIndex_altBlocks start ns hge hpos hge2]
    set k := ns.length
    set M := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j : Fin k ↦ if j.1 = 0 ∨ j.1 + 1 = k then ns[j.1] + 1 else ns[j.1])
    have hM_ge2 : 2 ≤ M := by
      have h0 := Finset.le_sup' (f := fun j : Fin k ↦
        if j.1 = 0 ∨ j.1 + 1 = k then ns[j.1] + 1 else ns[j.1])
        (Finset.mem_univ ⟨0, by omega⟩)
      simp only [true_or, ↓reduceIte] at h0
      have := hpos 0 (by omega)
      omega
    have hsum_le : ns.sum + 2 ≤ k * M := by
      have hsum_fin : ns.sum = ∑ j : Fin k, ns[j.1] := (Fin.sum_univ_getElem ns).symm
      rw [hsum_fin]
      have hterm : ∀ j : Fin k,
          (if j.1 = 0 ∨ j.1 + 1 = k then ns[j.1] + 1 else ns[j.1]) ≤ M := fun j ↦
        Finset.le_sup' (f := fun j : Fin k ↦
          if j.1 = 0 ∨ j.1 + 1 = k then ns[j.1] + 1 else ns[j.1]) (Finset.mem_univ j)
      have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun j _ ↦ hterm j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
      have hsplit_sum :
          ∑ j : Fin k, (if j.1 = 0 ∨ j.1 + 1 = k then ns[j.1] + 1 else ns[j.1]) =
            (∑ j : Fin k, ns[j.1]) +
              ∑ j : Fin k, (if j.1 = 0 ∨ j.1 + 1 = k then (1 : ℕ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> omega
      rw [hsplit_sum] at htot
      have hcount2 : 2 ≤ ∑ j : Fin k, (if j.1 = 0 ∨ j.1 + 1 = k then (1 : ℕ) else 0) := by
        let j0 : Fin k := ⟨0, by omega⟩
        let jk : Fin k := ⟨k - 1, by omega⟩
        have hjne : j0 ≠ jk := by
          intro h; have := congrArg Fin.val h; simp [j0, jk] at this; omega
        have hsub : ({j0, jk} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset hsub
          (f := fun j : Fin k ↦ if j.1 = 0 ∨ j.1 + 1 = k then (1 : ℕ) else 0)
        rw [Finset.sum_pair hjne] at hle
        simp only [j0, jk, show k - 1 + 1 = k by omega, true_or, or_true, ↓reduceIte] at hle
        exact hle
      omega
    set h := k + M - 3 + 1
    have hkm : k + M = h + 2 := by omega
    have hamgm : 4 * (k * M) ≤ (k + M) ^ 2 := by nlinarith [sq_nonneg ((k : ℤ) - (M : ℤ))]
    rw [hkm] at hamgm
    have hdiv : k * M ≤ (h + 2) ^ 2 / 4 := by omega
    have hsq : (h + 2) ^ 2 / 4 = h ^ 2 / 4 + h + 1 := by
      have : (h + 2) ^ 2 = h ^ 2 + 4 * (h + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by omega)]
      omega
    omega

/-- Monotonicity step for the binary length bound `f(h) = ⌊h² / 4⌋ + h - 1`:
for `h ≥ 1`, `f(h) + 2 ≤ f(h + 1)`. -/
private theorem maxlen_step_ge_two {h : ℕ} (hh : 1 ≤ h) :
    h ^ 2 / 4 + h - 1 + 2 ≤ (1 + h) ^ 2 / 4 + (1 + h) - 1 := by
  have hsq : (1 + h) ^ 2 = h ^ 2 + 2 * h + 1 := by ring
  rw [hsq]
  by_cases h1 : h = 1
  · subst h1; decide
  · have : 4 ≤ 2 * h + 1 := by omega
    have hdiv : h ^ 2 / 4 + 1 ≤ (h ^ 2 + (2 * h + 1)) / 4 := by omega
    omega

/-- Helper: the last element of a positive replicate list `c^n` is `some c`. -/
private theorem getLast?_replicate_of_pos {n : ℕ} (hn : 1 ≤ n) (c : Bool) :
    (List.replicate n c).getLast? = some c := by
  cases n with
  | zero => omega
  | succ k => simp [List.replicate_succ']

/-- Upper bound for any positive block-length list `ns` by strong induction on `ns.length`. -/
private theorem sum_le_bound_altBlocks :
    ∀ (m : ℕ) (start : Bool) (ns : List ℕ), ns.length = m →
      (∀ j (hj : j < ns.length), 1 ≤ ns[j]) →
      let h := piecewiseComplexity (altBlocks start ns)
      ns.sum ≤ h ^ 2 / 4 + h - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro start ns hlen hpos
    by_cases hall : ∀ j (hj : j < ns.length), 0 < j → j + 1 < ns.length → 2 ≤ ns[j]
    · exact sum_le_bound_of_interior_ge2 start ns hpos hall
    · push Not at hall
      obtain ⟨j, hj, hj0, hj1, hjlt⟩ := hall
      have hnj : ns[j] = 1 := by have := hpos j hj; omega
      have hjm1 : j - 1 < ns.length := by omega
      have hjp1 : j + 1 < ns.length := by omega
      by_cases hprev1 : ns[j - 1]'hjm1 = 1
      · let ns' := ns.take (j - 1) ++ ns.drop (j + 1)
        have hns_split : ns = ns.take (j - 1) ++ [1, 1] ++ ns.drop (j + 1) := by
          have h1 := (List.take_append_drop (j - 1) ns).symm
          have h2 : ns.drop (j - 1) = 1 :: 1 :: ns.drop (j + 1) := by
            rw [List.drop_eq_getElem_cons hjm1, hprev1]
            congr 1
            have hidx : j - 1 + 1 = j := by omega
            rw [hidx, List.drop_eq_getElem_cons hj, hnj]
          conv_lhs => rw [h1, h2]
          simp [List.append_assoc]
        have hlen' : ns'.length < m := by
          have := congrArg List.length hns_split
          simp only [ns', List.length_append, List.length_cons, List.length_nil] at this ⊢
          omega
        have hpos' : ∀ i (hi : i < ns'.length), 1 ≤ ns'[i] := by
          intro i hi
          have hmem : ns'[i] ∈ ns := by
            have hm : ns'[i] ∈ ns' := List.getElem_mem hi
            rw [hns_split]
            rcases List.mem_append.mp hm with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact List.mem_append_right _ h2
          obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
          rw [← hreq]
          exact hpos r hr
        have hih := ih ns'.length hlen' start ns' rfl hpos'
        set p := altBlocks start (ns.take (j - 1))
        set c := xor start ((j - 1) % 2 == 1)
        set q := altBlocks c (ns.drop (j + 1))
        have htake_len : (ns.take (j - 1)).length = j - 1 := List.length_take_of_le (by omega)
        have hw_eq : altBlocks start ns = p ++ [c, !c] ++ q := by
          conv_lhs => rw [hns_split]
          rw [altBlocks_append, altBlocks_append]
          simp only [List.length_append, htake_len, List.length_cons, List.length_nil,
            Nat.add_mod_right]
          simp [p, q, c, List.append_assoc]
        have hw'_eq : altBlocks start ns' = p ++ q := by
          simp only [ns']
          rw [altBlocks_append, htake_len]
        have hp_last : p.getLast? ≠ some c := by
          cases hj_zero : j - 1 with
          | zero => simp [p, hj_zero]
          | succ r =>
            have htk : ns.take (r + 1) = ns.take r ++ [ns[r]'(by omega)] := by
              rw [List.take_add_one]; simp [show r < ns.length by omega]
            have hp_eq : p = altBlocks start (ns.take r) ++
                List.replicate (ns[r]'(by omega)) (!c) := by
              have hlen_r : (ns.take r).length = r := List.length_take_of_le (by omega)
              simp only [p, hj_zero, htk]
              rw [altBlocks_append, hlen_r]
              have hpar : xor start (r % 2 == 1) = !c := by
                simp only [c, hj_zero, xor_parity_succ, Bool.not_not]
              rw [hpar]
              simp
            have hnr : 1 ≤ ns[r]'(by omega) := hpos r (by omega)
            rw [hp_eq, List.getLast?_append_of_ne_nil _ (by simp; omega),
              getLast?_replicate_of_pos hnr (!c)]
            cases c <;> decide
        have hq_head : q.head? ≠ some (!c) := by
          have hdrop_eq : ns.drop (j + 1) = ns[j + 1]'hjp1 :: ns.drop (j + 2) :=
            List.drop_eq_getElem_cons hjp1
          have hq_eq : q = List.replicate (ns[j + 1]'hjp1) c ++
              altBlocks (!c) (ns.drop (j + 2)) := by
            simp only [q, hdrop_eq, altBlocks_cons]
          have hn1 : 1 ≤ ns[j + 1]'hjp1 := hpos (j + 1) hjp1
          cases hn : ns[j + 1]'hjp1 with
          | zero => omega
          | succ k =>
            rw [hq_eq, hn, List.replicate_succ, List.cons_append, List.head?_cons]
            cases c <;> decide
        have hrho := minimalityIndex_insert_ab_bool p q c hp_last hq_head
        have hh_eq : piecewiseComplexity (altBlocks start ns) =
            1 + piecewiseComplexity (altBlocks start ns') := by
          rw [hw_eq, hw'_eq, piecewiseComplexity_bool, piecewiseComplexity_bool, hrho]
          omega
        have hsum_eq : ns.sum = ns'.sum + 2 := by
          conv_lhs => rw [hns_split]
          simp [ns', List.sum_append]
          omega
        have hpos_h' : 1 ≤ piecewiseComplexity (altBlocks start ns') := by
          rw [piecewiseComplexity_bool]; omega
        dsimp only at hih ⊢
        rw [hh_eq, hsum_eq]
        have hstep := maxlen_step_ge_two hpos_h'
        omega
      · by_cases hnext1 : ns[j + 1]'hjp1 = 1
        · let ns' := ns.take j ++ ns.drop (j + 2)
          have hns_split : ns = ns.take j ++ [1, 1] ++ ns.drop (j + 2) := by
            have h1 := (List.take_append_drop j ns).symm
            have h2 : ns.drop j = 1 :: 1 :: ns.drop (j + 2) := by
              rw [List.drop_eq_getElem_cons hj, hnj]
              congr 1
              rw [List.drop_eq_getElem_cons hjp1, hnext1]
            conv_lhs => rw [h1, h2]
            simp [List.append_assoc]
          have hlen' : ns'.length < m := by
            have := congrArg List.length hns_split
            simp only [ns', List.length_append, List.length_cons, List.length_nil] at this ⊢
            omega
          have hpos' : ∀ i (hi : i < ns'.length), 1 ≤ ns'[i] := by
            intro i hi
            have hm : ns'[i] ∈ ns' := List.getElem_mem hi
            have hmem : ns'[i] ∈ ns := by
              rw [hns_split]
              rcases List.mem_append.mp hm with h1 | h2
              · exact List.mem_append_left _ (List.mem_append_left _ h1)
              · exact List.mem_append_right _ h2
            obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
            rw [← hreq]
            exact hpos r hr
          have hih := ih ns'.length hlen' start ns' rfl hpos'
          set p := altBlocks start (ns.take j)
          set c := xor start (j % 2 == 1)
          set q := altBlocks c (ns.drop (j + 2))
          have htake_len : (ns.take j).length = j := List.length_take_of_le (by omega)
          have hw_eq : altBlocks start ns = p ++ [c, !c] ++ q := by
            conv_lhs => rw [hns_split]
            rw [altBlocks_append, altBlocks_append]
            simp only [List.length_append, htake_len, List.length_cons, List.length_nil,
              Nat.add_mod_right]
            simp [p, q, c, List.append_assoc]
          have hw'_eq : altBlocks start ns' = p ++ q := by
            simp only [ns']
            rw [altBlocks_append, htake_len]
          have hp_last : p.getLast? ≠ some c := by
            have htk : ns.take j = ns.take (j - 1) ++ [ns[j - 1]'hjm1] := by
              have hj_eq : j = (j - 1) + 1 := by omega
              conv_lhs => rw [hj_eq, List.take_add_one]
              simp [hjm1]
            have hp_eq : p = altBlocks start (ns.take (j - 1)) ++
                List.replicate (ns[j - 1]'hjm1) (!c) := by
              have hlen_r : (ns.take (j - 1)).length = j - 1 := List.length_take_of_le (by omega)
              simp only [p, htk]
              rw [altBlocks_append, hlen_r]
              have hpar : xor start ((j - 1) % 2 == 1) = !c := by
                have hj_eq : j = (j - 1) + 1 := by omega
                simp only [c]
                conv_rhs => rw [hj_eq]
                rw [xor_parity_succ, Bool.not_not]
              rw [hpar]
              simp
            have hnr : 1 ≤ ns[j - 1]'hjm1 := hpos (j - 1) hjm1
            rw [hp_eq, List.getLast?_append_of_ne_nil _ (by simp; omega),
              getLast?_replicate_of_pos hnr (!c)]
            cases c <;> decide
          have hq_head : q.head? ≠ some (!c) := by
            cases hdrop : ns.drop (j + 2) with
            | nil => simp [q, hdrop]
            | cons d tl =>
              have hd_mem : d ∈ ns := by
                have : d ∈ ns.drop (j + 2) := by rw [hdrop]; exact List.mem_cons_self
                exact List.mem_of_mem_drop this
              obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hd_mem
              have hd_pos : 1 ≤ ns[r]'hr := hpos r hr
              cases hn : ns[r]'hr with
              | zero => omega
              | succ k =>
                simp only [q, hdrop, hn, altBlocks_cons, List.replicate_succ, List.cons_append,
                  List.head?_cons]
                cases c <;> decide
          have hrho := minimalityIndex_insert_ab_bool p q c hp_last hq_head
          have hh_eq : piecewiseComplexity (altBlocks start ns) =
              1 + piecewiseComplexity (altBlocks start ns') := by
            rw [hw_eq, hw'_eq, piecewiseComplexity_bool, piecewiseComplexity_bool, hrho]
            omega
          have hsum_eq : ns.sum = ns'.sum + 2 := by
            conv_lhs => rw [hns_split]
            simp [ns', List.sum_append]
            omega
          have hpos_h' : 1 ≤ piecewiseComplexity (altBlocks start ns') := by
            rw [piecewiseComplexity_bool]; omega
          dsimp only at hih ⊢
          rw [hh_eq, hsum_eq]
          have hstep := maxlen_step_ge_two hpos_h'
          omega
        · have hn_prev_ge2 : 2 ≤ ns[j - 1]'hjm1 := by have := hpos (j - 1) hjm1; omega
          have hn_next_ge2 : 2 ≤ ns[j + 1]'hjp1 := by have := hpos (j + 1) hjp1; omega
          set m1 := ns[j - 1]'hjm1
          set m2 := ns[j + 1]'hjp1
          let ns' := ns.take (j - 1) ++ [m1 + 1, m2 + 1] ++ ns.drop (j + 2)
          have hns_split : ns = ns.take (j - 1) ++ [m1, 1, m2] ++ ns.drop (j + 2) := by
            have h1 := (List.take_append_drop (j - 1) ns).symm
            have h2 : ns.drop (j - 1) = m1 :: 1 :: m2 :: ns.drop (j + 2) := by
              rw [List.drop_eq_getElem_cons hjm1]
              congr 1
              have hidx1 : j - 1 + 1 = j := by omega
              rw [hidx1, List.drop_eq_getElem_cons hj, hnj]
              congr 1
              rw [List.drop_eq_getElem_cons hjp1]
            conv_lhs => rw [h1, h2]
            simp [List.append_assoc]
          have hlen' : ns'.length < m := by
            have := congrArg List.length hns_split
            simp only [ns', List.length_append, List.length_cons, List.length_nil] at this ⊢
            omega
          have hpos' : ∀ i (hi : i < ns'.length), 1 ≤ ns'[i] := by
            intro i hi
            have hm : ns'[i] ∈ ns' := List.getElem_mem hi
            rcases List.mem_append.mp hm with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · have hmem : ns'[i] ∈ ns := List.mem_of_mem_take h1
                obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
                rw [← hreq]
                exact hpos r hr
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with h | h <;> omega
            · have hmem : ns'[i] ∈ ns := List.mem_of_mem_drop h3
              obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
              rw [← hreq]
              exact hpos r hr
          have hih := ih ns'.length hlen' start ns' rfl hpos'
          set a := xor start ((j - 1) % 2 == 1)
          set u := altBlocks start (ns.take (j - 1)) ++ List.replicate (m1 - 2) a
          set v := List.replicate (m2 - 2) a ++ altBlocks (!a) (ns.drop (j + 2))
          have htake_len : (ns.take (j - 1)).length = j - 1 := List.length_take_of_le (by omega)
          have hpar3 : xor start ((j - 1 + 3) % 2 == 1) = !a := by
            have h3 : j - 1 + 3 = (j - 1 + 2) + 1 := by omega
            rw [h3, xor_parity_succ, Nat.add_mod_right]
          have hpar2 : xor start ((j - 1 + 2) % 2 == 1) = a := by simp [a]
          have hw_eq : altBlocks start ns = u ++ [a, a, !a, a, a] ++ v := by
            conv_lhs => rw [hns_split]
            rw [altBlocks_append, altBlocks_append]
            simp only [List.length_append, htake_len, List.length_cons, List.length_nil, hpar3]
            have ha_def : xor start ((j - 1) % 2 == 1) = a := rfl
            have hm1_rep : List.replicate m1 a = List.replicate (m1 - 2) a ++ [a, a] := by
              have : m1 = (m1 - 2) + 2 := by omega
              conv_lhs => rw [this, List.replicate_add]
              rfl
            have hm2_rep : List.replicate m2 a = [a, a] ++ List.replicate (m2 - 2) a := by
              have : m2 = 2 + (m2 - 2) := by omega
              conv_lhs => rw [this, List.replicate_add]
              rfl
            rw [ha_def]
            simp only [altBlocks_cons, altBlocks_nil, List.append_nil, Bool.not_not,
              List.replicate_one, hm1_rep, hm2_rep, u, v, List.append_assoc]
            rfl
          have hw'_eq : altBlocks start ns' = u ++ [a, a, a, !a, !a, !a] ++ flipWord v := by
            simp only [ns']
            rw [altBlocks_append, altBlocks_append]
            simp only [List.length_append, htake_len, List.length_cons, List.length_nil, hpar2]
            have ha_def : xor start ((j - 1) % 2 == 1) = a := rfl
            have hm1_rep : List.replicate (m1 + 1) a =
                List.replicate (m1 - 2) a ++ [a, a, a] := by
              have : m1 + 1 = (m1 - 2) + 3 := by omega
              conv_lhs => rw [this, List.replicate_add]
              rfl
            have hm2_rep : List.replicate (m2 + 1) (!a) =
                [!a, !a, !a] ++ List.replicate (m2 - 2) (!a) := by
              have : m2 + 1 = 3 + (m2 - 2) := by omega
              conv_lhs => rw [this, List.replicate_add]
              rfl
            have hv_flip : flipWord v =
                List.replicate (m2 - 2) (!a) ++ altBlocks a (ns.drop (j + 2)) := by
              simp only [v, flipWord_append, flipWord_replicate]
              congr 1
              have := altBlocks_not (!a) (ns.drop (j + 2))
              simpa using this.symm
            rw [ha_def]
            simp only [altBlocks_cons, altBlocks_nil, List.append_nil, hm1_rep, hm2_rep, hv_flip,
              u, List.append_assoc]
            rfl
          have hrho := minimalityIndex_aabaa_bool u v a
          have hh_eq : piecewiseComplexity (altBlocks start ns) =
              piecewiseComplexity (altBlocks start ns') := by
            rw [hw_eq, hw'_eq, piecewiseComplexity_bool, piecewiseComplexity_bool, hrho]
          have hsum_eq : ns.sum + 1 = ns'.sum := by
            conv_lhs => rw [hns_split]
            simp [ns', List.sum_append]
            omega
          dsimp only at hih ⊢
          rw [hh_eq]
          omega

/-- Theorem `thm-maxlenu-binary` (Eq. `eq-maxlenu-binary`, upper bound over `Bool`):
for any binary word `u : List Bool`, `|u| ≤ ⌊h(u)² / 4⌋ + h(u) - 1`. -/
theorem length_le_piecewiseComplexity_bool (u : List Bool) :
    u.length ≤ piecewiseComplexity u ^ 2 / 4 + piecewiseComplexity u - 1 := by
  by_cases hu : u = []
  · subst hu; simp
  · have hrecon := altBlocks_runLengths u hu
    have hpos : ∀ j (hj : j < (runLengths u).length), 1 ≤ (runLengths u)[j] :=
      fun j hj ↦ runLengths_pos u _ (List.getElem_mem hj)
    have hbd := sum_le_bound_altBlocks (runLengths u).length (u.head hu) (runLengths u) rfl hpos
    dsimp only at hbd
    rw [hrecon] at hbd
    have hlen : u.length = (runLengths u).sum := by
      conv_lhs => rw [← hrecon]
      exact length_altBlocks _ _
    omega

/-- Theorem `thm-maxlenu-binary` (Eq. `eq-maxlenu-binary`, upper bound for any 2-letter alphabet):
for any word `u` over an alphabet `A` with `|A| = 2`, `|u| ≤ ⌊h(u)² / 4⌋ + h(u) - 1`. -/
theorem length_le_piecewiseComplexity_binary {A : Type u} [Fintype A] (hcard : Fintype.card A = 2)
    (u : List A) :
    u.length ≤ piecewiseComplexity u ^ 2 / 4 + piecewiseComplexity u - 1 := by
  classical
  have e : A ≃ Bool := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_bool])
  have hu_eq : (u.map e).map e.symm = u := by simp
  by_cases hnil : u = []
  · subst hnil; simp
  · have hne_bool : u.map e ≠ [] := by simp [hnil]
    have hh : piecewiseComplexity u = piecewiseComplexity (u.map e) := by
      conv_lhs => rw [← hu_eq]
      exact piecewiseComplexity_map_injective e.symm.injective hne_bool
    have hbd := length_le_piecewiseComplexity_bool (u.map e)
    simpa [hh] using hbd

/-- Theorem `thm-maxlenu-binary` (tightness over `Bool`):
for every `m ≥ 1`, there exists a binary word `u : List Bool` with `h(u) = m` and
`|u| = ⌊m² / 4⌋ + m - 1`. -/
theorem exists_bool_word_attaining_maxlen {m : ℕ} (hm : 1 ≤ m) :
    ∃ u : List Bool, piecewiseComplexity u = m ∧ u.length = m ^ 2 / 4 + m - 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨[], by simp, by decide⟩
  · let e := (m + 1) / 2
    let k := m / 2 + 1
    let ns : List ℕ := List.ofFn fun i : Fin k ↦
      if i.1 = 0 ∨ i.1 + 1 = k then e else e + 1
    have hk : 2 ≤ ns.length := by simp [ns, k]; omega
    have hpos : ∀ j (hj : j < ns.length), 1 ≤ ns[j] := by
      intro j hj
      simp only [ns, List.getElem_ofFn]
      split_ifs <;> omega
    have hge2 : ∀ j (hj : j < ns.length), 0 < j → j + 1 < ns.length → 2 ≤ ns[j] := by
      intro j hj h1 h2
      simp only [ns, List.getElem_ofFn, List.length_ofFn] at h2 ⊢
      have : ¬ (j = 0 ∨ j + 1 = k) := by omega
      simp [this]
      omega
    refine ⟨altBlocks false ns, ?_, ?_⟩
    · rw [piecewiseComplexity_bool, minimalityIndex_altBlocks false ns hk hpos hge2]
      have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j : Fin ns.length ↦
            if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1]) = e + 1 := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun j _ ↦ ?_
          simp only [ns, List.getElem_ofFn, List.length_ofFn]
          split_ifs <;> omega
        · have h0 := Finset.le_sup' (f := fun j : Fin ns.length ↦
            if j.1 = 0 ∨ j.1 + 1 = ns.length then ns[j.1] + 1 else ns[j.1])
            (Finset.mem_univ ⟨0, by omega⟩)
          have h0_val : (if (⟨0, by omega⟩ : Fin ns.length).1 = 0 ∨
              (⟨0, by omega⟩ : Fin ns.length).1 + 1 = ns.length then
              ns[(⟨0, by omega⟩ : Fin ns.length).1] + 1 else
              ns[(⟨0, by omega⟩ : Fin ns.length).1]) = e + 1 := by
            simp [ns]
          rw [h0_val] at h0
          exact h0
      rw [hsup]
      simp only [ns, List.length_ofFn]
      omega
    · rw [length_altBlocks]
      have hsum : ns.sum = 2 * e + (k - 2) * (e + 1) := by
        have hk2 : 2 ≤ k := by omega
        have hsum_fn : ns.sum = ∑ i : Fin k, (if i.1 = 0 ∨ i.1 + 1 = k then e else e + 1) :=
          List.sum_ofFn
        rw [hsum_fn]
        have hsplit :
            ∑ i : Fin k, (if i.1 = 0 ∨ i.1 + 1 = k then e else e + 1) + 2 =
              ∑ i : Fin k, (e + 1) := by
          have h2 : ∑ i : Fin k, (if i.1 = 0 ∨ i.1 + 1 = k then (1 : ℕ) else 0) = 2 := by
            let j0 : Fin k := ⟨0, by omega⟩
            let jk : Fin k := ⟨k - 1, by omega⟩
            have hjne : j0 ≠ jk := by
              intro h; have := congrArg Fin.val h; simp [j0, jk] at this; omega
            rw [← Finset.sum_subset (Finset.subset_univ ({j0, jk} : Finset (Fin k)))]
            · rw [Finset.sum_pair hjne]
              simp [j0, jk, show k - 1 + 1 = k by omega]
            · intro i _ hi
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              have h1 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
              have h2' : i.1 + 1 ≠ k := fun h ↦ hi.2 (Fin.ext (by simp [jk]; omega))
              simp [h1, h2']
          rw [← h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsplit
        have hmul : k * (e + 1) = 2 * (e + 1) + (k - 2) * (e + 1) := by
          rw [← Nat.add_mul, show 2 + (k - 2) = k by omega]
        omega
      rw [hsum]
      rcases Nat.even_or_odd m with ⟨g, rfl⟩ | ⟨g, rfl⟩
      · cases g with
        | zero => omega
        | succ g' =>
          have he : e = g' + 1 := by omega
          have hk_eq : k = g' + 2 := by omega
          rw [he, hk_eq]
          have hsq : (g' + 1 + (g' + 1)) ^ 2 / 4 = (g' + 1) * (g' + 1) := by
            have : (g' + 1 + (g' + 1)) ^ 2 = 4 * ((g' + 1) * (g' + 1)) := by ring
            rw [this, Nat.mul_div_right _ (by omega)]
          rw [hsq]
          have hsub1 : g' + 2 - 2 = g' := by omega
          have hsub2 : (g' + 1) * (g' + 1) + (g' + 1 + (g' + 1)) - 1 =
              (g' + 1) * (g' + 1) + 2 * g' + 1 := by omega
          rw [hsub1, hsub2]
          ring
      · cases g with
        | zero => omega
        | succ g' =>
          have he : e = g' + 2 := by omega
          have hk_eq : k = g' + 2 := by omega
          rw [he, hk_eq]
          have hsq : (2 * (g' + 1) + 1) ^ 2 / 4 = (g' + 1) * (g' + 1) + (g' + 1) := by
            have : (2 * (g' + 1) + 1) ^ 2 = 1 + 4 * ((g' + 1) * (g' + 1) + (g' + 1)) := by ring
            rw [this, Nat.add_mul_div_left _ _ (by omega)]
            omega
          rw [hsq]
          have hsub1 : g' + 2 - 2 = g' := by omega
          have hsub2 : (g' + 1) * (g' + 1) + (g' + 1) + (2 * (g' + 1) + 1) - 1 =
              (g' + 1) * (g' + 1) + 3 * (g' + 1) := by omega
          rw [hsub1, hsub2]
          ring

/-- Theorem `thm-maxlenu-binary` (tightness for any 2-letter alphabet `A`):
for every `m ≥ 1`, there exists `u : List A` with `h(u) = m` and `|u| = ⌊m² / 4⌋ + m - 1`. -/
theorem exists_binary_word_attaining_maxlen {A : Type u} [Fintype A] (hcard : Fintype.card A = 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ u : List A, piecewiseComplexity u = m ∧ u.length = m ^ 2 / 4 + m - 1 := by
  classical
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have e : Bool ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_bool, hcard])
  obtain ⟨w, hw_h, hw_len⟩ := exists_bool_word_attaining_maxlen hm
  refine ⟨w.map e, ?_, by simpa using hw_len⟩
  by_cases hw : w = []
  · subst hw
    simp only [List.map_nil, piecewiseComplexity_nil] at hw_h ⊢
    exact hw_h
  · rw [piecewiseComplexity_map_injective e.injective hw, hw_h]

end BinaryMaxLength

end Papers.arxiv_2412_16560

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie Simpson, "Palindromic Periodicities",
   arXiv:2402.05381, https://arxiv.org/abs/2402.05381. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Combinatorics.Words.Christoffel

/-!
# Palindromic Periodicities: Preliminaries

This module formalizes Section 1 of Jamie Simpson's *Palindromic Periodicities*
(`arXiv:2402.05381`): finite-word periodicity lemmas, half-integer (`ℤ/2`) center/radius
coordinates and reflection equations, the prefix and factor characterizations of palindromic
periodicities, essential versus non-essential palindromic centers, the alternative center-sum
definition, period extension from two essential centers, and sharp alphabet-size bounds by center
parity.

## Main declarations

- `border_hasPeriod`, `fineWilf_hasPeriod`, `hasPeriod_take_drop_sub`, `hasPeriod_of_infix_dvd`,
  `hasPeriod_append_append_of_overlap`, `hasPeriod_gcd_of_eq_slice`:
  word periodicity preliminaries.
- `FactorContainsCenter`, `getElem_eq_of_palindrome_slice`,
  `getElem_eq_twoC_of_palindrome_slice`, `reverse_slice_eq_of_palindrome_slice`,
  `not_slice_eq_without_reverse_e1_5`, `palindrome_slice_shrink`:
  half-integer (`ℤ/2`) center containment and palindrome reflection identities.
- `IsPalindromicPeriodicityWith`, `normalizeOffset`, `IsPalindromicPeriodicityAt`,
  `IsPalindromicPeriodicityOfPeriod`, `IsPalindromicPeriodicity`,
  `intro_def_extra_clause_counterexample`, `isPalindromicPeriodicityOfPeriod_iff_prefix`,
  `isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith`,
  `exists_palindrome_rotate_of_not_odd_odd`, `not_palindrome_rotate_zero_one`:
  palindromic periodicity predicates, intro-definition witness, prefix/offset equivalences, and
  single-palindrome rotation.
- `IsCenterOfPalPrefixOrSuffix`, `isCenterOfPalPrefixOrSuffix_essential`,
  `non_essential_center_not_prefix_or_suffix_witness`, `maxEssentialPrefLen`,
  `maxEssentialPrefLen_def`, `maxEssentialSuffLen`, `maxEssentialSuffLen_def`,
  `alt_def_without_length_bound_counterexample`, `isPalindromicPeriodicityWith_iff_forall_center`,
  `isPalindromicPeriodicityWith_iff_alt`, `isPalindromicPeriodicityWith_iff_alt_distinct`:
  essential centers, alternative definition equivalences, and length-bound counterexample.
- `eq_of_hasPeriod_eq_slice`, `eq_of_isPalindromicPeriodicityWith_eq_slice`,
  `card_toFinset_le_of_hasPeriod`, `card_toFinset_le_of_isPalindromicPeriodicityWith_even_even`,
  `card_toFinset_le_of_isPalindromicPeriodicityWith_odd_even`,
  `card_toFinset_le_of_isPalindromicPeriodicityWith_odd_odd`, and tightness witnesses:
  extension from a half-period / two essential centers and alphabet-size bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.05381`, Section 1,
compiled lines 69–167):
- `\label{border implies periodic}` (Remark 1.1) — `border_hasPeriod`.
- `\label{FW}` (Lemma 1.2) — `fineWilf_hasPeriod`.
- `\label{LA}` (Lemma 1.3) — `hasPeriod_take_drop_sub`.
- `\label{L4}` (Lemma 1.4) — `hasPeriod_of_infix_dvd`.
- `\label{overlapping periodicities}` (Lemma 1.5) — `hasPeriod_append_append_of_overlap`.
- `\label{new lemma}` (Lemma 1.6) — `hasPeriod_gcd_of_eq_slice`.
- `\eqref{e1}` and `\eqref{e1.5}` (lines 127–135) — `FactorContainsCenter`,
  `getElem_eq_of_palindrome_slice`, `getElem_eq_twoC_of_palindrome_slice`,
  `reverse_slice_eq_of_palindrome_slice`, `not_slice_eq_without_reverse_e1_5`,
  `palindrome_slice_shrink`.
- Definition (lines 58, 70, 157) & single-palindrome observation (line 157) —
  `IsPalindromicPeriodicityOfPeriod`, `intro_def_extra_clause_counterexample`,
  `exists_palindrome_rotate_of_not_odd_odd`, `not_palindrome_rotate_zero_one`.
- `\label{remark}` (Remark 1.7, line 159) — `isPalindromicPeriodicityOfPeriod_iff_prefix`,
  `isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith`.
- Essential centers remark (Remark 1.8, lines 161–163) — `isCenterOfPalPrefixOrSuffix_essential`,
  `non_essential_center_not_prefix_or_suffix_witness`.
- Alternative definition (line 165) — `alt_def_without_length_bound_counterexample`,
  `isPalindromicPeriodicityWith_iff_forall_center`, `isPalindromicPeriodicityWith_iff_alt`,
  `isPalindromicPeriodicityWith_iff_alt_distinct`.
- `\label{extending from half-period}` (Remark 1.9, line 167) — `eq_of_hasPeriod_eq_slice`,
  `eq_of_isPalindromicPeriodicityWith_eq_slice`, `card_toFinset_le_of_hasPeriod`,
  `card_toFinset_le_of_isPalindromicPeriodicityWith_even_even`,
  `card_toFinset_le_of_isPalindromicPeriodicityWith_odd_even`,
  `card_toFinset_le_of_isPalindromicPeriodicityWith_odd_odd`, and tightness witnesses.

## Formalization Notes

- **Introduction definition extra clause (`main.tex:70`)**: adds the extra condition
  "`|p| ≥ 2` and `|s| ≥ 2` or one of `s` and `t` [typo for `p` and `s`] has length at least `2`
  and this factor occurs at least twice in `w`", which contradicts the Abstract (`line 58`), the
  recalled definition and `(b, acca)` / `(cabac, ε)` examples on `line 157`, the alternative
  definition (`line 165`), Remark 2.4, Lemma 3.6 (`[0, 0]`), and Table 2 (`[0, 1]^6` of period `2`).
  `IsPalindromicPeriodicityOfPeriod` follows `lines 58, 157`;
  `intro_def_extra_clause_counterexample` witnesses the failure on `[0, 1, 0, 1]`, `[0, 1]^6`,
  and `[0, 0]`.
- **Equation (1.2) (`\label{e1.5}`, line 132)**: states `w[i..j] = w[2c - j .. 2c - i]` for any
  factor `w[i..j]` inside a palindrome centered at `c`. As witnessed by
  `not_slice_eq_without_reverse_e1_5` (`w = [0, 1, 2, 1, 0]` over `Fin 3`, `c = 3`, `i = 1`,
  `j = 2`), equality holds only after reversing one side: `R(w[i..j]) = w[2c - j .. 2c - i]`
  (`reverse_slice_eq_of_palindrome_slice`).
- **Alternative definition (line 165)**: characterizes a palindromic periodicity of offset `r` and
  half-period `h` by requiring each `r + k * h ≤ |w|` to center a palindromic prefix or suffix and
  the longest such prefix and suffix lengths to sum to at least `|w|`, without explicitly stating
  `2h ≤ |w|` (or distinct prefix/suffix centers). When `2h > |w|`, a single essential center at
  `(|w| + 1)/2` centers all of `w` as both a prefix and a suffix of length `|w|`
  (`alt_def_without_length_bound_counterexample`, `w = [0, 1, 0]`, `twoR = 4`, `twoH = 4`).
  Repaired both by adding `twoH ≤ w.length` (`isPalindromicPeriodicityWith_iff_alt`) and by
  requiring two distinct essential centers in `[1/2, |w| + 1/2]`
  (`isPalindromicPeriodicityWith_iff_alt_distinct`).
-/

@[expose] public section

namespace Papers.arxiv_2402_05381

section WordPeriodicityPreliminaries

variable {α : Type*}

private lemma mod_add_left_cancel {m a x y : ℕ} (hm : 0 < m)
    (h : (a + x) % m = (a + y) % m) : x % m = y % m := by
  have h1 : ((m - a % m) + (a + x)) % m = ((m - a % m) + (a + y)) % m := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have hlt : a % m < m := Nat.mod_lt a hm
  have hstep : ∀ z : ℕ, ((m - a % m) + (a + z)) % m = z % m := fun z ↦ by
    rw [← Nat.add_assoc, Nat.add_mod (m - a % m + a) z m,
      ← Nat.add_mod_mod (m - a % m) a m, show m - a % m + a % m = m by omega,
      Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  exact (hstep x).symm.trans (h1.trans (hstep y))

/-- If `x` is a proper border of `w` (`x <+: w`, `x <:+ w`, `x.length < w.length`), then `w` has
period `w.length - x.length`. -/
theorem border_hasPeriod {w x : List α} (hpref : x <+: w) (hsuff : x <:+ w)
    (hlt : x.length < w.length) : List.HasBoundedPeriod w (w.length - x.length) := by
  rw [List.hasBoundedPeriod_iff_take_eq_drop]
  refine ⟨by omega, by omega, ?_⟩
  rcases hpref with ⟨t, rfl⟩
  rcases hsuff with ⟨l, hl⟩
  simp only [List.length_append] at hlt ⊢
  rw [show x.length + t.length - (x.length + t.length - x.length) = x.length by omega,
    List.take_left]
  have hl_len : l.length = t.length := by
    have := congrArg List.length hl
    simp only [List.length_append] at this
    omega
  rw [← hl, show x.length + t.length - x.length = l.length by omega]
  exact List.drop_left.symm

/-- Periodicity lemma of Fine and Wilf on finite words: two periods `p` and `q` of `w` yield
period `Nat.gcd p q` whenever `p + q - Nat.gcd p q ≤ w.length`. -/
theorem fineWilf_hasPeriod {w : List α} {p q : ℕ} (hp : List.HasBoundedPeriod w p)
    (hq : List.HasBoundedPeriod w q) (hlen : p + q - Nat.gcd p q ≤ w.length) :
    List.HasBoundedPeriod w (Nat.gcd p q) :=
  hp.gcd hq hlen

/-- If a word `w` has periods `p` and `q` with `q < p`, then both its prefix of length
`w.length - q` and its suffix obtained by dropping `q` letters have period `p - q`. -/
theorem hasPeriod_take_drop_sub {w : List α} {p q : ℕ} (hp : List.HasBoundedPeriod w p)
    (hq : List.HasBoundedPeriod w q) (hqp : q < p) :
    List.HasBoundedPeriod (w.take (w.length - q)) (p - q) ∧
      List.HasBoundedPeriod (w.drop q) (p - q) := by
  have hplen := hp.le_length
  have htake : List.HasBoundedPeriod (w.take (w.length - q)) (p - q) := by
    refine List.hasBoundedPeriod_iff_getElem.mpr
      ⟨by omega, by simp only [List.length_take]; omega, fun i hi ↦ ?_⟩
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take]
    have h1 := hp.getElem_eq_add (i := i) (by omega)
    have h2 := hq.getElem_eq_add (i := i + (p - q)) (by omega)
    exact h1.trans (by convert h2.symm using 2; omega)
  have hdrop : List.HasBoundedPeriod (w.drop q) (p - q) := by
    refine List.hasBoundedPeriod_iff_getElem.mpr
      ⟨by omega, by simp only [List.length_drop]; omega, fun i hi ↦ ?_⟩
    simp only [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    have h1 := hq.getElem_eq_add (i := i) (by omega)
    have h2 := hp.getElem_eq_add (i := i) (by omega)
    have h1' : w[q + i]'(by omega) = w[i]'(by omega) := by convert h1.symm using 2; omega
    have h2' : w[i]'(by omega) = w[q + (i + (p - q))]'(by omega) := by convert h2 using 2; omega
    exact h1'.trans h2'
  exact ⟨htake, hdrop⟩

/-- If `w` has period `q` and contains a factor `u` of length at least `q` with period `r`
dividing `q`, then `w` has period `r`. -/
theorem hasPeriod_of_infix_dvd {w u : List α} {q r : ℕ} (hw : List.HasBoundedPeriod w q)
    (huw : u <:+: w) (hqu : q ≤ u.length) (hu : List.HasBoundedPeriod u r) (hrq : r ∣ q) :
    List.HasBoundedPeriod w r := by
  rcases huw with ⟨s, t, rfl⟩
  have hq_pos := hw.pos; have hr_pos := hu.pos; have hr_le_q : r ≤ q := Nat.le_of_dvd hq_pos hrq
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨hr_pos, hr_le_q.trans hw.le_length, fun i hi ↦ ?_⟩
  let j₁ := (i + q - s.length % q) % q
  let j₂ := (i + r + q - s.length % q) % q
  have hj₁_lt : j₁ < q := Nat.mod_lt _ hq_pos
  have hj₂_lt : j₂ < q := Nat.mod_lt _ hq_pos
  have hj₁_u : j₁ < u.length := hj₁_lt.trans_le hqu
  have hj₂_u : j₂ < u.length := hj₂_lt.trans_le hqu
  have hsm_lt : s.length % q < q := Nat.mod_lt _ hq_pos
  have hmod_q₁ : (s.length + j₁) % q = i % q := by
    dsimp only [j₁]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show s.length % q + (i + q - s.length % q) = i + q by omega, Nat.add_mod_right]
  have hmod_q₂ : (s.length + j₂) % q = (i + r) % q := by
    dsimp only [j₂]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show s.length % q + (i + r + q - s.length % q) = i + r + q by omega, Nat.add_mod_right]
  have hw1 : (s ++ u ++ t)[i] = (s ++ u ++ t)[s.length + j₁]'(by simp; omega) :=
    hw.getElem_eq_of_mod_eq (by omega) (by simp only [List.length_append]; omega) hmod_q₁.symm
  have hw2 : (s ++ u ++ t)[s.length + j₂]'(by simp; omega) = (s ++ u ++ t)[i + r] :=
    hw.getElem_eq_of_mod_eq (by simp only [List.length_append]; omega) hi hmod_q₂
  have hu_get₁ : (s ++ u ++ t)[s.length + j₁]'(by simp; omega) = u[j₁] := by
    simp only [List.append_assoc, List.getElem_append_right (by omega : s.length ≤ s.length + j₁),
      Nat.add_sub_cancel_left, List.getElem_append_left hj₁_u]
  have hu_get₂ : (s ++ u ++ t)[s.length + j₂]'(by simp; omega) = u[j₂] := by
    simp only [List.append_assoc, List.getElem_append_right (by omega : s.length ≤ s.length + j₂),
      Nat.add_sub_cancel_left, List.getElem_append_left hj₂_u]
  have hj_mod_r : j₁ % r = j₂ % r := by
    have hs₁ : (s.length + j₁) % r = i % r := by
      simpa only [Nat.mod_mod_of_dvd _ hrq] using congrArg (· % r) hmod_q₁
    have hs₂ : (s.length + j₂) % r = (i + r) % r := by
      simpa only [Nat.mod_mod_of_dvd _ hrq] using congrArg (· % r) hmod_q₂
    rw [Nat.add_mod_right] at hs₂; exact mod_add_left_cancel hr_pos (hs₁.trans hs₂.symm)
  exact hw1.trans (hu_get₁.trans ((hu.getElem_eq_of_mod_eq hj₁_u hj₂_u hj_mod_r).trans
    (hu_get₂.symm.trans hw2)))

/-- If `u ++ v` and `v ++ w` both have period `p` and `p ≤ v.length`, then `u ++ v ++ w` has
period `p`. -/
theorem hasPeriod_append_append_of_overlap {u v w : List α} {p : ℕ}
    (huv : List.HasBoundedPeriod (u ++ v) p) (hvw : List.HasBoundedPeriod (v ++ w) p)
    (hpv : p ≤ v.length) :
    List.HasBoundedPeriod (u ++ v ++ w) p := by
  refine List.hasBoundedPeriod_iff_getElem.mpr
    ⟨huv.pos, by simp only [List.length_append]; omega, fun i hi ↦ ?_⟩
  simp only [List.length_append] at hi
  by_cases hil : i + p < (u ++ v).length
  · rw [List.getElem_append_left hil,
      List.getElem_append_left (by simp only [List.length_append] at hil ⊢; omega)]
    exact huv.getElem_eq_add hil
  · simp only [List.length_append] at hil
    have hstep := hvw.getElem_eq_add (i := i - u.length) (by simp only [List.length_append]; omega)
    simp only [List.append_assoc, List.getElem_append_right (by omega : u.length ≤ i),
      List.getElem_append_right (by omega : u.length ≤ i + p)]
    convert hstep using 2; omega

/-- If `w` has period `p` and contains equal length-`q` factors starting at `i` and `j` with
`i + 1 < j < i + q`, `j + q ≤ w.length`, and `p ≤ q`, then `w` has period `Nat.gcd p (j - i)`. -/
theorem hasPeriod_gcd_of_eq_slice {w : List α} {p q i j : ℕ} (hw : List.HasBoundedPeriod w p)
    (hij : i + 1 < j) (hjq : j < i + q) (hjlen : j + q ≤ w.length) (hpq : p ≤ q)
    (heq : (w.drop i).take q = (w.drop j).take q) :
    List.HasBoundedPeriod w (Nat.gcd p (j - i)) := by
  let f := (w.drop i).take (j + q - i)
  have hf_len : f.length = j + q - i := by simp only [f, List.length_take, List.length_drop]; omega
  have hf_infix : f <:+: w := (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hpref_f : (w.drop i).take q <+: f := ⟨(w.drop (i + q)).take (j - i), by
    dsimp only [f]; rw [← show q + (j - i) = j + q - i by omega, List.take_add, List.drop_drop]⟩
  have hsuff_f : (w.drop i).take q <:+ f := by
    rw [heq]; refine ⟨(w.drop i).take (j - i), ?_⟩
    dsimp only [f]
    rw [← show (j - i) + q = j + q - i by omega, List.take_add, List.drop_drop,
      show i + (j - i) = j by omega]
  have hq_lt_f : ((w.drop i).take q).length < f.length := by
    simp only [List.length_take, List.length_drop, hf_len]; omega
  have hf_sub : List.HasBoundedPeriod f (j - i) := by
    have h := border_hasPeriod hpref_f hsuff_f hq_lt_f
    have htake_len : ((w.drop i).take q).length = q := by
      simp only [List.length_take, List.length_drop]; omega
    rwa [hf_len, htake_len, show j + q - i - q = j - i by omega] at h
  have hf_gcd : List.HasBoundedPeriod f (Nat.gcd p (j - i)) := by
    have hg_pos : 0 < Nat.gcd p (j - i) := Nat.gcd_pos_of_pos_left _ hw.pos
    exact fineWilf_hasPeriod (hw.infix hf_infix (by omega)) hf_sub (by rw [hf_len]; omega)
  exact hasPeriod_of_infix_dvd hw hf_infix (by omega) hf_gcd (Nat.gcd_dvd_left p (j - i))

end WordPeriodicityPreliminaries

section HalfIntegerCentersAndReflection

variable {α : Type*}

/-- Half-integer (`ℤ/2`) center containment convention: for a 1-based factor `w[a..b]`, the
doubled center `twoC : ℤ` (`2 * c`) belongs to `w[a..b]` iff `2 * a - 1 ≤ twoC ∧ twoC ≤ 2 * b`,
so `a - 1/2` is included and `b + 1/2` is excluded. -/
def FactorContainsCenter (a b : ℕ) (twoC : ℤ) : Prop :=
  2 * (a : ℤ) - 1 ≤ twoC ∧ twoC ≤ 2 * (b : ℤ)

lemma factorContainsCenter_def (a b : ℕ) (twoC : ℤ) :
    FactorContainsCenter a b twoC = (2 * (a : ℤ) - 1 ≤ twoC ∧ twoC ≤ 2 * (b : ℤ)) :=
  rfl

@[simp, grind =] lemma factorContainsCenter_iff {a b : ℕ} {twoC : ℤ} :
    FactorContainsCenter a b twoC ↔ 2 * (a : ℤ) - 1 ≤ twoC ∧ twoC ≤ 2 * (b : ℤ) :=
  Iff.rfl

/-- Palindrome reflection identity in 0-based indexing: if `(w.drop a).take (b - a)` is a
palindrome (`b ≤ w.length`), then `w[i] = w[a + b - 1 - i]` for all `a ≤ i < b`. -/
theorem getElem_eq_of_palindrome_slice {w : List α} {a b i : ℕ}
    (hpal : ((w.drop a).take (b - a)).Palindrome)
    (hai : a ≤ i) (hib : i < b) (hb : b ≤ w.length) :
    w[i] = w[a + b - 1 - i]'(by omega) := by
  have hlen : ((w.drop a).take (b - a)).length = b - a := by
    simp only [List.length_take, List.length_drop]; omega
  have heq := hpal.getElem_eq_sub (i := i - a) (by omega)
  simp only [hlen, List.getElem_take, List.getElem_drop] at heq
  convert heq using 2 <;> omega

/-- Palindrome reflection identity using 1-based doubled center `twoC = (a : ℤ) + 1 + b`: for
`a ≤ i < b ≤ w.length`, `w[i] = w[(twoC - 2 - i).toNat]`. -/
theorem getElem_eq_twoC_of_palindrome_slice {w : List α} {a b i : ℕ} {twoC : ℤ}
    (hpal : ((w.drop a).take (b - a)).Palindrome) (htwoC : twoC = (a : ℤ) + 1 + (b : ℤ))
    (hai : a ≤ i) (hib : i < b) (hb : b ≤ w.length) :
    w[i] = w[(twoC - 2 - (i : ℤ)).toNat]'(by omega) := by
  have h := getElem_eq_of_palindrome_slice hpal hai hib hb
  convert h using 2
  omega

/-- Palindrome slice reflection identity (with reversal): if `((w.drop a).take (b - a)).Palindrome`
(`a ≤ i ≤ j ≤ b ≤ w.length`), then
`((w.drop i).take (j - i)).reverse = (w.drop (a + b - j)).take (j - i)`. -/
theorem reverse_slice_eq_of_palindrome_slice {w : List α} {a b i j : ℕ}
    (hpal : ((w.drop a).take (b - a)).Palindrome)
    (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b) (hb : b ≤ w.length) :
    ((w.drop i).take (j - i)).reverse = (w.drop (a + b - j)).take (j - i) := by
  have hlen₁ : ((w.drop i).take (j - i)).reverse.length = j - i := by
    simp only [List.length_reverse, List.length_take, List.length_drop]; omega
  have hlen₂ : ((w.drop (a + b - j)).take (j - i)).length = j - i := by
    simp only [List.length_take, List.length_drop]; omega
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun m hm₁ hm₂ ↦ ?_
  have hm : m < j - i := by simpa only [hlen₂] using hm₂
  rw [List.getElem_reverse, List.getElem_take, List.getElem_drop,
    List.getElem_take, List.getElem_drop]
  have hlen_sub : ((w.drop i).take (j - i)).length = j - i := by
    simp only [List.length_take, List.length_drop]; omega
  simp only [hlen_sub]
  have href := getElem_eq_of_palindrome_slice hpal (i := i + (j - i - 1 - m))
    (by omega) (by omega) hb
  convert href using 2
  omega

/-- Counterexample showing that the slice-reflection equation without reversal fails on a
non-palindromic factor: for `w = [0, 1, 2, 1, 0]` over `Fin 3`, the whole word is a palindrome,
yet `(w.drop 0).take 2 = [0, 1] ≠ [1, 0] = (w.drop 3).take 2`. -/
lemma not_slice_eq_without_reverse_e1_5 :
    let w : List (Fin 3) := [0, 1, 2, 1, 0]
    ((w.drop 0).take 5).Palindrome ∧ (w.drop 0).take 2 ≠ (w.drop 3).take 2 := by
  decide

/-- Shrinking a palindrome factor of length at least `2` by one letter on each end yields a nested
palindrome. -/
theorem palindrome_slice_shrink {w : List α} {a b : ℕ}
    (hpal : ((w.drop a).take (b - a)).Palindrome) (hab : a + 2 ≤ b) (hb : b ≤ w.length) :
    ((w.drop (a + 1)).take (b - 1 - (a + 1))).Palindrome := by
  rw [List.palindrome_iff_forall_getElem]
  have hlen : ((w.drop (a + 1)).take (b - 1 - (a + 1))).length = b - a - 2 := by
    simp only [List.length_take, List.length_drop]; omega
  intro m hm
  rw [hlen] at hm
  simp only [hlen, List.getElem_take, List.getElem_drop]
  have href := getElem_eq_of_palindrome_slice hpal (i := a + 1 + m) (by omega) (by omega) hb
  convert href using 2
  omega

end HalfIntegerCentersAndReflection

section PalindromicPeriodicityDefs

variable {α : Type*}

/-- Canonical palindromic periodicity predicate with 1-based doubled offset `twoR` (`2 * r`) and
doubled half-period (full period) `twoH` (`2 * h`): `1 ≤ twoR ≤ twoH ≤ w.length`, the prefix
`w.take (twoR - 1)` and the following factor `(w.drop (twoR - 1)).take (twoH - (twoR - 1))` are
palindromes, and `w` has period `twoH`. -/
def IsPalindromicPeriodicityWith (w : List α) (twoR twoH : ℕ) : Prop :=
  1 ≤ twoR ∧ twoR ≤ twoH ∧ twoH ≤ w.length ∧
    (w.take (twoR - 1)).Palindrome ∧
    ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).Palindrome ∧
    List.HasBoundedPeriod w twoH

lemma isPalindromicPeriodicityWith_def (w : List α) (twoR twoH : ℕ) :
    IsPalindromicPeriodicityWith w twoR twoH =
      (1 ≤ twoR ∧ twoR ≤ twoH ∧ twoH ≤ w.length ∧
        (w.take (twoR - 1)).Palindrome ∧
        ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).Palindrome ∧
        List.HasBoundedPeriod w twoH) :=
  rfl

@[simp, grind =] lemma isPalindromicPeriodicityWith_iff {w : List α} {twoR twoH : ℕ} :
    IsPalindromicPeriodicityWith w twoR twoH ↔
      1 ≤ twoR ∧ twoR ≤ twoH ∧ twoH ≤ w.length ∧
        (w.take (twoR - 1)).Palindrome ∧
        ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).Palindrome ∧
        List.HasBoundedPeriod w twoH :=
  Iff.rfl

/-- Decidable instance for `IsPalindromicPeriodicityWith` over alphabets with decidable equality.
-/
instance instDecidableIsPalindromicPeriodicityWith [DecidableEq α] (w : List α) (twoR twoH : ℕ) :
    Decidable (IsPalindromicPeriodicityWith w twoR twoH) :=
  decidable_of_iff _ isPalindromicPeriodicityWith_iff.symm

lemma IsPalindromicPeriodicityWith.one_le_twoR {w : List α} {twoR twoH : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) : 1 ≤ twoR := h.1

lemma IsPalindromicPeriodicityWith.twoR_le_twoH {w : List α} {twoR twoH : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) : twoR ≤ twoH := h.2.1

lemma IsPalindromicPeriodicityWith.twoH_le_length {w : List α} {twoR twoH : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) : twoH ≤ w.length := h.2.2.1

lemma IsPalindromicPeriodicityWith.palindrome_prefix {w : List α} {twoR twoH : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) : (w.take (twoR - 1)).Palindrome :=
  h.2.2.2.1

lemma IsPalindromicPeriodicityWith.palindrome_infix {w : List α} {twoR twoH : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) :
    ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).Palindrome :=
  h.2.2.2.2.1

lemma IsPalindromicPeriodicityWith.hasPeriod {w : List α} {twoR twoH : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) : List.HasBoundedPeriod w twoH :=
  h.2.2.2.2.2

/-- Normalize an arbitrary integer doubled offset `twoR : ℤ` modulo `twoH` into `{1, ..., twoH}`
(or `0` when `twoH = 0`), so offset `0` represents `twoH`. -/
def normalizeOffset (twoR : ℤ) (twoH : ℕ) : ℕ :=
  if twoH = 0 then 0 else Int.toNat ((twoR - 1) % (twoH : ℤ)) + 1

lemma normalizeOffset_def (twoR : ℤ) (twoH : ℕ) :
    normalizeOffset twoR twoH =
      if twoH = 0 then 0 else Int.toNat ((twoR - 1) % (twoH : ℤ)) + 1 :=
  rfl

lemma normalizeOffset_pos {twoR : ℤ} {twoH : ℕ} (h : 0 < twoH) :
    1 ≤ normalizeOffset twoR twoH := by
  simp only [normalizeOffset, Nat.ne_of_gt h, ↓reduceIte]; omega

lemma normalizeOffset_le {twoR : ℤ} {twoH : ℕ} (h : 0 < twoH) :
    normalizeOffset twoR twoH ≤ twoH := by
  simp only [normalizeOffset, Nat.ne_of_gt h, ↓reduceIte]
  have hlt := Int.emod_lt_of_pos (twoR - 1) (Int.natCast_pos.mpr h)
  have hnn := Int.emod_nonneg (twoR - 1) (Int.natCast_ne_zero.mpr h.ne')
  omega

lemma normalizeOffset_eq_self {r twoH : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ twoH) :
    normalizeOffset (r : ℤ) twoH = r := by
  have hpos : 0 < twoH := by omega
  simp only [normalizeOffset, Nat.ne_of_gt hpos, ↓reduceIte]
  have hmod : ((r : ℤ) - 1) % (twoH : ℤ) = (r : ℤ) - 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  omega

lemma normalizeOffset_add_mul (twoR k : ℤ) (twoH : ℕ) :
    normalizeOffset (twoR + k * (twoH : ℤ)) twoH = normalizeOffset twoR twoH := by
  by_cases h0 : twoH = 0
  · simp only [normalizeOffset, h0, ↓reduceIte]
  · simp only [normalizeOffset, h0, ↓reduceIte]
    rw [show twoR + k * (twoH : ℤ) - 1 = (twoR - 1) + k * (twoH : ℤ) by omega,
      Int.add_mul_emod_self_right]

lemma normalizeOffset_mod {twoR : ℤ} {twoH : ℕ} (h : 0 < twoH) :
    (normalizeOffset twoR twoH : ℤ) % (twoH : ℤ) = twoR % (twoH : ℤ) := by
  simp only [normalizeOffset, Nat.ne_of_gt h, ↓reduceIte]
  have hnn := Int.emod_nonneg (twoR - 1) (Int.natCast_ne_zero.mpr h.ne')
  rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hnn, Int.emod_add_emod,
    show twoR - 1 + 1 = twoR by omega]

/-- Palindromic periodicity predicate with an arbitrary integer doubled offset `twoR : ℤ`
normalized modulo `twoH` into `{1, ..., twoH}`. -/
def IsPalindromicPeriodicityAt (w : List α) (twoR : ℤ) (twoH : ℕ) : Prop :=
  IsPalindromicPeriodicityWith w (normalizeOffset twoR twoH) twoH

lemma isPalindromicPeriodicityAt_def (w : List α) (twoR : ℤ) (twoH : ℕ) :
    IsPalindromicPeriodicityAt w twoR twoH =
      IsPalindromicPeriodicityWith w (normalizeOffset twoR twoH) twoH :=
  rfl

@[simp, grind =] lemma isPalindromicPeriodicityAt_iff {w : List α} {twoR : ℤ} {twoH : ℕ} :
    IsPalindromicPeriodicityAt w twoR twoH ↔
      IsPalindromicPeriodicityWith w (normalizeOffset twoR twoH) twoH :=
  Iff.rfl

lemma isPalindromicPeriodicityAt_natCast_iff {w : List α} {twoR twoH : ℕ}
    (h1 : 1 ≤ twoR) (h2 : twoR ≤ twoH) :
    IsPalindromicPeriodicityAt w (twoR : ℤ) twoH ↔
      IsPalindromicPeriodicityWith w twoR twoH := by
  rw [isPalindromicPeriodicityAt_iff, normalizeOffset_eq_self h1 h2]

lemma isPalindromicPeriodicityAt_add_mul {w : List α} {twoR k : ℤ} {twoH : ℕ} :
    IsPalindromicPeriodicityAt w (twoR + k * (twoH : ℤ)) twoH ↔
      IsPalindromicPeriodicityAt w twoR twoH := by
  simp only [isPalindromicPeriodicityAt_iff, normalizeOffset_add_mul]

/-- A finite word `w` is a palindromic periodicity of period `per` if `w` is a contiguous factor
of length at least `per` of `(p ++ s)^ω` for palindromes `p` and `s` with `(p ++ s).length = per`
and `p ++ s ≠ []`. -/
def IsPalindromicPeriodicityOfPeriod (w : List α) (per : ℕ) : Prop :=
  ∃ p s : List α, (p ++ s).length = per ∧ ∃ hne : p ++ s ≠ [], per ≤ w.length ∧
    p.Palindrome ∧ s.Palindrome ∧
    ∃ off : ℕ, w = List.infSlice (List.periodicWord (p ++ s) hne) off w.length

lemma isPalindromicPeriodicityOfPeriod_def (w : List α) (per : ℕ) :
    IsPalindromicPeriodicityOfPeriod w per =
      (∃ p s : List α, (p ++ s).length = per ∧ ∃ hne : p ++ s ≠ [], per ≤ w.length ∧
        p.Palindrome ∧ s.Palindrome ∧
        ∃ off : ℕ, w = List.infSlice (List.periodicWord (p ++ s) hne) off w.length) :=
  rfl

lemma isPalindromicPeriodicityOfPeriod_iff {w : List α} {per : ℕ} :
    IsPalindromicPeriodicityOfPeriod w per ↔
      ∃ p s : List α, (p ++ s).length = per ∧ ∃ hne : p ++ s ≠ [], per ≤ w.length ∧
        p.Palindrome ∧ s.Palindrome ∧
        ∃ off : ℕ, w = List.infSlice (List.periodicWord (p ++ s) hne) off w.length :=
  Iff.rfl

/-- A finite word `w` is a palindromic periodicity if it is one for some period `per`. -/
def IsPalindromicPeriodicity (w : List α) : Prop :=
  ∃ per : ℕ, IsPalindromicPeriodicityOfPeriod w per

lemma isPalindromicPeriodicity_def (w : List α) :
    IsPalindromicPeriodicity w = ∃ per : ℕ, IsPalindromicPeriodicityOfPeriod w per :=
  rfl

@[simp, grind =] lemma isPalindromicPeriodicity_iff {w : List α} :
    IsPalindromicPeriodicity w ↔ ∃ per : ℕ, IsPalindromicPeriodicityOfPeriod w per :=
  Iff.rfl

private lemma palindrome_take_drop_split {p : List α} (hp : p.Palindrome) {m : ℕ}
    (hm : 2 * m ≤ p.length) :
    p = p.take m ++ (p.drop m).take (p.length - 2 * m) ++ (p.take m).reverse ∧
      ((p.drop m).take (p.length - 2 * m)).Palindrome := by
  have hrev_eq : p.drop (p.length - m) = (p.take m).reverse := by
    have hl₁ : (p.drop (p.length - m)).length = m := by simp only [List.length_drop]; omega
    have hl₂ : (p.take m).reverse.length = m := by
      simp only [List.length_reverse, List.length_take]; omega
    refine List.ext_getElem (hl₁.trans hl₂.symm) fun i hi₁ hi₂ ↦ ?_
    have hi : i < m := by simpa only [hl₁] using hi₁
    rw [List.getElem_drop, List.getElem_reverse, List.getElem_take]
    have htake_len : (p.take m).length = m := List.length_take_of_le (by omega)
    simp only [htake_len]
    have hpal := hp.getElem_eq_sub (i := m - 1 - i) (by omega)
    convert hpal.symm using 2
    omega
  have hsplit : p = p.take m ++ (p.drop m).take (p.length - 2 * m) ++ (p.take m).reverse := by
    rw [← hrev_eq, List.append_assoc]
    conv_lhs => rw [← List.take_append_drop m p]
    congr 1
    conv_lhs => rw [← List.take_append_drop (p.length - 2 * m) (p.drop m)]
    rw [List.drop_drop, show m + (p.length - 2 * m) = p.length - m by omega]
  have hmid : ((p.drop m).take (p.length - 2 * m)).Palindrome := by
    rw [List.palindrome_iff_forall_getElem]
    have hlen : ((p.drop m).take (p.length - 2 * m)).length = p.length - 2 * m := by
      simp only [List.length_take, List.length_drop]; omega
    intro i hi
    rw [hlen] at hi
    simp only [hlen, List.getElem_take, List.getElem_drop]
    have hpal := hp.getElem_eq_sub (i := m + i) (by omega)
    convert hpal using 2
    omega
  exact ⟨hsplit, hmid⟩

private lemma palindrome_append_reverse_self {u s : List α} (hs : s.Palindrome) :
    (u.reverse ++ s ++ u).Palindrome := by
  refine List.Palindrome.of_reverse_eq ?_
  rw [List.reverse_append, List.reverse_append, List.reverse_reverse, hs.reverse_eq,
    List.append_assoc]

private lemma rotate_append_palindromes_left {p s : List α} (hp : p.Palindrome)
    (hs : s.Palindrome) (hne : p ++ s ≠ []) {m : ℕ} (hm : m < p.length) :
    ∃ p' s' : List α, p'.Palindrome ∧ s'.Palindrome ∧ s' ≠ [] ∧
      p' ++ s' = (p ++ s).rotate m := by
  by_cases hm0 : m = 0
  · subst hm0; rw [List.rotate_zero]
    by_cases hs0 : s = []
    · subst hs0
      refine ⟨[], p, List.Palindrome.nil, hp, ?_, by simp⟩
      intro hp0; subst hp0; exact hne rfl
    · exact ⟨p, s, hp, hs, hs0, rfl⟩
  · by_cases h2m : 2 * m ≤ p.length
    · obtain ⟨hsplit, hmid⟩ := palindrome_take_drop_split hp h2m
      let u := p.take m; let mid := (p.drop m).take (p.length - 2 * m)
      have hu_len : u.length = m := List.length_take_of_le (by omega)
      refine ⟨mid, u.reverse ++ s ++ u, hmid, palindrome_append_reverse_self hs, ?_, ?_⟩
      · intro h0; have hlen := congrArg List.length h0
        simp only [List.length_append, List.length_reverse, hu_len, List.length_nil] at hlen; omega
      · have hps : p ++ s = u ++ (mid ++ u.reverse ++ s) := by
          rw [hsplit]; simp only [List.append_assoc, u, mid]
        rw [hps, ← hu_len, List.rotate_append_length_eq]; simp only [List.append_assoc]
    · let k := p.length - m
      have h2k : 2 * k ≤ p.length := by omega
      obtain ⟨hsplit, hmid⟩ := palindrome_take_drop_split hp h2k
      let u := p.take k; let mid := (p.drop k).take (p.length - 2 * k)
      have hu_len : u.length = k := List.length_take_of_le (by omega)
      have hmid_len : mid.length = p.length - 2 * k := by
        simp only [mid, List.length_take, List.length_drop]; omega
      have hum_len : (u ++ mid).length = m := by
        simp only [List.length_append, hu_len, hmid_len]; omega
      refine ⟨u.reverse ++ s ++ u, mid, palindrome_append_reverse_self hs, hmid, ?_, ?_⟩
      · intro h0; rw [h0, List.length_nil] at hmid_len; omega
      · have hps : p ++ s = (u ++ mid) ++ (u.reverse ++ s) := by
          conv_lhs => rw [hsplit]
          simp only [List.append_assoc, u, mid]
        rw [hps, ← hum_len, List.rotate_append_length_eq]; simp only [List.append_assoc]

private lemma rotate_append_palindromes {p s : List α} (hp : p.Palindrome) (hs : s.Palindrome)
    (hne : p ++ s ≠ []) (m : ℕ) :
    ∃ p' s' : List α, p'.Palindrome ∧ s'.Palindrome ∧ s' ≠ [] ∧
      p' ++ s' = (p ++ s).rotate m := by
  have hpos : 0 < (p ++ s).length := List.length_pos_of_ne_nil hne
  have hm_lt : m % (p ++ s).length < (p ++ s).length := Nat.mod_lt m hpos
  rw [← List.rotate_mod]
  by_cases hm_p : m % (p ++ s).length < p.length
  · exact rotate_append_palindromes_left hp hs hne hm_p
  · have hrot : (p ++ s).rotate (m % (p ++ s).length) =
        (s ++ p).rotate (m % (p ++ s).length - p.length) := by
      have hsum : p.length + (m % (p ++ s).length - p.length) = m % (p ++ s).length := by omega
      conv_lhs => rw [← hsum]; rw [← List.rotate_rotate, List.rotate_append_length_eq]
    have hsp_ne : s ++ p ≠ [] := by
      intro h0; have := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at *; omega
    have hm_s : m % (p ++ s).length - p.length < s.length := by
      have : (p ++ s).length = p.length + s.length := List.length_append; omega
    obtain ⟨p', s', hp', hs', hs'_ne, heq⟩ :=
      rotate_append_palindromes_left hs hp hsp_ne hm_s
    exact ⟨p', s', hp', hs', hs'_ne, heq.trans hrot.symm⟩

private lemma infSlice_periodicWord_eq_infPrefix_rotate {u : List α} (hu : u ≠ [])
    (off len : ℕ) :
    List.infSlice (List.periodicWord u hu) off len =
      List.infPrefix (List.periodicWord (u.rotate (off % u.length))
        (by simpa [List.rotate_eq_nil_iff] using hu)) len := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have hi : i < len := by simpa only [List.length_infSlice] using hi₁
  rw [List.getElem_infSlice, List.getElem_infPrefix, List.periodicWord_rotate u hu,
    List.periodicWord_def, List.periodicWord_def]
  congr 1
  rw [Nat.add_comm off i, Nat.add_mod_mod]

private lemma hasPeriod_infPrefix_periodicWord {u : List α} (hu : u ≠ []) {len : ℕ}
    (hlen : u.length ≤ len) :
    List.HasBoundedPeriod (List.infPrefix (List.periodicWord u hu) len) u.length := by
  refine List.hasBoundedPeriod_iff_getElem.mpr
    ⟨List.length_pos_of_ne_nil hu, by simpa only [List.length_infPrefix] using hlen,
      fun i hi ↦ ?_⟩
  simp only [List.length_infPrefix] at hi
  rw [List.getElem_infPrefix, List.getElem_infPrefix, List.periodicWord_add_length]

private lemma isPalindromicPeriodicityOfPeriod_of_with {w : List α} {twoR per : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR per) :
    ∃ p s : List α, (p ++ s).length = per ∧ ∃ hne : p ++ s ≠ [], per ≤ w.length ∧
      p.Palindrome ∧ s.Palindrome ∧
      w = List.infPrefix (List.periodicWord (p ++ s) hne) w.length := by
  let p := w.take (twoR - 1)
  let s := (w.drop (twoR - 1)).take (per - (twoR - 1))
  have h1 := h.one_le_twoR; have h2 := h.twoR_le_twoH; have h3 := h.twoH_le_length
  have hps_eq : p ++ s = w.take per := by
    dsimp only [p, s]
    have hsum : (twoR - 1) + (per - (twoR - 1)) = per := by omega
    conv_rhs => rw [← hsum, List.take_add]
  have hps_len : (p ++ s).length = per := by rw [hps_eq, List.length_take_of_le h3]
  have hne : p ++ s ≠ [] := by intro h0; rw [h0, List.length_nil] at hps_len; omega
  refine ⟨p, s, hps_len, hne, h3, h.palindrome_prefix, h.palindrome_infix, ?_⟩
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [List.getElem_infPrefix, List.periodicWord_def]; simp only [hps_eq]
  have hmod_lt : i % per < per := Nat.mod_lt i (by omega)
  have htake_len : (w.take per).length = per := List.length_take_of_le h3
  rw [List.getElem_take]; convert h.hasPeriod.getElem_eq_mod i hi using 2; rw [htake_len]

/-- Prefix characterization: a finite word `w` is a palindromic periodicity of period `per` iff
`w` is a prefix of `(p ++ s)^ω` for palindromes `p, s` with `(p ++ s).length = per ≤ w.length`. -/
theorem isPalindromicPeriodicityOfPeriod_iff_prefix {w : List α} {per : ℕ} :
    IsPalindromicPeriodicityOfPeriod w per ↔
      ∃ p s : List α, (p ++ s).length = per ∧ ∃ hne : p ++ s ≠ [], per ≤ w.length ∧
        p.Palindrome ∧ s.Palindrome ∧
        w = List.infPrefix (List.periodicWord (p ++ s) hne) w.length := by
  constructor
  · rintro ⟨p, s, hlen, hne, hper_le, hp, hs, off, hw⟩
    obtain ⟨p', s', hp', hs', _, heq⟩ := rotate_append_palindromes hp hs hne (off % (p ++ s).length)
    have hps'_len : (p' ++ s').length = per := by rw [heq, List.length_rotate, hlen]
    have hps'_ne : p' ++ s' ≠ [] := by
      have := List.length_pos_of_ne_nil hne; intro h0; rw [h0, List.length_nil] at hps'_len; omega
    refine ⟨p', s', hps'_len, hps'_ne, hper_le, hp', hs', ?_⟩
    rw [hw, List.length_infSlice, infSlice_periodicWord_eq_infPrefix_rotate hne]
    congr 2; exact heq.symm
  · rintro ⟨p, s, hlen, hne, hper_le, hp, hs, hw⟩
    exact ⟨p, s, hlen, hne, hper_le, hp, hs, 0, by simpa only [List.infSlice_zero_left] using hw⟩

/-- Equivalence between `IsPalindromicPeriodicityOfPeriod w per` and existence of an offset
`twoR` satisfying `IsPalindromicPeriodicityWith w twoR per`. -/
theorem isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith
    {w : List α} {per : ℕ} :
    IsPalindromicPeriodicityOfPeriod w per ↔
      ∃ twoR : ℕ, IsPalindromicPeriodicityWith w twoR per := by
  constructor
  · rintro ⟨p, s, hlen, hne, hper_le, hp, hs, off, hw⟩
    have hper_pos : 0 < per := by rw [← hlen]; exact List.length_pos_of_ne_nil hne
    obtain ⟨p', s', hp', hs', hs'_ne, heq⟩ :=
      rotate_append_palindromes hp hs hne (off % (p ++ s).length)
    have hps'_len : (p' ++ s').length = per := by rw [heq, List.length_rotate, hlen]
    have hps'_ne : p' ++ s' ≠ [] := by intro h0; rw [h0, List.length_nil] at hps'_len; omega
    have hs'_pos : 0 < s'.length := List.length_pos_of_ne_nil hs'_ne
    have hp'_lt : p'.length < per := by rw [← hps'_len, List.length_append]; omega
    let twoR := p'.length + 1
    have hw_pref : w = List.infPrefix (List.periodicWord (p' ++ s') hps'_ne) w.length := by
      rw [hw, List.length_infSlice, infSlice_periodicWord_eq_infPrefix_rotate hne]
      congr 2; exact heq.symm
    have htake_per : w.take per = p' ++ s' := by
      rw [hw_pref, List.infPrefix_take, Nat.min_eq_left hper_le]
      refine List.ext_getElem (by simp [hps'_len]) fun i hi _ ↦ ?_
      rw [List.getElem_infPrefix, List.periodicWord_of_lt _ _ (by simp at hi; omega)]
    have htake_p' : w.take (twoR - 1) = p' := by
      rw [show twoR - 1 = min (twoR - 1) per by omega, ← List.take_take, htake_per]
      simpa only [twoR, Nat.add_sub_cancel] using List.take_left (l₁ := p') (l₂ := s')
    have hdrop_s' : (w.drop (twoR - 1)).take (per - (twoR - 1)) = s' := by
      have hdt : (w.drop p'.length).take (per - p'.length) = (w.take per).drop p'.length := by
        rw [List.drop_take]
      rw [show per - (twoR - 1) = per - p'.length by omega,
        show twoR - 1 = p'.length by omega, hdt, htake_per, List.drop_left]
    have hper_w : List.HasBoundedPeriod w per := by
      rw [hw_pref, ← hps'_len]
      exact hasPeriod_infPrefix_periodicWord hps'_ne (by rw [hps'_len]; exact hper_le)
    exact ⟨twoR, by omega, by omega, hper_le, htake_p' ▸ hp', hdrop_s' ▸ hs', hper_w⟩
  · rintro ⟨twoR, h⟩
    obtain ⟨p, s, hlen, hne, hper_le, hp, hs, hw⟩ := isPalindromicPeriodicityOfPeriod_of_with h
    exact ⟨p, s, hlen, hne, hper_le, hp, hs, 0, by simpa only [List.infSlice_zero_left] using hw⟩

/-- Witness refuting the extra length/occurrence clause in `main.tex:70`:
(1) `w4 = [0, 1, 0, 1]` has `IsPalindromicPeriodicityOfPeriod w4 2`, yet no `(p, s)` of length
`≤ 4` satisfies `2 ≤ p.length ∧ 2 ≤ s.length` and no palindrome of length `≥ 2` occurs twice in
`w4`; (2) `w12 = [0, 1]^6` (Table 2) has period `2`, yet every period-`2` `(p, s)` satisfies
`p.length < 2 ∧ s.length < 2`; (3) `w2 = [0, 0]` (`Lemma 3.6`) has palindromic border `[0]` of
length `≥ |w2|/2`, yet fails `main.tex:70` for every `(p, s)` of length `≤ 2`. -/
lemma intro_def_extra_clause_counterexample :
    let w4 : List (Fin 2) := [0, 1, 0, 1]
    let w12 : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
    let w2 : List (Fin 2) := [0, 0]
    IsPalindromicPeriodicityOfPeriod w4 2 ∧
      (∀ p s : List (Fin 2), (p ++ s).length ≤ 4 → (hne : p ++ s ≠ []) →
        p.Palindrome → s.Palindrome →
        (∃ off : ℕ, w4 = List.infSlice (List.periodicWord (p ++ s) hne) off w4.length) →
        ¬ (2 ≤ p.length ∧ 2 ≤ s.length)) ∧
      (∀ x : List (Fin 2), x.Palindrome → 2 ≤ x.length →
        (Finset.filter (fun i ↦ (w4.drop i).take x.length = x)
          (Finset.range (w4.length + 1))).card ≤ 1) ∧
      IsPalindromicPeriodicityOfPeriod w12 2 ∧
      (∀ p s : List (Fin 2), (p ++ s).length = 2 → (hne : p ++ s ≠ []) →
        p.Palindrome → s.Palindrome →
        (∃ off : ℕ, w12 = List.infSlice (List.periodicWord (p ++ s) hne) off w12.length) →
        p.length < 2 ∧ s.length < 2) ∧
      (([0] : List (Fin 2)) <+: w2 ∧ ([0] : List (Fin 2)) <:+ w2 ∧
        ([0] : List (Fin 2)).Palindrome ∧ w2.length ≤ 2 * ([0] : List (Fin 2)).length ∧
        IsPalindromicPeriodicity w2) ∧
      (∀ p s : List (Fin 2), (p ++ s).length ≤ 2 →
        ¬ (2 ≤ p.length ∧ 2 ≤ s.length) ∧
        ∀ x : List (Fin 2), 2 ≤ x.length →
          (Finset.filter (fun i ↦ (w2.drop i).take x.length = x)
            (Finset.range (w2.length + 1))).card ≤ 1) := by
  intro w4 w12 w2
  have hget : ∀ {u w : List (Fin 2)} {hu : u ≠ []} {off i : ℕ},
      w = List.infSlice (List.periodicWord u hu) off w.length → (hi : i < w.length) →
      u[(off + i) % u.length]? = some (w[i]'hi) := by
    intro u w hu off i hw hi
    have h := congrArg (fun l : List (Fin 2) ↦ l[i]?) hw
    have hi' : i < (List.infSlice (List.periodicWord u hu) off w.length).length := by
      simpa only [List.length_infSlice] using hi
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      List.getElem_infSlice, List.periodicWord_def,
      ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hu))] at h
    exact h.symm
  have hpal2 : ∀ u : List (Fin 2), u.length = 2 → u.Palindrome → u = [0, 0] ∨ u = [1, 1] := by
    rintro (_ | ⟨a, _ | ⟨b, _ | _⟩⟩) hu h <;> simp only [List.length_cons, List.length_nil] at hu
    · contradiction
    · contradiction
    · have : a = b := by simpa using h.getElem_eq_sub (i := 0) (by simp)
      subst this; fin_cases a <;> simp
    · omega
  have hle_drop : ∀ {w x : List (Fin 2)} {i : ℕ}, 1 ≤ x.length →
      (w.drop i).take x.length = x → i + x.length ≤ w.length := fun {w x i} _ h ↦ by
    have := congrArg List.length h; simp only [List.length_take, List.length_drop] at this; omega
  have hc4 : ∀ u ∈ ([([0, 0, 0, 0] : List (Fin 2)), [0, 0, 1, 1], [1, 1, 0, 0], [1, 1, 1, 1]]),
      ∀ r ∈ Finset.range 4, ¬ (u[r]? = some 0 ∧ u[(r + 1) % 4]? = some 1 ∧
        u[(r + 2) % 4]? = some 0) := by decide
  have hc2 : ∀ u ∈ ([([0, 0] : List (Fin 2)), [1, 1]]), ∀ r ∈ Finset.range 2,
      ¬ (u[r]? = some 0 ∧ u[(r + 1) % 2]? = some 1) := by decide
  refine ⟨⟨[0], [1], by decide, by decide, by decide, by decide, by decide, 0, by decide⟩,
    ?_, ?_, ⟨[0], [1], by decide, by decide, by decide, by decide, by decide, 0, by decide⟩,
    ?_, ⟨by decide, by decide, by decide, by decide, ⟨1, [0], [], by decide, by decide,
      by decide, by decide, by decide, 0, by decide⟩⟩, ?_⟩
  · rintro p s hlen hne hp hs ⟨off, hw⟩ ⟨hp2, hs2⟩
    have hp_len : p.length = 2 := by simp only [List.length_append] at hlen; omega
    have hs_len : s.length = 2 := by simp only [List.length_append] at hlen; omega
    have hlen4 : (p ++ s).length = 4 := by simp [hp_len, hs_len]
    have h0 : (p ++ s)[off % 4]? = some 0 := by
      have h := hget hw (i := 0) (by decide); simp only [hlen4, Nat.add_zero] at h; exact h
    have h1 : (p ++ s)[(off + 1) % 4]? = some 1 := by
      have h := hget hw (i := 1) (by decide); rw [hlen4] at h; exact h
    have h2 : (p ++ s)[(off + 2) % 4]? = some 0 := by
      have h := hget hw (i := 2) (by decide); rw [hlen4] at h; exact h
    have hu_mem : p ++ s ∈
        ([([0, 0, 0, 0] : List (Fin 2)), [0, 0, 1, 1], [1, 1, 0, 0], [1, 1, 1, 1]]) := by
      rcases hpal2 p hp_len hp with rfl | rfl <;> rcases hpal2 s hs_len hs with rfl | rfl <;> simp
    exact hc4 (p ++ s) hu_mem (off % 4) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
      ⟨h0, by simpa [show (off % 4 + 1) % 4 = (off + 1) % 4 by omega] using h1,
       by simpa [show (off % 4 + 2) % 4 = (off + 2) % 4 by omega] using h2⟩
  · intro x hx_pal hx_len
    by_cases hx4 : x.length ≤ 4
    · rw [Finset.card_le_one]; intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hi hj
      have huniq : ∀ len ∈ Finset.Icc 2 4, ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5,
          a + len ≤ 4 → b + len ≤ 4 → ((w4.drop a).take len).Palindrome →
          (w4.drop a).take len = (w4.drop b).take len → a = b := by decide
      exact huniq x.length (Finset.mem_Icc.mpr ⟨hx_len, hx4⟩) i (Finset.mem_range.mpr hi.1)
        j (Finset.mem_range.mpr hj.1) (hle_drop (by omega) hi.2) (hle_drop (by omega) hj.2)
        (by rw [hi.2]; exact hx_pal) (hi.2.trans hj.2.symm)
    · have h0 : Finset.filter (fun i ↦ (w4.drop i).take x.length = x)
          (Finset.range (w4.length + 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ heq
        have := hle_drop (by omega) heq; have hlen4 : w4.length = 4 := rfl; omega
      simp [h0]
  · intro p s hlen hne hp hs ⟨off, hw⟩
    by_contra hnot
    have hp_or : p = [] ∨ s = [] := by
      simp only [List.length_append] at hlen; by_contra h'; push Not at h'
      have := List.length_pos_of_ne_nil h'.1; have := List.length_pos_of_ne_nil h'.2
      rw [not_and_or, not_lt, not_lt] at hnot; omega
    have h0 : (p ++ s)[off % 2]? = some 0 := by
      have h := hget hw (i := 0) (by decide); simp only [hlen, Nat.add_zero] at h; exact h
    have h1 : (p ++ s)[(off + 1) % 2]? = some 1 := by
      have h := hget hw (i := 1) (by decide); rw [hlen] at h; exact h
    have hu_mem : p ++ s ∈ ([([0, 0] : List (Fin 2)), [1, 1]]) := by
      rcases hp_or with rfl | rfl
      · rcases hpal2 s (by simpa using hlen) hs with rfl | rfl <;> simp
      · rcases hpal2 p (by simpa using hlen) hp with rfl | rfl <;> simp
    exact hc2 (p ++ s) hu_mem (off % 2) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
      ⟨h0, by simpa [show (off % 2 + 1) % 2 = (off + 1) % 2 by omega] using h1⟩
  · intro p s hlen
    refine ⟨by simp only [List.length_append] at hlen; omega, fun x hx_len ↦ ?_⟩
    rw [Finset.card_le_one]; intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have := hle_drop (by omega) hi.2; have := hle_drop (by omega) hj.2
    have hlen2 : w2.length = 2 := rfl; omega

/-- Single-palindrome replacement observation: if `p` and `s` are palindromes with `p ++ s ≠ []`
and not both have odd length, then some cyclic rotation `q` of `p ++ s` is a nonempty
palindrome. -/
theorem exists_palindrome_rotate_of_not_odd_odd {p s : List α} (hp : p.Palindrome)
    (hs : s.Palindrome) (hne : p ++ s ≠ []) (hnot : ¬ (Odd p.length ∧ Odd s.length)) :
    ∃ q : List α, q.Palindrome ∧ q ≠ [] ∧ q.length = (p ++ s).length ∧
      ∃ k : ℕ, q = (p ++ s).rotate k := by
  have hev : Even p.length ∨ Even s.length := by
    rw [not_and_or] at hnot; simpa only [Nat.not_odd_iff_even] using hnot
  rcases hev with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨hsplit, _⟩ := palindrome_take_drop_split hp (m := k) (by omega)
    have hmid_nil : (p.drop k).take (p.length - 2 * k) = [] := by
      rw [show p.length - 2 * k = 0 by omega, List.take_zero]
    rw [hmid_nil, List.append_nil] at hsplit
    let u := p.take k
    have hu_len : u.length = k := List.length_take_of_le (by omega)
    have hrot : (p ++ s).rotate k = u.reverse ++ s ++ u := by
      have hps : p ++ s = u ++ (u.reverse ++ s) := by rw [hsplit, List.append_assoc]
      rw [hps, ← hu_len, List.rotate_append_length_eq, List.append_assoc]
    have hne_q : u.reverse ++ s ++ u ≠ [] := by
      intro h0; have hlen := congrArg List.length h0
      rw [← hrot, List.length_rotate, List.length_nil] at hlen
      exact hne (List.length_eq_zero_iff.mp hlen)
    exact ⟨u.reverse ++ s ++ u, palindrome_append_reverse_self hs, hne_q,
      by rw [← hrot, List.length_rotate], k, hrot.symm⟩
  · obtain ⟨hsplit, _⟩ := palindrome_take_drop_split hs (m := k) (by omega)
    have hmid_nil : (s.drop k).take (s.length - 2 * k) = [] := by
      rw [show s.length - 2 * k = 0 by omega, List.take_zero]
    rw [hmid_nil, List.append_nil] at hsplit
    let v := s.take k
    have hv_len : v.length = k := List.length_take_of_le (by omega)
    have hrot : (p ++ s).rotate (p.length + k) = v.reverse ++ p ++ v := by
      rw [← List.rotate_rotate, List.rotate_append_length_eq]
      have hsp : s ++ p = v ++ (v.reverse ++ p) := by rw [hsplit, List.append_assoc]
      rw [hsp, ← hv_len, List.rotate_append_length_eq, List.append_assoc]
    have hne_q : v.reverse ++ p ++ v ≠ [] := by
      intro h0; have hlen := congrArg List.length h0
      rw [← hrot, List.length_rotate, List.length_nil] at hlen
      exact hne (List.length_eq_zero_iff.mp hlen)
    exact ⟨v.reverse ++ p ++ v, palindrome_append_reverse_self hp, hne_q,
      by rw [← hrot, List.length_rotate], p.length + k, hrot.symm⟩

/-- Negative witness for single-palindrome replacement: `p = [0]` and `s = [1]` over `Fin 2` are
both odd-length palindromes, and no cyclic rotation of `[0] ++ [1]` is a palindrome. -/
lemma not_palindrome_rotate_zero_one :
    Odd ([0] : List (Fin 2)).length ∧ Odd ([1] : List (Fin 2)).length ∧
      ∀ k : ℕ, ¬ (([0] ++ [1] : List (Fin 2)).rotate k).Palindrome := by
  refine ⟨by decide, by decide, fun k ↦ ?_⟩
  rw [← List.rotate_mod]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h | h <;> rw [show ([0] ++ [1] : List (Fin 2)).length = 2 by decide, h] <;>
    decide

end PalindromicPeriodicityDefs

section EssentialCentersAndAltDef

variable {α : Type*}

/-- Indexwise reflection across any essential center of a palindromic periodicity: if
`IsPalindromicPeriodicityWith w twoR twoH`, `i < w.length`, `j < w.length`, and
`((i : ℤ) + (j : ℤ)) % (twoH : ℤ) = ((twoR : ℤ) - 2) % (twoH : ℤ)`, then `w[i] = w[j]`. -/
theorem getElem_eq_of_isPalindromicPeriodicityWith_sum_mod {w : List α} {twoR twoH i j : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) (hi : i < w.length) (hj : j < w.length)
    (hmod : ((i : ℤ) + (j : ℤ)) % (twoH : ℤ) = ((twoR : ℤ) - 2) % (twoH : ℤ)) :
    w[i] = w[j] := by
  have h1 := h.one_le_twoR; have h2 := h.twoR_le_twoH; have h3 := h.twoH_le_length
  have hpos : 0 < twoH := by omega
  let r₁ := i % twoH; let r₂ := j % twoH
  have hr₁_lt : r₁ < twoH := Nat.mod_lt i hpos
  have hr₂_lt : r₂ < twoH := Nat.mod_lt j hpos
  have hr_mod : ((r₁ : ℤ) + (r₂ : ℤ)) % (twoH : ℤ) = ((twoR : ℤ) - 2) % (twoH : ℤ) := by
    simpa only [r₁, r₂, Int.natCast_mod, Int.add_emod, Int.emod_emod] using hmod
  have hdiff_mod : (r₂ : ℤ) % (twoH : ℤ) = ((twoR : ℤ) - 2 - (r₁ : ℤ)) % (twoH : ℤ) := by
    simpa only [Int.emod_sub_emod, add_sub_cancel_left] using
      congrArg (fun x : ℤ ↦ (x - (r₁ : ℤ)) % (twoH : ℤ)) hr_mod
  rw [h.hasPeriod.getElem_eq_mod i hi, h.hasPeriod.getElem_eq_mod j hj]
  by_cases hr₁_p : r₁ < twoR - 1
  · have hr₂_eq : r₂ = twoR - 2 - r₁ := by
      have hL : (r₂ : ℤ) % (twoH : ℤ) = (r₂ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have hR : ((twoR : ℤ) - 2 - (r₁ : ℤ)) % (twoH : ℤ) = (twoR : ℤ) - 2 - (r₁ : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have heq : (r₂ : ℤ) = (twoR : ℤ) - 2 - (r₁ : ℤ) := by rw [← hL, ← hR, hdiff_mod]
      omega
    have hpref_len : (w.take (twoR - 1)).length = twoR - 1 := List.length_take_of_le (by omega)
    have hpal := h.palindrome_prefix.getElem_eq_sub (i := r₁) (by omega)
    simp only [hpref_len, List.getElem_take] at hpal; convert hpal using 2
  · have hr₂_eq : r₂ = twoR + twoH - 2 - r₁ := by
      have hL : (r₂ : ℤ) % (twoH : ℤ) = (r₂ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have hsub : ((twoR : ℤ) - 2 - (r₁ : ℤ)) % (twoH : ℤ) =
          ((twoR : ℤ) - 2 + (twoH : ℤ) - (r₁ : ℤ)) % (twoH : ℤ) := by
        rw [show (twoR : ℤ) - 2 + (twoH : ℤ) - (r₁ : ℤ) =
          ((twoR : ℤ) - 2 - (r₁ : ℤ)) + 1 * (twoH : ℤ) by omega, Int.add_mul_emod_self_right]
      have hR : ((twoR : ℤ) - 2 + (twoH : ℤ) - (r₁ : ℤ)) % (twoH : ℤ) =
          (twoR : ℤ) - 2 + (twoH : ℤ) - (r₁ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have heq : (r₂ : ℤ) = (twoR : ℤ) - 2 + (twoH : ℤ) - (r₁ : ℤ) := by
        rw [← hL, ← hR, ← hsub, hdiff_mod]
      omega
    have hsuf_len : ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).length =
        twoH - (twoR - 1) := by simp only [List.length_take, List.length_drop]; omega
    have hpal := h.palindrome_infix.getElem_eq_sub (i := r₁ - (twoR - 1)) (by omega)
    simp only [hsuf_len, List.getElem_take, List.getElem_drop] at hpal
    convert hpal using 2 <;> omega

/-- Predicate asserting that 1-based doubled center `twoC` is the center of a palindromic prefix
of `w` (when `twoC ≤ w.length + 1`) or of a palindromic suffix of `w` (when `w.length + 1 ≤ twoC`).
-/
def IsCenterOfPalPrefixOrSuffix (w : List α) (twoC : ℕ) : Prop :=
  1 ≤ twoC ∧ twoC ≤ 2 * w.length + 1 ∧
    ((twoC ≤ w.length + 1 ∧ (w.take (twoC - 1)).Palindrome) ∨
      (w.length + 1 ≤ twoC ∧ (w.drop (twoC - w.length - 1)).Palindrome))

lemma isCenterOfPalPrefixOrSuffix_def (w : List α) (twoC : ℕ) :
    IsCenterOfPalPrefixOrSuffix w twoC =
      (1 ≤ twoC ∧ twoC ≤ 2 * w.length + 1 ∧
        ((twoC ≤ w.length + 1 ∧ (w.take (twoC - 1)).Palindrome) ∨
          (w.length + 1 ≤ twoC ∧ (w.drop (twoC - w.length - 1)).Palindrome))) :=
  rfl

@[simp, grind =] lemma isCenterOfPalPrefixOrSuffix_iff {w : List α} {twoC : ℕ} :
    IsCenterOfPalPrefixOrSuffix w twoC ↔
      1 ≤ twoC ∧ twoC ≤ 2 * w.length + 1 ∧
        ((twoC ≤ w.length + 1 ∧ (w.take (twoC - 1)).Palindrome) ∨
          (w.length + 1 ≤ twoC ∧ (w.drop (twoC - w.length - 1)).Palindrome)) :=
  Iff.rfl

/-- Decidable instance for `IsCenterOfPalPrefixOrSuffix` over alphabets with decidable equality. -/
instance instDecidableIsCenterOfPalPrefixOrSuffix [DecidableEq α] (w : List α) (twoC : ℕ) :
    Decidable (IsCenterOfPalPrefixOrSuffix w twoC) :=
  decidable_of_iff _ isCenterOfPalPrefixOrSuffix_iff.symm

/-- Essential centers of a palindromic periodicity: every `twoC = twoR + k * twoH` in
`[1, 2 * w.length + 1]` is the center of a palindromic prefix (if `twoC ≤ w.length + 1`) or
palindromic suffix (if `w.length + 1 ≤ twoC`). -/
theorem isCenterOfPalPrefixOrSuffix_essential {w : List α} {twoR twoH k : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH)
    (hle : twoR + k * twoH ≤ 2 * w.length + 1) :
    IsCenterOfPalPrefixOrSuffix w (twoR + k * twoH) ∧
      (twoR + k * twoH ≤ w.length + 1 → (w.take (twoR + k * twoH - 1)).Palindrome) ∧
      (w.length + 1 ≤ twoR + k * twoH →
        (w.drop (twoR + k * twoH - w.length - 1)).Palindrome) := by
  let twoC := twoR + k * twoH
  have h1 := h.one_le_twoR
  have hpref : twoC ≤ w.length + 1 → (w.take (twoC - 1)).Palindrome := fun hle_p ↦ by
    rw [List.palindrome_iff_forall_getElem]
    have hlen : (w.take (twoC - 1)).length = twoC - 1 := List.length_take_of_le (by omega)
    intro i hi
    rw [hlen] at hi
    simp only [hlen, List.getElem_take]
    apply getElem_eq_of_isPalindromicPeriodicityWith_sum_mod h (by omega) (by omega)
    rw [show (i : ℤ) + ((twoC - 1 - 1 - i : ℕ) : ℤ) =
        ((twoR : ℤ) - 2) + (k : ℤ) * (twoH : ℤ) by omega, Int.add_mul_emod_self_right]
  have hsuff : w.length + 1 ≤ twoC → (w.drop (twoC - w.length - 1)).Palindrome := fun hle_s ↦ by
    rw [List.palindrome_iff_forall_getElem]
    have hlen : (w.drop (twoC - w.length - 1)).length = 2 * w.length + 1 - twoC := by
      simp only [List.length_drop]; omega
    intro i hi
    rw [hlen] at hi
    simp only [hlen, List.getElem_drop]
    have heq := getElem_eq_of_isPalindromicPeriodicityWith_sum_mod h
      (i := twoC - w.length - 1 + i)
      (j := twoC - w.length - 1 + (2 * w.length + 1 - twoC - 1 - i))
      (by omega) (by omega) (by
        rw [show ((twoC - w.length - 1 + i : ℕ) : ℤ) +
            ((twoC - w.length - 1 + (2 * w.length + 1 - twoC - 1 - i) : ℕ) : ℤ) =
            ((twoR : ℤ) - 2) + (k : ℤ) * (twoH : ℤ) by omega, Int.add_mul_emod_self_right])
    convert heq using 2
  refine ⟨⟨by omega, hle, ?_⟩, hpref, hsuff⟩
  rcases le_or_gt twoC (w.length + 1) with hc | hc
  · exact Or.inl ⟨hc, hpref hc⟩
  · exact Or.inr ⟨hc.le, hsuff hc.le⟩

/-- Non-essential center counterexample: in `w = [0, 1, 1, 2, 1, 1, 0]` over `Fin 3`
(`twoR = 2`, `twoH = 6`), the palindromic factor `[1, 1]` has doubled center `5`, which is not an
essential center and is neither a palindromic prefix center nor a palindromic suffix center. -/
lemma non_essential_center_not_prefix_or_suffix_witness :
    let w : List (Fin 3) := [0, 1, 1, 2, 1, 1, 0]
    IsPalindromicPeriodicityWith w 2 6 ∧ ((w.drop 1).take 2).Palindrome ∧
      (∀ k : ℕ, 2 + k * 6 ≠ 5) ∧ ¬ IsCenterOfPalPrefixOrSuffix w 5 := by
  refine ⟨by decide, by decide, fun k hk ↦ by omega, by decide⟩

/-- Longest palindromic prefix length centered at an essential position `twoR + k * twoH ≤ 2|w|`
with `twoR + k * twoH ≤ |w| + 1`. -/
noncomputable def maxEssentialPrefLen (w : List α) (twoR twoH : ℕ) : ℕ :=
  sSup {ℓ : ℕ | ∃ k : ℕ, twoR + k * twoH ≤ w.length + 1 ∧ twoR + k * twoH ≤ 2 * w.length ∧
    (w.take (twoR + k * twoH - 1)).Palindrome ∧ ℓ = twoR + k * twoH - 1}

lemma maxEssentialPrefLen_def (w : List α) (twoR twoH : ℕ) :
    maxEssentialPrefLen w twoR twoH =
      sSup {ℓ : ℕ | ∃ k : ℕ, twoR + k * twoH ≤ w.length + 1 ∧ twoR + k * twoH ≤ 2 * w.length ∧
        (w.take (twoR + k * twoH - 1)).Palindrome ∧ ℓ = twoR + k * twoH - 1} :=
  rfl

/-- Upper bound `maxEssentialPrefLen w twoR twoH ≤ w.length`. -/
theorem maxEssentialPrefLen_le_length (w : List α) (twoR twoH : ℕ) :
    maxEssentialPrefLen w twoR twoH ≤ w.length := by
  rw [maxEssentialPrefLen_def]
  refine csSup_le' ?_
  rintro _ ⟨k, hk, _, _, rfl⟩
  omega

/-- Longest palindromic suffix length centered at an essential position `twoR + k * twoH ≤ 2|w|`
with `|w| + 1 ≤ twoR + k * twoH`. -/
noncomputable def maxEssentialSuffLen (w : List α) (twoR twoH : ℕ) : ℕ :=
  sSup {ℓ : ℕ | ∃ k : ℕ, w.length + 1 ≤ twoR + k * twoH ∧ twoR + k * twoH ≤ 2 * w.length ∧
    (w.drop (twoR + k * twoH - w.length - 1)).Palindrome ∧
    ℓ = 2 * w.length + 1 - (twoR + k * twoH)}

lemma maxEssentialSuffLen_def (w : List α) (twoR twoH : ℕ) :
    maxEssentialSuffLen w twoR twoH =
      sSup {ℓ : ℕ | ∃ k : ℕ, w.length + 1 ≤ twoR + k * twoH ∧ twoR + k * twoH ≤ 2 * w.length ∧
        (w.drop (twoR + k * twoH - w.length - 1)).Palindrome ∧
        ℓ = 2 * w.length + 1 - (twoR + k * twoH)} :=
  rfl

/-- Upper bound `maxEssentialSuffLen w twoR twoH ≤ w.length`. -/
theorem maxEssentialSuffLen_le_length (w : List α) (twoR twoH : ℕ) :
    maxEssentialSuffLen w twoR twoH ≤ w.length := by
  rw [maxEssentialSuffLen_def]
  refine csSup_le' ?_
  rintro _ ⟨k, hk, _, _, rfl⟩
  omega

/-- Counterexample showing that the alternative center-and-sum condition without `twoH ≤ w.length`
fails when a single essential center at `(|w| + 1)/2` serves as both prefix and suffix center:
for `w = [0, 1, 0]` (`Fin 2`), `twoR = 4`, `twoH = 4`, every essential center `≤ 2 * |w|`
satisfies `IsCenterOfPalPrefixOrSuffix` and `|w| ≤ maxEssentialPrefLen + maxEssentialSuffLen`, yet
`¬ IsPalindromicPeriodicityWith w 4 4`. -/
lemma alt_def_without_length_bound_counterexample :
    let w : List (Fin 2) := [0, 1, 0]
    (1 ≤ 4 ∧ 4 ≤ 4) ∧
      (∀ k : ℕ, 4 + k * 4 ≤ 2 * w.length → IsCenterOfPalPrefixOrSuffix w (4 + k * 4)) ∧
      w.length ≤ maxEssentialPrefLen w 4 4 + maxEssentialSuffLen w 4 4 ∧
      ¬ IsPalindromicPeriodicityWith w 4 4 := by
  refine ⟨⟨by omega, by omega⟩, fun k hk ↦ ?_, ?_, by decide⟩
  · obtain rfl : k = 0 := by change 4 + k * 4 ≤ 2 * 3 at hk; omega
    decide
  · have hbdd : BddAbove {ℓ : ℕ | ∃ k : ℕ, 4 + k * 4 ≤ ([0, 1, 0] : List (Fin 2)).length + 1 ∧
        4 + k * 4 ≤ 2 * ([0, 1, 0] : List (Fin 2)).length ∧
        (([0, 1, 0] : List (Fin 2)).take (4 + k * 4 - 1)).Palindrome ∧ ℓ = 4 + k * 4 - 1} :=
      ⟨3, fun _ ⟨k, hk, _, _, hℓ⟩ ↦ by change 4 + k * 4 ≤ 4 at hk; omega⟩
    have hle : 3 ≤ maxEssentialPrefLen ([0, 1, 0] : List (Fin 2)) 4 4 :=
      le_csSup hbdd ⟨0, by decide, by decide, by decide, rfl⟩
    change 3 ≤ _; omega

private lemma hasPeriod_of_palPrefix_and_palSuffix {w : List α} {L₁ L₂ twoH : ℕ}
    (hL₁ : L₁ ≤ w.length) (hL₂ : L₂ ≤ w.length)
    (hsum : L₁ + L₂ + twoH = 2 * w.length) (htwoH : 1 ≤ twoH) (htwoH_le : twoH ≤ w.length)
    (hu : (w.take L₁).Palindrome) (hv : (w.drop (w.length - L₂)).Palindrome) :
    List.HasBoundedPeriod w twoH := by
  refine List.hasBoundedPeriod_iff_getElem.mpr ⟨htwoH, htwoH_le, fun i hi ↦ ?_⟩
  have hL₁_len : (w.take L₁).length = L₁ := List.length_take_of_le hL₁
  have hL₂_len : (w.drop (w.length - L₂)).length = L₂ := by
    simp only [List.length_drop]; omega
  have h1_eq : w[i] = w[L₁ - 1 - i]'(by omega) := by
    have hp := hu.getElem_eq_sub (i := i) (by omega)
    simp only [hL₁_len, List.getElem_take] at hp
    exact hp
  have h2_eq : w[L₁ - 1 - i]'(by omega) = w[i + twoH] := by
    have hp := hv.getElem_eq_sub (i := L₁ - 1 - i - (w.length - L₂)) (by rw [hL₂_len]; omega)
    simp only [hL₂_len, List.getElem_drop] at hp
    convert hp using 2 <;> omega
  exact h1_eq.trans h2_eq

private lemma exists_center_split {n twoR twoH : ℕ} (h1 : 1 ≤ twoR) (h2 : twoR ≤ twoH)
    (h3 : twoH ≤ n) :
    ∃ k : ℕ, twoR + k * twoH ≤ n + 1 ∧ n + 1 < twoR + (k + 1) * twoH ∧
      (k + 1) * twoH = k * twoH + twoH := by
  refine ⟨(n + 1 - twoR) / twoH, ?_, ?_, Nat.add_one_mul _ _⟩
  · have := Nat.div_mul_le_self (n + 1 - twoR) twoH
    omega
  · have hrem := Nat.div_add_mod (n + 1 - twoR) twoH
    have hmod := Nat.mod_lt (n + 1 - twoR) (by omega : 0 < twoH)
    rw [Nat.mul_comm twoH] at hrem
    rw [Nat.add_one_mul]
    omega

private lemma center_pref_of_forall {w : List α} {twoR twoH k : ℕ}
    (hforall : ∀ k : ℕ, twoR + k * twoH ≤ 2 * w.length →
      IsCenterOfPalPrefixOrSuffix w (twoR + k * twoH))
    (h1 : 1 ≤ w.length) (hk : twoR + k * twoH ≤ w.length + 1) :
    (w.take (twoR + k * twoH - 1)).Palindrome := by
  rcases (hforall k (by omega)).2.2 with ⟨_, hpal⟩ | ⟨hle, hpal⟩
  · exact hpal
  · have heq : twoR + k * twoH = w.length + 1 := by omega
    rw [heq, show w.length + 1 - w.length - 1 = 0 by omega, List.drop_zero] at hpal
    rwa [heq, Nat.add_sub_cancel, List.take_length]

private lemma center_suff_of_forall {w : List α} {twoR twoH k : ℕ}
    (hforall : ∀ k : ℕ, twoR + k * twoH ≤ 2 * w.length →
      IsCenterOfPalPrefixOrSuffix w (twoR + k * twoH))
    (hk1 : w.length + 1 ≤ twoR + k * twoH) (hk2 : twoR + k * twoH ≤ 2 * w.length) :
    (w.drop (twoR + k * twoH - w.length - 1)).Palindrome := by
  rcases (hforall k hk2).2.2 with ⟨hle, hpal⟩ | ⟨_, hpal⟩
  · have heq : twoR + k * twoH = w.length + 1 := by omega
    rw [heq, Nat.add_sub_cancel, List.take_length] at hpal
    rwa [heq, show w.length + 1 - w.length - 1 = 0 by omega, List.drop_zero]
  · exact hpal

/-- Alternative center characterization of `IsPalindromicPeriodicityWith w twoR twoH` when
`1 ≤ twoR ≤ twoH ≤ w.length`. -/
theorem isPalindromicPeriodicityWith_iff_forall_center {w : List α} {twoR twoH : ℕ}
    (h1 : 1 ≤ twoR) (h2 : twoR ≤ twoH) (h3 : twoH ≤ w.length) :
    IsPalindromicPeriodicityWith w twoR twoH ↔
      ∀ k : ℕ, twoR + k * twoH ≤ 2 * w.length →
        IsCenterOfPalPrefixOrSuffix w (twoR + k * twoH) := by
  constructor
  · intro h k hk
    exact (isCenterOfPalPrefixOrSuffix_essential h (by omega)).1
  · intro hforall
    have hw_pos : 1 ≤ w.length := by omega
    obtain ⟨k, hk_le, hk_gt, hmul⟩ := exists_center_split h1 h2 h3
    have hper : List.HasBoundedPeriod w twoH := by
      by_cases hc₁_eq : twoR + k * twoH = w.length + 1
      · have hk_pos : 1 ≤ k := by
          by_contra hk0; have hk_z : k = 0 := by omega
          rw [hk_z, Nat.zero_mul, Nat.add_zero] at hc₁_eq; omega
        by_cases hfull : twoH = w.length
        · rw [hfull]; exact List.hasBoundedPeriod_length hw_pos
        · have hw_pal : w.Palindrome := by
            have hp := center_pref_of_forall hforall hw_pos hk_le
            rwa [hc₁_eq, Nat.add_sub_cancel, List.take_length] at hp
          have hmul_prev : (k - 1) * twoH + twoH = k * twoH := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
          have hprev_eq : twoR + (k - 1) * twoH = w.length + 1 - twoH := by omega
          have hx_pal : (w.take (w.length - twoH)).Palindrome := by
            have hp := center_pref_of_forall hforall hw_pos
              (by omega : twoR + (k - 1) * twoH ≤ w.length + 1)
            rwa [hprev_eq, show w.length + 1 - twoH - 1 = w.length - twoH by omega] at hp
          have hsub := hw_pal.hasBoundedPeriod_sub_of_prefix (List.take_prefix _ _)
            (by intro h0; have := congrArg List.length h0
                rw [List.length_take, List.length_nil] at this; omega)
            (by rw [List.length_take]; omega) hx_pal
          rwa [List.length_take_of_le (by omega), show w.length - (w.length - twoH) = twoH by omega]
            at hsub
      · have hu := center_pref_of_forall hforall hw_pos hk_le
        have hv := center_suff_of_forall hforall (by omega)
          (by omega : twoR + (k + 1) * twoH ≤ 2 * w.length)
        have hv' : (w.drop (w.length - (2 * w.length + 1 - (twoR + (k + 1) * twoH)))).Palindrome :=
          by convert hv using 2; omega
        exact hasPeriod_of_palPrefix_and_palSuffix (by omega) (by omega)
          (by omega) (by omega) h3 hu hv'
    have hp_pal : (w.take (twoR - 1)).Palindrome := by
      have hu := center_pref_of_forall hforall hw_pos hk_le
      rw [List.palindrome_iff_forall_getElem]
      have hlen : (w.take (twoR - 1)).length = twoR - 1 := List.length_take_of_le (by omega)
      intro i hi; rw [hlen] at hi; simp only [hlen, List.getElem_take]
      have hL₁_len : (w.take (twoR + k * twoH - 1)).length = twoR + k * twoH - 1 :=
        List.length_take_of_le (by omega)
      have hpal_u := hu.getElem_eq_sub (i := i) (by rw [hL₁_len]; omega)
      simp only [hL₁_len, List.getElem_take] at hpal_u
      have hmod : (twoR + k * twoH - 1 - 1 - i) % twoH = (twoR - 2 - i) % twoH := by
        rw [show twoR + k * twoH - 1 - 1 - i = (twoR - 2 - i) + k * twoH by omega,
          Nat.add_mul_mod_self_right]
      exact hpal_u.trans (hper.getElem_eq_of_mod_eq (by omega) (by omega) hmod)
    have hs_pal : ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).Palindrome := by
      rw [List.palindrome_iff_forall_getElem]
      have hlen : ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).length = twoH - (twoR - 1) := by
        simp only [List.length_take, List.length_drop]; omega
      intro i hi; rw [hlen] at hi; simp only [hlen, List.getElem_take, List.getElem_drop]
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.zero_mul, Nat.add_zero] at hk_le; rw [Nat.zero_add, Nat.one_mul] at hk_gt
        have hv := center_suff_of_forall hforall (by rw [Nat.one_mul]; omega)
          (by rw [Nat.one_mul]; omega : twoR + 1 * twoH ≤ 2 * w.length)
        have hL₂_len : (w.drop (twoR + 1 * twoH - w.length - 1)).length =
            2 * w.length + 1 - (twoR + 1 * twoH) := by simp only [List.length_drop]; omega
        have hpal_v := hv.getElem_eq_sub (i := (twoR - 1 + i) - (twoR + 1 * twoH - w.length - 1))
          (by rw [hL₂_len, Nat.one_mul]; omega)
        simp only [hL₂_len, List.getElem_drop] at hpal_v
        convert hpal_v using 2 <;> omega
      · have hu := center_pref_of_forall hforall hw_pos hk_le
        have hL₁_len : (w.take (twoR + k * twoH - 1)).length = twoR + k * twoH - 1 :=
          List.length_take_of_le (by omega)
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hmul_prev : (k - 1) * twoH + twoH = k * twoH := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
        have htwoH_le_k : twoH ≤ k * twoH := Nat.le_mul_of_pos_left twoH hk1
        have hpal_u := hu.getElem_eq_sub (i := twoR - 1 + i) (by rw [hL₁_len]; omega)
        simp only [hL₁_len, List.getElem_take] at hpal_u
        have hmod : (twoR + k * twoH - 1 - 1 - (twoR - 1 + i)) % twoH =
            (twoR - 1 + (twoH - (twoR - 1) - 1 - i)) % twoH := by
          rw [show twoR + k * twoH - 1 - 1 - (twoR - 1 + i) =
              (twoR - 1 + (twoH - (twoR - 1) - 1 - i)) + (k - 1) * twoH by omega,
            Nat.add_mul_mod_self_right]
        exact hpal_u.trans (hper.getElem_eq_of_mod_eq (by omega) (by omega) hmod)
    exact ⟨h1, h2, h3, hp_pal, hs_pal, hper⟩

/-- Alternative definition equivalence under `1 ≤ twoR ≤ twoH ≤ w.length`, including the
prefix-plus-suffix length sum bound
`w.length ≤ maxEssentialPrefLen w twoR twoH + maxEssentialSuffLen w twoR twoH`. -/
theorem isPalindromicPeriodicityWith_iff_alt {w : List α} {twoR twoH : ℕ}
    (h1 : 1 ≤ twoR) (h2 : twoR ≤ twoH) (h3 : twoH ≤ w.length) :
    IsPalindromicPeriodicityWith w twoR twoH ↔
      (∀ k : ℕ, twoR + k * twoH ≤ 2 * w.length →
        IsCenterOfPalPrefixOrSuffix w (twoR + k * twoH)) ∧
      w.length ≤ maxEssentialPrefLen w twoR twoH + maxEssentialSuffLen w twoR twoH := by
  rw [isPalindromicPeriodicityWith_iff_forall_center h1 h2 h3]
  refine ⟨fun hforall ↦ ⟨hforall, ?_⟩, fun h ↦ h.1⟩
  have hbdd_p : BddAbove {ℓ : ℕ | ∃ k : ℕ, twoR + k * twoH ≤ w.length + 1 ∧
      twoR + k * twoH ≤ 2 * w.length ∧ (w.take (twoR + k * twoH - 1)).Palindrome ∧
      ℓ = twoR + k * twoH - 1} := ⟨w.length, fun _ ⟨_, _, _, _, hℓ⟩ ↦ by omega⟩
  have hbdd_s : BddAbove {ℓ : ℕ | ∃ k : ℕ, w.length + 1 ≤ twoR + k * twoH ∧
      twoR + k * twoH ≤ 2 * w.length ∧ (w.drop (twoR + k * twoH - w.length - 1)).Palindrome ∧
      ℓ = 2 * w.length + 1 - (twoR + k * twoH)} := ⟨w.length, fun _ ⟨_, _, _, _, hℓ⟩ ↦ by omega⟩
  obtain ⟨k, hk_le, hk_gt, hmul⟩ := exists_center_split h1 h2 h3
  have hpref_k := center_pref_of_forall hforall (by omega) hk_le
  have hp_le : twoR + k * twoH - 1 ≤ maxEssentialPrefLen w twoR twoH :=
    le_csSup hbdd_p ⟨k, hk_le, by omega, hpref_k, rfl⟩
  by_cases hc₁_eq : twoR + k * twoH = w.length + 1
  · have hsuff_k : (w.drop (twoR + k * twoH - w.length - 1)).Palindrome := by
      rw [hc₁_eq, Nat.add_sub_cancel, List.take_length] at hpref_k
      rwa [hc₁_eq, show w.length + 1 - w.length - 1 = 0 by omega, List.drop_zero]
    have hs_le : 2 * w.length + 1 - (twoR + k * twoH) ≤ maxEssentialSuffLen w twoR twoH :=
      le_csSup hbdd_s ⟨k, by omega, by omega, hsuff_k, rfl⟩
    omega
  · have hsuff_k1 := center_suff_of_forall hforall (by omega)
      (by omega : twoR + (k + 1) * twoH ≤ 2 * w.length)
    have hs_le : 2 * w.length + 1 - (twoR + (k + 1) * twoH) ≤ maxEssentialSuffLen w twoR twoH :=
      le_csSup hbdd_s ⟨k + 1, by omega, by omega, hsuff_k1, rfl⟩
    omega

/-- Distinct-center characterization without assuming `twoH ≤ w.length`: for `1 ≤ twoR ≤ twoH`,
`IsPalindromicPeriodicityWith w twoR twoH` holds iff every essential center in
`[1, 2 * w.length + 1]` centers a palindromic prefix or suffix and there exist distinct prefix
and suffix centers `k₁ < k₂` whose palindromic prefix and suffix lengths sum to at least
`w.length` (which forces `twoH ≤ w.length`). -/
theorem isPalindromicPeriodicityWith_iff_alt_distinct {w : List α} {twoR twoH : ℕ}
    (h1 : 1 ≤ twoR) (h2 : twoR ≤ twoH) :
    IsPalindromicPeriodicityWith w twoR twoH ↔
      (∀ k : ℕ, twoR + k * twoH ≤ 2 * w.length + 1 →
        IsCenterOfPalPrefixOrSuffix w (twoR + k * twoH)) ∧
      ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ twoR + k₁ * twoH ≤ w.length + 1 ∧
        w.length + 1 ≤ twoR + k₂ * twoH ∧ twoR + k₂ * twoH ≤ 2 * w.length + 1 ∧
        w.length ≤ (twoR + k₁ * twoH - 1) + (2 * w.length + 1 - (twoR + k₂ * twoH)) := by
  constructor
  · intro h
    have h3 : twoH ≤ w.length := h.twoH_le_length
    refine ⟨fun k hk ↦ (isCenterOfPalPrefixOrSuffix_essential h hk).1, ?_⟩
    obtain ⟨k, hk_le, hk_gt, hmul⟩ := exists_center_split h1 h2 h3
    by_cases heq : twoR + k * twoH = w.length + 1
    · rcases Nat.eq_zero_or_pos k with hkz | hk_pos
      · rw [hkz, Nat.zero_mul, Nat.add_zero] at heq
        exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩
      · have hmul_p : (k - 1) * twoH + twoH = k * twoH := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hk_pos]
        exact ⟨k - 1, k, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨k, k + 1, by omega, hk_le, by omega, by omega, by omega⟩
  · rintro ⟨hforall, k₁, k₂, hlt, hk₁, hk₂_lo, hk₂_hi, hsum⟩
    have hdiff : twoH ≤ k₂ * twoH - k₁ * twoH := by
      simpa only [Nat.one_mul, Nat.sub_mul] using
        Nat.mul_le_mul_right twoH (by omega : 1 ≤ k₂ - k₁)
    have hle_mul : k₁ * twoH ≤ k₂ * twoH := Nat.mul_le_mul_right twoH hlt.le
    exact (isPalindromicPeriodicityWith_iff_forall_center h1 h2 (by omega)).mpr
      fun k hk ↦ hforall k (by omega)

end EssentialCentersAndAltDef

section ExtensionAndAlphabetBounds

variable {α : Type*}

/-- Extending a word of period `p` from any factor of length `p`: two equal-length words with
period `p` sharing a length-`p` slice at the same offset are equal. -/
theorem eq_of_hasPeriod_eq_slice {u v : List α} {p i : ℕ} (hu : List.HasBoundedPeriod u p)
    (hv : List.HasBoundedPeriod v p) (hlen : u.length = v.length) (hip : i + p ≤ u.length)
    (hslice : (u.drop i).take p = (v.drop i).take p) : u = v := by
  refine List.ext_getElem hlen fun m hm₁ hm₂ ↦ ?_
  let r := (m + p - i % p) % p
  have hr_lt : r < p := Nat.mod_lt _ hu.pos
  have hmod_ir : (i + r) % p = m % p := by
    have hlt := Nat.mod_lt i hu.pos
    dsimp only [r]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show i % p + (m + p - i % p) = m + p by omega, Nat.add_mod_right]
  have hget := congrArg (fun l : List α ↦ l[r]?) hslice
  have hr₁ : r < ((u.drop i).take p).length := by
    simp only [List.length_take, List.length_drop]; omega
  have hr₂ : r < ((v.drop i).take p).length := by
    simp only [List.length_take, List.length_drop]; omega
  rw [List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂, Option.some.injEq,
    List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop] at hget
  exact (hu.getElem_eq_of_mod_eq hm₁ (by omega) hmod_ir.symm).trans
    (hget.trans (hv.getElem_eq_of_mod_eq (by omega) hm₂ hmod_ir))

/-- Extending a palindromic periodicity from two consecutive essential centers: if `u` and `v`
have the same length and satisfy `IsPalindromicPeriodicityWith _ twoR twoH`, and agree on a slice
`(·.drop a).take (b - a)` containing two consecutive essential centers `twoC₁ = twoR + k * twoH`
and `twoC₂ = twoC₁ + twoH`, then `u = v`. -/
theorem eq_of_isPalindromicPeriodicityWith_eq_slice {u v : List α}
    {twoR twoH a b k : ℕ} {twoC₁ twoC₂ : ℤ}
    (hu : IsPalindromicPeriodicityWith u twoR twoH)
    (hv : IsPalindromicPeriodicityWith v twoR twoH) (hlen : u.length = v.length)
    (hb : b ≤ u.length)
    (hc₁_in : FactorContainsCenter (a + 1) b twoC₁)
    (hc₂_in : FactorContainsCenter (a + 1) b twoC₂)
    (hc₁_eq : twoC₁ = (twoR : ℤ) + (k : ℤ) * (twoH : ℤ))
    (hc₂_eq : twoC₂ = twoC₁ + (twoH : ℤ))
    (hslice : (u.drop a).take (b - a) = (v.drop a).take (b - a)) : u = v := by
  have h1 := hu.one_le_twoR; have h2 := hu.twoR_le_twoH; have hpos : 0 < twoH := by omega
  rw [factorContainsCenter_iff] at hc₁_in hc₂_in
  refine List.ext_getElem hlen fun m hm₁ hm₂ ↦ ?_
  let x := a + Int.toNat (((m : ℤ) - (a : ℤ)) % (twoH : ℤ))
  have hnn := Int.emod_nonneg ((m : ℤ) - (a : ℤ)) (Int.natCast_ne_zero.mpr hpos.ne')
  have hlt := Int.emod_lt_of_pos ((m : ℤ) - (a : ℤ)) (Int.natCast_pos.mpr hpos)
  have hx_mod : (x : ℤ) % (twoH : ℤ) = (m : ℤ) % (twoH : ℤ) := by
    dsimp only [x]
    rw [Nat.cast_add, Int.toNat_of_nonneg hnn, Int.add_emod_emod,
      show (a : ℤ) + ((m : ℤ) - (a : ℤ)) = (m : ℤ) by omega]
  let idx := if x < b then x else Int.toNat (twoC₂ - 2 - (x : ℤ))
  have hidx_ab : a ≤ idx ∧ idx < b := by dsimp only [idx]; split_ifs <;> omega
  have hidx_u : idx < u.length := hidx_ab.2.trans_le hb
  have hidx_v : idx < v.length := hlen ▸ hidx_u
  have hslice_idx : u[idx] = v[idx] := by
    have hget := congrArg (fun l : List α ↦ l[idx - a]?) hslice
    have hlen₁ : idx - a < ((u.drop a).take (b - a)).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hlen₂ : idx - a < ((v.drop a).take (b - a)).length := by
      simp only [List.length_take, List.length_drop]; omega
    rw [List.getElem?_eq_getElem hlen₁, List.getElem?_eq_getElem hlen₂, Option.some.injEq,
      List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop] at hget
    convert hget using 2 <;> omega
  by_cases hxb : x < b
  · have hidx_eq : idx = x := by dsimp only [idx]; split_ifs; rfl
    have hmod_nat : idx % twoH = m % twoH := by
      have hcast : ((idx : ℤ) % (twoH : ℤ)) = ((m : ℤ) % (twoH : ℤ)) := hidx_eq ▸ hx_mod; omega
    exact (hu.hasPeriod.getElem_eq_of_mod_eq hm₁ hidx_u hmod_nat.symm).trans
      (hslice_idx.trans (hv.hasPeriod.getElem_eq_of_mod_eq hidx_v hm₂ hmod_nat))
  · have hidx_eq : (idx : ℤ) = twoC₂ - 2 - (x : ℤ) := by dsimp only [idx]; split_ifs; omega
    have hsum_mod : ((m : ℤ) + (idx : ℤ)) % (twoH : ℤ) = ((twoR : ℤ) - 2) % (twoH : ℤ) := by
      rw [Int.add_emod, ← hx_mod, ← Int.add_emod, hidx_eq,
        show (x : ℤ) + (twoC₂ - 2 - (x : ℤ)) = ((twoR : ℤ) - 2) + ((k : ℤ) + 1) * (twoH : ℤ) by
          rw [hc₂_eq, hc₁_eq]; ring, Int.add_mul_emod_self_right]
    have hvm := getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hv hm₂ hidx_v hsum_mod
    exact (getElem_eq_of_isPalindromicPeriodicityWith_sum_mod hu hm₁ hidx_u hsum_mod).trans
      (hslice_idx.trans hvm.symm)

private lemma toFinset_subset_take_of_hasPeriod [DecidableEq α] {w : List α} {p : ℕ}
    (hw : List.HasBoundedPeriod w p) : w.toFinset ⊆ (w.take p).toFinset := by
  intro a ha
  rw [List.mem_toFinset, List.mem_iff_getElem] at ha ⊢
  rcases ha with ⟨i, hi, rfl⟩
  have hlt_take : i % p < (w.take p).length := by
    have := Nat.mod_lt i hw.pos
    simp only [List.length_take]; exact lt_min this (this.trans_le hw.le_length)
  rw [hw.getElem_eq_mod i hi]
  exact ⟨i % p, hlt_take, List.getElem_take⟩

/-- Maximum alphabet size of a word with period `p` is at most `p`. -/
theorem card_toFinset_le_of_hasPeriod [DecidableEq α] {w : List α} {p : ℕ}
    (hw : List.HasBoundedPeriod w p) : w.toFinset.card ≤ p :=
  (Finset.card_le_card (toFinset_subset_take_of_hasPeriod hw)).trans
    ((List.toFinset_card_le _).trans (List.length_take_le p w))

private lemma card_toFinset_le_of_palindrome [DecidableEq α] {u : List α} (hu : u.Palindrome) :
    u.toFinset.card ≤ (u.length + 1) / 2 := by
  have hsub : u.toFinset ⊆ (u.take ((u.length + 1) / 2)).toFinset := by
    intro a ha
    rw [List.mem_toFinset, List.mem_iff_getElem] at ha ⊢
    rcases ha with ⟨i, hi, rfl⟩
    by_cases hhalf : i < (u.length + 1) / 2
    · exact ⟨i, by simp only [List.length_take]; omega, List.getElem_take⟩
    · rw [hu.getElem_eq_sub hi]
      exact ⟨u.length - 1 - i, by simp only [List.length_take]; omega, List.getElem_take⟩
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (List.length_take_le ((u.length + 1) / 2) u))

private lemma card_toFinset_le_pal_split [DecidableEq α] {w : List α} {twoR twoH : ℕ}
    (h : IsPalindromicPeriodicityWith w twoR twoH) :
    w.toFinset.card ≤ twoR / 2 + (twoH - twoR + 2) / 2 := by
  have h1 := h.one_le_twoR; have h2 := h.twoR_le_twoH; have h3 := h.twoH_le_length
  have hsplit :
      w.take twoH = w.take (twoR - 1) ++ (w.drop (twoR - 1)).take (twoH - (twoR - 1)) := by
    have hsum : (twoR - 1) + (twoH - (twoR - 1)) = twoH := by omega
    conv_lhs => rw [← hsum, List.take_add]
  have hsub : w.toFinset ⊆ (w.take (twoR - 1)).toFinset ∪
      ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).toFinset := by
    have h0 := toFinset_subset_take_of_hasPeriod h.hasPeriod
    rwa [hsplit, List.toFinset_append] at h0
  have hlen₁ : (w.take (twoR - 1)).length = twoR - 1 := List.length_take_of_le (by omega)
  have hlen₂ : ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).length = twoH - (twoR - 1) := by
    simp only [List.length_take, List.length_drop]; omega
  calc w.toFinset.card
      ≤ ((w.take (twoR - 1)).toFinset ∪
          ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).toFinset).card := Finset.card_le_card hsub
    _ ≤ (w.take (twoR - 1)).toFinset.card +
          ((w.drop (twoR - 1)).take (twoH - (twoR - 1))).toFinset.card := Finset.card_union_le _ _
    _ ≤ ((w.take (twoR - 1)).length + 1) / 2 +
          (((w.drop (twoR - 1)).take (twoH - (twoR - 1))).length + 1) / 2 :=
        Nat.add_le_add (card_toFinset_le_of_palindrome h.palindrome_prefix)
          (card_toFinset_le_of_palindrome h.palindrome_infix)
    _ = twoR / 2 + (twoH - twoR + 2) / 2 := by
        rw [hlen₁, hlen₂, show twoR - 1 + 1 = twoR by omega,
          show twoH - (twoR - 1) + 1 = twoH - twoR + 2 by omega]

/-- Alphabet-size bound for all-even essential centers (`Odd twoR`, `Even twoH`):
`w.toFinset.card ≤ twoH / 2`. -/
theorem card_toFinset_le_of_isPalindromicPeriodicityWith_even_even [DecidableEq α] {w : List α}
    {twoR twoH : ℕ} (h : IsPalindromicPeriodicityWith w twoR twoH)
    (hR : Odd twoR) (hH : Even twoH) : w.toFinset.card ≤ twoH / 2 := by
  have := card_toFinset_le_pal_split h; have := h.twoR_le_twoH
  rcases hR with ⟨a, rfl⟩; rcases hH with ⟨b, rfl⟩; omega

/-- Alphabet-size bound for alternating odd/even essential centers (`Odd twoH`):
`w.toFinset.card ≤ (twoH + 1) / 2`. -/
theorem card_toFinset_le_of_isPalindromicPeriodicityWith_odd_even [DecidableEq α] {w : List α}
    {twoR twoH : ℕ} (h : IsPalindromicPeriodicityWith w twoR twoH) (hH : Odd twoH) :
    w.toFinset.card ≤ (twoH + 1) / 2 := by
  have := card_toFinset_le_pal_split h; have := h.one_le_twoR; have := h.twoR_le_twoH
  rcases hH with ⟨b, rfl⟩; omega

/-- Alphabet-size bound for all-odd essential centers (`Even twoR`, `Even twoH`):
`w.toFinset.card ≤ twoH / 2 + 1`. -/
theorem card_toFinset_le_of_isPalindromicPeriodicityWith_odd_odd [DecidableEq α] {w : List α}
    {twoR twoH : ℕ} (h : IsPalindromicPeriodicityWith w twoR twoH)
    (hR : Even twoR) (hH : Even twoH) : w.toFinset.card ≤ twoH / 2 + 1 := by
  have := card_toFinset_le_pal_split h; have := h.one_le_twoR; have := h.twoR_le_twoH
  rcases hR with ⟨a, rfl⟩; rcases hH with ⟨b, rfl⟩; omega

/-- Tightness witness for `card_toFinset_le_of_hasPeriod`. -/
lemma hasPeriod_alphabet_tight_witness :
    let w : List (Fin 3) := [0, 1, 2, 0, 1, 2]
    List.HasBoundedPeriod w 3 ∧ w.toFinset.card = 3 := by
  decide

/-- Tightness witness for `card_toFinset_le_of_isPalindromicPeriodicityWith_even_even` (`h = 2`).
-/
lemma palindromicPeriodicity_even_even_alphabet_tight_witness :
    let w : List (Fin 2) := [0, 0, 1, 1, 0, 0, 1, 1]
    IsPalindromicPeriodicityWith w 3 4 ∧ Odd 3 ∧ Even 4 ∧ w.toFinset.card = 4 / 2 := by
  decide

/-- Tightness witness for `card_toFinset_le_of_isPalindromicPeriodicityWith_odd_even`
(`h = 5 / 2`). -/
lemma palindromicPeriodicity_odd_even_alphabet_tight_witness :
    let w : List (Fin 3) := [0, 1, 0, 2, 2, 0, 1, 0, 2, 2]
    IsPalindromicPeriodicityWith w 4 5 ∧ Odd 5 ∧ w.toFinset.card = (5 + 1) / 2 := by
  decide

/-- Tightness witness for `card_toFinset_le_of_isPalindromicPeriodicityWith_odd_odd` (`h = 2`).
-/
lemma palindromicPeriodicity_odd_odd_alphabet_tight_witness :
    let w : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1]
    IsPalindromicPeriodicityWith w 2 4 ∧ Even 2 ∧ Even 4 ∧ w.toFinset.card = 4 / 2 + 1 := by
  decide

end ExtensionAndAlphabetBounds

end Papers.arxiv_2402_05381

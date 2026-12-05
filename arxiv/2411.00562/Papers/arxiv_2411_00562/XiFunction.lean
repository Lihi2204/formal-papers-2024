module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Garbe, "An alternating colouring
   function on strings", arXiv:2411.00562 (v1), https://arxiv.org/abs/2411.00562. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00562.WordOperations

/-!
# The Function $\xi$ on Binary Strings

Recursive definition, symmetry laws, prefix/suffix/middle-infix propagation, and sharp
classification of vanishing middle-infix configurations for $\xi : \{0, 1\}^* \to \{-1, 0, 1\}$,
formalizing Section 1 (Definition through Lemma 1.14) of Jonathan Garbe, *An alternating colouring
function on strings* (`arXiv:2411.00562v1`). Closed-walk sign changes and the monochromatic
$\xi = 1$ subshift of finite type (Theorem 1.15 and Corollary 1.16) are proved in
`Papers.arxiv_2411_00562.XiClosedWalks`.

## Main declarations

* `xi`: the ternary colouring function $\xi : \{0, 1\}^* \to \{-1, 0, 1\}$, together with
  `xi_def`, `xi_nil`, `xi_singleton`, `xi_of_isPosEvenAltZero`, `xi_of_isPosEvenAltOne`,
  `xi_altZero_of_even_pos`, `xi_altOne_of_even_pos`, `xi_eq_sign_of_not_posEvenAlt`,
  `xi_mem_three_values`, `abs_xi_le_one`, and `xi_table_le_three`.
* `xi_comp_wordComp`, `xi_comp_wordRev`, `xi_wordComp`, `xi_wordRev`,
  `xi_eq_zero_of_palindrome`, `not_palindrome_and_xi_eq_zero_counterexample`,
  `xi_altZero_of_odd`, `xi_altOne_of_odd`: reversal/complement antisymmetry and palindrome
  vanishing.
* `xi_eq_zero_iff`, `xi_eq_zero_iff_ne`, `xi_eq_xi_leftPrefix`, `xi_eq_xi_rightSuffix`,
  `xi_allZero_append_allOne`, `xi_allOne_append_allZero`, `xi_altZero_concat_false`,
  `xi_altZero_concat_true`, `xi_altOne_concat_false`, `xi_altOne_concat_true`: zero/nonzero
  characterizations and evaluations on step and almost-alternating strings.
* `isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero`,
  `isPosEvenAltZero_of_xi_leftPrefix_rightSuffix_eq_zero`,
  `isPosEvenAltOne_of_xi_leftPrefix_rightSuffix_eq_zero`, `xi_middleInfix_eq_zero`,
  `xi_middleInfix_ne_zero`, `isPosEvenAltZero_of_xi_middleInfix_eq_neg_one`: three-value
  monotonicity argument and middle-infix propagation.
* `xi_left_eq_zero_and_xi_right_eq_zero_iff`, `xi_left_eq_one_and_xi_right_eq_one_iff`,
  `xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff`, `xi_left_eq_zero_and_xi_right_eq_one_iff`,
  `xi_left_eq_zero_and_xi_right_eq_neg_one_iff`, `xi_left_eq_one_and_xi_right_eq_zero_iff`,
  `xi_left_eq_neg_one_and_xi_right_eq_zero_iff`: sharp classification of strings with
  $\xi(m(w)) = 0$, paired with small-length boundary counterexamples.

## Source correspondence

Corresponds to `chapters/content.tex`, Section 1
(*The function $\xi$*, lines 81–714):
* Definition of $\xi$ (lines 84–100) and Table 0 (`\label{tab:xi}`, lines 102–123):
  `xi`, `xi_def`, `xi_table_le_three`.
* Lemma 1.0 (`\label{lemma:xiCxiR}`, lines 166–229):
  `xi_comp_wordComp`, `xi_comp_wordRev`, `xi_wordComp`, `xi_wordRev`.
* Corollary 1.1 (`\label{corll:xipalindrome}`, lines 231–244) and
  Counterexample (lines 246–248): `xi_eq_zero_of_palindrome`,
  `not_palindrome_and_xi_eq_zero_counterexample`.
* Corollary 1.2 (`\label{corll:xiTodd}`, lines 250–261):
  `xi_altZero_of_odd`, `xi_altOne_of_odd`.
* Observation 1.3 (`\label{observ:xi0}`, lines 263–271): `xi_eq_zero_iff`.
* Corollary 1.4 (`\label{eq:xi0*}`, lines 273–283): `xi_eq_zero_iff_ne`.
* Lemma 1.5 (`\label{lemma:xixil}`,
  lines 289–308): `xi_eq_xi_leftPrefix`, `xi_eq_xi_rightSuffix`.
* Lemma 1.6 (`\label{lemma:xi0i1j}`, lines 310–327) and Corollary 1.7
  (`\label{corll:xi1j0i}`, lines 329–343):
  `xi_allZero_append_allOne`, `xi_allOne_append_allZero`.
* Lemma 1.8 (`\label{lemma:xiTk0}`, `\label{eq:xiTk0}`–`\label{eq:xiCTk1}`, lines 345–421):
  `xi_altZero_concat_false`, `xi_altZero_concat_true`, `xi_altOne_concat_false`,
  `xi_altOne_concat_true` (and front-cons duals `xi_false_cons_altZero`, `xi_true_cons_altZero`,
  `xi_false_cons_altOne`, `xi_true_cons_altOne`).
* Lemma 1.9 (`\label{lemma:xilr0}`,
  `\label{eq:xilr0xi0}`–`\label{eq:xilr0xim1}`, lines 423–521):
  `isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero`,
  `isPosEvenAltZero_of_xi_leftPrefix_rightSuffix_eq_zero`,
  `isPosEvenAltOne_of_xi_leftPrefix_rightSuffix_eq_zero`.
* Lemma 1.10 (`\label{lemma:xi0xim0}`, lines 526–570):
  `xi_middleInfix_eq_zero`. (Number 1.11 `\label{corll:skipped}` is intentionally skipped in the
  source to keep Sections 1 and 2 aligned.)
* Theorem 1.12 (`\label{thrm:ximne0}`, lines 578–632):
  `xi_middleInfix_ne_zero`.
* Lemma 1.13 (`\label{lemma:ximw0w}`, `\label{eq:ximw0w0n1n}`–`\label{eq:ximw0w10n1}`,
  lines 638–702): `xi_left_eq_zero_and_xi_right_eq_zero_iff` through
  `xi_left_eq_neg_one_and_xi_right_eq_zero_iff` (see *Source discrepancies* below).
* Lemma 1.14 (`\label{lemma:xilximnegxir}`, lines 708–713):
  `isPosEvenAltZero_of_xi_middleInfix_eq_neg_one`.

## Formalization Notes

* **Erratum #1 — Lower-bound threshold on $n$ in Lemma 1.13 (`\label{lemma:ximw0w}`,
  `arXiv:2411.00562v1`, lines 638–685)**: The compiled statement assumes $n \ge 2$ for all seven
  equivalences `(1-19)`–`(1-25)`. At $n = 2$, every $w \in \{0, 1\}^2$ satisfies
  $m(w) = \varepsilon$ and hence $\xi(m(w)) = 0$, while $l(w)$ and $r(w)$ have length $1$ so
  $\xi(l(w)) = \xi(r(w)) = 0$: thus $w = \mathbf{01}$ and $w = \mathbf{10}$ satisfy the left-hand
  side of `(1-19)` without lying in $\{\mathbf{0}^2, \mathbf{1}^2\}$,
  and satisfy the right-hand sides of `(1-22)`–`(1-25)` (`\label{eq:ximw0w0n11}`–
  `\label{eq:ximw0w10n1}`) while $\xi(l(w)) = \xi(r(w)) = 0$ fails the nonzero requirements
  (`xi_middleInfix_zero_length_two_counterexample`). Furthermore, at $n = 3$, $w = \mathbf{001}$ and
  $w = \mathbf{011}$ satisfy $m(w) \in \{\mathbf{0}, \mathbf{1}\}$, $\xi(m(w)) = 0$, and
  $w \in \{\mathbf{0} T^2, T^2 \mathbf{1}\}$ with $3$ odd, yet $\xi(\mathbf{00}) = 0$ and
  $\xi(\mathbf{11}) = 0$ violate $\xi(l(w)) = \xi(r(w)) = 1$ in `(1-20)`, and complementarily $w
  = \mathbf{100}, \mathbf{110}$ violate
  `(1-21)` (`xi_middleInfix_zero_length_three_counterexample`). The
  sharp thresholds are $n \ge 3$ for `(1-19)` and `(1-22)`–`(1-25)`, and $n \ge 4$ for
  `(1-20)`–`(1-21)`.
-/

@[expose] public section

namespace Papers.arxiv_2411_00562

/-! ### 1. Definition of $\xi$, Range Bounds, and Table of Small Values -/

/-- Recursive alternating colouring function $\xi : \{0, 1\}^* \to \{-1, 0, 1\}$ on binary strings:
$\xi(\varepsilon) = 0$, $\xi(T^k) = 1$ and $\xi(CT^k) = -1$ for positive even $k$, and
$\xi(w) = \mathrm{sgn}(\xi(l(w)) + \xi(r(w)))$ otherwise. -/
def xi (w : List Bool) : ℤ :=
  if w = [] then 0
  else if IsPosEvenAltZero w then 1
  else if IsPosEvenAltOne w then -1
  else Int.sign (xi (leftPrefix w) + xi (rightSuffix w))
termination_by w.length
decreasing_by
  · next hw _ _ => rw [length_leftPrefix]; have := List.length_pos_iff.2 hw; omega
  · next hw _ _ => rw [length_rightSuffix]; have := List.length_pos_iff.2 hw; omega

/-- Unfolding equation for `xi`. -/
theorem xi_def (w : List Bool) :
    xi w =
      if w = [] then 0
      else if IsPosEvenAltZero w then 1
      else if IsPosEvenAltOne w then -1
      else Int.sign (xi (leftPrefix w) + xi (rightSuffix w)) := by
  rw [xi]

private def xiFuel : ℕ → List Bool → ℤ
  | 0, _ => 0
  | n + 1, w =>
    if w = [] then 0
    else if IsPosEvenAltZero w then 1
    else if IsPosEvenAltOne w then -1
    else Int.sign (xiFuel n (leftPrefix w) + xiFuel n (rightSuffix w))

private theorem xi_eq_xiFuel : ∀ (n : ℕ) (w : List Bool), w.length ≤ n → xi w = xiFuel n w
  | 0, w, hw => by
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rw [xi_def]; rfl
  | n + 1, w, hw => by
    rw [xi_def, xiFuel]
    split_ifs with hnil h0 h1
    · rfl
    · rfl
    · rfl
    · have hpos : 0 < w.length := List.length_pos_iff.2 hnil
      rw [xi_eq_xiFuel n (leftPrefix w) (by rw [length_leftPrefix]; omega),
        xi_eq_xiFuel n (rightSuffix w) (by rw [length_rightSuffix]; omega)]

private theorem xi_eq_eval (w : List Bool) : xi w = xiFuel w.length w :=
  xi_eq_xiFuel w.length w le_rfl

@[simp, grind =] theorem xi_nil : xi [] = 0 := by
  rw [xi_def]; simp

/-- Every positive-even alternating string starting with `false` has $\xi(w) = 1$. -/
theorem xi_of_isPosEvenAltZero {w : List Bool} (hw : IsPosEvenAltZero w) : xi w = 1 := by
  have hne : w ≠ [] := (isPosEvenAltZero_iff.1 hw).1
  rw [xi_def, ite_eq_right_iff.2 fun h ↦ (hne h).elim, ite_eq_left hw]

/-- Every positive-even alternating string starting with `true` has $\xi(w) = -1$. -/
theorem xi_of_isPosEvenAltOne {w : List Bool} (hw : IsPosEvenAltOne w) : xi w = -1 := by
  have hne : w ≠ [] := (isPosEvenAltOne_iff.1 hw).1
  have hnot0 : ¬ IsPosEvenAltZero w := fun h0 ↦ not_isPosEvenAltZero_and_isPosEvenAltOne w ⟨h0, hw⟩
  rw [xi_def, ite_eq_right_iff.2 fun h ↦ (hne h).elim,
    ite_eq_right_iff.2 fun h ↦ (hnot0 h).elim, ite_eq_left hw]

/-- For positive even `k`, $\xi(T^k) = 1$. -/
theorem xi_altZero_of_even_pos {k : ℕ} (hk : Even k) (hpos : 0 < k) : xi (altZero k) = 1 :=
  xi_of_isPosEvenAltZero (isPosEvenAltZero_altZero_iff.2 ⟨hpos, hk⟩)

/-- For positive even `k`, $\xi(CT^k) = -1$. -/
theorem xi_altOne_of_even_pos {k : ℕ} (hk : Even k) (hpos : 0 < k) : xi (altOne k) = -1 :=
  xi_of_isPosEvenAltOne (isPosEvenAltOne_altOne_iff.2 ⟨hpos, hk⟩)

/-- For a nonempty binary string outside positive-even alternating strings,
$\xi(w) = \mathrm{sgn}(\xi(l(w)) + \xi(r(w)))$. -/
theorem xi_eq_sign_of_not_posEvenAlt {w : List Bool} (hw : w ≠ [])
    (h0 : ¬ IsPosEvenAltZero w) (h1 : ¬ IsPosEvenAltOne w) :
    xi w = Int.sign (xi (leftPrefix w) + xi (rightSuffix w)) := by
  rw [xi_def, ite_eq_right_iff.2 fun h ↦ (hw h).elim,
    ite_eq_right_iff.2 fun h ↦ (h0 h).elim, ite_eq_right_iff.2 fun h ↦ (h1 h).elim]

@[simp, grind =] theorem xi_singleton (a : Bool) : xi [a] = 0 := by
  have h0 : ¬ IsPosEvenAltZero [a] := fun h ↦ by
    have hev := (isPosEvenAltZero_iff.1 h).2.1; simp at hev
  have h1 : ¬ IsPosEvenAltOne [a] := fun h ↦ by
    have hev := (isPosEvenAltOne_iff.1 h).2.1; simp at hev
  rw [xi_eq_sign_of_not_posEvenAlt (List.cons_ne_nil a []) h0 h1,
    leftPrefix_singleton, rightSuffix_singleton, xi_nil]
  simp

/-- The colouring function `xi` takes values exclusively in `{-1, 0, 1}`. -/
theorem xi_mem_three_values (w : List Bool) : xi w = -1 ∨ xi w = 0 ∨ xi w = 1 := by
  rw [xi_def]
  split_ifs with hnil h0 h1
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · rcases lt_trichotomy (xi (leftPrefix w) + xi (rightSuffix w)) 0 with hlt | heq | hgt
    · exact Or.inl (Int.sign_eq_neg_one_of_neg hlt)
    · rw [heq]; exact Or.inr (Or.inl Int.sign_zero)
    · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos hgt))

/-- Pointwise bound `|xi w| ≤ 1` for every binary string `w`. -/
theorem abs_xi_le_one (w : List Bool) : |xi w| ≤ 1 := by
  rcases xi_mem_three_values w with h | h | h <;> simp [h]

/-- Pointwise lower bound `-1 ≤ xi w`. -/
theorem neg_one_le_xi (w : List Bool) : -1 ≤ xi w := by
  rcases xi_mem_three_values w with h | h | h <;> omega

/-- Pointwise upper bound `xi w ≤ 1`. -/
theorem xi_le_one (w : List Bool) : xi w ≤ 1 := by
  rcases xi_mem_three_values w with h | h | h <;> omega

/-- Explicit values of `xi w` on all binary strings `w` of length at most `3`. -/
theorem xi_table_le_three :
    xi [] = 0 ∧
      xi [false] = 0 ∧ xi [true] = 0 ∧
      xi [false, false] = 0 ∧ xi [false, true] = 1 ∧
      xi [true, false] = -1 ∧ xi [true, true] = 0 ∧
      xi [false, false, false] = 0 ∧ xi [false, false, true] = 1 ∧
      xi [false, true, false] = 0 ∧ xi [false, true, true] = 1 ∧
      xi [true, false, false] = -1 ∧ xi [true, false, true] = 0 ∧
      xi [true, true, false] = -1 ∧ xi [true, true, true] = 0 := by
  simp only [xi_eq_eval]
  decide

/-! ### 2. Symmetries, Palindromes, Zero/Nonzero Characterizations, and Basic Evaluations -/

@[simp, grind =] theorem xi_wordComp (w : List Bool) : xi (wordComp w) = -xi w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hlen
    by_cases hw : w = []
    · subst hw; simp
    · by_cases h0 : IsPosEvenAltZero w
      · rw [xi_of_isPosEvenAltOne (isPosEvenAltOne_wordComp_iff.2 h0), xi_of_isPosEvenAltZero h0]
      · by_cases h1 : IsPosEvenAltOne w
        · rw [xi_of_isPosEvenAltZero (isPosEvenAltZero_wordComp_iff.2 h1),
            xi_of_isPosEvenAltOne h1]; ring
        · have hpos := List.length_pos_iff.2 hw
          rw [xi_eq_sign_of_not_posEvenAlt (wordComp_eq_nil_iff.not.2 hw)
              (by rwa [isPosEvenAltZero_wordComp_iff]) (by rwa [isPosEvenAltOne_wordComp_iff]),
            xi_eq_sign_of_not_posEvenAlt hw h0 h1, leftPrefix_wordComp, rightSuffix_wordComp,
            ih _ (by rw [length_leftPrefix]; omega) _ rfl,
            ih _ (by rw [length_rightSuffix]; omega) _ rfl,
            show -xi (leftPrefix w) + -xi (rightSuffix w) =
              -(xi (leftPrefix w) + xi (rightSuffix w)) by ring, Int.sign_neg]

@[simp, grind =] theorem xi_wordRev (w : List Bool) : xi (wordRev w) = -xi w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hlen
    by_cases hw : w = []
    · subst hw; simp
    · by_cases h0 : IsPosEvenAltZero w
      · rw [xi_of_isPosEvenAltOne (isPosEvenAltOne_wordRev_iff.2 h0), xi_of_isPosEvenAltZero h0]
      · by_cases h1 : IsPosEvenAltOne w
        · rw [xi_of_isPosEvenAltZero (isPosEvenAltZero_wordRev_iff.2 h1),
            xi_of_isPosEvenAltOne h1]; ring
        · have hpos := List.length_pos_iff.2 hw
          rw [xi_eq_sign_of_not_posEvenAlt (wordRev_eq_nil_iff.not.2 hw)
              (by rwa [isPosEvenAltZero_wordRev_iff]) (by rwa [isPosEvenAltOne_wordRev_iff]),
            xi_eq_sign_of_not_posEvenAlt hw h0 h1, leftPrefix_wordRev, rightSuffix_wordRev,
            ih _ (by rw [length_rightSuffix]; omega) _ rfl,
            ih _ (by rw [length_leftPrefix]; omega) _ rfl,
            show -xi (rightSuffix w) + -xi (leftPrefix w) =
              -(xi (leftPrefix w) + xi (rightSuffix w)) by ring, Int.sign_neg]

/-- Function-level complement antisymmetry $\xi \circ C = -\xi$. -/
theorem xi_comp_wordComp : xi ∘ wordComp = -xi := funext xi_wordComp

/-- Function-level reversal antisymmetry $\xi \circ R = -\xi$. -/
theorem xi_comp_wordRev : xi ∘ wordRev = -xi := funext xi_wordRev

/-- Every binary palindrome `w` satisfies `xi w = 0`. -/
theorem xi_eq_zero_of_palindrome {w : List Bool} (hw : w.Palindrome) : xi w = 0 := by
  have hxi := xi_wordRev w; rw [palindrome_iff_wordRev_eq.1 hw] at hxi; omega

/-- The non-palindromic binary string $\mathbf{001101}$ nevertheless satisfies
$\xi(\mathbf{001101}) = 0$. -/
theorem not_palindrome_and_xi_eq_zero_counterexample :
    ¬ [false, false, true, true, false, true].Palindrome ∧
      xi [false, false, true, true, false, true] = 0 := by
  rw [palindrome_iff_wordRev_eq, xi_eq_eval]; decide

/-- For odd `k`, $\xi(T^k) = 0$. -/
theorem xi_altZero_of_odd {k : ℕ} (hk : Odd k) : xi (altZero k) = 0 :=
  xi_eq_zero_of_palindrome (palindrome_altZero_of_odd hk)

/-- For odd `k`, $\xi(CT^k) = 0$. -/
theorem xi_altOne_of_odd {k : ℕ} (hk : Odd k) : xi (altOne k) = 0 :=
  xi_eq_zero_of_palindrome (palindrome_altOne_of_odd hk)

@[simp, grind =] theorem xi_allZero (n : ℕ) : xi (allZero n) = 0 :=
  xi_eq_zero_of_palindrome (palindrome_allZero n)

@[simp, grind =] theorem xi_allOne (n : ℕ) : xi (allOne n) = 0 :=
  xi_eq_zero_of_palindrome (palindrome_allOne n)

/-- Every constant binary string $w \in \{\mathbf{0}\}^* \cup \{\mathbf{1}\}^*$ has $\xi(w) = 0$. -/
theorem xi_eq_zero_of_isConstWord {w : List Bool} (hw : IsConstWord w) : xi w = 0 :=
  xi_eq_zero_of_palindrome hw.palindrome

private theorem xi_left_right_eq_zero_of_posEvenAlt {w : List Bool}
    (hw : IsPosEvenAltZero w ∨ IsPosEvenAltOne w) :
    xi (leftPrefix w) = 0 ∧ xi (rightSuffix w) = 0 := by
  have hz : ∀ u : List Bool, IsPosEvenAltZero u →
      xi (leftPrefix u) = 0 ∧ xi (rightSuffix u) = 0 := fun u h0 ↦ by
    obtain ⟨hne, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
    have := List.length_pos_iff.2 hne
    have hodd : Odd (u.length - 1) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, u = altZero n := ⟨u.length, heq⟩
    rw [length_altZero] at hodd
    exact ⟨by rw [leftPrefix_altZero]; exact xi_altZero_of_odd hodd,
      by rw [rightSuffix_altZero]; exact xi_altOne_of_odd hodd⟩
  rcases hw with h0 | h1
  · exact hz w h0
  · obtain ⟨hl, hr⟩ := hz (wordComp w) (isPosEvenAltZero_wordComp_iff.2 h1)
    simp only [leftPrefix_wordComp, rightSuffix_wordComp, xi_wordComp, neg_eq_zero] at hl hr
    exact ⟨hl, hr⟩

/-- For a nonempty binary string `w`, $\xi(w) = 0$ if and only if `w` is neither a positive-even
$T^k$ nor a positive-even $CT^k$ and $\xi(l(w)) = -\xi(r(w))$. -/
theorem xi_eq_zero_iff {w : List Bool} (hw : w ≠ []) :
    xi w = 0 ↔
      ¬ IsPosEvenAltZero w ∧ ¬ IsPosEvenAltOne w ∧ xi (leftPrefix w) = -xi (rightSuffix w) := by
  refine ⟨fun hxi ↦ ?_, fun ⟨h0, h1, hsum⟩ ↦ ?_⟩
  · have h0 : ¬ IsPosEvenAltZero w := fun h ↦ by rw [xi_of_isPosEvenAltZero h] at hxi; omega
    have h1 : ¬ IsPosEvenAltOne w := fun h ↦ by rw [xi_of_isPosEvenAltOne h] at hxi; omega
    rw [xi_eq_sign_of_not_posEvenAlt hw h0 h1, Int.sign_eq_zero_iff_zero] at hxi
    exact ⟨h0, h1, by omega⟩
  · rw [xi_eq_sign_of_not_posEvenAlt hw h0 h1, hsum, neg_add_cancel, Int.sign_zero]

/-- When both $\xi(l(w))$ and $\xi(r(w))$ are nonzero, $\xi(w) = 0$ if and only if
$\xi(l(w)) \ne \xi(r(w))$. -/
theorem xi_eq_zero_iff_ne {w : List Bool} (hw : w ≠ [])
    (hl : xi (leftPrefix w) ≠ 0) (hr : xi (rightSuffix w) ≠ 0) :
    xi w = 0 ↔ xi (leftPrefix w) ≠ xi (rightSuffix w) := by
  have h0 : ¬ IsPosEvenAltZero w := fun h ↦ hl (xi_left_right_eq_zero_of_posEvenAlt (.inl h)).1
  have h1 : ¬ IsPosEvenAltOne w := fun h ↦ hl (xi_left_right_eq_zero_of_posEvenAlt (.inr h)).1
  rw [xi_eq_zero_iff hw]; simp only [h0, h1, not_false_eq_true, true_and]
  rcases xi_mem_three_values (leftPrefix w) with hlv | hlv | hlv <;>
    rcases xi_mem_three_values (rightSuffix w) with hrv | hrv | hrv <;> omega

/-- If $\xi(w) \ne 0$ and $\xi(l(w)) \ne 0$, then $\xi(w) = \xi(l(w))$. -/
theorem xi_eq_xi_leftPrefix {w : List Bool} (hw : w ≠ [])
    (hxi : xi w ≠ 0) (hl : xi (leftPrefix w) ≠ 0) :
    xi w = xi (leftPrefix w) := by
  have h0 : ¬ IsPosEvenAltZero w := fun h ↦ hl (xi_left_right_eq_zero_of_posEvenAlt (.inl h)).1
  have h1 : ¬ IsPosEvenAltOne w := fun h ↦ hl (xi_left_right_eq_zero_of_posEvenAlt (.inr h)).1
  rw [xi_eq_sign_of_not_posEvenAlt hw h0 h1] at hxi ⊢
  rcases xi_mem_three_values (leftPrefix w) with hlv | hlv | hlv <;>
    rcases xi_mem_three_values (rightSuffix w) with hrv | hrv | hrv <;> simp_all

/-- If $\xi(w) \ne 0$ and $\xi(r(w)) \ne 0$, then $\xi(w) = \xi(r(w))$. -/
theorem xi_eq_xi_rightSuffix {w : List Bool} (hw : w ≠ [])
    (hxi : xi w ≠ 0) (hr : xi (rightSuffix w) ≠ 0) :
    xi w = xi (rightSuffix w) := by
  have h0 : ¬ IsPosEvenAltZero w := fun h ↦ hr (xi_left_right_eq_zero_of_posEvenAlt (.inl h)).2
  have h1 : ¬ IsPosEvenAltOne w := fun h ↦ hr (xi_left_right_eq_zero_of_posEvenAlt (.inr h)).2
  rw [xi_eq_sign_of_not_posEvenAlt hw h0 h1] at hxi ⊢
  rcases xi_mem_three_values (leftPrefix w) with hlv | hlv | hlv <;>
    rcases xi_mem_three_values (rightSuffix w) with hrv | hrv | hrv <;> simp_all

/-- Every step string $\mathbf{0}^i \mathbf{1}^j$ with $i, j \ge 1$ satisfies
$\xi(\mathbf{0}^i \mathbf{1}^j) = 1$. -/
theorem xi_allZero_append_allOne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    xi (allZero i ++ allOne j) = 1 := by
  induction hs : i + j using Nat.strong_induction_on generalizing i j with
  | _ s ih =>
    subst hs
    by_cases hij2 : i + j = 2
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := ⟨by omega, by omega⟩
      rw [xi_eq_eval]; decide
    · have hne_w : allZero i ++ allOne j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have hnot0 : ¬ IsPosEvenAltZero (allZero i ++ allOne j) := fun h ↦ by
        obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 h
        simp only [List.length_append, length_allZero, length_allOne] at hev heq
        have : 4 ≤ i + j := by rcases hev with ⟨m, hm⟩; omega
        by_cases hi2 : 2 ≤ i
        · have hget := congrArg (·[1]?) heq
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
            List.getElem_append_left (by simp; omega), getElem_allZero, getElem_altZero] at hget
          simp at hget
        · obtain rfl : i = 1 := by omega
          have hget := congrArg (·[2]?) heq
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
            List.getElem_append_right (by simp), getElem_allOne, getElem_altZero] at hget
          simp [Nat.odd_iff] at hget
      have hnot1 : ¬ IsPosEvenAltOne (allZero i ++ allOne j) := fun h ↦ by
        have hget := congrArg (·[0]?) (isPosEvenAltOne_iff.1 h).2.2
        simp only [List.length_append, length_allZero, length_allOne] at hget
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
          List.getElem_append_left (by simp; omega), getElem_allZero, getElem_altOne] at hget
        simp at hget
      rw [xi_eq_sign_of_not_posEvenAlt hne_w hnot0 hnot1,
        leftPrefix_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega)),
        leftPrefix_allOne,
        rightSuffix_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)),
        rightSuffix_allZero]
      have hl_val : xi (allZero i ++ allOne (j - 1)) = if j = 1 then 0 else 1 := by
        split_ifs with hj1
        · subst hj1; simp
        · exact ih (i + (j - 1)) (by omega) hi (by omega) rfl
      have hr_val : xi (allZero (i - 1) ++ allOne j) = if i = 1 then 0 else 1 := by
        split_ifs with hi1
        · subst hi1; simp
        · exact ih ((i - 1) + j) (by omega) (by omega) hj rfl
      rw [hl_val, hr_val]; split_ifs <;> [omega; simp; simp; decide]

/-- Every downward step string $\mathbf{1}^j \mathbf{0}^i$ with $i, j \ge 1$ satisfies
$\xi(\mathbf{1}^j \mathbf{0}^i) = -1$. -/
theorem xi_allOne_append_allZero {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    xi (allOne j ++ allZero i) = -1 := by
  have hrev : wordRev (allZero i ++ allOne j) = allOne j ++ allZero i := by simp
  rw [← hrev, xi_wordRev, xi_allZero_append_allOne hi hj]

private theorem xi_altZero_concat_aux :
    ∀ k : ℕ, 2 ≤ k →
      xi (altZero k ++ [false]) = (if Even k then 0 else -1) ∧
      xi (altZero k ++ [true]) = 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp only [xi_eq_eval]; decide
  | succ k hk ih =>
    obtain ⟨ih0, ih1⟩ := ih
    rcases Nat.even_or_odd k with hev | hodd
    · have hev2 : Even (k + 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
      have ht11 := (altZero_of_even_pos hev2 (by omega)).symm
      have hnot0 : ¬ IsPosEvenAltZero (altZero (k + 1) ++ [false]) := fun h ↦ by
        have heq := (isPosEvenAltZero_iff.1 h).2.2
        simp only [List.length_append, length_altZero, List.length_singleton, ← ht11] at heq
        have := List.append_inj_right' heq rfl; simp at this
      have hnot1 : ¬ IsPosEvenAltOne (altZero (k + 1) ++ [false]) := fun h ↦ by
        have hget := congrArg (·[0]?) (isPosEvenAltOne_iff.1 h).2.2
        simp only [List.length_append, length_altZero, List.length_singleton] at hget
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
          List.getElem_append_left (by simp), getElem_altZero, getElem_altOne] at hget
        simp at hget
      have hct10 : xi (altOne k ++ [false]) = -1 := by
        have hc : wordComp (altZero k ++ [true]) = altOne k ++ [false] := by simp
        rw [← hc, xi_wordComp, ih1]
      refine ⟨?_, ht11 ▸ xi_altZero_of_even_pos hev2 (by omega)⟩
      rw [ite_eq_right_iff.2 fun h ↦ (Nat.not_even_iff_odd.2 hev.add_one h).elim,
        xi_eq_sign_of_not_posEvenAlt (List.ne_nil_of_length_pos (by simp)) hnot0 hnot1,
        leftPrefix_concat, rightSuffix_append_of_ne_nil (List.ne_nil_of_length_pos (by simp)),
        rightSuffix_altZero_succ, xi_altZero_of_odd hev.add_one, hct10]; decide
    · have hodd2 : Odd (k + 2) := by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
      have hnot_ev : ¬ Even k := Nat.not_even_iff_odd.2 hodd
      have hnot0 : ¬ IsPosEvenAltZero (altZero (k + 1) ++ [true]) := fun h ↦ by
        have hev' := (isPosEvenAltZero_iff.1 h).2.1
        simp only [List.length_append, length_altZero, List.length_singleton] at hev'
        exact Nat.not_even_iff_odd.2 hodd2 hev'
      have hnot1 : ¬ IsPosEvenAltOne (altZero (k + 1) ++ [true]) := fun h ↦ by
        have hev' := (isPosEvenAltOne_iff.1 h).2.1
        simp only [List.length_append, length_altZero, List.length_singleton] at hev'
        exact Nat.not_even_iff_odd.2 hodd2 hev'
      have hct11 : xi (altOne k ++ [true]) = 1 := by
        have hc : wordComp (altZero k ++ [false]) = altOne k ++ [true] := by simp
        rw [← hc, xi_wordComp, ih0, ite_eq_right_iff.2 fun h ↦ (hnot_ev h).elim]; rfl
      refine ⟨?_, ?_⟩
      · rw [ite_eq_left hodd.add_one, show altZero (k + 1) ++ [false] = altZero (k + 2) by
          simpa using (altZero_of_odd hodd2).symm]
        exact xi_altZero_of_odd hodd2
      · rw [xi_eq_sign_of_not_posEvenAlt (List.ne_nil_of_length_pos (by simp)) hnot0 hnot1,
          leftPrefix_concat, rightSuffix_append_of_ne_nil (List.ne_nil_of_length_pos (by simp)),
          rightSuffix_altZero_succ, xi_altZero_of_even_pos hodd.add_one (by omega), hct11]; decide

/-- For $k \ge 2$, $\xi(T^k \mathbf{0})$ equals $0$ when $k$ is even and $-1$ when $k$ is odd. -/
theorem xi_altZero_concat_false {k : ℕ} (hk : 2 ≤ k) :
    xi (altZero k ++ [false]) = if Even k then 0 else -1 := (xi_altZero_concat_aux k hk).1

/-- For $k \ge 2$, $\xi(T^k \mathbf{1}) = 1$. -/
theorem xi_altZero_concat_true {k : ℕ} (hk : 2 ≤ k) :
    xi (altZero k ++ [true]) = 1 := (xi_altZero_concat_aux k hk).2

/-- For $k \ge 2$, $\xi(CT^k \mathbf{0}) = -1$. -/
theorem xi_altOne_concat_false {k : ℕ} (hk : 2 ≤ k) :
    xi (altOne k ++ [false]) = -1 := by
  have hc : wordComp (altZero k ++ [true]) = altOne k ++ [false] := by simp
  rw [← hc, xi_wordComp, xi_altZero_concat_true hk]

/-- For $k \ge 2$, $\xi(CT^k \mathbf{1})$ equals $0$ when $k$ is even and $1$ when $k$ is odd. -/
theorem xi_altOne_concat_true {k : ℕ} (hk : 2 ≤ k) :
    xi (altOne k ++ [true]) = if Even k then 0 else 1 := by
  have hc : wordComp (altZero k ++ [false]) = altOne k ++ [true] := by simp
  rw [← hc, xi_wordComp, xi_altZero_concat_false hk]; split_ifs <;> rfl

/-- Front-cons evaluation $\xi(\mathbf{0} T^k) = 1$ for $k \ge 2$. -/
theorem xi_false_cons_altZero {k : ℕ} (hk : 2 ≤ k) :
    xi (false :: altZero k) = 1 := by
  rcases Nat.even_or_odd k with hev | hodd
  · rw [show false :: altZero k = wordRev (altOne k ++ [false]) by
      rw [wordRev_concat, wordRev_altOne_of_even hev], xi_wordRev, xi_altOne_concat_false hk]; rfl
  · rw [show false :: altZero k = wordRev (altZero k ++ [false]) by
      rw [wordRev_concat, wordRev_altZero_of_odd hodd], xi_wordRev, xi_altZero_concat_false hk,
      ite_eq_right_iff.2 fun h ↦ (Nat.not_even_iff_odd.2 hodd h).elim]; rfl

/-- Front-cons evaluation $\xi(\mathbf{1} T^k)$ for $k \ge 2$: equals $0$ when $k$ is even and $-1$
when $k$ is odd. -/
theorem xi_true_cons_altZero {k : ℕ} (hk : 2 ≤ k) :
    xi (true :: altZero k) = if Even k then 0 else -1 := by
  rw [← altOne_succ_eq_cons]; split_ifs with hev
  · exact xi_altOne_of_odd hev.add_one
  · exact xi_altOne_of_even_pos (Nat.not_even_iff_odd.1 hev).add_one (by omega)

/-- Front-cons evaluation $\xi(\mathbf{0} CT^k)$ for $k \ge 2$: equals $0$ when $k$ is even and $1$
when $k$ is odd. -/
theorem xi_false_cons_altOne {k : ℕ} (hk : 2 ≤ k) :
    xi (false :: altOne k) = if Even k then 0 else 1 := by
  rw [← altZero_succ_eq_cons]; split_ifs with hev
  · exact xi_altZero_of_odd hev.add_one
  · exact xi_altZero_of_even_pos (Nat.not_even_iff_odd.1 hev).add_one (by omega)

/-- Front-cons evaluation $\xi(\mathbf{1} CT^k) = -1$ for $k \ge 2$. -/
theorem xi_true_cons_altOne {k : ℕ} (hk : 2 ≤ k) :
    xi (true :: altOne k) = -1 := by
  rw [show true :: altOne k = wordComp (false :: altZero k) by simp,
    xi_wordComp, xi_false_cons_altZero hk]

/-! ### 3. Three-Value Inequality Argument, Middle-Infix Propagation, and Classification -/

private theorem sign_chain_eq_zero {x₁ x₂ x₃ x₄ : ℤ}
    (h₁ : -1 ≤ x₁ ∧ x₁ ≤ 1) (h₂ : -1 ≤ x₂ ∧ x₂ ≤ 1)
    (h₃ : -1 ≤ x₃ ∧ x₃ ≤ 1) (h₄ : -1 ≤ x₄ ∧ x₄ ≤ 1)
    (hab : Int.sign (x₁ - x₂) = Int.sign (x₂ - x₃))
    (hbc : Int.sign (x₂ - x₃) = Int.sign (x₃ - x₄)) :
    Int.sign (x₁ - x₂) = 0 := by
  have hlt_iff : ∀ d : ℤ, Int.sign d = -1 → d < 0 := fun d hd ↦ by
    rcases lt_trichotomy d 0 with h | rfl | h
    · exact h
    · simp at hd
    · rw [Int.sign_eq_one_of_pos h] at hd; omega
  rcases lt_trichotomy (x₁ - x₂) 0 with hlt | heq | hgt
  · have hs : Int.sign (x₁ - x₂) = -1 := Int.sign_eq_neg_one_of_neg hlt
    have := hlt_iff _ (hab.symm.trans hs)
    have := hlt_iff _ (hbc.symm.trans (hab.symm.trans hs))
    omega
  · rw [heq]; exact Int.sign_zero
  · have hs : Int.sign (x₁ - x₂) = 1 := Int.sign_eq_one_of_pos hgt
    have := Int.sign_eq_one_iff_pos.1 (hab.symm.trans hs)
    have := Int.sign_eq_one_iff_pos.1 (hbc.symm.trans (hab.symm.trans hs))
    omega

private theorem middle_eq_zero_of_sign_chain_ne_zero {x₁ x₂ x₃ : ℤ}
    (h₁ : -1 ≤ x₁ ∧ x₁ ≤ 1) (h₂ : -1 ≤ x₂ ∧ x₂ ≤ 1) (h₃ : -1 ≤ x₃ ∧ x₃ ≤ 1)
    (heq : Int.sign (x₂ - x₁) = Int.sign (x₃ - x₂))
    (hne : Int.sign (x₂ - x₁) ≠ 0) :
    x₂ = 0 := by
  rcases lt_trichotomy (x₂ - x₁) 0 with hlt | hz | hgt
  · have hs : Int.sign (x₂ - x₁) = -1 := Int.sign_eq_neg_one_of_neg hlt
    have hs' : Int.sign (x₃ - x₂) = -1 := heq.symm.trans hs
    rcases lt_trichotomy (x₃ - x₂) 0 with hlt' | hz' | hgt'
    · omega
    · rw [hz'] at hs'; simp at hs'
    · rw [Int.sign_eq_one_of_pos hgt'] at hs'; omega
  · rw [hz, Int.sign_zero] at hne; exact (hne rfl).elim
  · have hs : Int.sign (x₂ - x₁) = 1 := Int.sign_eq_one_of_pos hgt
    have := Int.sign_eq_one_iff_pos.1 (heq.symm.trans hs)
    omega

private theorem posEvenAlt_rightSuffix_concat_of_xi_zero {u : List Bool} {b : Bool}
    (hxi : xi (u ++ [b]) = 0) (hu : IsPosEvenAltZero u ∨ IsPosEvenAltOne u) :
    IsPosEvenAltZero (rightSuffix (u ++ [b])) ∨ IsPosEvenAltOne (rightSuffix (u ++ [b])) := by
  rcases hu with h0 | h1
  · obtain ⟨hne, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
    have hpos := List.length_pos_iff.2 hne
    have hk2 : 2 ≤ u.length := by rcases hev with ⟨m, hm⟩; omega
    obtain ⟨k, rfl⟩ : ∃ k, u = altZero k := ⟨u.length, heq⟩
    rw [length_altZero] at hev hk2
    cases b
    · right
      have ht : altZero (k + 1) = altZero k ++ [false] := by
        simpa using altZero_of_odd hev.add_one
      rw [← ht, rightSuffix_altZero_succ]
      exact isPosEvenAltOne_altOne_iff.2 ⟨by omega, hev⟩
    · rw [xi_altZero_concat_true hk2] at hxi; omega
  · obtain ⟨hne, hev, heq⟩ := isPosEvenAltOne_iff.1 h1
    have hpos := List.length_pos_iff.2 hne
    have hk2 : 2 ≤ u.length := by rcases hev with ⟨m, hm⟩; omega
    obtain ⟨k, rfl⟩ : ∃ k, u = altOne k := ⟨u.length, heq⟩
    rw [length_altOne] at hev hk2
    cases b
    · rw [xi_altOne_concat_false hk2] at hxi; omega
    · left
      have ht : altOne (k + 1) = altOne k ++ [true] := by
        simpa using altOne_of_odd hev.add_one
      rw [← ht, rightSuffix_altOne_succ]
      exact isPosEvenAltZero_altZero_iff.2 ⟨by omega, hev⟩

private theorem posEvenAlt_leftPrefix_cons_of_xi_zero {a : Bool} {u : List Bool}
    (hxi : xi (a :: u) = 0) (hu : IsPosEvenAltZero u ∨ IsPosEvenAltOne u) :
    IsPosEvenAltZero (leftPrefix (a :: u)) ∨ IsPosEvenAltOne (leftPrefix (a :: u)) := by
  have hrev_xi : xi (wordRev u ++ [a]) = 0 := by
    have hx := congrArg xi (wordRev_cons a u)
    rw [xi_wordRev, hxi, neg_zero] at hx; exact hx.symm
  have hrev_alt : IsPosEvenAltZero (wordRev u) ∨ IsPosEvenAltOne (wordRev u) :=
    hu.elim (fun h ↦ .inr (isPosEvenAltOne_wordRev_iff.2 h))
      (fun h ↦ .inl (isPosEvenAltZero_wordRev_iff.2 h))
  have hrs := posEvenAlt_rightSuffix_concat_of_xi_zero hrev_xi hrev_alt
  rw [show rightSuffix (wordRev u ++ [a]) = wordRev (leftPrefix (a :: u)) by
    rw [← wordRev_cons, rightSuffix_wordRev]] at hrs
  exact hrs.elim (fun h ↦ .inr (isPosEvenAltZero_wordRev_iff.1 h))
    (fun h ↦ .inl (isPosEvenAltOne_wordRev_iff.1 h))

private theorem not_posEvenAltZero_middle_of_xi_zero {v : List Bool} (hv : 2 ≤ v.length)
    (hl : xi (leftPrefix v) = 0) (hr : xi (rightSuffix v) = 0) (h0 : xi v = 0) :
    ¬ IsPosEvenAltZero (middleInfix v) := by
  intro hm0
  obtain ⟨x, y, hv_d, hl_d, hr_d⟩ := exists_cons_concat_of_two_le hv
  obtain ⟨hm_ne, hm_ev, hm_eq⟩ := isPosEvenAltZero_iff.1 hm0
  have hk2 : 2 ≤ (middleInfix v).length := by
    have := List.length_pos_iff.2 hm_ne; rcases hm_ev with ⟨q, hq⟩; omega
  set k := (middleInfix v).length
  have hy : y = false := by
    cases y; · rfl
    · rw [hr_d, hm_eq, xi_altZero_concat_true hk2] at hr; omega
  have hx : x = true := by
    cases x
    · rw [hl_d, hm_eq, xi_false_cons_altZero hk2] at hl; omega
    · rfl
  have ht : altZero (k + 1) = altZero k ++ [false] := by simpa using altZero_of_odd hm_ev.add_one
  have hv_alt : v = altOne (k + 2) := by
    rw [hv_d, hx, hy, hm_eq, ← ht, ← altOne_succ_eq_cons]
  have hev2 : Even (k + 2) := by rcases hm_ev with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
  rw [hv_alt, xi_altOne_of_even_pos hev2 (by omega)] at h0; omega

private theorem eq_allZero_or_allOne_of_const_lr {w : List Bool} (hw : 3 ≤ w.length)
    (hl : IsConstWord (leftPrefix w)) (hr : IsConstWord (rightSuffix w)) :
    w = allZero w.length ∨ w = allOne w.length := by
  rw [isConstWord_iff, length_leftPrefix] at hl
  rw [isConstWord_iff, length_rightSuffix] at hr
  rcases hl with hl0 | hl1 <;> rcases hr with hr0 | hr1
  · exact .inl (eq_of_leftPrefix_eq_of_rightSuffix_eq (by omega)
      (by rw [leftPrefix_allZero, hl0]) (by rw [rightSuffix_allZero, hr0]))
  · exfalso
    have h1 : middleInfix w = allZero (w.length - 2) := by
      rw [← rightSuffix_leftPrefix, hl0, rightSuffix_allZero, Nat.sub_sub]
    have h2 : middleInfix w = allOne (w.length - 2) := by
      rw [middleInfix_def, hr1, leftPrefix_allOne, Nat.sub_sub]
    exact allZero_ne_allOne_of_pos (by omega) (h1.symm.trans h2)
  · exfalso
    have h1 : middleInfix w = allOne (w.length - 2) := by
      rw [← rightSuffix_leftPrefix, hl1, rightSuffix_allOne, Nat.sub_sub]
    have h2 : middleInfix w = allZero (w.length - 2) := by
      rw [middleInfix_def, hr0, leftPrefix_allZero, Nat.sub_sub]
    exact allZero_ne_allOne_of_pos (by omega) (h2.symm.trans h1)
  · exact .inr (eq_of_leftPrefix_eq_of_rightSuffix_eq (by omega)
      (by rw [leftPrefix_allOne, hl1]) (by rw [rightSuffix_allOne, hr1]))

/-- If a nonempty binary string `w` satisfies $\xi(l(w)) = \xi(r(w)) = 0$ and $\xi(w) = 1$, then
$w \in \{T\}^{\mathrm{even} > 0}$. -/
theorem isPosEvenAltZero_of_xi_leftPrefix_rightSuffix_eq_zero {w : List Bool} (hw : w ≠ [])
    (hl : xi (leftPrefix w) = 0) (hr : xi (rightSuffix w) = 0) (h1 : xi w = 1) :
    IsPosEvenAltZero w := by
  by_contra hnot0
  by_cases hpos1 : IsPosEvenAltOne w
  · rw [xi_of_isPosEvenAltOne hpos1] at h1; omega
  · rw [xi_eq_sign_of_not_posEvenAlt hw hnot0 hpos1, hl, hr] at h1; simp at h1

/-- If a nonempty binary string `w` satisfies $\xi(l(w)) = \xi(r(w)) = 0$ and $\xi(w) = -1$, then
$w \in \{CT\}^{\mathrm{even} > 0}$. -/
theorem isPosEvenAltOne_of_xi_leftPrefix_rightSuffix_eq_zero {w : List Bool} (hw : w ≠ [])
    (hl : xi (leftPrefix w) = 0) (hr : xi (rightSuffix w) = 0) (hm1 : xi w = -1) :
    IsPosEvenAltOne w := by
  by_contra hpos1
  by_cases hpos0 : IsPosEvenAltZero w
  · rw [xi_of_isPosEvenAltZero hpos0] at hm1; omega
  · rw [xi_eq_sign_of_not_posEvenAlt hw hpos0 hpos1, hl, hr] at hm1; simp at hm1

/-- If a nonempty binary string `w` satisfies $\xi(l(w)) = \xi(r(w)) = 0$ and $\xi(w) = 0$, then
`w` is constant ($w \in \{\mathbf{0}\}^* \cup \{\mathbf{1}\}^*$). -/
theorem isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero {w : List Bool} (hw : w ≠ [])
    (hl : xi (leftPrefix w) = 0) (hr : xi (rightSuffix w) = 0) (h0 : xi w = 0) :
    IsConstWord w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hlen
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
    · exact (hw rfl).elim
    · exact isConstWord_singleton a
    · cases a <;> cases b
      · exact isConstWord_allZero 2
      · exfalso; rw [xi_eq_eval] at h0; revert h0; decide
      · exfalso; rw [xi_eq_eval] at h0; revert h0; decide
      · exact isConstWord_allOne 2
    · set v : List Bool := a :: b :: c :: u
      have hv_len : 3 ≤ v.length := by simp [v]
      have hne_l : leftPrefix v ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have hne_r : rightSuffix v ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      obtain ⟨_, _, hl_eq⟩ := (xi_eq_zero_iff hne_l).1 hl
      obtain ⟨_, _, hr_eq⟩ := (xi_eq_zero_iff hne_r).1 hr
      rw [rightSuffix_leftPrefix] at hl_eq; rw [← middleInfix_def] at hr_eq
      have hm_not0 := not_posEvenAltZero_middle_of_xi_zero (by omega) hl hr h0
      have hm_not1 : ¬ IsPosEvenAltOne (middleInfix v) := fun hm1 ↦
        not_posEvenAltZero_middle_of_xi_zero (v := wordComp v) (by simp; omega)
          (by simp [hl]) (by simp [hr]) (by simp [h0])
          (by rwa [middleInfix_wordComp, isPosEvenAltZero_wordComp_iff])
      have hm_zero : xi (middleInfix v) = 0 := by
        by_cases hv3 : v.length = 3
        · have hmlen : (middleInfix v).length = 1 := by simp [hv3]
          rcases hms : middleInfix v with _ | ⟨d, _ | _⟩ <;> simp_all
        · have hl_dec := (eq_leftPrefix_append_getLast hne_l).symm
          have hr_dec := (cons_head_rightSuffix hne_r).symm
          have hll_not : ¬ IsPosEvenAltZero (leftPrefix (leftPrefix v)) ∧
              ¬ IsPosEvenAltOne (leftPrefix (leftPrefix v)) :=
            ⟨fun h ↦ (by have := posEvenAlt_rightSuffix_concat_of_xi_zero (hl_dec ▸ hl) (.inl h)
                         rw [← hl_dec, rightSuffix_leftPrefix] at this
                         exact this.elim hm_not0 hm_not1),
             fun h ↦ (by have := posEvenAlt_rightSuffix_concat_of_xi_zero (hl_dec ▸ hl) (.inr h)
                         rw [← hl_dec, rightSuffix_leftPrefix] at this
                         exact this.elim hm_not0 hm_not1)⟩
          have hrr_not : ¬ IsPosEvenAltZero (rightSuffix (rightSuffix v)) ∧
              ¬ IsPosEvenAltOne (rightSuffix (rightSuffix v)) :=
            ⟨fun h ↦ (by have := posEvenAlt_leftPrefix_cons_of_xi_zero (hr_dec ▸ hr) (.inl h)
                         rw [← hr_dec, ← middleInfix_def] at this
                         exact this.elim hm_not0 hm_not1),
             fun h ↦ (by have := posEvenAlt_leftPrefix_cons_of_xi_zero (hr_dec ▸ hr) (.inr h)
                         rw [← hr_dec, ← middleInfix_def] at this
                         exact this.elim hm_not0 hm_not1)⟩
          have hx_ll := xi_eq_sign_of_not_posEvenAlt
            (List.ne_nil_of_length_pos (by rw [length_leftPrefix_leftPrefix]; omega))
            hll_not.1 hll_not.2
          have hx_m := xi_eq_sign_of_not_posEvenAlt
            (List.ne_nil_of_length_pos (by rw [length_middleInfix]; omega)) hm_not0 hm_not1
          have hx_rr := xi_eq_sign_of_not_posEvenAlt
            (List.ne_nil_of_length_pos (by rw [length_rightSuffix_rightSuffix]; omega))
            hrr_not.1 hrr_not.2
          rw [rightSuffix_leftPrefix_leftPrefix] at hx_ll
          rw [leftPrefix_rightSuffix_rightSuffix] at hx_rr
          have hs1 : xi (leftPrefix (leftPrefix v)) = Int.sign
              (xi (leftPrefix (leftPrefix (leftPrefix v))) - -xi (leftPrefix (middleInfix v))) := by
            rw [hx_ll]; congr 1; ring
          have hs2 : -xi (middleInfix v) =
              Int.sign (-xi (leftPrefix (middleInfix v)) - xi (rightSuffix (middleInfix v))) := by
            rw [hx_m, ← Int.sign_neg]; congr 1; ring
          have hs3 : xi (rightSuffix (rightSuffix v)) =
              Int.sign (xi (rightSuffix (middleInfix v)) -
                -xi (rightSuffix (rightSuffix (rightSuffix v)))) := by
            rw [hx_rr]; congr 1; ring
          have hzero := sign_chain_eq_zero
            ⟨neg_one_le_xi _, xi_le_one _⟩
            ⟨by have := xi_le_one (leftPrefix (middleInfix v)); omega,
             by have := neg_one_le_xi (leftPrefix (middleInfix v)); omega⟩
            ⟨neg_one_le_xi _, xi_le_one _⟩
            ⟨by have := xi_le_one (rightSuffix (rightSuffix (rightSuffix v))); omega,
             by have := neg_one_le_xi (rightSuffix (rightSuffix (rightSuffix v))); omega⟩
            (hs1.symm.trans (hl_eq.trans hs2)) (hs2.symm.trans ((by omega : -xi (middleInfix v) =
              xi (rightSuffix (rightSuffix v))).trans hs3))
          have := hs1.trans hzero; omega
      have hl_c := ih (leftPrefix v).length (by rw [length_leftPrefix]; omega) hne_l
        (by omega) (by rwa [rightSuffix_leftPrefix]) hl rfl
      have hr_c := ih (rightSuffix v).length (by rw [length_rightSuffix]; omega) hne_r
        (by rwa [← middleInfix_def]) (by omega) hr rfl
      exact isConstWord_iff.2 (eq_allZero_or_allOne_of_const_lr hv_len hl_c hr_c)

private theorem xi_middleInfix_eq_zero_of_posEvenAltZero_left {w : List Bool}
    (hw3 : 3 ≤ w.length) (h0 : IsPosEvenAltZero (leftPrefix w)) : xi (middleInfix w) = 0 := by
  obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
  rw [length_leftPrefix] at hev heq
  have hodd : Odd (w.length - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  rw [← rightSuffix_leftPrefix, heq, rightSuffix_altZero, Nat.sub_sub]
  exact xi_altOne_of_odd hodd

/-- For every binary string `w` of length at least `2`, $\xi(w) = 0$ implies $\xi(m(w)) = 0$. -/
theorem xi_middleInfix_eq_zero {w : List Bool} (hw : 2 ≤ w.length) (hxi : xi w = 0) :
    xi (middleInfix w) = 0 := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨_, _, hlr⟩ := (xi_eq_zero_iff hne).1 hxi
  by_cases hl0 : xi (leftPrefix w) = 0
  · exact xi_eq_zero_of_isConstWord
      (isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero hne hl0 (by omega) hxi).middleInfix
  · have hlen3 : 3 ≤ w.length := by
      by_contra hlt
      have hllen : (leftPrefix w).length = 1 := by simp [show w.length = 2 by omega]
      rcases hls : leftPrefix w with _ | ⟨d, _ | _⟩ <;> simp_all
    by_cases hl_z : IsPosEvenAltZero (leftPrefix w)
    · exact xi_middleInfix_eq_zero_of_posEvenAltZero_left hlen3 hl_z
    by_cases hl_o : IsPosEvenAltOne (leftPrefix w)
    · have h := xi_middleInfix_eq_zero_of_posEvenAltZero_left (w := wordComp w) (by simp; omega)
        (by rwa [leftPrefix_wordComp, isPosEvenAltZero_wordComp_iff])
      simpa using h
    by_cases hr_z : IsPosEvenAltZero (rightSuffix w)
    · have h := xi_middleInfix_eq_zero_of_posEvenAltZero_left (w := wordComp (wordRev w))
        (by simp; omega) (by simpa using hr_z)
      simpa using h
    by_cases hr_o : IsPosEvenAltOne (rightSuffix w)
    · have h := xi_middleInfix_eq_zero_of_posEvenAltZero_left (w := wordRev w)
        (by simp; omega) (by simpa using hr_o)
      simpa using h
    have hxl := xi_eq_sign_of_not_posEvenAlt (List.ne_nil_of_length_pos (by simp; omega)) hl_z hl_o
    have hxr := xi_eq_sign_of_not_posEvenAlt (List.ne_nil_of_length_pos (by simp; omega)) hr_z hr_o
    rw [rightSuffix_leftPrefix] at hxl; rw [← middleInfix_def] at hxr
    have hs1 : xi (leftPrefix w) =
        Int.sign (xi (middleInfix w) - -xi (leftPrefix (leftPrefix w))) := by
      rw [hxl]; congr 1; ring
    have hs2 : -xi (rightSuffix w) =
        Int.sign (-xi (rightSuffix (rightSuffix w)) - xi (middleInfix w)) := by
      rw [hxr, ← Int.sign_neg]; congr 1; ring
    exact middle_eq_zero_of_sign_chain_ne_zero
      ⟨by have := xi_le_one (leftPrefix (leftPrefix w)); omega,
       by have := neg_one_le_xi (leftPrefix (leftPrefix w)); omega⟩
      ⟨neg_one_le_xi _, xi_le_one _⟩
      ⟨by have := xi_le_one (rightSuffix (rightSuffix w)); omega,
       by have := neg_one_le_xi (rightSuffix (rightSuffix w)); omega⟩
      (hs1.symm.trans (hlr.trans hs2)) (hs1 ▸ hl0)

private theorem xi_cons_allZero_nonpos (a : Bool) {k : ℕ} (hk : 1 ≤ k) :
    xi (a :: allZero k) ≤ 0 := by
  cases a
  · rw [← allZero_succ, xi_allZero]
  · change xi (allOne 1 ++ allZero k) ≤ 0; rw [xi_allOne_append_allZero hk le_rfl]; omega

private theorem xi_allZero_concat_nonneg (b : Bool) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ xi (allZero k ++ [b]) := by
  cases b
  · rw [allZero_concat, xi_allZero]
  · change 0 ≤ xi (allZero k ++ allOne 1); rw [xi_allZero_append_allOne hk le_rfl]; omega

private theorem xi_cons_allOne_nonneg (a : Bool) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ xi (a :: allOne k) := by
  cases a
  · change 0 ≤ xi (allZero 1 ++ allOne k); rw [xi_allZero_append_allOne le_rfl hk]; omega
  · rw [← allOne_succ, xi_allOne]

private theorem xi_allOne_concat_nonpos (b : Bool) {k : ℕ} (hk : 1 ≤ k) :
    xi (allOne k ++ [b]) ≤ 0 := by
  cases b
  · change xi (allOne k ++ allZero 1) ≤ 0; rw [xi_allOne_append_allZero le_rfl hk]; omega
  · rw [allOne_concat, xi_allOne]

private theorem sign_add_one_nonneg {x : ℤ} (hx : -1 ≤ x) : 0 ≤ Int.sign (x + 1) := by
  rcases lt_trichotomy (x + 1) 0 with hlt | heq | hgt
  · omega
  · rw [heq, Int.sign_zero]
  · rw [Int.sign_eq_one_of_pos hgt]; omega

private theorem sign_sub_one_nonpos {x : ℤ} (hx : x ≤ 1) : Int.sign (x + -1) ≤ 0 := by
  rcases lt_trichotomy (x + -1) 0 with hlt | heq | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]; omega
  · rw [heq, Int.sign_zero]
  · omega

private theorem xi_middleInfix_ne_zero_of_posEvenAltZero_ll {w : List Bool}
    (hw : 2 ≤ w.length) (hm3 : 3 ≤ (middleInfix w).length)
    (h0 : IsPosEvenAltZero (leftPrefix (leftPrefix w))) : xi (middleInfix w) ≠ 0 := by
  obtain ⟨a, _, _, hl_eq, _⟩ := exists_cons_concat_of_two_le hw
  set m := middleInfix w
  have hm_ne : m ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hll_decomp : leftPrefix (leftPrefix w) = a :: leftPrefix m := by
    rw [hl_eq, leftPrefix_cons_of_ne_nil a hm_ne]
  obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
  have hlen_ll : (leftPrefix (leftPrefix w)).length = m.length := by
    rw [hll_decomp, List.length_cons, length_leftPrefix]; omega
  rw [hlen_ll] at hev heq
  have hodd : Odd (m.length - 1) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
  have hlm : leftPrefix m = altOne (m.length - 1) := by
    have := congrArg rightSuffix (hll_decomp.symm.trans heq)
    rwa [rightSuffix_cons, rightSuffix_altZero] at this
  have hm_form := (eq_leftPrefix_append_getLast hm_ne).symm
  rw [hlm] at hm_form
  intro hm0
  cases hm_last : m.getLast hm_ne
  · rw [hm_last] at hm_form; rw [hm_form, xi_altOne_concat_false (by omega)] at hm0; omega
  · rw [hm_last] at hm_form
    rw [hm_form, xi_altOne_concat_true (by omega),
      ite_eq_right_iff.2 fun h ↦ (Nat.not_even_iff_odd.2 hodd h).elim] at hm0; omega

/-- If `w` has length at least `2` and $\xi(l^2(w)) = \xi(r^2(w)) \ne 0$, then
$\xi(m(w)) \ne 0$. -/
theorem xi_middleInfix_ne_zero {w : List Bool} (hw : 2 ≤ w.length)
    (hlr : xi (leftPrefix (leftPrefix w)) = xi (rightSuffix (rightSuffix w)))
    (hne : xi (leftPrefix (leftPrefix w)) ≠ 0) :
    xi (middleInfix w) ≠ 0 := by
  obtain ⟨a, b, _, hl_eq, hr_eq⟩ := exists_cons_concat_of_two_le hw
  intro hm0
  set m := middleInfix w
  have hm_len2 : 2 ≤ m.length := by
    by_contra hlt
    rcases hms : m with _ | ⟨c, _ | _⟩
    · have : leftPrefix (leftPrefix w) = [] := by simp [hl_eq, m, hms]
      rw [this, xi_nil] at hne; exact hne rfl
    · have : leftPrefix (leftPrefix w) = [a] := by simp [hl_eq, m, hms]
      rw [this, xi_singleton] at hne; exact hne rfl
    · simp [hms] at hlt
  have hm_ne : m ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hll_decomp : leftPrefix (leftPrefix w) = a :: leftPrefix m := by
    rw [hl_eq, leftPrefix_cons_of_ne_nil a hm_ne]
  have hrr_decomp : rightSuffix (rightSuffix w) = rightSuffix m ++ [b] := by
    rw [hr_eq, rightSuffix_append_of_ne_nil hm_ne]
  by_cases hm2 : m.length = 2
  · rcases hms : m with _ | ⟨c, _ | ⟨d, _ | _⟩⟩
    · simp [hms] at hm2
    · simp [hms] at hm2
    · cases c <;> cases d
      · have h1 : xi (leftPrefix (leftPrefix w)) ≤ 0 := by
          rw [hll_decomp, hms]; exact xi_cons_allZero_nonpos a le_rfl
        have h2 : 0 ≤ xi (rightSuffix (rightSuffix w)) := by
          rw [hrr_decomp, hms]; exact xi_allZero_concat_nonneg b le_rfl
        omega
      · rw [hms, xi_eq_eval] at hm0; revert hm0; decide
      · rw [hms, xi_eq_eval] at hm0; revert hm0; decide
      · have h1 : 0 ≤ xi (leftPrefix (leftPrefix w)) := by
          rw [hll_decomp, hms]; exact xi_cons_allOne_nonneg a le_rfl
        have h2 : xi (rightSuffix (rightSuffix w)) ≤ 0 := by
          rw [hrr_decomp, hms]; exact xi_allOne_concat_nonpos b le_rfl
        omega
    · simp [hms] at hm2
  · have hm3 : 3 ≤ (middleInfix w).length := by change 3 ≤ m.length; omega
    have hm0' : xi (middleInfix w) = 0 := hm0
    by_cases hll0 : IsPosEvenAltZero (leftPrefix (leftPrefix w))
    · exact xi_middleInfix_ne_zero_of_posEvenAltZero_ll hw hm3 hll0 hm0'
    by_cases hll1 : IsPosEvenAltOne (leftPrefix (leftPrefix w))
    · exact xi_middleInfix_ne_zero_of_posEvenAltZero_ll (w := wordComp w) (by simp; omega)
        (by simpa using hm3) (by simpa using hll1) (by simp [hm0'])
    by_cases hrr0 : IsPosEvenAltZero (rightSuffix (rightSuffix w))
    · exact xi_middleInfix_ne_zero_of_posEvenAltZero_ll (w := wordComp (wordRev w))
        (by simp; omega) (by simpa using hm3) (by simpa using hrr0) (by simp [hm0'])
    by_cases hrr1 : IsPosEvenAltOne (rightSuffix (rightSuffix w))
    · exact xi_middleInfix_ne_zero_of_posEvenAltZero_ll (w := wordRev w) (by simp; omega)
        (by simpa using hm3) (by simpa using hrr1) (by simp [hm0'])
    have hx_ll := xi_eq_sign_of_not_posEvenAlt
      (List.ne_nil_of_length_pos (by rw [hll_decomp]; simp)) hll0 hll1
    have hx_rr := xi_eq_sign_of_not_posEvenAlt
      (List.ne_nil_of_length_pos (by rw [hrr_decomp]; simp)) hrr0 hrr1
    rw [rightSuffix_leftPrefix_leftPrefix] at hx_ll
    rw [leftPrefix_rightSuffix_rightSuffix] at hx_rr
    obtain ⟨_, _, hm_sum⟩ := (xi_eq_zero_iff hm_ne).1 hm0
    have hlm0 : xi (leftPrefix m) = 0 := by
      rcases xi_mem_three_values (leftPrefix m) with hlm | hlm | hlm
      · have hrm : xi (rightSuffix m) = 1 := by omega
        have h1 : xi (leftPrefix (leftPrefix w)) ≤ 0 := by
          rw [hx_ll, hlm]; exact sign_sub_one_nonpos (xi_le_one _)
        have h2 : 0 ≤ xi (rightSuffix (rightSuffix w)) := by
          rw [hx_rr, hrm, add_comm]; exact sign_add_one_nonneg (neg_one_le_xi _)
        omega
      · exact hlm
      · have hrm : xi (rightSuffix m) = -1 := by omega
        have h1 : 0 ≤ xi (leftPrefix (leftPrefix w)) := by
          rw [hx_ll, hlm]; exact sign_add_one_nonneg (neg_one_le_xi _)
        have h2 : xi (rightSuffix (rightSuffix w)) ≤ 0 := by
          rw [hx_rr, hrm, add_comm]; exact sign_sub_one_nonpos (xi_le_one _)
        omega
    have hm_const := isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero hm_ne hlm0 (by omega) hm0
    rcases isConstWord_iff.1 hm_const with hm_z | hm_o
    · have h1 : xi (leftPrefix (leftPrefix w)) ≤ 0 := by
        rw [hll_decomp, hm_z, leftPrefix_allZero]; exact xi_cons_allZero_nonpos a (by omega)
      have h2 : 0 ≤ xi (rightSuffix (rightSuffix w)) := by
        rw [hrr_decomp, hm_z, rightSuffix_allZero]; exact xi_allZero_concat_nonneg b (by omega)
      omega
    · have h1 : 0 ≤ xi (leftPrefix (leftPrefix w)) := by
        rw [hll_decomp, hm_o, leftPrefix_allOne]; exact xi_cons_allOne_nonneg a (by omega)
      have h2 : xi (rightSuffix (rightSuffix w)) ≤ 0 := by
        rw [hrr_decomp, hm_o, rightSuffix_allOne]; exact xi_allOne_concat_nonpos b (by omega)
      omega

private theorem isConstWord_leftPrefix_of_xi_middleInfix_eq_zero {n : ℕ} {w : List Bool}
    (hn : 3 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0)
    (hl : xi (leftPrefix w) = 0) :
    IsConstWord (leftPrefix w) := by
  have hne_l : leftPrefix w ≠ [] := List.ne_nil_of_length_pos (by simp [hw]; omega)
  obtain ⟨_, _, hll⟩ := (xi_eq_zero_iff hne_l).1 hl
  rw [rightSuffix_leftPrefix, hm, neg_zero] at hll
  exact isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero hne_l hll
    (by rwa [rightSuffix_leftPrefix]) hl

/-- Sharp characterization of $\xi(l(w)) = \xi(r(w)) = 0$ for strings of length $n \ge 3$ with
$\xi(m(w)) = 0$: equivalent to $w \in \{\mathbf{0}^n, \mathbf{1}^n\}$. -/
theorem xi_left_eq_zero_and_xi_right_eq_zero_iff {n : ℕ} {w : List Bool}
    (hn : 3 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0) :
    xi (leftPrefix w) = 0 ∧ xi (rightSuffix w) = 0 ↔ w = allZero n ∨ w = allOne n := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hcl := isConstWord_leftPrefix_of_xi_middleInfix_eq_zero hn hw hm hl
    have hcr : IsConstWord (rightSuffix w) := by
      have hc := isConstWord_leftPrefix_of_xi_middleInfix_eq_zero hn (w := wordRev w)
        (by simp [hw]) (by simp [hm]) (by simp [hr])
      rwa [leftPrefix_wordRev, isConstWord_wordRev_iff] at hc
    simpa only [hw] using eq_allZero_or_allOne_of_const_lr (by omega) hcl hcr
  · rcases h with rfl | rfl <;> simp

/-- Sharp characterization of $\xi(l(w)) = 0 \land \xi(r(w)) = 1$ for strings of length $n \ge 3$
with $\xi(m(w)) = 0$: equivalent to $w = \mathbf{0}^{n - 1} \mathbf{1}$. -/
theorem xi_left_eq_zero_and_xi_right_eq_one_iff {n : ℕ} {w : List Bool}
    (hn : 3 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0) :
    xi (leftPrefix w) = 0 ∧ xi (rightSuffix w) = 1 ↔ w = allZero (n - 1) ++ [true] := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hcl := isConstWord_leftPrefix_of_xi_middleInfix_eq_zero hn hw hm hl
    rw [isConstWord_iff, length_leftPrefix, hw] at hcl
    have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw_dec := (eq_leftPrefix_append_getLast hne).symm
    rcases hcl with hl0 | hl1
    · rw [hl0] at hw_dec
      cases hb : w.getLast hne
      · rw [hb, allZero_concat, show n - 1 + 1 = n by omega] at hw_dec
        rw [hw_dec, rightSuffix_allZero, xi_allZero] at hr; omega
      · rw [hb] at hw_dec; exact hw_dec
    · rw [hl1] at hw_dec
      cases hb : w.getLast hne
      · rw [hb] at hw_dec
        have hrs : rightSuffix w = allOne (n - 2) ++ allZero 1 := by
          rw [hw_dec, rightSuffix_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)),
            rightSuffix_allOne, Nat.sub_sub]; rfl
        rw [hrs, xi_allOne_append_allZero le_rfl (by omega)] at hr; omega
      · rw [hb, allOne_concat, show n - 1 + 1 = n by omega] at hw_dec
        rw [hw_dec, rightSuffix_allOne, xi_allOne] at hr; omega
  · subst h
    refine ⟨by rw [leftPrefix_concat, xi_allZero], ?_⟩
    rw [rightSuffix_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)),
      rightSuffix_allZero, Nat.sub_sub]
    exact xi_allZero_append_allOne (by omega) le_rfl

/-- Sharp characterization of $\xi(l(w)) = 0 \land \xi(r(w)) = -1$ for strings of length $n \ge 3$
with $\xi(m(w)) = 0$: equivalent to $w = \mathbf{1}^{n - 1} \mathbf{0}$. -/
theorem xi_left_eq_zero_and_xi_right_eq_neg_one_iff {n : ℕ} {w : List Bool}
    (hn : 3 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0) :
    xi (leftPrefix w) = 0 ∧ xi (rightSuffix w) = -1 ↔ w = allOne (n - 1) ++ [false] := by
  have hc := xi_left_eq_zero_and_xi_right_eq_one_iff hn (w := wordComp w)
    (by simp [hw]) (by simp [hm])
  simp only [leftPrefix_wordComp, rightSuffix_wordComp, xi_wordComp, neg_eq_zero] at hc
  exact ⟨fun ⟨hl, hr⟩ ↦ by simpa using congrArg wordComp (hc.1 ⟨hl, by omega⟩),
    fun h ↦ by obtain ⟨hl, hr⟩ := hc.2 (by subst h; simp); exact ⟨hl, by omega⟩⟩

/-- Sharp characterization of $\xi(l(w)) = 1 \land \xi(r(w)) = 0$ for strings of length $n \ge 3$
with $\xi(m(w)) = 0$: equivalent to $w = \mathbf{0} \mathbf{1}^{n - 1}$. -/
theorem xi_left_eq_one_and_xi_right_eq_zero_iff {n : ℕ} {w : List Bool}
    (hn : 3 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0) :
    xi (leftPrefix w) = 1 ∧ xi (rightSuffix w) = 0 ↔ w = false :: allOne (n - 1) := by
  have hr_iff := xi_left_eq_zero_and_xi_right_eq_neg_one_iff hn (w := wordRev w)
    (by simp [hw]) (by simp [hm])
  simp only [leftPrefix_wordRev, rightSuffix_wordRev, xi_wordRev, neg_eq_zero] at hr_iff
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg wordRev (hr_iff.1 ⟨hr, by omega⟩)
    rwa [wordRev_wordRev, wordRev_concat, wordRev_allOne] at this
  · obtain ⟨hr, hl⟩ := hr_iff.2 (by subst h; simp); exact ⟨by omega, hr⟩

/-- Sharp characterization of $\xi(l(w)) = -1 \land \xi(r(w)) = 0$ for strings of length $n \ge 3$
with $\xi(m(w)) = 0$: equivalent to $w = \mathbf{1} \mathbf{0}^{n - 1}$. -/
theorem xi_left_eq_neg_one_and_xi_right_eq_zero_iff {n : ℕ} {w : List Bool}
    (hn : 3 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0) :
    xi (leftPrefix w) = -1 ∧ xi (rightSuffix w) = 0 ↔ w = true :: allZero (n - 1) := by
  have hc := xi_left_eq_one_and_xi_right_eq_zero_iff hn (w := wordComp w)
    (by simp [hw]) (by simp [hm])
  simp only [leftPrefix_wordComp, rightSuffix_wordComp, xi_wordComp, neg_eq_zero] at hc
  exact ⟨fun ⟨hl, hr⟩ ↦ by simpa using congrArg wordComp (hc.1 ⟨by omega, hr⟩),
    fun h ↦ by obtain ⟨hl, hr⟩ := hc.2 (by subst h; simp); exact ⟨by omega, hr⟩⟩

/-- Sharp characterization of $\xi(l(w)) = \xi(r(w)) = 1$ for strings of length $n \ge 4$ with
$\xi(m(w)) = 0$: equivalent to $w \in \{\mathbf{0} T^{n - 1}, T^{n - 1} \mathbf{1}\}$ and $n$ odd.
-/
theorem xi_left_eq_one_and_xi_right_eq_one_iff {n : ℕ} {w : List Bool}
    (hn : 4 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0) :
    xi (leftPrefix w) = 1 ∧ xi (rightSuffix w) = 1 ↔
      (w = false :: altZero (n - 1) ∨ w = altZero (n - 1) ++ [true]) ∧ Odd n := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hw_or, hodd⟩ ↦ ?_⟩
  · have hm_odd_alt : Odd (n - 2) ∧
        (middleInfix w = altZero (n - 2) ∨ middleInfix w = altOne (n - 2)) := by
      by_contra hnot
      have hxl2 : xi (leftPrefix (leftPrefix w)) = 1 := by
        by_cases hl0 : IsPosEvenAltZero (leftPrefix w)
        · exfalso; apply hnot
          obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 hl0
          rw [length_leftPrefix, hw] at hev heq
          have hodd2 : Odd (n - 2) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
          exact ⟨hodd2, .inr (by rw [← rightSuffix_leftPrefix, heq, rightSuffix_altZero,
            Nat.sub_sub])⟩
        · have hl1 : ¬ IsPosEvenAltOne (leftPrefix w) := fun h ↦ by
            rw [xi_of_isPosEvenAltOne h] at hl; omega
          have h := xi_eq_sign_of_not_posEvenAlt
            (List.ne_nil_of_length_pos (by simp [hw]; omega)) hl0 hl1
          rw [rightSuffix_leftPrefix, hm, add_zero, hl] at h
          have := Int.sign_eq_one_iff_pos.1 h.symm; have := xi_le_one (leftPrefix (leftPrefix w))
          omega
      have hxr2 : xi (rightSuffix (rightSuffix w)) = 1 := by
        by_cases hr0 : IsPosEvenAltZero (rightSuffix w)
        · exfalso; apply hnot
          obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 hr0
          rw [length_rightSuffix, hw] at hev heq
          have hodd2 : Odd (n - 2) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
          exact ⟨hodd2, .inl (by rw [middleInfix_def, heq, leftPrefix_altZero, Nat.sub_sub])⟩
        · have hr1 : ¬ IsPosEvenAltOne (rightSuffix w) := fun h ↦ by
            rw [xi_of_isPosEvenAltOne h] at hr; omega
          have h := xi_eq_sign_of_not_posEvenAlt
            (List.ne_nil_of_length_pos (by simp [hw]; omega)) hr0 hr1
          rw [← middleInfix_def, hm, zero_add, hr] at h
          have := Int.sign_eq_one_iff_pos.1 h.symm; have := xi_le_one (rightSuffix (rightSuffix w))
          omega
      exact xi_middleInfix_ne_zero (by omega) (hxl2.trans hxr2.symm) (by omega) hm
    obtain ⟨hodd2, hm_cases⟩ := hm_odd_alt
    have hodd_n : Odd n := by rcases hodd2 with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
    have hn5 : 5 ≤ n := by rcases hodd_n with ⟨q, hq⟩; omega
    obtain ⟨a, b, hw_dec, hl_dec, hr_dec⟩ := exists_cons_concat_of_two_le (w := w) (by omega)
    refine ⟨?_, hodd_n⟩
    rcases hm_cases with hm0 | hm1
    · left
      have ha : a = false := by
        cases a; · rfl
        · rw [hl_dec, hm0, xi_true_cons_altZero (by omega),
            ite_eq_right_iff.2 fun h ↦ (Nat.not_even_iff_odd.2 hodd2 h).elim] at hl; omega
      have hb : b = true := by
        cases b
        · rw [hr_dec, hm0, xi_altZero_concat_false (by omega),
            ite_eq_right_iff.2 fun h ↦ (Nat.not_even_iff_odd.2 hodd2 h).elim] at hr; omega
        · rfl
      have hev1 : Even (n - 1) := by rcases hodd2 with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
      rw [hw_dec, ha, hb, hm0, show altZero (n - 2) ++ [true] = altZero (n - 1) by
        rw [altZero_of_even_pos hev1 (by omega), Nat.sub_sub]]
    · right
      have ha : a = false := by
        cases a; · rfl
        · rw [hl_dec, hm1, xi_true_cons_altOne (by omega)] at hl; omega
      have hb : b = true := by
        cases b
        · rw [hr_dec, hm1, xi_altOne_concat_false (by omega)] at hr; omega
        · rfl
      rw [hw_dec, ha, hb, hm1, ← List.cons_append,
        show false :: altOne (n - 2) = altZero (n - 1) by
          rw [show n - 1 = (n - 2) + 1 by omega, altZero_succ_eq_cons]]
  · have hn5 : 5 ≤ n := by rcases hodd with ⟨q, hq⟩; omega
    have hev1 : Even (n - 1) := by rcases hodd with ⟨q, hq⟩; exact ⟨q, by omega⟩
    have hodd2 : Odd (n - 2) := by rcases hodd with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    rcases hw_or with rfl | rfl
    · exact ⟨by rw [leftPrefix_cons_of_ne_nil false (List.ne_nil_of_length_pos (by simp; omega)),
                  leftPrefix_altZero, Nat.sub_sub]; exact xi_false_cons_altZero (by omega),
             by rw [rightSuffix_cons]; exact xi_altZero_of_even_pos hev1 (by omega)⟩
    · exact ⟨by rw [leftPrefix_concat]; exact xi_altZero_of_even_pos hev1 (by omega),
             by rw [rightSuffix_append_of_ne_nil (List.ne_nil_of_length_pos (by simp; omega)),
                  rightSuffix_altZero, Nat.sub_sub, xi_altOne_concat_true (by omega),
                  ite_eq_right_iff.2 fun h ↦ (Nat.not_even_iff_odd.2 hodd2 h).elim]⟩

/-- Sharp characterization of $\xi(l(w)) = \xi(r(w)) = -1$ for strings of length $n \ge 4$ with
$\xi(m(w)) = 0$: equivalent to $w \in \{CT^{n - 1} \mathbf{0}, \mathbf{1} CT^{n - 1}\}$ and $n$
odd. -/
theorem xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff {n : ℕ} {w : List Bool}
    (hn : 4 ≤ n) (hw : w.length = n) (hm : xi (middleInfix w) = 0) :
    xi (leftPrefix w) = -1 ∧ xi (rightSuffix w) = -1 ↔
      (w = altOne (n - 1) ++ [false] ∨ w = true :: altOne (n - 1)) ∧ Odd n := by
  have hc := xi_left_eq_one_and_xi_right_eq_one_iff hn (w := wordComp w)
    (by simp [hw]) (by simp [hm])
  simp only [leftPrefix_wordComp, rightSuffix_wordComp, xi_wordComp] at hc
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hw_or, hodd⟩ ↦ ?_⟩
  · obtain ⟨hcw, hodd⟩ := hc.1 ⟨by omega, by omega⟩
    exact ⟨hcw.elim (fun h ↦ .inr (by simpa using congrArg wordComp h))
      (fun h ↦ .inl (by simpa using congrArg wordComp h)), hodd⟩
  · obtain ⟨hl, hr⟩ := hc.2 ⟨hw_or.elim (fun h ↦ .inr (by subst h; simp))
      (fun h ↦ .inl (by subst h; simp)), hodd⟩
    exact ⟨by omega, by omega⟩

/-- Length-$2$ boundary counterexamples showing that $w = \mathbf{01}$ and $w = \mathbf{10}$ satisfy
$w \in \{0, 1\}^2$ and $\xi(m(w)) = 0$, yet $\xi(l(w)) = \xi(r(w)) = 0$ holds without
$w \in \{\mathbf{0}^2, \mathbf{1}^2\}$, and $w = \mathbf{0}^1 \mathbf{1} = \mathbf{0} \mathbf{1}^1$
and $w = \mathbf{1}^1 \mathbf{0} = \mathbf{1} \mathbf{0}^1$ hold while $\xi(l(w)) = \xi(r(w)) = 0$
violates the nonzero prefix/suffix conditions. -/
theorem xi_middleInfix_zero_length_two_counterexample :
    [false, true].length = 2 ∧ xi (middleInfix [false, true]) = 0 ∧
      xi (leftPrefix [false, true]) = 0 ∧ xi (rightSuffix [false, true]) = 0 ∧
      ¬ ([false, true] = allZero 2 ∨ [false, true] = allOne 2) ∧
      [false, true] = allZero 1 ++ [true] ∧ [false, true] = false :: allOne 1 ∧
      [true, false].length = 2 ∧ xi (middleInfix [true, false]) = 0 ∧
      xi (leftPrefix [true, false]) = 0 ∧ xi (rightSuffix [true, false]) = 0 ∧
      ¬ ([true, false] = allZero 2 ∨ [true, false] = allOne 2) ∧
      [true, false] = allOne 1 ++ [false] ∧ [true, false] = true :: allZero 1 := by
  simp only [xi_eq_eval]; decide

/-- Length-$3$ boundary counterexamples showing that $\mathbf{001} = \mathbf{0} T^2$,
$\mathbf{011} = T^2 \mathbf{1}$, $\mathbf{100} = CT^2 \mathbf{0}$, and
$\mathbf{110} = \mathbf{1} CT^2$ have odd length $3$ and $\xi(m(w)) = 0$, yet fail
$\xi(l(w)) = \xi(r(w)) = 1$ and $\xi(l(w)) = \xi(r(w)) = -1$ respectively. -/
theorem xi_middleInfix_zero_length_three_counterexample :
    Odd 3 ∧ [false, false, true].length = 3 ∧ xi (middleInfix [false, false, true]) = 0 ∧
      [false, false, true] = false :: altZero 2 ∧
      ¬ (xi (leftPrefix [false, false, true]) = 1 ∧ xi (rightSuffix [false, false, true]) = 1) ∧
      [false, true, true].length = 3 ∧ xi (middleInfix [false, true, true]) = 0 ∧
      [false, true, true] = altZero 2 ++ [true] ∧
      ¬ (xi (leftPrefix [false, true, true]) = 1 ∧ xi (rightSuffix [false, true, true]) = 1) ∧
      [true, false, false].length = 3 ∧ xi (middleInfix [true, false, false]) = 0 ∧
      [true, false, false] = altOne 2 ++ [false] ∧
      ¬ (xi (leftPrefix [true, false, false]) = -1 ∧ xi (rightSuffix [true, false, false]) = -1) ∧
      [true, true, false].length = 3 ∧ xi (middleInfix [true, true, false]) = 0 ∧
      [true, true, false] = true :: altOne 2 ∧
      ¬ (xi (leftPrefix [true, true, false]) = -1 ∧ xi (rightSuffix [true, true, false]) = -1) := by
  simp only [xi_eq_eval]; decide

/-- If a binary string `w` of length at least `4` satisfies $\xi(l(w)) \ne -1$,
$\xi(m(w)) = -1$, and $\xi(r(w)) \ne -1$, then $w \in \{T\}^{\mathrm{even} > 0}$. -/
theorem isPosEvenAltZero_of_xi_middleInfix_eq_neg_one {w : List Bool}
    (hw : 4 ≤ w.length) (hl : xi (leftPrefix w) ≠ -1)
    (hm : xi (middleInfix w) = -1) (hr : xi (rightSuffix w) ≠ -1) :
    IsPosEvenAltZero w := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne_l : leftPrefix w ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hne_r : rightSuffix w ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hl0 : xi (leftPrefix w) = 0 := by
    by_contra hlnz
    have heq := xi_eq_xi_rightSuffix hne_l hlnz (by rw [rightSuffix_leftPrefix, hm]; omega)
    rw [rightSuffix_leftPrefix, hm] at heq; exact hl heq
  have hr0 : xi (rightSuffix w) = 0 := by
    by_contra hrnz
    have heq := xi_eq_xi_leftPrefix hne_r hrnz (by rw [← middleInfix_def, hm]; omega)
    rw [← middleInfix_def, hm] at heq; exact hr heq
  rcases xi_mem_three_values w with hxi | hxi | hxi
  · exfalso
    obtain ⟨_, hev, heq⟩ := isPosEvenAltOne_iff.1
      (isPosEvenAltOne_of_xi_leftPrefix_rightSuffix_eq_zero hne hl0 hr0 hxi)
    have hev2 : Even (w.length - 2) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    have hm_eq : middleInfix w = altZero (w.length - 2) := by
      conv_lhs => rw [heq]
      rw [middleInfix_altOne]
    rw [hm_eq, xi_altZero_of_even_pos hev2 (by omega)] at hm; omega
  · have := xi_middleInfix_eq_zero (by omega) hxi; omega
  · exact isPosEvenAltZero_of_xi_leftPrefix_rightSuffix_eq_zero hne hl0 hr0 hxi

end Papers.arxiv_2411_00562

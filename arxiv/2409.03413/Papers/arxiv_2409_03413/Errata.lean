module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, "New bound on small range sum
   polynomials of degree (p-1)/2", arXiv:2409.03413, https://arxiv.org/abs/2409.03413.
   Original paper copyright (c) 2024 Ádám Markó, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2409_03413.CharacterBounds
public import Papers.arxiv_2409_03413.DegreeBound

/-!
# Concrete Counterexamples for Source Statement Discrepancies

Self-contained, machine-checked counterexamples on genuine `ZMod p`, `Polynomial (ZMod p)`, and
`Finset (ZMod p)` carriers in the paper's `23 < p` prime regime (`p = 29` and `p = 31`) documenting
the five compiled statement and proof-step discrepancies in Ádám Markó, *New bound on small range
sum polynomials of degree $\frac{p-1}{2}$* (`arXiv:2409.03413v1`,
`main.tex`).

## Main declarations

- `ZMod.erratum_thm1_const_counterexample`, `ZMod.erratum_thm1_const_counterexample_forall`:
  constant polynomial `1 : Polynomial (ZMod p)` has `polyRangeSum 1 = p` and
  `natDegree 1 = 0 < (p - 1) / 2` for every prime `p > 23` (witnessed concretely at `p = 29`).
- `ZMod.erratum_lemma22_identical_sums_counterexample`: on `p = 29`, `f = X ^ 14 + 1` has
  `f.natDegree = (29 - 1) / 2`, `polyRangeSum f = 29`, and `f.leadingCoeff = 1`, whereas
  subtracting identical shifted Legendre sums yields `0`, matching neither `f.leadingCoeff.val = 1`
  nor `f.leadingCoeff.val - 29 = -28`.
- `ZMod.erratum_table1_mod_four_eq_three_counterexample`: on `p = 31` (`31 ≡ 3 (mod 4)`),
  `|A_{1, -1}| = 7 ≠ 8 = (31 + 1) / 4` and `|A_{-1, 1}| = 8 ≠ 7 = (31 - 3) / 4` when
  `(α₁ - α₂ | 31) = 1` (`α₁ = 1, α₂ = 0`), with the reverse values `8` and `7` when
  `(α₁ - α₂ | 31) = -1` (`α₁ = 0, α₂ = 1`).
- `ZMod.erratum_propLC_non_strict_threshold_counterexample`,
  `ZMod.erratum_propLC_abs_two_point_counterexample`: two-point threshold witnesses on `ZMod 29`
  (`|A| = 14`, two distinct `γ` attaining `4 * ∑ (α - γ | 29) = -28 ≤ -(29 - 1)`) and on `ZMod 31`
  (`|A| = 15`, two distinct `γ` attaining `4 * |∑ (α - γ | 31)| = 32 > 31 - 1` with opposite
  signs).
- `ZMod.erratum_unicity_half_sub_one_sign_counterexample`,
  `ZMod.erratum_unicity_shift_sign_counterexample`: sign-typo witnesses on `ZMod 29` showing that
  `((p - 1) / 2) * (X ^ ((p - 1) / 2) + 1)` has `polyRangeSum = 406 ≠ 29` (whereas
  `((p - 1) / 2) * (X ^ ((p - 1) / 2) - 1)` has `polyRangeSum = 29`), and that the monic
  polynomial `(X - 1) ^ 14 + 1` whose roots satisfy `(α - 1 | 29) = -1` differs from
  `(X + 1) ^ 14 + 1`.

## Source correspondence

- `main.tex` (Section 1, lines 149–151):
  `ZMod.erratum_thm1_const_counterexample`, `ZMod.erratum_thm1_const_counterexample_forall`.
- `main.tex` (Section 2, Lemma 2.2, lines 172–177):
  `ZMod.erratum_lemma22_identical_sums_counterexample`.
- `main.tex` (Section 3, Table 1 `\label{tqr}`, lines 215–252):
  `ZMod.erratum_table1_mod_four_eq_three_counterexample`.
- `main.tex` (Subsection 3.1, `\label{prop:LC}` proof, lines 352
  and 483–486): `ZMod.erratum_propLC_non_strict_threshold_counterexample`,
  `ZMod.erratum_propLC_abs_two_point_counterexample`.
- `main.tex` (Subsection 3.2, lines 513 and 524):
  `ZMod.erratum_unicity_half_sub_one_sign_counterexample`,
  `ZMod.erratum_unicity_shift_sign_counterexample`.

## Formalization Notes

1. **`main.tex:149–151`**: the theorem statement omits the non-constancy
   assumption mentioned in the surrounding prose (`main.tex:143`); the constant polynomial `1`
   satisfies `polyRangeSum 1 = p` with degree `0 < (p - 1) / 2` (repaired in
   `ZMod.half_sub_one_le_natDegree_of_gt_23`).
2. **`main.tex:172–177` (Lemma 2.2)**: the displayed formula writes `\sum_{i=1}^{\dd/2}
   (\alpha_i - \gamma | p)` on both sides instead of summing over the `(p - 1) / 2` roots on the
   left and the excess multiset `B` on the right as in `main.tex:348` (repaired in
   `ZMod.sum_roots_legendreSym_sub_eq_add_or_sub`).
3. **`main.tex:215–252` (Table 1)**: in the `p ≡ 3 (mod 4)` column of both
   subtables, the entries for `|A_{1, -1}|` and `|A_{-1, 1}|` are transposed (repaired in
   `ZMod.four_mul_card_quadResTranslatePairs_mod_four_eq_three`).
4. **`main.tex:352` and `main.tex:483–486` (`\label{prop:LC}` proof)**: uniqueness of `γ` fails
   for the non-strict bound `∑_{\alpha \in A} (\alpha - \gamma | p) ≤ -(p - 1) / 4` (requiring
   strict `< -(p - 1) / 4`, proved in `ZMod.eq_of_four_mul_sum_legendreSym_lt_neg`) and for the
   two-sided absolute-value bound `|∑_{\alpha \in A} (\alpha - \gamma | p)| > (p - 1) / 4` when
   `p ≡ 3 (mod 4)` (requiring the one-sided positive bound `> (p - 1) / 4`, proved in
   `ZMod.eq_of_four_mul_sum_legendreSym_gt`).
5. **`main.tex:513` and `main.tex:524` (Subsection 3.2)**: the product over
   `(\alpha - \gamma | p) = -1` equals `(X - C γ) ^ ((p - 1) / 2) + 1` rather than
   `(X + C γ) ^ ((p - 1) / 2) + 1`, and for leading coefficient `(p - 1) / 2` the polynomial of
   range sum `p` is `((p - 1) / 2) * (X ^ ((p - 1) / 2) - 1)` (equivalently
   `((p + 1) / 2) * (1 - X ^ ((p - 1) / 2))`) rather than `((p - 1) / 2) * (X ^ ((p - 1) / 2) + 1)`.
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_2409_03413

section FiniteChecks

private lemma prime_29 : Nat.Prime 29 := by
  decide

private lemma prime_31 : Nat.Prime 31 := by
  decide

private lemma sum_val_pow_14_add_one_29 :
    ∑ x : ZMod 29, (x ^ 14 + 1).val = 29 := by
  decide

private lemma table1_zmod31_pos_check :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    legendreSym 31 ((1 - 0 : ZMod 31).val : ℤ) = 1 ∧
      (quadResTranslatePairs 31 1 0 1 (-1)).card = 7 ∧
      (quadResTranslatePairs 31 1 0 (-1) 1).card = 8 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  decide

private lemma table1_zmod31_neg_check :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    legendreSym 31 ((0 - 1 : ZMod 31).val : ℤ) = -1 ∧
      (quadResTranslatePairs 31 0 1 1 (-1)).card = 8 ∧
      (quadResTranslatePairs 31 0 1 (-1) 1).card = 7 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  decide

private lemma propLC_non_strict_zmod29_check :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    ({0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 17, 19, 21} : Finset (ZMod 29)).card = 14 ∧
      (0 : ZMod 29) ≠ 2 ∧
      4 * ∑ α ∈ ({0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 17, 19, 21} : Finset (ZMod 29)),
          legendreSym 29 ((α - 0 : ZMod 29).val : ℤ) = -28 ∧
      4 * ∑ α ∈ ({0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 17, 19, 21} : Finset (ZMod 29)),
          legendreSym 29 ((α - 2 : ZMod 29).val : ℤ) = -28 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  decide

private lemma propLC_abs_zmod31_check :
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 25} : Finset (ZMod 31)).card = 15 ∧
      (0 : ZMod 31) ≠ 10 ∧
      4 * |∑ α ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 25} : Finset (ZMod 31)),
          legendreSym 31 ((α - 0 : ZMod 31).val : ℤ)| = 32 ∧
      4 * |∑ α ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 25} : Finset (ZMod 31)),
          legendreSym 31 ((α - 10 : ZMod 31).val : ℤ)| = 32 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  decide

private lemma sum_val_half_mul_pow_14_add_one_29 :
    ∑ x : ZMod 29, ((((29 - 1) / 2 : ℕ) : ZMod 29) * (x ^ ((29 - 1) / 2) + 1)).val = 406 := by
  decide

private lemma sum_val_half_mul_pow_14_sub_one_29 :
    ∑ x : ZMod 29, ((((29 - 1) / 2 : ℕ) : ZMod 29) * (x ^ ((29 - 1) / 2) - 1)).val = 29 := by
  decide

private lemma sum_val_sub_one_pow_14_add_one_29 :
    ∑ x : ZMod 29, ((x - 1) ^ 14 + 1).val = 29 := by
  decide

private lemma roots_sub_one_pow_14_add_one_legendre_29 :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∀ α : ZMod 29, (α - 1) ^ 14 + 1 = 0 →
      legendreSym 29 ((α - 1 : ZMod 29).val : ℤ) = -1 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  decide

private lemma shift_eval_at_one_29 :
    ((1 - 1 : ZMod 29) ^ 14 + 1) = 1 ∧ ((1 + 1 : ZMod 29) ^ 14 + 1) = 0 := by
  decide

end FiniteChecks

section Discrepancy1

/-- Concrete witness (`p = 29 > 23`, `f = 1`) showing that a polynomial over `ZMod p` with
`polyRangeSum f = p` need not have `natDegree` at least `(p - 1) / 2` unless constant polynomials
are excluded. -/
theorem erratum_thm1_const_counterexample :
    ∃ p : ℕ, ∃ (_ : Fact p.Prime), 23 < p ∧
      ∃ f : Polynomial (ZMod p), polyRangeSum f = p ∧ f.natDegree < (p - 1) / 2 := by
  have hp : Fact (Nat.Prime 29) := ⟨prime_29⟩
  refine ⟨29, hp, by decide, 1, polyRangeSum_one, ?_⟩
  rw [natDegree_one]
  decide

/-- For every prime `p` with `23 < p`, the constant polynomial `1 : Polynomial (ZMod p)` satisfies
`polyRangeSum 1 = p` and `natDegree 1 < (p - 1) / 2`. -/
theorem erratum_thm1_const_counterexample_forall {p : ℕ} [Fact p.Prime] (hp : 23 < p) :
    polyRangeSum (1 : Polynomial (ZMod p)) = p ∧
      (1 : Polynomial (ZMod p)).natDegree < (p - 1) / 2 := by
  refine ⟨polyRangeSum_one, ?_⟩
  rw [natDegree_one]
  omega

end Discrepancy1

section Discrepancy2

/-- On `ZMod 29` (`23 < 29`), the monic polynomial `f = X ^ 14 + 1` has degree `(29 - 1) / 2 = 14`,
`polyRangeSum f = 29`, `f.leadingCoeff = 1`, and `14` distinct roots, while subtracting identical
shifted Legendre sums over any subset `S : Finset (ZMod 29)` (such as the root set or any prefix of
size `(29 - 1) / 4`) yields `0`, which equals neither `(f.leadingCoeff.val : ℤ) = 1` nor
`(f.leadingCoeff.val : ℤ) - 29 = -28`. -/
theorem erratum_lemma22_identical_sums_counterexample :
    ∃ (_ : Fact (Nat.Prime 29)), 23 < 29 ∧
      ∃ f : Polynomial (ZMod 29),
        f = X ^ 14 + 1 ∧
        f.natDegree = (29 - 1) / 2 ∧
        polyRangeSum f = 29 ∧
        f.leadingCoeff = 1 ∧
        (Finset.univ.filter fun x : ZMod 29 ↦ f.eval x = 0).card = (29 - 1) / 2 ∧
        (f.leadingCoeff.val : ℤ) = 1 ∧
        (f.leadingCoeff.val : ℤ) - 29 = -28 ∧
        ∀ (S : Finset (ZMod 29)) (γ : ZMod 29),
          (∑ α ∈ S, legendreSym 29 ((α - γ : ZMod 29).val : ℤ)) -
              (∑ α ∈ S, legendreSym 29 ((α - γ : ZMod 29).val : ℤ)) = 0 ∧
            ¬ ∃ r : ℤ, (r = (f.leadingCoeff.val : ℤ) ∨ r = (f.leadingCoeff.val : ℤ) - 29) ∧
              ∑ α ∈ S, legendreSym 29 ((α - γ : ZMod 29).val : ℤ) =
                (∑ α ∈ S, legendreSym 29 ((α - γ : ZMod 29).val : ℤ)) + r := by
  have hp : Fact (Nat.Prime 29) := ⟨prime_29⟩
  let f : Polynomial (ZMod 29) := X ^ 14 + 1
  have hmonic : f.Monic := monic_X_pow_add_C 1 (by decide : 14 ≠ 0)
  have hdeg : f.natDegree = (29 - 1) / 2 := by
    simpa only [f, C_1] using natDegree_X_pow_add_C (n := 14) (r := (1 : ZMod 29))
  have hsum : polyRangeSum f = 29 := by
    rw [polyRangeSum_def]
    simp only [f, eval_add, eval_pow, eval_X, eval_one]
    exact sum_val_pow_14_add_one_29
  have hlc : f.leadingCoeff = 1 := hmonic.leadingCoeff
  have hroots : (Finset.univ.filter fun x : ZMod 29 ↦ f.eval x = 0).card = (29 - 1) / 2 :=
    (splits_of_natDegree_eq_half_sub_one hdeg hsum).2.2
  have hlc_val : (f.leadingCoeff.val : ℤ) = 1 := by
    rw [hlc, ZMod.val_one, Nat.cast_one]
  refine ⟨hp, by decide, f, rfl, hdeg, hsum, hlc, hroots, hlc_val, by omega, fun S γ ↦ ?_⟩
  refine ⟨sub_self _, ?_⟩
  rintro ⟨r, hr, hEq⟩
  rw [hlc_val] at hr
  omega

end Discrepancy2

section Discrepancy3

/-- On `ZMod 31` (`23 < 31`, `31 % 4 = 3`), for `α₁ = 1, α₂ = 0` (`(1 - 0 | 31) = 1`) the
translated quadratic-character pair counts satisfy `|A_{1, -1}| = (31 - 3) / 4 = 7 ≠ 8` and
`|A_{-1, 1}| = (31 + 1) / 4 = 8 ≠ 7`, while for `α₁ = 0, α₂ = 1` (`(0 - 1 | 31) = -1`) they satisfy
`|A_{1, -1}| = (31 + 1) / 4 = 8 ≠ 7` and `|A_{-1, 1}| = (31 - 3) / 4 = 7 ≠ 8`. -/
theorem erratum_table1_mod_four_eq_three_counterexample :
    ∃ (_ : Fact (Nat.Prime 31)), 23 < 31 ∧ 31 % 4 = 3 ∧
      (1 : ZMod 31) ≠ 0 ∧
      legendreSym 31 ((1 - 0 : ZMod 31).val : ℤ) = 1 ∧
      (quadResTranslatePairs 31 1 0 1 (-1)).card = (31 - 3) / 4 ∧
      (quadResTranslatePairs 31 1 0 1 (-1)).card ≠ (31 + 1) / 4 ∧
      (quadResTranslatePairs 31 1 0 (-1) 1).card = (31 + 1) / 4 ∧
      (quadResTranslatePairs 31 1 0 (-1) 1).card ≠ (31 - 3) / 4 ∧
      (0 : ZMod 31) ≠ 1 ∧
      legendreSym 31 ((0 - 1 : ZMod 31).val : ℤ) = -1 ∧
      (quadResTranslatePairs 31 0 1 1 (-1)).card = (31 + 1) / 4 ∧
      (quadResTranslatePairs 31 0 1 1 (-1)).card ≠ (31 - 3) / 4 ∧
      (quadResTranslatePairs 31 0 1 (-1) 1).card = (31 - 3) / 4 ∧
      (quadResTranslatePairs 31 0 1 (-1) 1).card ≠ (31 + 1) / 4 := by
  have hp : Fact (Nat.Prime 31) := ⟨prime_31⟩
  obtain ⟨hleg_pos, hc_pos_1, hc_pos_2⟩ := table1_zmod31_pos_check
  obtain ⟨hleg_neg, hc_neg_1, hc_neg_2⟩ := table1_zmod31_neg_check
  have h10 : (1 : ZMod 31) ≠ 0 := by decide +revert
  have h01 : (0 : ZMod 31) ≠ 1 := by decide +revert
  refine ⟨hp, by decide, by decide, h10, hleg_pos, ?_, ?_, ?_, ?_,
    h01, hleg_neg, ?_, ?_, ?_, ?_⟩ <;> omega

end Discrepancy3

section Discrepancy4

/-- On `ZMod 29` (`23 < 29`), there exist a `(29 - 1) / 2`-element subset `A` and two distinct
shifts `γ₁ = 0 ≠ 2 = γ₂` both attaining the non-strict bound
`4 * ∑ α ∈ A, (α - γ | 29) = -28 ≤ -(29 - 1)`. -/
theorem erratum_propLC_non_strict_threshold_counterexample :
    ∃ (_ : Fact (Nat.Prime 29)), 23 < 29 ∧
      ∃ (A : Finset (ZMod 29)) (γ₁ γ₂ : ZMod 29),
        A = {0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 17, 19, 21} ∧
        γ₁ = 0 ∧ γ₂ = 2 ∧
        A.card = (29 - 1) / 2 ∧
        γ₁ ≠ γ₂ ∧
        4 * ∑ α ∈ A, legendreSym 29 ((α - γ₁ : ZMod 29).val : ℤ) = -28 ∧
        4 * ∑ α ∈ A, legendreSym 29 ((α - γ₁ : ZMod 29).val : ℤ) ≤ -((29 : ℤ) - 1) ∧
        4 * ∑ α ∈ A, legendreSym 29 ((α - γ₂ : ZMod 29).val : ℤ) = -28 ∧
        4 * ∑ α ∈ A, legendreSym 29 ((α - γ₂ : ZMod 29).val : ℤ) ≤ -((29 : ℤ) - 1) := by
  have hp : Fact (Nat.Prime 29) := ⟨prime_29⟩
  obtain ⟨hcard, hne, hs1, hs2⟩ := propLC_non_strict_zmod29_check
  refine ⟨hp, by decide,
    {0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 17, 19, 21}, 0, 2,
    rfl, rfl, rfl, hcard, hne, hs1, ?_, hs2, ?_⟩ <;> omega

/-- On `ZMod 31` (`23 < 31`), there exist a `(31 - 1) / 2`-element subset `A` and two distinct
shifts `γ₁ = 0 ≠ 10 = γ₂` both satisfying the strict absolute-value inequality
`4 * |∑ α ∈ A, (α - γ | 31)| = 32 > 31 - 1`. -/
theorem erratum_propLC_abs_two_point_counterexample :
    ∃ (_ : Fact (Nat.Prime 31)), 23 < 31 ∧
      ∃ (A : Finset (ZMod 31)) (γ₁ γ₂ : ZMod 31),
        A = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 25} ∧
        γ₁ = 0 ∧ γ₂ = 10 ∧
        A.card = (31 - 1) / 2 ∧
        γ₁ ≠ γ₂ ∧
        4 * |∑ α ∈ A, legendreSym 31 ((α - γ₁ : ZMod 31).val : ℤ)| = 32 ∧
        (31 : ℤ) - 1 < 4 * |∑ α ∈ A, legendreSym 31 ((α - γ₁ : ZMod 31).val : ℤ)| ∧
        4 * |∑ α ∈ A, legendreSym 31 ((α - γ₂ : ZMod 31).val : ℤ)| = 32 ∧
        (31 : ℤ) - 1 < 4 * |∑ α ∈ A, legendreSym 31 ((α - γ₂ : ZMod 31).val : ℤ)| := by
  have hp : Fact (Nat.Prime 31) := ⟨prime_31⟩
  obtain ⟨hcard, hne, hs1, hs2⟩ := propLC_abs_zmod31_check
  refine ⟨hp, by decide,
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 25}, 0, 10,
    rfl, rfl, rfl, hcard, hne, hs1, ?_, hs2, ?_⟩ <;> omega

end Discrepancy4

section Discrepancy5

/-- On `ZMod 29` (`23 < 29`), the polynomial
`g = C (((29 - 1) / 2 : ℕ) : ZMod 29) * (X ^ ((29 - 1) / 2) + 1)` has degree `(29 - 1) / 2` and
leading coefficient `((29 - 1) / 2 : ZMod 29)` yet `polyRangeSum g = 406 ≠ 29`, whereas
`g_fix = C (((29 - 1) / 2 : ℕ) : ZMod 29) * (X ^ ((29 - 1) / 2) - 1)` has the same degree and
leading coefficient with `polyRangeSum g_fix = 29`. -/
theorem erratum_unicity_half_sub_one_sign_counterexample :
    ∃ (_ : Fact (Nat.Prime 29)), 23 < 29 ∧
      ∃ g g_fix : Polynomial (ZMod 29),
        g = C (((29 - 1) / 2 : ℕ) : ZMod 29) * (X ^ ((29 - 1) / 2) + 1) ∧
        g_fix = C (((29 - 1) / 2 : ℕ) : ZMod 29) * (X ^ ((29 - 1) / 2) - 1) ∧
        g.natDegree = (29 - 1) / 2 ∧
        g.leadingCoeff = (((29 - 1) / 2 : ℕ) : ZMod 29) ∧
        polyRangeSum g = 406 ∧
        polyRangeSum g ≠ 29 ∧
        g_fix.natDegree = (29 - 1) / 2 ∧
        g_fix.leadingCoeff = (((29 - 1) / 2 : ℕ) : ZMod 29) ∧
        polyRangeSum g_fix = 29 := by
  have hp : Fact (Nat.Prime 29) := ⟨prime_29⟩
  let c : ZMod 29 := (((29 - 1) / 2 : ℕ) : ZMod 29)
  have hc_ne : c ≠ 0 := by decide +revert
  let h_add : Polynomial (ZMod 29) := X ^ ((29 - 1) / 2) + 1
  let h_sub : Polynomial (ZMod 29) := X ^ ((29 - 1) / 2) - 1
  have hadd_monic : h_add.Monic := monic_X_pow_add_C 1 (by decide : (29 - 1) / 2 ≠ 0)
  have hsub_eq : h_sub = X ^ ((29 - 1) / 2) + C (-1 : ZMod 29) := by
    simp only [h_sub, map_neg, map_one, sub_eq_add_neg]
  have hsub_monic : h_sub.Monic := by
    rw [hsub_eq]
    exact monic_X_pow_add_C (-1) (by decide : (29 - 1) / 2 ≠ 0)
  have hadd_deg : h_add.natDegree = (29 - 1) / 2 := by
    simpa only [h_add, C_1] using
      natDegree_X_pow_add_C (n := (29 - 1) / 2) (r := (1 : ZMod 29))
  have hsub_deg : h_sub.natDegree = (29 - 1) / 2 := by
    rw [hsub_eq]
    exact natDegree_X_pow_add_C (n := (29 - 1) / 2) (r := (-1 : ZMod 29))
  let g : Polynomial (ZMod 29) := C c * h_add
  let g_fix : Polynomial (ZMod 29) := C c * h_sub
  have hg_deg : g.natDegree = (29 - 1) / 2 := by
    rw [natDegree_C_mul hc_ne, hadd_deg]
  have hg_lc : g.leadingCoeff = c := by
    rw [leadingCoeff_mul, leadingCoeff_C, hadd_monic.leadingCoeff, mul_one]
  have hg_sum : polyRangeSum g = 406 := by
    rw [polyRangeSum_def]
    simp only [g, h_add, c, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one]
    exact sum_val_half_mul_pow_14_add_one_29
  have hgf_deg : g_fix.natDegree = (29 - 1) / 2 := by
    rw [natDegree_C_mul hc_ne, hsub_deg]
  have hgf_lc : g_fix.leadingCoeff = c := by
    rw [leadingCoeff_mul, leadingCoeff_C, hsub_monic.leadingCoeff, mul_one]
  have hgf_sum : polyRangeSum g_fix = 29 := by
    rw [polyRangeSum_def]
    simp only [g_fix, h_sub, c, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
    exact sum_val_half_mul_pow_14_sub_one_29
  exact ⟨hp, by decide, g, g_fix, rfl, rfl, hg_deg, hg_lc, hg_sum, by omega,
    hgf_deg, hgf_lc, hgf_sum⟩

/-- On `ZMod 29` (`23 < 29`), for shift `γ = 1 : ZMod 29`, the monic polynomial
`f = (X - C 1) ^ 14 + 1` has degree `14`, `polyRangeSum f = 29`, and every root `α` of `f`
satisfies `(α - 1 | 29) = -1`, yet `f ≠ (X + C 1) ^ 14 + 1` (distinguished at `x = 1`). -/
theorem erratum_unicity_shift_sign_counterexample :
    ∃ (_ : Fact (Nat.Prime 29)), 23 < 29 ∧
      ∃ f : Polynomial (ZMod 29),
        f = (X - C 1) ^ 14 + 1 ∧
        f.natDegree = 14 ∧
        f.leadingCoeff = 1 ∧
        polyRangeSum f = 29 ∧
        (∀ α ∈ Finset.univ.filter (fun x : ZMod 29 ↦ f.eval x = 0),
          legendreSym 29 ((α - 1 : ZMod 29).val : ℤ) = -1) ∧
        f.eval 1 = 1 ∧
        ((X + C 1 : Polynomial (ZMod 29)) ^ 14 + 1).eval 1 = 0 ∧
        f ≠ (X + C 1) ^ 14 + 1 := by
  have hp : Fact (Nat.Prime 29) := ⟨prime_29⟩
  let p_pow : Polynomial (ZMod 29) := (X - C 1) ^ 14
  have hpow_monic : p_pow.Monic := (monic_X_sub_C (1 : ZMod 29)).pow 14
  have hpow_deg : p_pow.natDegree = 14 := by
    rw [show p_pow = (X - C (1 : ZMod 29)) ^ 14 from rfl, natDegree_pow, natDegree_X_sub_C, mul_one]
  let f : Polynomial (ZMod 29) := p_pow + 1
  have hf_deg : f.natDegree = 14 := by
    have hlt : (1 : Polynomial (ZMod 29)).natDegree < p_pow.natDegree := by
      rw [natDegree_one, hpow_deg]
      decide
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpow_deg]
  have hf_lc : f.leadingCoeff = 1 := by
    have hlt : (1 : Polynomial (ZMod 29)).degree < p_pow.degree := by
      rw [degree_one, degree_eq_natDegree hpow_monic.ne_zero, hpow_deg]
      decide
    rw [leadingCoeff_add_of_degree_lt' hlt]
    exact hpow_monic.leadingCoeff
  have hf_sum : polyRangeSum f = 29 := by
    rw [polyRangeSum_def]
    simp only [f, p_pow, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
    exact sum_val_sub_one_pow_14_add_one_29
  have hf_roots : ∀ α ∈ Finset.univ.filter (fun x : ZMod 29 ↦ f.eval x = 0),
      legendreSym 29 ((α - 1 : ZMod 29).val : ℤ) = -1 := by
    intro α hα
    have heval : (α - 1) ^ 14 + 1 = 0 := by
      simpa only [f, p_pow, Finset.mem_filter, Finset.mem_univ, true_and, eval_add, eval_pow,
        eval_sub, eval_X, eval_C, eval_one] using hα
    exact roots_sub_one_pow_14_add_one_legendre_29 α heval
  have hev1 : f.eval 1 = 1 := by
    simp only [f, p_pow, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
    exact shift_eval_at_one_29.1
  have hev2 : ((X + C 1 : Polynomial (ZMod 29)) ^ 14 + 1).eval 1 = 0 := by
    simp only [eval_add, eval_pow, eval_X, eval_C, eval_one]
    exact shift_eval_at_one_29.2
  have hne : f ≠ (X + C 1) ^ 14 + 1 := by
    intro hEq
    have hcongr := congrArg (fun q : Polynomial (ZMod 29) ↦ q.eval 1) hEq
    rw [hev1, hev2] at hcongr
    exact one_ne_zero hcongr
  exact ⟨hp, by decide, f, rfl, hf_deg, hf_lc, hf_sum, hf_roots, hev1, hev2, hne⟩

end Discrepancy5

end Papers.arxiv_2409_03413



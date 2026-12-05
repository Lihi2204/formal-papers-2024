module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.CertSwapXY
public import Papers.arxiv_2410_15329.CertSwapYZ

/-!
# Main Theorem, Open Conjecture, and Sharpness

This module establishes the main theorem of Angel Y. He and Mark Holmes (`arXiv:2410.15329`):
in the real-valued three-player "All In" Gambler's Ruin Markov chain, if `0 < x < y < z`, then
`f(x, y, z) > f(y, x, z) > f(z, x, y)`.

## Main declarations

* `Papers.arxiv_2410_15329.want_to_swap`: Theorem 1, proving
  `loseProb z x y < loseProb y x z ∧ loseProb y x z < loseProb x y z` for `0 < x < y < z`.
* `Papers.arxiv_2410_15329.want_to_swap_ordered`: symmetric ordering
  `loseProb z y x < loseProb y z x ∧ loseProb y z x < loseProb x y z` for `0 < x < y < z`.
* `Papers.arxiv_2410_15329.EqualStackConjecture`: formal `Prop` statement of Conjecture 1
  (`\label{conj:equal1}`, Section 5.3):
  `∀ x y z : ℝ, 0 < x → x < y → 0 < z → f(y, y, z) < f(x, y, z)`.
* `Papers.arxiv_2410_15329.sharpness_delta3_4_5_6` and
  `Papers.arxiv_2410_15329.sharpness_diff4_7_8_23`: exact sharpness witnesses at `(4, 5, 6)` and
  `(7, 8, 23)` matching Section 5.1.

## Source correspondence

* Section 1 (`\label{thm:want_to_swap}`, Theorem 1) & Section 2
  (`Proof of Theorem \ref{thm:want_to_swap}`): `want_to_swap`, `want_to_swap_ordered`.
* Section 5.1 (footnotes 11–12): `sharpness_delta3_4_5_6`, `sharpness_diff4_7_8_23`.
* Section 5.3 (`\label{conj:equal1}`, Conjecture 1): `EqualStackConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_15329

/-! ### 1. Main Theorem -/

/-- Main Theorem (`\label{thm:want_to_swap}`, Theorem 1, Section 1): if `0 < x < y < z`, then
`f(x, y, z) > f(y, x, z) > f(z, x, y)`. In particular, player 1 is strictly less likely to lose
when swapping their initial stack with a player who starts with a larger stack. -/
theorem want_to_swap {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    loseProb z x y < loseProb y x z ∧ loseProb y x z < loseProb x y z := by
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have h1 : loseProb y x z < loseProb x y z :=
    loseProb_gt_of_deltaSum_gt_alpha hx hy hz (lemma_swap_xy1 hx hxy hyz).2
  have h2 : loseProb z y x < loseProb y z x :=
    loseProb_gt_of_deltaSum_gt_alpha hy hz hx (lemma_swap_yz1 hx hxy hyz).2
  rw [loseProb_swap_snd_trd (x := z) (y := x) (z := y) hz]
  rw [← loseProb_swap_snd_trd (x := y) (y := x) (z := z) hy] at h2
  exact ⟨h2, h1⟩

/-- Ordered-opponent variant of `want_to_swap`: for `0 < x < y < z`,
`f(z, y, x) < f(y, z, x) < f(x, y, z)`. -/
theorem want_to_swap_ordered {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    loseProb z y x < loseProb y z x ∧ loseProb y z x < loseProb x y z := by
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  have h := want_to_swap hx hxy hyz
  rwa [loseProb_swap_snd_trd (x := z) (y := x) (z := y) hz,
    loseProb_swap_snd_trd (x := y) (y := x) (z := z) hy] at h

/-! ### 2. Open Conjecture (`\label{conj:equal1}`, Section 5.3) -/

/-- Conjecture 1 (`\label{conj:equal1}`, Section 5.3): for all `x, y, z > 0` with `x < y`,
`f(x, y, z) > f(y, y, z)`. -/
def EqualStackConjecture : Prop :=
  ∀ x y z : ℝ, 0 < x → x < y → 0 < z → loseProb y y z < loseProb x y z

@[simp]
theorem equalStackConjecture_def :
    EqualStackConjecture ↔
      ∀ x y z : ℝ, 0 < x → x < y → 0 < z → loseProb y y z < loseProb x y z :=
  Iff.rfl

/-! ### 3. Sharpness witnesses at `(4, 5, 6)` and `(7, 8, 23)` (Section 5.1) -/

/-- Sharpness of `delta3_sub_alpha3_ge_neg_one_sixtieth` at `(x, y, z) = (4, 5, 6)`
(Section 5.1, footnote 11): `Δ₃(4, 5, 6) - α₃ = -1/60`. -/
theorem sharpness_delta3_4_5_6 :
    deltaSum 3 4 5 6 - thresholdAlpha 3 = (-1 / 60 : ℝ) := by
  simp only [deltaSum_def, thresholdAlpha_def, roundElimFormula_succ_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  simp only [roundElimFormula_one]
  norm_num

/-- Sharpness of `roundElim4_sub_swap_ge_neg_eleven_648` at `(x, y, z) = (7, 8, 23)`
(Section 5.1, footnote 12): `h₄(7, 8, 23) - h₄(8, 7, 23) = -11/648`. -/
theorem sharpness_diff4_7_8_23 :
    roundElimFormula 4 7 8 23 - roundElimFormula 4 8 7 23 = (-11 / 648 : ℝ) := by
  simp only [roundElimFormula_succ_succ, Nat.zero_add]
  simp only [roundElimFormula_one]
  norm_num

/-! ### 4. Intended-domain non-vacuity checks -/

/-- Non-vacuity check: the canonical `TauCeti.Probability.markovChainLaw` of `allInKernel` started
at `(4, 5, 6)` is a genuine probability measure (`IsProbabilityMeasure`), `(4, 5, 6)` lies in the
strict-order cone `0 < x < y < z`, and `want_to_swap` yields
`f(6, 4, 5) < f(5, 4, 6) < f(4, 5, 6)`. -/
theorem nonvacuous_allIn_domain :
    MeasureTheory.IsProbabilityMeasure
        (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac ((4, 5, 6) : ℝ × ℝ × ℝ))
          allInKernel) ∧
      loseProb 6 4 5 < loseProb 5 4 6 ∧
      loseProb 5 4 6 < loseProb 4 5 6 := by
  refine ⟨inferInstance, want_to_swap (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity check: the strict-order cone `0 < x < y < z` is non-empty (witnessed by
`(4, 5, 6)`), and non-emptiness of the strict homogeneous cone on `0 < x < y < z` is equivalent
to non-emptiness of its `1`-tightened closed cone. -/
theorem nonvacuous_milp_cones :
    (0 < (4 : ℝ) ∧ (4 : ℝ) < 5 ∧ (5 : ℝ) < 6) ∧
      ({p ∈ strictHomCone {(1, 0, 0), (-1, 1, 0), (0, -1, 1)} ∅ | True}.Nonempty ↔
        {p ∈ tightenedHomCone {(1, 0, 0), (-1, 1, 0), (0, -1, 1)} ∅ 1 | True}.Nonempty) :=
  ⟨by norm_num, strictHomCone_nonempty_iff_tightenedHomCone_nonempty zero_lt_one
    (fun {_} _ _ ↦ Iff.rfl)⟩

end Papers.arxiv_2410_15329

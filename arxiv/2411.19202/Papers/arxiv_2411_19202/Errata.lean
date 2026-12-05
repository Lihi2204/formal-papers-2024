module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Zsuzsa Weiner, "Points
   below a parabola in affine planes of prime order", arXiv:2411.19202,
   https://arxiv.org/abs/2411.19202, DOI: https://doi.org/10.36045/j.bbms.241203. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2411_19202.Parabola

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples

This module provides compiling Lean 4 counterexamples on genuine carriers (`ZMod p`,
`belowParabola`, `belowOrOnParabola`, `nonZeroSquares`, `sizeConst`, `kissSomlaiSet`,
`IsSpecialDirection`) for four minor statement and proof discrepancies in Sam Adriaensen and
Zsuzsa Weiner, *"Points below a parabola in affine planes of prime order"* (`arXiv:2411.19202v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `not_kissSomlaiThreeSpecialDirectionsClassification_five` and
   `counterexample_kissSomlai_classification_without_dvd_five` (Result 1.1 / `Res:KissSomlai`,
   `main.tex` line 186): the uniqueness sentence omits the standing divisibility assumption
   `p ∣ |S|` from `main.tex` lines 168–169; at `p = 5`, the non-collinear triangle
   `S = {(0, 0), (1, 0), (0, 1)}` of size `3` (`¬ (5 ∣ 3)`) has `3` special directions
   `{some 0, some 4, none}` while `(kissSomlaiSet 5).card = 10` and
   `(Finset.univ \ kissSomlaiSet 5).card = 15`. The sharp `p ∣ S.card` classification
   `kissSomlai_three_special_directions_classification` is proved in `AffineDirections.lean`.
2. `counterexample_size_s_dvd_prime_three` (Theorem 3.3 / `Thm:SizeS`, `main.tex` lines 396, 406,
   422): divisibility of `(belowParabola α β γ).card` by `p` requires `p > 3` rather than `p > 2`;
   at `p = 3` with `α = 1`, `β = 0`, `γ = 0`, `(belowParabola (1 : ZMod 3) 0 0).card = 2`, which
   is not divisible by `3`. The sharp repaired statement `card_belowParabola_dvd_prime` for `3 < p`
   is proved in `Parabola.lean`.
3. `counterexample_size_s_proof_step_seven` (proof of Theorem 3.3 / `Thm:SizeS`, `main.tex` line
   438): the intermediate bound `|2 ∑_{y ∈ Q} ν(y) - p(p - 1)/2| ≤ c_p - 1` omits the factor
   `p * √p * log p`; at `p = 7`, the left-hand side equals `7` while `sizeConst 7 - 1 = 1`.
4. `counterexample_remark_isomorphism_cross_101` (Remark 3.6, `main.tex` line 561): the
   cross-isomorphism condition between `{y < f(x)}` and `{y ≤ g(x)}` for `f(X) = g(X) + 1`
   requires `f(X)` never to take the value `0` (rather than `-1`); at `p = 101 ≥ 97` with
   nonsquare `α₀ = 2`, `f(x) = 2 * x ^ 2` and `g(x) = 2 * x ^ 2 - 1` satisfy `f(x) = g(x) + 1`
   and `f(x) ≠ -1` for all `x`, yet `(belowParabola 2 0 0).card = 5050` while
   `(belowOrOnParabola 2 0 (-1)).card = 5151`, precluding any bijection or affine equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2411_19202

open scoped BigOperators

section DiscrepancyCounterexamples

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private lemma finset_isEmpty_equiv_of_card_ne {α β : Type*} (s : Finset α) (t : Finset β)
    (h : s.card ≠ t.card) : IsEmpty (s ≃ t) := by
  refine ⟨fun e ↦ h ?_⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr e

private lemma card_belowOrOnGraph_eq_sum_nu {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    (belowOrOnGraph g).card = ∑ x : ZMod p, (nu p (g x) + 1) := by
  rw [← sum_projFn_eq_card (belowOrOnGraph g) none]
  simp_rw [projFn_belowOrOnGraph_none]
  refine Finset.sum_bij (fun b _ ↦ -b) ?_ ?_ ?_ ?_
  · intro b _; exact Finset.mem_univ _
  · intro b₁ _ b₂ _ h; exact neg_injective h
  · intro x _; exact ⟨-x, Finset.mem_univ _, neg_neg x⟩
  · intro _ _; rfl

private lemma nu_sub_one_add_one {p : ℕ} [Fact p.Prime] {z : ZMod p} (hz : z ≠ 0) :
    nu p (z - 1) + 1 = nu p z := by
  have hsub : (z - 1) + 1 = z := sub_add_cancel z 1
  have hne : (z - 1) + 1 ≠ 0 := by rwa [hsub]
  have h := nu_add_one p hne
  rw [hsub] at h
  exact h.symm

/-- Counterexample at `p = 5` to the uniqueness statement of Result 1.1 (`Res:KissSomlai`,
`main.tex` line 186) when the standing divisibility assumption `p ∣ |S|` (`main.tex` lines
168–169) is omitted: in `AG(2, 5)`, the non-collinear triangle `S = {(0, 0), (1, 0), (0, 1)}` has
cardinality `3` (`¬ (5 ∣ 3)`) and exactly `3` special directions `{some 0, some 4, none}`, while
`(kissSomlaiSet 5).card = 10` and `(Finset.univ \ kissSomlaiSet 5).card = 15`. -/
theorem counterexample_kissSomlai_classification_without_dvd_five :
    Fact (Nat.Prime 5) ∧
    2 < 5 ∧
    (({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 5 × ZMod 5))).card = 3 ∧
    ¬ (5 ∣ (({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 5 × ZMod 5))).card) ∧
    (({some (0 : ZMod 5), some 4, none} : Finset (Option (ZMod 5)))).card = 3 ∧
    (∀ d : Option (ZMod 5),
      d ∈ ({some (0 : ZMod 5), some 4, none} : Finset (Option (ZMod 5))) ↔
        IsSpecialDirection ({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 5 × ZMod 5)) d) ∧
    (kissSomlaiSet 5).card = 10 ∧
    (Finset.univ \ kissSomlaiSet 5).card = 15 ∧
    ¬ ∃ φ : (ZMod 5 × ZMod 5) ≃ᵃ[ZMod 5] (ZMod 5 × ZMod 5),
      (({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 5 × ZMod 5))).image φ = kissSomlaiSet 5 ∨
        (({(0, 0), (1, 0), (0, 1)} : Finset (ZMod 5 × ZMod 5))).image φ =
          Finset.univ \ kissSomlaiSet 5 := by
  let S : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (0, 1)}
  let D : Finset (Option (ZMod 5)) := {some 0, some 4, none}
  have hS_card : S.card = 3 := by decide
  have hD_card : D.card = 3 := by decide
  have hspec : ∀ d : Option (ZMod 5), d ∈ D ↔ IsSpecialDirection S d := by
    simp_rw [isSpecialDirection_def, isEquidistributed_def]
    decide
  have hks_card : (kissSomlaiSet 5).card = 10 := by decide
  have hcompl_card : (Finset.univ \ kissSomlaiSet 5).card = 15 := by decide
  have hno_aff : ¬ ∃ φ : (ZMod 5 × ZMod 5) ≃ᵃ[ZMod 5] (ZMod 5 × ZMod 5),
      S.image φ = kissSomlaiSet 5 ∨ S.image φ = Finset.univ \ kissSomlaiSet 5 := by
    rintro ⟨φ, hφ | hφ⟩
    · have hcard := Finset.card_image_of_injective S φ.injective
      rw [hφ, hS_card, hks_card] at hcard
      omega
    · have hcard := Finset.card_image_of_injective S φ.injective
      rw [hφ, hS_card, hcompl_card] at hcard
      omega
  refine ⟨inferInstance, by norm_num, hS_card, by decide, hD_card, hspec, hks_card, hcompl_card,
    hno_aff⟩

/-- Refutation at `p = 5` of the literal un-divisibility-restricted statement
`KissSomlaiThreeSpecialDirectionsClassification 5` (`Res:KissSomlai`, `main.tex` line 186). -/
theorem not_kissSomlaiThreeSpecialDirectionsClassification_five :
    ¬ KissSomlaiThreeSpecialDirectionsClassification 5 := by
  intro hcls
  obtain ⟨_, hp, _, _, hD_card, hspec, _, _, hno_aff⟩ :=
    counterexample_kissSomlai_classification_without_dvd_five
  exact hno_aff (hcls hp {(0, 0), (1, 0), (0, 1)} ⟨{some 0, some 4, none}, hD_card, hspec⟩)

/-- Counterexample at `p = 3` to the divisibility claim `p ∣ |S|` in Theorem 3.3 (`Thm:SizeS`,
`main.tex` lines 396, 406, 422): for `p = 3 > 2` and `α = (1 : ZMod 3) ≠ 0`, `β = 0`, `γ = 0`,
`(belowParabola (1 : ZMod 3) 0 0).card = 2`, which is not divisible by `3`. -/
theorem counterexample_size_s_dvd_prime_three :
    Fact (Nat.Prime 3) ∧
    2 < 3 ∧
    (1 : ZMod 3) ≠ 0 ∧
    (belowParabola (1 : ZMod 3) 0 0).card = 2 ∧
    ¬ (3 ∣ (belowParabola (1 : ZMod 3) 0 0).card) := by
  have hcard : (belowParabola (1 : ZMod 3) 0 0).card = 2 := by decide
  refine ⟨inferInstance, by norm_num, by decide, hcard, ?_⟩
  omega

/-- Counterexample at `p = 7` to the unscaled intermediate bound
`|2 ∑_{y ∈ Q} ν(y) - p(p - 1)/2| ≤ c_p - 1` in the proof of Theorem 3.3 (`Thm:SizeS`,
`main.tex` line 438): for `p = 7 > 2`, the left-hand side equals `7` while `sizeConst 7 - 1 = 1`. -/
theorem counterexample_size_s_proof_step_seven :
    Fact (Nat.Prime 7) ∧
    2 < 7 ∧
    |(2 * (∑ y ∈ nonZeroSquares 7, nu 7 y : ℝ)) - ((7 * 6 / 2 : ℕ) : ℝ)| = 7 ∧
    sizeConst 7 - 1 = 1 ∧
    ¬ (|(2 * (∑ y ∈ nonZeroSquares 7, nu 7 y : ℝ)) - ((7 * 6 / 2 : ℕ) : ℝ)| ≤
      sizeConst 7 - 1) := by
  have hsum_nat : ∑ y ∈ nonZeroSquares 7, nu 7 y = 7 := by decide
  have hsum_real : (∑ y ∈ nonZeroSquares 7, nu 7 y : ℝ) = 7 := by
    exact_mod_cast hsum_nat
  have h7 : sizeConst 7 = 2 := rfl
  have hconst : sizeConst 7 - 1 = 1 := by
    rw [h7]
    norm_num
  have hdiff : |(2 * (∑ y ∈ nonZeroSquares 7, nu 7 y : ℝ)) - ((7 * 6 / 2 : ℕ) : ℝ)| = 7 := by
    rw [hsum_real]
    norm_num
  refine ⟨inferInstance, by norm_num, hdiff, hconst, ?_⟩
  linarith

/-- Counterexample at `p = 101 ≥ 97` to the cross-isomorphism criterion in Remark 3.6
(`main.tex` line 561): with nonsquare `α₀ = (2 : ZMod 101) ∈ nonSquares 101`, the polynomials
`f(x) = 2 * x ^ 2` and `g(x) = 2 * x ^ 2 - 1` satisfy `f(x) = g(x) + 1` and `f(x) ≠ -1` for
all `x : ZMod 101`, yet `(belowParabola 2 0 0).card = 5050` while
`(belowOrOnParabola 2 0 (-1)).card = 5151`, so no bijection (and in particular no affine
equivalence) maps `belowParabola 2 0 0` onto `belowOrOnParabola 2 0 (-1)`. -/
theorem counterexample_remark_isomorphism_cross_101 :
    Fact (Nat.Prime 101) ∧
    97 ≤ 101 ∧
    (2 : ZMod 101) ∈ nonSquares 101 ∧
    (∀ x : ZMod 101, (2 : ZMod 101) * x ^ 2 = ((2 : ZMod 101) * x ^ 2 - 1) + 1) ∧
    (∀ x : ZMod 101, (2 : ZMod 101) * x ^ 2 ≠ (-1 : ZMod 101)) ∧
    (belowParabola (2 : ZMod 101) 0 0).card = 5050 ∧
    (belowOrOnParabola (2 : ZMod 101) 0 (-1)).card = 5151 ∧
    IsEmpty (belowParabola (2 : ZMod 101) 0 0 ≃ belowOrOnParabola (2 : ZMod 101) 0 (-1)) ∧
    ¬ ∃ φ : (ZMod 101 × ZMod 101) ≃ᵃ[ZMod 101] (ZMod 101 × ZMod 101),
      (belowParabola (2 : ZMod 101) 0 0).image φ = belowOrOnParabola (2 : ZMod 101) 0 (-1) := by
  have hnsq : (2 : ZMod 101) ∈ nonSquares 101 := by decide
  have hrel : ∀ x : ZMod 101, (2 : ZMod 101) * x ^ 2 = ((2 : ZMod 101) * x ^ 2 - 1) + 1 := by
    intro x
    ring
  have hne_neg1 : ∀ x : ZMod 101, (2 : ZMod 101) * x ^ 2 ≠ (-1 : ZMod 101) := by decide
  have h2_ne0 : (2 : ZMod 101) ≠ 0 := by decide
  have hcard_below : (belowParabola (2 : ZMod 101) 0 0).card = 5050 := by
    have h := (card_belowParabola_gamma_zero_bound (p := 101) (by norm_num) h2_ne0).2 (by norm_num)
    simpa using h
  have hcard_belowOrOn : (belowOrOnParabola (2 : ZMod 101) 0 (-1)).card = 5151 := by
    change (belowOrOnGraph fun x : ZMod 101 ↦ (2 : ZMod 101) * x ^ 2 + 0 * x + (-1)).card = 5151
    rw [card_belowOrOnGraph_eq_sum_nu,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 101))]
    have h0 : nu 101 ((2 : ZMod 101) * 0 ^ 2 + 0 * 0 + (-1)) + 1 = 101 := by decide
    have herase :
        ∑ x ∈ Finset.univ.erase (0 : ZMod 101),
          (nu 101 ((2 : ZMod 101) * x ^ 2 + 0 * x + (-1)) + 1) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod 101),
          nu 101 ((2 : ZMod 101) * x ^ 2 + 0 * x + 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hfx0 : (2 : ZMod 101) * x ^ 2 ≠ 0 := mul_ne_zero h2_ne0 (pow_ne_zero 2 hx0)
      have harg1 : (2 : ZMod 101) * x ^ 2 + 0 * x + (-1) = (2 : ZMod 101) * x ^ 2 - 1 := by ring
      have harg2 : (2 : ZMod 101) * x ^ 2 + 0 * x + 0 = (2 : ZMod 101) * x ^ 2 := by ring
      rw [harg1, harg2]
      exact nu_sub_one_add_one hfx0
    have hsum_below :
        ∑ x ∈ Finset.univ.erase (0 : ZMod 101), nu 101 ((2 : ZMod 101) * x ^ 2 + 0 * x + 0) =
        (belowParabola (2 : ZMod 101) 0 0).card := by
      rw [card_belowParabola_eq_sum_nu,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 101))]
      have h0b : nu 101 ((2 : ZMod 101) * 0 ^ 2 + 0 * 0 + 0) = 0 := by decide
      rw [h0b, zero_add]
    rw [h0, herase, hsum_below, hcard_below]
  have hno_equiv :
      IsEmpty (belowParabola (2 : ZMod 101) 0 0 ≃ belowOrOnParabola (2 : ZMod 101) 0 (-1)) :=
    finset_isEmpty_equiv_of_card_ne _ _ (by omega)
  have hno_aff :
      ¬ ∃ φ : (ZMod 101 × ZMod 101) ≃ᵃ[ZMod 101] (ZMod 101 × ZMod 101),
        (belowParabola (2 : ZMod 101) 0 0).image φ = belowOrOnParabola (2 : ZMod 101) 0 (-1) := by
    rintro ⟨φ, hφ⟩
    have hcard_eq : (belowParabola (2 : ZMod 101) 0 0).card =
        (belowOrOnParabola (2 : ZMod 101) 0 (-1)).card := by
      rw [← hφ, Finset.card_image_of_injective _ φ.injective]
    omega
  exact ⟨inferInstance, by norm_num, hnsq, hrel, hne_neg1, hcard_below, hcard_belowOrOn,
    hno_equiv, hno_aff⟩

end DiscrepancyCounterexamples

end Papers.arxiv_2411_19202

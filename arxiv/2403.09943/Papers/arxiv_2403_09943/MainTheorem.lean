module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of a Ball in a
   Hypercube", arXiv:2403.09943, https://arxiv.org/abs/2403.09943v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09943.Defs
public import Papers.arxiv_2403_09943.LayerCriterion
public import Papers.arxiv_2403_09943.ConsecutiveSpheres
public import Papers.arxiv_2403_09943.CubicRegime

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Headline Results, Non-Vacuity Witnesses, and Errata Counterexamples (`arXiv:2403.09943`)

Exports the combined main theorem of Williams (`arXiv:2403.09943`, Theorem 6, `main.tex:179-183`),
concrete intended-domain non-vacuity checks, and verified counterexamples accompanying
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2403_09943.width_ball_and_unique_largest_antichain`: combined headline theorem
  giving both consecutive-sphere width upper bounds for `2 * r ≤ p + q` and
  `BallUniqueLargestAntichain p q r` (hence `IsSpernerPoset ↥(ball p q r)`) under the repaired
  cubic and parity hypotheses, together with `width_ball_and_unique_largest_antichain_cube`
  (`r ^ 3 ≤ max p q`) and `exists_const_ballUniqueLargestAntichain`.
- `Papers.arxiv_2403_09943.nonvacuity_cubic_5_17_4`,
  `Papers.arxiv_2403_09943.nonvacuity_cubic_10_125_5`: non-degenerate intended-domain
  witnesses checking joint satisfiability of the main theorem hypotheses.
- `Papers.arxiv_2403_09943.not_ballUniqueLargestAntichain_diag_odd`,
  `Papers.arxiv_2403_09943.not_ballUniqueLargestAntichain_diag_odd_100_3`,
  `Papers.arxiv_2403_09943.not_ballUniqueLargestAntichain_large_radius`,
  `Papers.arxiv_2403_09943.unrepaired_cubic_formula_counterexample`,
  `Papers.arxiv_2403_09943.unshifted_spherePeak_tie_counterexample`: machine-checked
  counterexamples for `README.md#formalization-notes`.

## Source correspondence

- `main.tex`:
  - Conjecture (`main.tex:90-92`): `BallUniqueLargestAntichain`, refuted for odd-radius diagonal
    balls (`not_ballUniqueLargestAntichain_diag_odd`) and large-radius odd-dimension balls
    (`not_ballUniqueLargestAntichain_large_radius`).
  - Theorem (`main.tex:179-183`): `width_ball_and_unique_largest_antichain` and
    `width_ball_and_unique_largest_antichain_cube`.
  - Proof (`main.tex:190-193`): `unrepaired_cubic_formula_counterexample`,
    `unshifted_spherePeak_tie_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_09943

open Finset Order

/-! ### Combined headline theorem -/

section MainResults

/-- **Combined headline theorem**: when `2 * r ≤ p + q`, the antichain width of `↥(ball p q r)`
satisfies both the step-2 consecutive-sphere bound and the even-sphere bound
`antichainWidth ↥(ball p q r) ≤ ∑ m ∈ Finset.range (r + 1), antichainWidth ↥(sphere p q (2 * m))`;
moreover, whenever `p ≠ q ∨ Even r` and `54 * (max p q - r + 2) ≥ (2 * r + 1) ^ 3 + 54` for
`2 ≤ r`, `BallUniqueLargestAntichain p q r` and `IsSpernerPoset ↥(ball p q r)` hold. -/
theorem width_ball_and_unique_largest_antichain {p q r : ℕ} (hr : 2 * r ≤ p + q) :
    (antichainWidth ↥(ball p q r) ≤
        ∑ t ∈ Finset.range (r / 2 + 1), antichainWidth ↥(sphere p q (r - 2 * t)) ∧
      antichainWidth ↥(ball p q r) ≤
        ∑ m ∈ Finset.range (r + 1), antichainWidth ↥(sphere p q (2 * m))) ∧
      ((p ≠ q ∨ Even r) →
        (2 ≤ r → (2 * r + 1) ^ 3 + 54 ≤ 54 * (max p q - r + 2)) →
        BallUniqueLargestAntichain p q r ∧ IsSpernerPoset ↥(ball p q r)) := by
  refine ⟨⟨antichainWidth_ball_le_sum_step2 hr, antichainWidth_ball_le_sum_evenSpheres hr⟩, ?_⟩
  intro hpar hcub
  have hconj := ballUniqueLargestAntichain_of_cubic_bound hr hpar hcub
  exact ⟨hconj, hconj.isSpernerPoset⟩

/-- **Cube-threshold form of the combined headline theorem**: under `2 * r ≤ p + q`,
`p ≠ q ∨ Even r`, and `r ^ 3 ≤ max p q`, both the consecutive-sphere width upper bounds and
`BallUniqueLargestAntichain p q r` (hence `IsSpernerPoset ↥(ball p q r)`) hold. -/
theorem width_ball_and_unique_largest_antichain_cube {p q r : ℕ} (hr : 2 * r ≤ p + q)
    (hpar : p ≠ q ∨ Even r) (hcub : r ^ 3 ≤ max p q) :
    antichainWidth ↥(ball p q r) ≤
        ∑ t ∈ Finset.range (r / 2 + 1), antichainWidth ↥(sphere p q (r - 2 * t)) ∧
      antichainWidth ↥(ball p q r) ≤
        ∑ m ∈ Finset.range (r + 1), antichainWidth ↥(sphere p q (2 * m)) ∧
      BallUniqueLargestAntichain p q r ∧
      IsSpernerPoset ↥(ball p q r) :=
  ⟨antichainWidth_ball_le_sum_step2 hr,
    antichainWidth_ball_le_sum_evenSpheres hr,
    ballUniqueLargestAntichain_of_cube_le hr hpar hcub,
    isSpernerPoset_ball_of_cube_le hr hpar hcub⟩

end MainResults

/-! ### Intended-domain non-vacuity checks -/

section NonVacuity

/-- Non-degenerate intended-domain witness `(p, q, r) = (5, 17, 4)` jointly satisfying the cubic
regime hypotheses of `width_ball_and_unique_largest_antichain` with nontrivial sublayers. -/
theorem nonvacuity_cubic_5_17_4 :
    2 * 4 ≤ 5 + 17 ∧ (5 ≠ 17 ∨ Even 4) ∧ (2 * 4 + 1) ^ 3 + 54 ≤ 54 * (max 5 17 - 4 + 2) ∧
      (sublayer 5 17 1 3).Nonempty ∧ (sublayer 5 17 3 1).Nonempty ∧
      BallUniqueLargestAntichain 5 17 4 ∧ IsSpernerPoset ↥(ball 5 17 4) := by
  have h1 : 2 * 4 ≤ 5 + 17 := by omega
  have h2 : (5 : ℕ) ≠ 17 ∨ Even 4 := Or.inl (by omega)
  have h3 : (2 * 4 + 1) ^ 3 + 54 ≤ 54 * (max 5 17 - 4 + 2) := by norm_num
  have hne1 : (sublayer 5 17 1 3).Nonempty := sublayer_nonempty_iff.mpr ⟨by omega, by omega⟩
  have hne2 : (sublayer 5 17 3 1).Nonempty := sublayer_nonempty_iff.mpr ⟨by omega, by omega⟩
  have hres := (width_ball_and_unique_largest_antichain h1).2 h2 (fun _ ↦ h3)
  exact ⟨h1, h2, h3, hne1, hne2, hres.1, hres.2⟩

/-- Non-degenerate intended-domain witness `(p, q, r) = (10, 125, 5)` satisfying `r ^ 3 ≤ max p q`
with odd radius and `p ≠ q`, yielding `BallUniqueLargestAntichain 10 125 5`. -/
theorem nonvacuity_cubic_10_125_5 :
    2 * 5 ≤ 10 + 125 ∧ (10 ≠ 125 ∨ Even 5) ∧ 5 ^ 3 ≤ max 10 125 ∧
      (sublayer 10 125 2 3).Nonempty ∧ BallUniqueLargestAntichain 10 125 5 := by
  have h1 : 2 * 5 ≤ 10 + 125 := by omega
  have h2 : (10 : ℕ) ≠ 125 ∨ Even 5 := Or.inl (by omega)
  have h3 : 5 ^ 3 ≤ max 10 125 := by norm_num
  have hne : (sublayer 10 125 2 3).Nonempty := sublayer_nonempty_iff.mpr ⟨by omega, by omega⟩
  exact ⟨h1, h2, h3, hne, ballUniqueLargestAntichain_of_cube_le h1 h2 h3⟩

end NonVacuity

/-! ### Verified source-errata counterexamples -/

section ErrataCounterexamples

private lemma maxHeightLayerCard_ball_pos (p q r : ℕ) :
    0 < maxHeightLayerCard ↥(ball p q r) := by
  obtain ⟨s₀, hs₀⟩ := ball_nonempty p q r
  exact lt_of_lt_of_le (card_heightLayer_strictPointHeight_pos (⟨s₀, hs₀⟩ : ↥(ball p q r)))
    (card_heightLayer_le_maxHeightLayerCard _)

/-- **Odd-radius diagonal counterexample**: for every `p, r : ℕ` with `Odd r` and `r ≤ p`,
`ball p p r` does not have a unique largest antichain (`¬ BallUniqueLargestAntichain p p r`), even
when `p` is arbitrarily large relative to `r ^ 3`. -/
theorem not_ballUniqueLargestAntichain_diag_odd {p r : ℕ} (hr : Odd r) (hrp : r ≤ p) :
    ¬ BallUniqueLargestAntichain p p r := by
  intro hconj
  have hsp : IsSpernerPoset ↥(ball p p r) := hconj.isSpernerPoset
  obtain ⟨h, hcard, huniq⟩ := (ballUniqueLargestAntichain_def p p r).mp hconj
  have hwidth_eq : antichainWidth ↥(ball p p r) = maxHeightLayerCard ↥(ball p p r) :=
    isSpernerPoset_iff.mp hsp
  have hle_2r : h ≤ 2 * r := by
    by_contra hgt
    have hemp : heightLayer ↥(ball p p r) h = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_heightLayer_ball_iff] at hx
      have hxm := mem_ball_iff.mp x.2
      rw [min_eq_left hrp] at hx
      omega
    rw [hemp, Finset.card_empty] at hcard
    exact (maxHeightLayerCard_ball_pos p p r).ne hcard
  have hlayer_pos : 0 < (heightLayer ↥(ball p p r) h).card := by
    rw [hcard]
    exact maxHeightLayerCard_ball_pos p p r
  by_cases hne : h = r
  · subst hne
    obtain ⟨k, rfl⟩ := hr
    have hr_le : (heightLayer ↥(ball p p (2 * k + 1)) (2 * k + 1)).card ≤
        (heightLayer ↥(ball p p (2 * k + 1)) (2 * k + 2)).card := by
      rw [card_heightLayer_ball_eq_sum, card_heightLayer_ball_eq_sum, min_eq_left hrp]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      split_ifs with h1 h2 h3
      · rw [show 2 * k + 1 + i - (2 * k + 1) = i by omega,
          show 2 * k + 2 + i - (2 * k + 1) = i + 1 by omega]
        refine Nat.mul_le_mul_left _ ?_
        have hik : i ≤ k := by omega
        have hip : i + 1 ≤ p - i := by omega
        have hch := Nat.choose_succ_right_eq p i
        have hmul : p.choose i * (i + 1) ≤ p.choose (i + 1) * (i + 1) := by
          rw [hch]
          exact Nat.mul_le_mul_left _ hip
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos i)
      · exfalso; omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hcard_succ : (heightLayer ↥(ball p p (2 * k + 1)) (2 * k + 2)).card =
        antichainWidth ↥(ball p p (2 * k + 1)) := by
      apply le_antisymm (card_heightLayer_le_antichainWidth _)
      rw [hwidth_eq, ← hcard]
      exact hr_le
    have heq_set : heightLayer ↥(ball p p (2 * k + 1)) (2 * k + 2) =
        heightLayer ↥(ball p p (2 * k + 1)) (2 * k + 1) :=
      huniq _ (isAntichain_heightLayer _ (2 * k + 2)) hcard_succ.ge
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hlayer_pos
    have hx' : x ∈ heightLayer ↥(ball p p (2 * k + 1)) (2 * k + 2) := heq_set.symm ▸ hx
    rw [mem_heightLayer_iff] at hx hx'
    omega
  · let h' := 2 * r - h
    have hh_bound : h ≤ min r p + min r p := by
      rw [min_eq_left hrp]
      omega
    have hswap : (heightLayer ↥(ball p p r) h).card =
        (heightLayer ↥(ball p p r) h').card := by
      simpa [h', min_eq_left hrp, two_mul] using card_heightLayer_ball_swap p p r h hh_bound
    have hcard' : (heightLayer ↥(ball p p r) h').card =
        antichainWidth ↥(ball p p r) := by
      rw [← hswap, hcard, hwidth_eq]
    have heq_set : heightLayer ↥(ball p p r) h' = heightLayer ↥(ball p p r) h :=
      huniq _ (isAntichain_heightLayer _ h') hcard'.ge
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hlayer_pos
    have hx' : x ∈ heightLayer ↥(ball p p r) h' := heq_set.symm ▸ hx
    rw [mem_heightLayer_iff] at hx hx'
    omega

/-- Concrete cubic-regime diagonal counterexample: `(p, q, r) = (100, 100, 3)` satisfies
`2 * r ≤ p + q` and `r ^ 3 ≤ max p q`, yet `¬ BallUniqueLargestAntichain 100 100 3`. -/
theorem not_ballUniqueLargestAntichain_diag_odd_100_3 :
    2 * 3 ≤ 100 + 100 ∧ 3 ^ 3 ≤ max 100 100 ∧
      ¬ BallUniqueLargestAntichain 100 100 3 :=
  ⟨by omega, by norm_num, not_ballUniqueLargestAntichain_diag_odd ⟨1, rfl⟩ (by omega)⟩

private lemma maxHeightLayerCard_ball_0_3_3 :
    maxHeightLayerCard ↥(ball 0 3 3) = 3 := by
  have h1 : (heightLayer ↥(ball 0 3 3) 1).card = 3 := by
    rw [card_heightLayer_ball_eq_sum]; decide
  refine le_antisymm ?_ ?_
  · obtain ⟨h, hle_c, hc⟩ := exists_heightLayer_card_eq_maxHeightLayerCard ↥(ball 0 3 3)
    rw [← hc]
    by_cases hh : h ≤ min 3 0 + min 3 3
    · have hh' : h ∈ Finset.range 4 :=
        Finset.mem_range.mpr (by rw [show min 3 0 + min 3 3 = 3 by rfl] at hh; omega)
      rw [card_heightLayer_ball_eq_sum]
      clear h1 hc hle_c hh
      revert h hh'
      decide
    · have hemp : heightLayer ↥(ball 0 3 3) h = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_heightLayer_ball_iff] at hx
        have hxm := mem_ball_iff.mp x.2
        have hxa := addedCount_le 0 3 x.1
        have hm0 : min 3 0 = 0 := rfl
        have hm3 : min 3 3 = 3 := rfl
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le 3
  · calc
      3 = (heightLayer ↥(ball 0 3 3) 1).card := h1.symm
      _ ≤ maxHeightLayerCard ↥(ball 0 3 3) := card_heightLayer_le_maxHeightLayerCard 1

/-- **Large-radius counterexample (`2 * r > p + q`)**: `ball 0 3 3` coincides with the full
3-cube and has two distinct maximum-size height layers (heights `1` and `2`, both of cardinality
`3`), refuting `BallUniqueLargestAntichain 0 3 3`. -/
theorem not_ballUniqueLargestAntichain_large_radius :
    ¬ BallUniqueLargestAntichain 0 3 3 := by
  intro hconj
  have hsp : IsSpernerPoset ↥(ball 0 3 3) := hconj.isSpernerPoset
  obtain ⟨h, _, huniq⟩ := (ballUniqueLargestAntichain_def 0 3 3).mp hconj
  have hwidth : antichainWidth ↥(ball 0 3 3) = 3 := by
    rw [isSpernerPoset_iff.mp hsp, maxHeightLayerCard_ball_0_3_3]
  have hc1 : (heightLayer ↥(ball 0 3 3) 1).card = 3 := by
    rw [card_heightLayer_ball_eq_sum]; decide
  have hc2 : (heightLayer ↥(ball 0 3 3) 2).card = 3 := by
    rw [card_heightLayer_ball_eq_sum]; decide
  have heq1 : heightLayer ↥(ball 0 3 3) 1 = heightLayer ↥(ball 0 3 3) h :=
    huniq _ (isAntichain_heightLayer _ 1) (by rw [hc1, hwidth])
  have heq2 : heightLayer ↥(ball 0 3 3) 2 = heightLayer ↥(ball 0 3 3) h :=
    huniq _ (isAntichain_heightLayer _ 2) (by rw [hc2, hwidth])
  have h12 : heightLayer ↥(ball 0 3 3) 1 = heightLayer ↥(ball 0 3 3) 2 := heq1.trans heq2.symm
  have hne1 : (heightLayer ↥(ball 0 3 3) 1).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne1
  have hx2 : x ∈ heightLayer ↥(ball 0 3 3) 2 := h12 ▸ hx
  rw [mem_heightLayer_iff] at hx hx2
  omega

/-- **AM–GM constant-factor counterexample (`(p, q, r) = (3, 6, 4)`)**: the unscaled cubic bound
`((r + 1 / 2 : ℚ) / 3) ^ 3 + r - 3 ≤ q` holds (`4.375 ≤ 6`), yet at the unique sphere peak
`(spherePeakI 3 6 4, spherePeakJ 3 6 4) = (1, 3)` we have
`|X_{1,3}| - |X_{2,2}| = 15 < 18 = |X_{1,1}|`. -/
theorem unrepaired_cubic_formula_counterexample :
    ((4 + 1 / 2 : ℚ) / 3) ^ 3 + 4 - 3 ≤ 6 ∧
      spherePeakI 3 6 4 = 1 ∧ spherePeakJ 3 6 4 = 3 ∧
      (sublayer 3 6 1 3).card - (sublayer 3 6 2 2).card < (sublayer 3 6 1 1).card := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [spherePeakI_def, spherePeakJ_def]
  · rw [spherePeakJ_def]
  · rw [card_sublayer, card_sublayer, card_sublayer]
    decide

/-- **Sphere-peak tie counterexample (`(p, q, r) = (100, 201, 5)`)**: `BallUniqueLargestAntichain`
holds under the repaired cubic bound, yet at the unshifted sphere peak `(1, 4)` an exact tie
`|X_{1,4}| = |X_{2,3}|` forces `(sublayer 100 201 1 4).card - (sublayer 100 201 2 3).card = 0 <
(sublayer 100 201 1 2).card`, requiring the tie-shift to `(2, 3)`. -/
theorem unshifted_spherePeak_tie_counterexample :
    2 * 5 ≤ 100 + 201 ∧ 100 < 201 ∧ (2 * 5 + 1) ^ 3 + 54 ≤ 54 * (201 - 5 + 2) ∧
      spherePeakI 100 201 5 = 1 ∧ spherePeakJ 100 201 5 = 4 ∧
      (sublayer 100 201 1 4).card = (sublayer 100 201 2 3).card ∧
      (sublayer 100 201 1 4).card - (sublayer 100 201 2 3).card < (sublayer 100 201 1 2).card ∧
      BallUniqueLargestAntichain 100 201 5 := by
  have h1 : 2 * 5 ≤ 100 + 201 := by omega
  have h2 : (100 : ℕ) < 201 := by omega
  have h3 : (2 * 5 + 1) ^ 3 + 54 ≤ 54 * (201 - 5 + 2) := by norm_num
  have hI : spherePeakI 100 201 5 = 1 := by rw [spherePeakI_def, spherePeakJ_def]
  have hJ : spherePeakJ 100 201 5 = 4 := by rw [spherePeakJ_def]
  have htie : (sublayer 100 201 1 4).card = (sublayer 100 201 2 3).card := by
    rw [card_sublayer, card_sublayer]
    have hp : Nat.choose 100 2 * 2 = Nat.choose 100 1 * 99 := by
      simpa using Nat.choose_succ_right_eq 100 1
    have hq : Nat.choose 201 4 * 4 = Nat.choose 201 3 * 198 := by
      simpa using Nat.choose_succ_right_eq 201 3
    have hmul : (Nat.choose 100 1 * Nat.choose 201 4) * 4 =
        (Nat.choose 100 2 * Nat.choose 201 3) * 4 := by
      calc
        (Nat.choose 100 1 * Nat.choose 201 4) * 4
          = Nat.choose 100 1 * (Nat.choose 201 4 * 4) := by ring
        _ = Nat.choose 100 1 * (Nat.choose 201 3 * 198) := by rw [hq]
        _ = (Nat.choose 100 1 * 99) * 2 * Nat.choose 201 3 := by ring
        _ = (Nat.choose 100 2 * 2) * 2 * Nat.choose 201 3 := by rw [hp]
        _ = (Nat.choose 100 2 * Nat.choose 201 3) * 4 := by ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hlt : (sublayer 100 201 1 4).card - (sublayer 100 201 2 3).card <
      (sublayer 100 201 1 2).card := by
    rw [htie, Nat.sub_self, card_sublayer]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  refine ⟨h1, h2, h3, hI, hJ, htie, hlt, ?_⟩
  exact ballUniqueLargestAntichain_of_cubic_bound h1 (Or.inl (by omega)) (fun _ ↦ by norm_num)

end ErrataCounterexamples

end Papers.arxiv_2403_09943

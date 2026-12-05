module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18480.GeneratingAsymptotics

/-!
# Companion Disproofs for Generating-Function and Laurent Errata

This module provides compiling Lean 4 counterexamples on the paper's canonical objects for the
compiled-source discrepancies in Sections 2 and 3 of `main.tex`
(recorded in `README.md#formalization-notes`).

## Main declarations

- **Section 2 & 4.3 (`\label{bgenfun}`, `\eqref{Lt}`, `\eqref{andrewslike}`)**:
  `oddDistinctHookCount_one_five`, `bgenfun_odd_denom_shift_counterexample`,
  `bgenfun_odd_exponent_counterexample`, `bgenfun_even_first_exponent_counterexample`,
  `bgenfun_even_second_exponent_counterexample`, `lt_odd_second_sum_exponent_counterexample`,
  `lt_even_first_qbinom_counterexample`, `lt_odd_second_qbinom_counterexample`,
  `andrewslike_finite_sum_counterexample`.
- **Section 3 (`\eqref{laur}`)**:
  `laur_odd_missing_quadratic_term`.

## Source correspondence

Source file: `main.tex`:
- Section 2–4.3: L268–269, L274–275, L488–489, L495, L515, L648–649, L653.

## Formalization Notes

See `README.md#formalization-notes` for the complete list of compiled-source discrepancies and
their corresponding repaired statements across the formalization.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2406_18480

/-! ### Section 1: Generating-Function Formulas in Sections 2 and 3 -/

section GenFunErrata

private lemma coeff_inv_one_add_X_pow_eq {d : ℕ} (hd : 1 ≤ d) (N k : ℕ) (hk : k < d * N) :
    PowerSeries.coeff k ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ d)⁻¹) =
      PowerSeries.coeff k
        (∑ r ∈ Finset.range N, (-1 : ℚ) ^ r • (PowerSeries.X : ℚ⟦X⟧) ^ (d * r)) := by
  have hprod :
      (1 + (PowerSeries.X : ℚ⟦X⟧) ^ d) *
          (∑ r ∈ Finset.range N, (-1 : ℚ) ^ r • (PowerSeries.X : ℚ⟦X⟧) ^ (d * r)) =
        1 - (-1 : ℚ) ^ N • (PowerSeries.X : ℚ⟦X⟧) ^ (d * N) := by
    clear hk
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, mul_smul_comm, ← pow_add,
        show d + d * N = d * (N + 1) by ring, pow_succ (-1 : ℚ) N, mul_neg_one, neg_smul,
        sub_neg_eq_add]; ring
  have hcc : PowerSeries.constantCoeff (1 + (PowerSeries.X : ℚ⟦X⟧) ^ d) ≠ 0 := by
    rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]
    exact one_ne_zero
  have hinv := congrArg ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ d)⁻¹ * ·) hprod
  rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hcc, one_mul, mul_sub, mul_one, mul_smul_comm,
    mul_comm ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ d)⁻¹) ((PowerSeries.X : ℚ⟦X⟧) ^ (d * N))] at hinv
  rw [hinv, map_sub, map_smul, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hk),
    smul_zero, sub_zero]

private lemma coeff_tsum_of_coeff_eq_zero {f : ℕ → ℚ⟦X⟧}
    (hf : ∀ d m, d < m → PowerSeries.coeff d (f m) = 0) (d : ℕ) :
    PowerSeries.coeff d (∑' m : ℕ, f m) =
      ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff d (f m) := by
  let g : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (f m)
  have hsum : HasSum f g := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n; rw [PowerSeries.coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ hf n m (by rw [Finset.mem_range] at hm; omega)
  rw [hsum.tsum_eq, PowerSeries.coeff_mk]

private lemma constantCoeff_FabcSeries {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (c : ℕ) :
    PowerSeries.constantCoeff (FabcSeries ℚ a b c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, FabcSeries_def,
    coeff_tsum_of_coeff_eq_zero (fun d m hdm ↦ by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right]
      have : m ≤ a * m := Nat.le_mul_of_pos_left m ha; omega),
    Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hq : PowerSeries.constantCoeff
      (TauCeti.qPochhammer (-(PowerSeries.X : ℚ⟦X⟧) ^ (2 * 0 + b))
        ((PowerSeries.X : ℚ⟦X⟧) ^ 2) c) = 1 := by
    rw [TauCeti.qPochhammer_def, map_prod]
    exact Finset.prod_eq_one fun k _ ↦ by
      simp [show b ≠ 0 by omega]
  have h1 := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel _
    (by rw [hq]; exact one_ne_zero))
  rwa [map_mul, map_one, hq, one_mul] at h1

private lemma constantCoeff_qBinom_X_sq {n k : ℕ} (hk : k ≤ n) :
    PowerSeries.constantCoeff (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) n k) = 1 := by
  rw [QAnalogue.map_qBinom PowerSeries.constantCoeff, map_pow, PowerSeries.constantCoeff_X,
    zero_pow two_ne_zero]
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact QAnalogue.qBinom_zero_right 0 0
  | succ n ih =>
    cases k with
    | zero => exact QAnalogue.qBinom_zero_right 0 (n + 1)
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add]
      exact ih (by omega)

private lemma coeff_mul_of_vanish_below (A B : ℚ⟦X⟧) (E : ℕ)
    (hB : ∀ k < E, PowerSeries.coeff k B = 0) :
    PowerSeries.coeff E (A * B) = PowerSeries.constantCoeff A * PowerSeries.coeff E B := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, E)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro x hx hne
    have hxsum := Finset.mem_antidiagonal.mp hx
    rw [hB x.2 (by by_contra hge; exact hne (Prod.ext (by omega) (by omega))), mul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add E)) hnot

private lemma coeff_mul_sub_X_pow_eq (E₁ E₂ : ℕ) (hE : E₁ < E₂) (S : ℚ⟦X⟧)
    (hS : PowerSeries.constantCoeff S = 1) :
    PowerSeries.coeff E₁
      (Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ E₁ * S - (PowerSeries.X : ℚ⟦X⟧) ^ E₂ * S)) = 1 := by
  rw [coeff_mul_of_vanish_below _ _ E₁]
  · rw [Nat.Partition.constantCoeff_oddDistinctsSeries, one_mul, map_sub,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hS, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega), sub_zero]
  · intro k hk
    rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]

private lemma coeff_oddDistincts_mul_X_mul_qPoch1_five (a : ℕ) :
    let F : ℚ⟦X⟧ := ∑' m : ℕ, (PowerSeries.X : ℚ⟦X⟧) ^ (2 * m) *
      (TauCeti.qPochhammer (-(PowerSeries.X : ℚ⟦X⟧) ^ (a * m + 1)) ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 1)⁻¹
    let c : ℕ → ℚ := fun k ↦ ((∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
      if 2 * m + (a * m + 1) * r = k then (-1 : ℤ) ^ r else 0 : ℤ) : ℚ)
    PowerSeries.coeff 5 (Nat.Partition.oddDistinctsSeries ℚ * ((PowerSeries.X : ℚ⟦X⟧) ^ 1 * F)) =
      c 4 + c 3 + c 1 + c 0 := by
  intro F c
  have hf : ∀ k ≤ 4, PowerSeries.coeff k F = c k := by
    intro k hk; dsimp only [F, c]
    rw [coeff_tsum_of_coeff_eq_zero (fun d m hdm ↦ by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)])]
    simp_rw [show ∀ m : ℕ, TauCeti.qPochhammer (-(PowerSeries.X : ℚ⟦X⟧) ^ (a * m + 1))
      ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 1 = 1 + (PowerSeries.X : ℚ⟦X⟧) ^ (a * m + 1) from
      fun m ↦ by simp [TauCeti.qPochhammer_def]]
    rw [Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ 5)) (fun m _ hm ↦ by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by rw [Finset.mem_range] at hm; omega)])]
    push_cast; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hm : 2 * m ≤ k
    · rw [ite_eq_left hm,
        coeff_inv_one_add_X_pow_eq (d := a * m + 1) (by omega) 5 (k - 2 * m) (by omega), map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
    · rw [ite_eq_right hm]
      exact (Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right (by omega)]).symm
  obtain ⟨⟨hd0, hd1, hd2, hd3, hd4⟩, _⟩ := Nat.Partition.selfConjugate_witnesses
  have hodd : ∀ k, PowerSeries.coeff k (Nat.Partition.oddDistinctsSeries ℚ) =
      (Nat.Partition.selfConjugates k).card := fun k ↦ by
    rw [Nat.Partition.coeff_oddDistinctsSeries,
      Nat.Partition.card_selfConjugates_eq_card_oddDistincts]
  have hant : Finset.antidiagonal 5 = {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)} := by decide
  rw [PowerSeries.coeff_mul, hant]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, and_self, or_self,
    not_false_eq_true, Finset.sum_singleton, PowerSeries.coeff_X_pow_mul', hodd,
    hd0, hd1, hd2, hd3, hd4]
  norm_num [hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), hf 4 (by omega)]
  ring

/-- Exact hook-count witness `b*_1(5) = 1` and
`PowerSeries.coeff 5 (oddDistinctHookSeries ℚ 1) = 1`. -/
theorem oddDistinctHookCount_one_five :
    oddDistinctHookCount 1 5 = 1 ∧ PowerSeries.coeff 5 (oddDistinctHookSeries ℚ 1) = 1 := by
  have h5 : PowerSeries.coeff 5 (oddDistinctHookSeries ℚ 1) = 1 := by
    rw [oddDistinctHookSeries_eq_odd ℚ (by decide : Odd 1)]
    have h1 : (∑ k ∈ Finset.range ((1 + 1) / 2),
          (PowerSeries.X : ℚ⟦X⟧) ^ (1 + 4 * k ^ 2 - 2 * k) *
            QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((1 - 2 * k - 1) / 2) (2 * k) *
            FabcSeries ℚ (2 * (2 * k + 1)) 1 ((1 - 2 * k + 1) / 2)) +
        ∑ k ∈ Finset.range ((1 - 1) / 2),
          (PowerSeries.X : ℚ⟦X⟧) ^ (1 + 4 * k ^ 2 + 6 * k + 3) *
            QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((1 - 2 * k - 3) / 2) (2 * k + 1) *
            FabcSeries ℚ (2 * (2 * k + 2)) 3 ((1 - 2 * k - 1) / 2) =
        (PowerSeries.X : ℚ⟦X⟧) ^ 1 * FabcSeries ℚ 2 1 1 := by simp [Finset.range_one]
    rw [h1, FabcSeries_def, coeff_oddDistincts_mul_X_mul_qPoch1_five 2]; dsimp only
    rw [show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (2 * m + 1) * r = 4 then (-1 : ℤ) ^ r else 0) = 2 by decide,
      show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (2 * m + 1) * r = 3 then (-1 : ℤ) ^ r else 0) = -1 by decide,
      show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (2 * m + 1) * r = 1 then (-1 : ℤ) ^ r else 0) = -1 by decide,
      show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (2 * m + 1) * r = 0 then (-1 : ℤ) ^ r else 0) = 1 by decide]
    norm_num
  refine ⟨?_, h5⟩
  rw [coeff_oddDistinctHookSeries] at h5; exact_mod_cast h5

/-- Companion disproof for the `(-q^{m+1}; q^2)_...` denominator shift at `t = 1` (`Odd 1`):
replacing `(-X^{2m+1}; X^2)_1` by `(-X^{m+1}; X^2)_1` gives `[X^5]` coefficient `0 ≠ 1`. -/
theorem bgenfun_odd_denom_shift_counterexample :
    let printedSeries : ℚ⟦X⟧ :=
      Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 1 * QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 0 0 *
          ∑' m : ℕ, (PowerSeries.X : ℚ⟦X⟧) ^ (2 * m) *
            (TauCeti.qPochhammer (-(PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))
              ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 1)⁻¹)
    PowerSeries.coeff 5 printedSeries = 0 ∧ oddDistinctHookSeries ℚ 1 ≠ printedSeries := by
  intro printedSeries
  have hcoeff : PowerSeries.coeff 5 printedSeries = 0 := by
    dsimp only [printedSeries]
    rw [QAnalogue.qBinom_zero_right, mul_one]
    have hrewrite :
        (∑' m : ℕ, (PowerSeries.X : ℚ⟦X⟧) ^ (2 * m) *
          (TauCeti.qPochhammer (-(PowerSeries.X : ℚ⟦X⟧) ^ (m + 1))
            ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 1)⁻¹) =
        ∑' m : ℕ, (PowerSeries.X : ℚ⟦X⟧) ^ (2 * m) *
          (TauCeti.qPochhammer (-(PowerSeries.X : ℚ⟦X⟧) ^ (1 * m + 1))
            ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 1)⁻¹ := by
      refine tsum_congr fun m ↦ ?_; rw [one_mul]
    rw [hrewrite, coeff_oddDistincts_mul_X_mul_qPoch1_five 1]; dsimp only
    rw [show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (1 * m + 1) * r = 4 then (-1 : ℤ) ^ r else 0) = 1 by decide,
      show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (1 * m + 1) * r = 3 then (-1 : ℤ) ^ r else 0) = -1 by decide,
      show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (1 * m + 1) * r = 1 then (-1 : ℤ) ^ r else 0) = -1 by decide,
      show (∑ m ∈ Finset.range 5, ∑ r ∈ Finset.range 5,
          if 2 * m + (1 * m + 1) * r = 0 then (-1 : ℤ) ^ r else 0) = 1 by decide]
    norm_num
  refine ⟨hcoeff, fun heq ↦ ?_⟩
  have h1 := oddDistinctHookCount_one_five.2; rw [heq, hcoeff] at h1; norm_num at h1

/-- Companion disproof for the `t + 4k^2 - 4k` exponent typo at `t = 7` (`Odd 7`):
`PowerSeries.coeff 7` of the true series is `1`, whereas replacing `t + 4k^2 - 2k` by
`t + 4k^2 - 4k` gives `2`. -/
theorem bgenfun_odd_exponent_counterexample :
    let printedOdd7 : ℚ⟦X⟧ :=
      Nat.Partition.oddDistinctsSeries ℚ *
        ((∑ k ∈ Finset.range 2,
            (PowerSeries.X : ℚ⟦X⟧) ^ (7 + 4 * k ^ 2 - 4 * k) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((7 - 2 * k - 1) / 2) (2 * k) *
              FabcSeries ℚ (2 * (2 * k + 1)) 1 ((7 - 2 * k + 1) / 2)) +
          ∑ k ∈ Finset.range 1,
            (PowerSeries.X : ℚ⟦X⟧) ^ (7 + 4 * k ^ 2 + 6 * k + 3) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((7 - 2 * k - 3) / 2) (2 * k + 1) *
              FabcSeries ℚ (2 * (2 * k + 2)) 3 ((7 - 2 * k - 1) / 2))
    PowerSeries.coeff 7 (oddDistinctHookSeries ℚ 7) = 1 ∧
      PowerSeries.coeff 7 printedOdd7 = 2 ∧
      oddDistinctHookSeries ℚ 7 ≠ printedOdd7 := by
  intro printedOdd7
  have hcc1 : PowerSeries.constantCoeff
      (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 0 * FabcSeries ℚ 2 1 4) = 1 := by
    rw [map_mul, constantCoeff_qBinom_X_sq (by omega),
      constantCoeff_FabcSeries (by omega) le_rfl 4, mul_one]
  have hcc2 : PowerSeries.constantCoeff
      (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 2 * FabcSeries ℚ 6 1 3) = 1 := by
    rw [map_mul, constantCoeff_qBinom_X_sq le_rfl,
      constantCoeff_FabcSeries (by omega) le_rfl 3, mul_one]
  let S₁ : ℚ⟦X⟧ := QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 0 * FabcSeries ℚ 2 1 4
  let S₂ : ℚ⟦X⟧ := QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 2 * FabcSeries ℚ 6 1 3
  let S₃ : ℚ⟦X⟧ := QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 1 * FabcSeries ℚ 4 3 3
  have hvan : ∀ k < 7, PowerSeries.coeff k
      ((PowerSeries.X : ℚ⟦X⟧) ^ 7 * S₁ + (PowerSeries.X : ℚ⟦X⟧) ^ 9 * S₂ +
        (PowerSeries.X : ℚ⟦X⟧) ^ 10 * S₃) = 0 := fun k hk ↦ by
    rw [map_add, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega)]; norm_num
  have htrue : PowerSeries.coeff 7 (oddDistinctHookSeries ℚ 7) = 1 := by
    have hseries : oddDistinctHookSeries ℚ 7 = Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 7 * S₁ + (PowerSeries.X : ℚ⟦X⟧) ^ 9 * S₂ +
          (PowerSeries.X : ℚ⟦X⟧) ^ 10 * S₃) := by
      rw [oddDistinctHookSeries_eq_odd ℚ (by decide : Odd 7)]
      refine congrArg (Nat.Partition.oddDistinctsSeries ℚ * ·) ?_
      dsimp only [S₁, S₂, S₃]
      rw [show (7 + 5) / 6 = 2 by decide, show (7 + 1) / 6 = 1 by decide]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv]
    rw [hseries,
      coeff_mul_of_vanish_below _ _ 7 hvan, Nat.Partition.constantCoeff_oddDistinctsSeries, one_mul,
      map_add, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hcc1, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega), PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]; norm_num
  have hprint : PowerSeries.coeff 7 printedOdd7 = 2 := by
    have hseries : printedOdd7 = Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 7 * S₁ + (PowerSeries.X : ℚ⟦X⟧) ^ 7 * S₂ +
          (PowerSeries.X : ℚ⟦X⟧) ^ 10 * S₃) := by
      dsimp only [printedOdd7, S₁, S₂, S₃]
      refine congrArg (Nat.Partition.oddDistinctsSeries ℚ * ·) ?_
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv]
    rw [hseries,
      coeff_mul_of_vanish_below _ _ 7 fun k hk ↦ by
        rw [map_add, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
          PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega)]; norm_num,
      Nat.Partition.constantCoeff_oddDistinctsSeries, one_mul, map_add, map_add,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hcc1, PowerSeries.coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hcc2,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]; norm_num
  refine ⟨htrue, hprint, fun heq ↦ ?_⟩
  rw [heq, hprint] at htrue; norm_num at htrue

/-- Companion disproof for the `t + 4k^2 + 4k` exponent typo in the first sum at `t = 10`
(`2 ≤ 10`, `Even 10`): the printed series differs from `oddDistinctHookSeries ℚ 10` at
`[X^{16}]`. -/
theorem bgenfun_even_first_exponent_counterexample :
    let printedEven10 : ℚ⟦X⟧ :=
      Nat.Partition.oddDistinctsSeries ℚ *
        ((∑ k ∈ Finset.range 2,
            (PowerSeries.X : ℚ⟦X⟧) ^ (10 + 4 * k ^ 2 + 4 * k) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((10 - 2 * k - 2) / 2) (2 * k + 1) *
              FabcSeries ℚ (2 * (2 * k + 2)) 1 ((10 - 2 * k) / 2)) +
          ∑ k ∈ Finset.range 2,
            (PowerSeries.X : ℚ⟦X⟧) ^ (10 + 4 * k ^ 2 + 2 * k + 1) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((10 - 2 * k - 2) / 2) (2 * k) *
              FabcSeries ℚ (2 * (2 * k + 1)) 3 ((10 - 2 * k) / 2))
    PowerSeries.coeff 16 (oddDistinctHookSeries ℚ 10 - printedEven10) = 1 ∧
      oddDistinctHookSeries ℚ 10 ≠ printedEven10 := by
  intro printedEven10
  have hcc : PowerSeries.constantCoeff
      (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 3 * FabcSeries ℚ 8 1 4) = 1 := by
    rw [map_mul, constantCoeff_qBinom_X_sq le_rfl,
      constantCoeff_FabcSeries (by omega) le_rfl 4, mul_one]
  have hc16 : PowerSeries.coeff 16 (oddDistinctHookSeries ℚ 10 - printedEven10) = 1 := by
    rw [show oddDistinctHookSeries ℚ 10 - printedEven10 = Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 16 *
            (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 3 * FabcSeries ℚ 8 1 4) -
          (PowerSeries.X : ℚ⟦X⟧) ^ 18 *
            (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 3 * FabcSeries ℚ 8 1 4)) by
      rw [oddDistinctHookSeries_eq_even ℚ (by decide : 2 ≤ 10) (by decide : Even 10)]
      dsimp only [printedEven10]
      simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]; norm_num; ring]
    exact coeff_mul_sub_X_pow_eq 16 18 (by omega) _ hcc
  refine ⟨hc16, fun heq ↦ ?_⟩
  rw [heq, sub_self, map_zero] at hc16; norm_num at hc16

/-- Companion disproof for the `t + 4k^2 + 4k + 1` exponent typo in the second sum at `t = 8`
(`2 ≤ 8`, `Even 8`): the printed series differs from `oddDistinctHookSeries ℚ 8` at `[X^{15}]`. -/
theorem bgenfun_even_second_exponent_counterexample :
    let printedEven8 : ℚ⟦X⟧ :=
      Nat.Partition.oddDistinctsSeries ℚ *
        ((∑ k ∈ Finset.range 1,
            (PowerSeries.X : ℚ⟦X⟧) ^ (8 + 4 * k ^ 2 + 2 * k) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((8 - 2 * k - 2) / 2) (2 * k + 1) *
              FabcSeries ℚ (2 * (2 * k + 2)) 1 ((8 - 2 * k) / 2)) +
          ∑ k ∈ Finset.range 2,
            (PowerSeries.X : ℚ⟦X⟧) ^ (8 + 4 * k ^ 2 + 4 * k + 1) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((8 - 2 * k - 2) / 2) (2 * k) *
              FabcSeries ℚ (2 * (2 * k + 1)) 3 ((8 - 2 * k) / 2))
    PowerSeries.coeff 15 (oddDistinctHookSeries ℚ 8 - printedEven8) = 1 ∧
      oddDistinctHookSeries ℚ 8 ≠ printedEven8 := by
  intro printedEven8
  have hcc : PowerSeries.constantCoeff
      (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 2 * FabcSeries ℚ 6 3 3) = 1 := by
    rw [map_mul, constantCoeff_qBinom_X_sq le_rfl,
      constantCoeff_FabcSeries (by omega) (by omega) 3, mul_one]
  have hc15 : PowerSeries.coeff 15 (oddDistinctHookSeries ℚ 8 - printedEven8) = 1 := by
    rw [show oddDistinctHookSeries ℚ 8 - printedEven8 = Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 15 *
            (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 2 * FabcSeries ℚ 6 3 3) -
          (PowerSeries.X : ℚ⟦X⟧) ^ 17 *
            (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 2 * FabcSeries ℚ 6 3 3)) by
      rw [oddDistinctHookSeries_eq_even ℚ (by decide : 2 ≤ 8) (by decide : Even 8)]
      dsimp only [printedEven8]
      simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]; norm_num; ring]
    exact coeff_mul_sub_X_pow_eq 15 17 (by omega) _ hcc
  refine ⟨hc15, fun heq ↦ ?_⟩
  rw [heq, sub_self, map_zero] at hc15; norm_num at hc15

/-- Companion disproof for the `t + k^2 + 6k + 3` exponent typo in the second sum for odd `t` at
`t = 11` (`Odd 11`): replacing `t + 4k^2 + 6k + 3` by `t + k^2 + 6k + 3` changes `[X^{21}]` by
`1`. -/
theorem lt_odd_second_sum_exponent_counterexample :
    let printedOdd11SecondExp : ℚ⟦X⟧ :=
      Nat.Partition.oddDistinctsSeries ℚ *
        ((∑ k ∈ Finset.range 2,
            (PowerSeries.X : ℚ⟦X⟧) ^ (11 + 4 * k ^ 2 - 2 * k) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((11 - 2 * k - 1) / 2) (2 * k) *
              FabcSeries ℚ (2 * (2 * k + 1)) 1 ((11 - 2 * k + 1) / 2)) +
          ∑ k ∈ Finset.range 2,
            (PowerSeries.X : ℚ⟦X⟧) ^ (11 + k ^ 2 + 6 * k + 3) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((11 - 2 * k - 3) / 2) (2 * k + 1) *
              FabcSeries ℚ (2 * (2 * k + 2)) 3 ((11 - 2 * k - 1) / 2))
    PowerSeries.coeff 21 (oddDistinctHookSeries ℚ 11 - printedOdd11SecondExp) = -1 ∧
      oddDistinctHookSeries ℚ 11 ≠ printedOdd11SecondExp := by
  intro printedOdd11SecondExp
  have hcc : PowerSeries.constantCoeff
      (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 3 * FabcSeries ℚ 8 3 4) = 1 := by
    rw [map_mul, constantCoeff_qBinom_X_sq le_rfl,
      constantCoeff_FabcSeries (by omega) (by omega) 4, mul_one]
  have hc21 : PowerSeries.coeff 21 (oddDistinctHookSeries ℚ 11 - printedOdd11SecondExp) = -1 := by
    have hdiff : printedOdd11SecondExp - oddDistinctHookSeries ℚ 11 =
        Nat.Partition.oddDistinctsSeries ℚ *
          ((PowerSeries.X : ℚ⟦X⟧) ^ 21 *
              (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 3 * FabcSeries ℚ 8 3 4) -
            (PowerSeries.X : ℚ⟦X⟧) ^ 24 *
              (QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 3 3 * FabcSeries ℚ 8 3 4)) := by
      rw [oddDistinctHookSeries_eq_odd ℚ (by decide : Odd 11)]
      dsimp only [printedOdd11SecondExp]
      simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add]; norm_num; ring
    have h1 := coeff_mul_sub_X_pow_eq 21 24 (by omega) _ hcc
    rw [← hdiff, map_sub] at h1
    linarith [show PowerSeries.coeff 21 (oddDistinctHookSeries ℚ 11 - printedOdd11SecondExp) =
      PowerSeries.coeff 21 (oddDistinctHookSeries ℚ 11) -
        PowerSeries.coeff 21 printedOdd11SecondExp by rw [map_sub]]
  refine ⟨hc21, fun heq ↦ ?_⟩
  rw [heq, sub_self, map_zero] at hc21; norm_num at hc21

/-- Companion disproof for the `q`-binomial lower-index typo in the first even-`t` sum of
`\eqref{Lt}` (`main.tex` L648) at `t = 6, k = 0`: printing `\binom{(t-2k-2)/2}{2k}_{q^2}` instead
of `\binom{(t-2k-2)/2}{2k+1}_{q^2}` omits `q^2` from `1 + q^2` and changes `[X^8]` by `1`. -/
theorem lt_even_first_qbinom_counterexample :
    let printedEven6Lt : ℚ⟦X⟧ :=
      Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 6 *
            QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 0 * FabcSeries ℚ 4 1 3 +
          (PowerSeries.X : ℚ⟦X⟧) ^ 7 *
            QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 0 * FabcSeries ℚ 2 3 3)
    QAnalogue.qBinom (1 : ℚ) 2 0 ≠ QAnalogue.qBinom (1 : ℚ) 2 1 ∧
      PowerSeries.coeff 8 (oddDistinctHookSeries ℚ 6 - printedEven6Lt) = 1 ∧
      oddDistinctHookSeries ℚ 6 ≠ printedEven6Lt := by
  intro printedEven6Lt
  have hqb_ne : QAnalogue.qBinom (1 : ℚ) 2 0 ≠ QAnalogue.qBinom (1 : ℚ) 2 1 := by
    rw [QAnalogue.qBinom_one_left, QAnalogue.qBinom_one_left]; norm_num
  have hqb21 : QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 1 =
      1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2 := by
    rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self, QAnalogue.qBinom_zero_right]; ring
  have hdiff : oddDistinctHookSeries ℚ 6 - printedEven6Lt =
      Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 8 * FabcSeries ℚ 4 1 3) := by
    rw [oddDistinctHookSeries_eq_even ℚ (by decide : 2 ≤ 6) (by decide : Even 6)]
    dsimp only [printedEven6Lt]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, mul_zero, add_zero, tsub_zero, QAnalogue.qBinom_zero_right,
      hqb21]
    ring
  have hc8 : PowerSeries.coeff 8 (oddDistinctHookSeries ℚ 6 - printedEven6Lt) = 1 := by
    rw [hdiff, mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      Nat.Partition.constantCoeff_oddDistinctsSeries,
      constantCoeff_FabcSeries (by omega) (by omega) 3, mul_one]
  refine ⟨hqb_ne, hc8, fun heq ↦ ?_⟩
  rw [heq, sub_self, map_zero] at hc8; norm_num at hc8

/-- Companion disproof for the `q`-binomial index typo in the second odd-`t` sum of `\eqref{Lt}`
(`main.tex` L649) at `t = 7, k = 0`: `(7 - 2 * 0 - 2) = 5` is odd (non-integral `(t-2k-2)/2`), and
using `⌊5 / 2⌋ = 2` with lower index `2k = 0` instead of `2k + 1 = 1` changes `[X^{12}]` by `1`. -/
theorem lt_odd_second_qbinom_counterexample :
    let printedOdd7Lt : ℚ⟦X⟧ :=
      Nat.Partition.oddDistinctsSeries ℚ *
        ((∑ k ∈ Finset.range 2,
            (PowerSeries.X : ℚ⟦X⟧) ^ (7 + 4 * k ^ 2 - 2 * k) *
              QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((7 - 2 * k - 1) / 2) (2 * k) *
              FabcSeries ℚ (2 * (2 * k + 1)) 1 ((7 - 2 * k + 1) / 2)) +
          (PowerSeries.X : ℚ⟦X⟧) ^ 10 *
            QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) ((7 - 2) / 2) 0 *
            FabcSeries ℚ 4 3 3)
    ¬ (2 ∣ (7 - 2 : ℕ)) ∧
      PowerSeries.coeff 12 (oddDistinctHookSeries ℚ 7 - printedOdd7Lt) = 1 ∧
      oddDistinctHookSeries ℚ 7 ≠ printedOdd7Lt := by
  intro printedOdd7Lt
  have hqb21 : QAnalogue.qBinom ((PowerSeries.X : ℚ⟦X⟧) ^ 2) 2 1 =
      1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2 := by
    rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self, QAnalogue.qBinom_zero_right]; ring
  have hdiff : oddDistinctHookSeries ℚ 7 - printedOdd7Lt =
      Nat.Partition.oddDistinctsSeries ℚ *
        ((PowerSeries.X : ℚ⟦X⟧) ^ 12 * FabcSeries ℚ 4 3 3) := by
    rw [oddDistinctHookSeries_eq_odd ℚ (by decide : Odd 7)]
    dsimp only [printedOdd7Lt]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, mul_zero, add_zero, tsub_zero, QAnalogue.qBinom_zero_right,
      hqb21]
    ring
  have hc12 : PowerSeries.coeff 12 (oddDistinctHookSeries ℚ 7 - printedOdd7Lt) = 1 := by
    rw [hdiff, mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      Nat.Partition.constantCoeff_oddDistinctsSeries,
      constantCoeff_FabcSeries (by omega) (by omega) 3, mul_one]
  refine ⟨by decide, hc12, fun heq ↦ ?_⟩
  rw [heq, sub_self, map_zero] at hc12; norm_num at hc12

/-- Companion disproof for the finite upper summation limit `n` printed in `\eqref{andrewslike}`
(`main.tex` L653): at `m = 0, n = 1, q = 1 / 2`, `1 / (-q; q^2)_1 = 2 / 3`, whereas the printed
finite sum `∑ j ≤ 1, qBinom (q^2) (1 + j - 1) j * (-q)^j` evaluates to `1 / 2`. -/
theorem andrewslike_finite_sum_counterexample :
    let q : ℝ := 1 / 2
    (TauCeti.qPochhammer (-(q ^ (2 * 0 + 1))) (q ^ 2) 1)⁻¹ = 2 / 3 ∧
      (∑ j ∈ Finset.range (1 + 1),
        QAnalogue.qBinom (q ^ 2) (1 + j - 1) j * (-(q ^ (2 * 0 + 1))) ^ j) = 1 / 2 ∧
      (TauCeti.qPochhammer (-(q ^ (2 * 0 + 1))) (q ^ 2) 1)⁻¹ ≠
        ∑ j ∈ Finset.range (1 + 1),
          QAnalogue.qBinom (q ^ 2) (1 + j - 1) j * (-(q ^ (2 * 0 + 1))) ^ j := by
  intro q
  have hlhs : (TauCeti.qPochhammer (-(q ^ (2 * 0 + 1))) (q ^ 2) 1)⁻¹ = 2 / 3 := by
    dsimp only [q]
    rw [TauCeti.qPochhammer_one]
    norm_num
  have hrhs : (∑ j ∈ Finset.range (1 + 1),
      QAnalogue.qBinom (q ^ 2) (1 + j - 1) j * (-(q ^ (2 * 0 + 1))) ^ j) = 1 / 2 := by
    dsimp only [q]
    simp [Finset.sum_range_succ]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end GenFunErrata

/-! ### Section 2: Odd-`t` Laurent Expansion (`\eqref{laur}`, L515) -/

section LaurentErrata

/-- Companion disproof for the odd-`t` Laurent expansion at `t = 1`: omitting `-t^2 z^2 / 16`
leaves a quadratic remainder whose quotient by `z^2` tends to `-1 / 16 ≠ 0` as `z = r → 0⁺`,
disproving the printed `O(‖z‖ ^ 6)` remainder in the right half-plane. -/
theorem laur_odd_missing_quadratic_term :
    Filter.Tendsto
      (fun r : ℝ ↦
        (scHookRatio 1 (Complex.exp (-(r : ℂ))) -
          (1 / (2 * (r : ℂ)) + (1 / 4 - 1 / 2) + (r : ℂ) / 6 -
            (r : ℂ) ^ 3 / 90 + (r : ℂ) ^ 4 / 96 + (r : ℂ) ^ 5 / 945)) / (r : ℂ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 16 : ℂ))) ∧
    ¬ ((fun z : ℂ ↦
          scHookRatio 1 (Complex.exp (-z)) -
            (1 / (2 * z) + (1 / 4 - (1 : ℂ) / 2) + (1 : ℂ) ^ 2 * z / 6 -
              (1 : ℂ) ^ 4 * z ^ 3 / 90 + (1 : ℂ) ^ 4 * z ^ 4 / 96 + (1 : ℂ) ^ 6 * z ^ 5 / 945))
        =O[𝓝[{z : ℂ | 0 < z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ 6) := by
  have hof : Filter.Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 < z.re}] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with r hr; simpa using hr)
  let fTrue : ℂ → ℂ := fun z ↦
    scHookRatio 1 (Complex.exp (-z)) -
      (1 / (2 * z) + (1 / 4 - ((1 : ℕ) : ℂ) / 2) + ((1 : ℕ) : ℂ) ^ 2 * z / 6 -
        ((1 : ℕ) : ℂ) ^ 2 * z ^ 2 / 16 - ((1 : ℕ) : ℂ) ^ 4 * z ^ 3 / 90 +
        ((1 : ℕ) : ℂ) ^ 4 * z ^ 4 / 96 + ((1 : ℕ) : ℂ) ^ 6 * z ^ 5 / 945)
  have h4 : ∀ C : ℝ, Filter.Tendsto (fun r : ℝ ↦ max C 0 * r ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    fun C ↦ by
      have hc : Continuous (fun r : ℝ ↦ max C 0 * r ^ 4) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hquot_zero :
      Filter.Tendsto (fun r : ℝ ↦ fTrue (r : ℂ) / (r : ℂ) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨C, hC⟩ := ((scHookRatio_laurent_odd (by decide : Odd 1)).comp_tendsto hof).bound
    refine squeeze_zero_norm' ?_ (h4 C)
    filter_upwards [hC, self_mem_nhdsWithin] with r hr hpos
    have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hpos
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos)]
    rw [Function.comp_apply, Function.comp_apply, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hpos), Real.norm_of_nonneg (pow_nonneg (le_of_lt hpos) 6)] at hr
    calc ‖fTrue (r : ℂ)‖ / r ^ 2 ≤ (C * r ^ 6) / r ^ 2 :=
          div_le_div_of_nonneg_right hr (sq_nonneg r)
      _ ≤ (max C 0 * r ^ 6) / r ^ 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (le_of_lt hpos) 6))
          (sq_nonneg r)
      _ = max C 0 * r ^ 4 := by field_simp [hr0]
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦
        (scHookRatio 1 (Complex.exp (-(r : ℂ))) -
          (1 / (2 * (r : ℂ)) + (1 / 4 - 1 / 2) + (r : ℂ) / 6 -
            (r : ℂ) ^ 3 / 90 + (r : ℂ) ^ 4 / 96 + (r : ℂ) ^ 5 / 945)) / (r : ℂ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 16 : ℂ))) := by
    rw [show (-(1 / 16 : ℂ)) = 0 - 1 / 16 by norm_num]
    refine (hquot_zero.sub_const (1 / 16 : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    dsimp only [fTrue]; push_cast; field_simp [hr0]; ring
  refine ⟨hlim, fun hprintO ↦ ?_⟩
  obtain ⟨C, hC⟩ := (hprintO.comp_tendsto hof).bound
  have hquot_print :
      Filter.Tendsto
        (fun r : ℝ ↦
          (scHookRatio 1 (Complex.exp (-(r : ℂ))) -
            (1 / (2 * (r : ℂ)) + (1 / 4 - 1 / 2) + (r : ℂ) / 6 -
              (r : ℂ) ^ 3 / 90 + (r : ℂ) ^ 4 / 96 + (r : ℂ) ^ 5 / 945)) / (r : ℂ) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (h4 C)
    filter_upwards [hC, self_mem_nhdsWithin] with r hr hpos
    have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hpos
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos)]
    rw [Function.comp_apply, Function.comp_apply, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hpos), Real.norm_of_nonneg (pow_nonneg (le_of_lt hpos) 6)] at hr
    have hr' : ‖scHookRatio 1 (Complex.exp (-(r : ℂ))) -
        (1 / (2 * (r : ℂ)) + (1 / 4 - 1 / 2) + (r : ℂ) / 6 -
          (r : ℂ) ^ 3 / 90 + (r : ℂ) ^ 4 / 96 + (r : ℂ) ^ 5 / 945)‖ ≤ C * r ^ 6 := by
      simpa only [one_pow, one_mul] using hr
    calc ‖scHookRatio 1 (Complex.exp (-(r : ℂ))) -
          (1 / (2 * (r : ℂ)) + (1 / 4 - 1 / 2) + (r : ℂ) / 6 -
            (r : ℂ) ^ 3 / 90 + (r : ℂ) ^ 4 / 96 + (r : ℂ) ^ 5 / 945)‖ / r ^ 2
        ≤ (C * r ^ 6) / r ^ 2 := div_le_div_of_nonneg_right hr' (sq_nonneg r)
      _ ≤ (max C 0 * r ^ 6) / r ^ 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (le_of_lt hpos) 6))
          (sq_nonneg r)
      _ = max C 0 * r ^ 4 := by field_simp [hr0]
  have heq := tendsto_nhds_unique hlim hquot_print; norm_num at heq

end LaurentErrata

end Papers.arxiv_2406_18480

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "The Proportion of
   Irreducible p-adic Polynomials", arXiv:2408.10534, https://arxiv.org/abs/2408.10534. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2408_10534.HenselBridges
public import Papers.arxiv_2408_10534.PreliminaryBounds
public import Papers.arxiv_2408_10534.QuarticHenselClaims
public import Papers.arxiv_2408_10534.SlopeHalfCounting

/-!
# Ambiguous-Locus Congruence Lemmas for Slope-`-1/2` Quartics

This helper module proves the `p`-adic congruence lemmas characterizing membership and
non-membership in the ambiguous locus `ambigSlopeSet p j` (where `X^4 + c₂ X^2 + c₁ X + c₀` is
congruent modulo `p^j` to `(X^2 + p A)^2`) for `Papers.arxiv_2408_10534.SlopeHalfQuartics`.

## Source correspondence

* `new.tex` (`\label{lemmaSlope0.5}`, precision stratification of
  `(X^2 + p A)^2 - p^2 (B X + C)^2` modulo `p^{2k+3}` and `p^{2k+4}`):
  `ambigSlopeSet`, `ambigSlopeSet_antitone`, `ambigSlopeSet_of_dvd_BC`,
  `not_mem_ambigSlopeSet_case1`, `ambigSlopeSet_add_four_of_dvd_BC`,
  `not_mem_ambigSlopeSet_case2`, `dvd_BC_of_mem_ambigSlopeSet_even`,
  `dvd_BC_of_mem_ambigSlopeSet_odd`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2408_10534

open SlopeHalfCounting

/-- The ambiguous locus at precision `p^j`: traceless quartics congruent modulo `p^j` to
`(X^2 + p A)^2 = quarticDiffSqPoly p 0 A 0 0` for some `p`-adic unit `A`. -/
def ambigSlopeSet (p j : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  {c | ∃ A : ℤ_[p], ¬ (p : ℤ_[p]) ∣ A ∧
    (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow j) =
      (quarticDiffSqPoly p 0 A 0 0).map (PadicInt.toZModPow j)}

/-- Antitonicity of `ambigSlopeSet p`: higher congruence precision implies lower precision. -/
theorem ambigSlopeSet_antitone {p m n : ℕ} [Fact p.Prime] (h : m ≤ n) :
    ambigSlopeSet p n ⊆ ambigSlopeSet p m := by
  rintro c ⟨A, hA, hpoly⟩
  refine ⟨A, hA, ?_⟩
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← Polynomial.map_map, ← Polynomial.map_map,
    hpoly]

private theorem toZModPow_eq_iff {p : ℕ} [Fact p.Prime] (m : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔ (p : ℤ_[p]) ^ m ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

/-- If `c` is congruent mod `p ^ (2 * k + 3)` to `quarticDiffSqPoly p 0 A B C'` with `p ∤ A`,
`p ^ k ∣ B`, and `p ^ (k + 1) ∣ C'`, then `c ∈ ambigSlopeSet p (2 * k + 3)`. -/
theorem ambigSlopeSet_of_dvd_BC {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : Fin 3 → ℤ_[p]) (k : ℕ) {A B C' : ℤ_[p]} (hA : ¬ (p : ℤ_[p]) ∣ A)
    (hB : (p : ℤ_[p]) ^ k ∣ B) (hC : (p : ℤ_[p]) ^ (k + 1) ∣ C')
    (hcongr : (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * k + 3))) :
    c ∈ ambigSlopeSet p (2 * k + 3) := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨c₁, rfl⟩ := hC
  set A' : ℤ_[p] := A - (p : ℤ_[p]) ^ (2 * k + 1) * b ^ 2 * Ring.inverse (2 : ℤ_[p])
  have hA' : ¬ (p : ℤ_[p]) ∣ A' := by
    intro hdvd
    apply hA
    have hsub : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (2 * k + 1) * b ^ 2 * Ring.inverse (2 : ℤ_[p]) := by
      rw [show (p : ℤ_[p]) ^ (2 * k + 1) = (p : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k) by
        rw [← pow_succ']]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    simpa [A'] using dvd_add hdvd hsub
  refine ⟨A', hA', ?_⟩
  rw [tracelessMonicOfCoeff_four_map_eq_diffSq_iff] at hcongr ⊢
  obtain ⟨h0, h1, h2⟩ := hcongr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  have h2_inv : 2 * Ring.inverse (2 : ℤ_[p]) = 1 :=
    mul_comm (Ring.inverse (2 : ℤ_[p])) 2 ▸
      Ring.inverse_mul_cancel (2 : ℤ_[p]) (isUnit_two_padicInt hp2)
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, toZModPow_eq_iff]
    have hsq : A' ^ 2 =
        A ^ 2 - (p : ℤ_[p]) ^ (2 * k + 1) * (2 * A * b ^ 2 * Ring.inverse (2 : ℤ_[p])) +
          (p : ℤ_[p]) ^ (4 * k + 2) * (b ^ 4 * (Ring.inverse (2 : ℤ_[p])) ^ 2) := by
      dsimp only [A']
      have hpow : ((p : ℤ_[p]) ^ (2 * k + 1)) ^ 2 = (p : ℤ_[p]) ^ (4 * k + 2) := by
        rw [← pow_mul, show (2 * k + 1) * 2 = 4 * k + 2 by omega]
      linear_combination (b ^ 2 * Ring.inverse (2 : ℤ_[p])) ^ 2 * hpow
    have hk2 : ((p : ℤ_[p]) ^ (k + 1)) ^ 2 = (p : ℤ_[p]) ^ (2 * k + 2) := by
      rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    rw [hsq]
    have hdiff : (p : ℤ_[p]) ^ 2 * (A ^ 2 - ((p : ℤ_[p]) ^ (k + 1) * c₁) ^ 2) -
        (p : ℤ_[p]) ^ 2 * (A ^ 2 -
          (p : ℤ_[p]) ^ (2 * k + 1) * (2 * A * b ^ 2 * Ring.inverse (2 : ℤ_[p])) +
          (p : ℤ_[p]) ^ (4 * k + 2) * (b ^ 4 * (Ring.inverse (2 : ℤ_[p])) ^ 2)) =
        (p : ℤ_[p]) ^ (2 * k + 3) * (2 * A * b ^ 2 * Ring.inverse (2 : ℤ_[p]) -
          p * c₁ ^ 2 - (p : ℤ_[p]) ^ (2 * k + 1) * b ^ 4 * (Ring.inverse (2 : ℤ_[p])) ^ 2) := by
      have hp1 : (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ (2 * k + 1) = (p : ℤ_[p]) ^ (2 * k + 3) := by
        rw [← pow_add, show 2 + (2 * k + 1) = 2 * k + 3 by omega]
      have hp2' : (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ (2 * k + 2) = (p : ℤ_[p]) ^ (2 * k + 3) * p := by
        rw [← pow_add, show 2 + (2 * k + 2) = (2 * k + 3) + 1 by omega, pow_succ]
      have hp3 : (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ (4 * k + 2) =
          (p : ℤ_[p]) ^ (2 * k + 3) * (p : ℤ_[p]) ^ (2 * k + 1) := by
        rw [← pow_add, ← pow_add, show 2 + (4 * k + 2) = (2 * k + 3) + (2 * k + 1) by omega]
      calc (p : ℤ_[p]) ^ 2 * (A ^ 2 - ((p : ℤ_[p]) ^ (k + 1) * c₁) ^ 2) -
            (p : ℤ_[p]) ^ 2 * (A ^ 2 -
              (p : ℤ_[p]) ^ (2 * k + 1) * (2 * A * b ^ 2 * Ring.inverse (2 : ℤ_[p])) +
              (p : ℤ_[p]) ^ (4 * k + 2) * (b ^ 4 * (Ring.inverse (2 : ℤ_[p])) ^ 2))
          = (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ (2 * k + 1) *
              (2 * A * b ^ 2 * Ring.inverse (2 : ℤ_[p])) -
            (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (k + 1)) ^ 2 * c₁ ^ 2 -
            (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ (4 * k + 2) *
              (b ^ 4 * (Ring.inverse (2 : ℤ_[p])) ^ 2) := by ring
        _ = (p : ℤ_[p]) ^ (2 * k + 3) * (2 * A * b ^ 2 * Ring.inverse (2 : ℤ_[p]) -
              p * c₁ ^ 2 -
              (p : ℤ_[p]) ^ (2 * k + 1) * b ^ 4 * (Ring.inverse (2 : ℤ_[p])) ^ 2) := by
            rw [hp1, hk2, hp2', hp3]
            ring
    rw [hdiff]
    exact dvd_mul_right _ _
  · rw [h1, toZModPow_eq_iff]
    have hdiff : -2 * (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) *
        ((p : ℤ_[p]) ^ (k + 1) * c₁) - 0 = (p : ℤ_[p]) ^ (2 * k + 3) * (-2 * b * c₁) := by
      rw [show 2 * k + 3 = 2 + k + (k + 1) by omega, pow_add, pow_add]
      ring
    rw [hdiff]
    exact dvd_mul_right _ _
  · rw [h2]
    congr 1
    dsimp only [A']
    have hp_exp : (p : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k + 1) =
        (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_succ', show (2 * k + 1) + 1 = 2 + k * 2 by omega]
    calc 2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) ^ 2
        = 2 * (p : ℤ_[p]) * A -
            (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k) ^ 2 * b ^ 2 * (2 * Ring.inverse (2 : ℤ_[p])) := by
          rw [h2_inv, mul_one]; ring
      _ = 2 * (p : ℤ_[p]) *
            (A - (p : ℤ_[p]) ^ (2 * k + 1) * b ^ 2 * Ring.inverse (2 : ℤ_[p])) := by
          rw [← hp_exp]; ring

/-- If `c` is congruent mod `p ^ (2 * k + 3)` to `quarticDiffSqPoly p 0 A B C'` in Case 1
(`p ^ k ∣ B, C'` and `p ^ (k + 1) ∤ C'`), then `c ∉ ambigSlopeSet p (2 * k + 3)`. -/
theorem not_mem_ambigSlopeSet_case1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : Fin 3 → ℤ_[p]) (k : ℕ) {A B C' : ℤ_[p]}
    (hB : (p : ℤ_[p]) ^ k ∣ B) (hC : (p : ℤ_[p]) ^ k ∣ C')
    (hC_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ C')
    (hcongr : (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * k + 3))) :
    c ∉ ambigSlopeSet p (2 * k + 3) := by
  rintro ⟨A', _, hA'⟩
  have hpoly : (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDiffSqPoly p 0 A' 0 0).map (PadicInt.toZModPow (2 * k + 3)) :=
    hcongr.symm.trans hA'
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨c₁, rfl⟩ := hC
  have hc₁_not : ¬ (p : ℤ_[p]) ∣ c₁ := fun ⟨v, hv⟩ ↦
    hC_not ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hc2_lhs, _, hc0_lhs⟩ :=
    coeff_quarticDiffSqPoly_zero A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c₁)
  obtain ⟨hc2_rhs, _, hc0_rhs⟩ := coeff_quarticDiffSqPoly_zero A' 0 0
  have hdvd2 := dvd_coeff_sub_of_map_toZModPow_eq (by omega : 2 * k + 2 ≤ 2 * k + 3) hpoly 2
  rw [hc2_lhs, hc2_rhs] at hdvd2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hdvd2
  have hAA'_dvd : (p : ℤ_[p]) ^ (2 * k + 1) ∣ (A - A') := by
    have hdvd2' : (p : ℤ_[p]) ^ ((2 * k + 1) + 1) ∣ 2 * (p : ℤ_[p]) * (A - A') := by
      have hp_b : (p : ℤ_[p]) ^ (2 * k + 2) ∣ (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) ^ 2 := by
        rw [show (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) ^ 2 = (p : ℤ_[p]) ^ (2 * k + 2) * b ^ 2 by
          rw [show 2 * k + 2 = 2 + k + k by omega, pow_add, pow_add]; ring]
        exact dvd_mul_right _ _
      rw [show (2 * k + 1) + 1 = 2 * k + 2 by omega,
        show 2 * (p : ℤ_[p]) * (A - A') =
          (2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) ^ 2 -
            2 * (p : ℤ_[p]) * A') + (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) ^ 2 by ring]
      exact dvd_add hdvd2 hp_b
    exact pow_2k_add_dvd_sub_padic hp2 (2 * k + 1) hdvd2'
  have hdvd0 := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hpoly 0
  rw [hc0_lhs, hc0_rhs] at hdvd0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hdvd0
  have hp_AA' : (p : ℤ_[p]) ^ (2 * k + 3) ∣ (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) := by
    rw [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring,
      show 2 * k + 3 = 2 + (2 * k + 1) by omega, pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hAA'_dvd _)
  have hc₁_sq_dvd : (p : ℤ_[p]) ^ (2 * k + 3) ∣ (p : ℤ_[p]) ^ (2 * k + 2) * c₁ ^ 2 := by
    have heq : (p : ℤ_[p]) ^ (2 * k + 2) * c₁ ^ 2 =
        (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) -
          ((p : ℤ_[p]) ^ 2 * (A ^ 2 - ((p : ℤ_[p]) ^ k * c₁) ^ 2) -
            (p : ℤ_[p]) ^ 2 * A' ^ 2) := by
      rw [show 2 * k + 2 = 2 + k + k by omega, pow_add, pow_add]
      ring
    rw [heq]
    exact dvd_sub hp_AA' hdvd0
  rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ] at hc₁_sq_dvd
  have hc₁_sq : (p : ℤ_[p]) ∣ c₁ ^ 2 :=
    (mul_dvd_mul_iff_left (pow_ne_zero (2 * k + 2) hp0)).mp hc₁_sq_dvd
  exact hc₁_not (PadicInt.prime_p.dvd_of_dvd_pow hc₁_sq)

/-- If `c` is congruent mod `p ^ (2 * m + 4)` to `quarticDiffSqPoly p 0 A B C'` with `p ∤ A`
and `p ^ (m + 1) ∣ B, C'`, then `c ∈ ambigSlopeSet p (2 * m + 4)`. -/
theorem ambigSlopeSet_add_four_of_dvd_BC {p : ℕ} [Fact p.Prime]
    (c : Fin 3 → ℤ_[p]) (m : ℕ) {A B C' : ℤ_[p]} (hA : ¬ (p : ℤ_[p]) ∣ A)
    (hB : (p : ℤ_[p]) ^ (m + 1) ∣ B) (hC : (p : ℤ_[p]) ^ (m + 1) ∣ C')
    (hcongr : (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * m + 4)) =
      (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * m + 4))) :
    c ∈ ambigSlopeSet p (2 * m + 4) := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨c₁, rfl⟩ := hC
  refine ⟨A, hA, ?_⟩
  rw [tracelessMonicOfCoeff_four_map_eq_diffSq_iff] at hcongr ⊢
  obtain ⟨h0, h1, h2⟩ := hcongr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  have hp_exp : (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1)) ^ 2 = (p : ℤ_[p]) ^ (2 * m + 4) := by
    rw [← pow_mul, ← pow_add, show 2 + (m + 1) * 2 = 2 * m + 4 by omega]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, toZModPow_eq_iff,
      show (p : ℤ_[p]) ^ 2 * (A ^ 2 - ((p : ℤ_[p]) ^ (m + 1) * c₁) ^ 2) -
        (p : ℤ_[p]) ^ 2 * A ^ 2 = -((p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1)) ^ 2 * c₁ ^ 2) by ring,
      hp_exp]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · rw [h1, toZModPow_eq_iff,
      show -2 * (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1) * b) *
        ((p : ℤ_[p]) ^ (m + 1) * c₁) - 0 =
        (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1)) ^ 2 * (-2 * b * c₁) by ring,
      hp_exp]
    exact dvd_mul_right _ _
  · rw [h2, toZModPow_eq_iff,
      show 2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1) * b) ^ 2 -
        2 * (p : ℤ_[p]) * A = -((p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1)) ^ 2 * b ^ 2) by ring,
      hp_exp]
    exact dvd_neg.mpr (dvd_mul_right _ _)

/-- If `c` is congruent mod `p ^ (2 * m + 4)` to `quarticDiffSqPoly p 0 A B C'` in Case 2
(`p ∤ A`, `p ^ m ∣ B`, `p ^ (m + 1) ∤ B`, `p ^ (m + 1) ∣ C'`), then
`c ∉ ambigSlopeSet p (2 * m + 4)`. -/
theorem not_mem_ambigSlopeSet_case2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : Fin 3 → ℤ_[p]) (m : ℕ) {A B C' : ℤ_[p]} (hA : ¬ (p : ℤ_[p]) ∣ A)
    (hB : (p : ℤ_[p]) ^ m ∣ B) (hB_not : ¬ (p : ℤ_[p]) ^ (m + 1) ∣ B)
    (hC : (p : ℤ_[p]) ^ (m + 1) ∣ C')
    (hcongr : (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * m + 4)) =
      (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * m + 4))) :
    c ∉ ambigSlopeSet p (2 * m + 4) := by
  rintro ⟨A', _, hA'⟩
  have hpoly : (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * m + 4)) =
      (quarticDiffSqPoly p 0 A' 0 0).map (PadicInt.toZModPow (2 * m + 4)) :=
    hcongr.symm.trans hA'
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨c₁, rfl⟩ := hC
  have hb_not : ¬ (p : ℤ_[p]) ∣ b := fun ⟨v, hv⟩ ↦
    hB_not ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hc2_lhs, _, hc0_lhs⟩ :=
    coeff_quarticDiffSqPoly_zero A ((p : ℤ_[p]) ^ m * b) ((p : ℤ_[p]) ^ (m + 1) * c₁)
  obtain ⟨hc2_rhs, _, hc0_rhs⟩ := coeff_quarticDiffSqPoly_zero A' 0 0
  have hdvd2 := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hpoly 2
  rw [hc2_lhs, hc2_rhs] at hdvd2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hdvd2
  have hp2m2 : (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m) ^ 2 = (p : ℤ_[p]) ^ (2 * m + 2) := by
    rw [← pow_mul, ← pow_add, show 2 + m * 2 = 2 * m + 2 by omega]
  have hAA'_dvd : (p : ℤ_[p]) ^ (2 * m + 1) ∣ (A - A') := by
    have hdvd2' : (p : ℤ_[p]) ^ ((2 * m + 1) + 1) ∣ 2 * (p : ℤ_[p]) * (A - A') := by
      have hle := (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * m + 2 ≤ 2 * m + 4)).trans hdvd2
      have hp_b : (p : ℤ_[p]) ^ (2 * m + 2) ∣
          (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 := by
        rw [show (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 =
          (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m) ^ 2 * b ^ 2 by ring, hp2m2]
        exact dvd_mul_right _ _
      rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega,
        show 2 * (p : ℤ_[p]) * (A - A') =
          (2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 -
            2 * (p : ℤ_[p]) * A') + (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 by ring]
      exact dvd_add hle hp_b
    exact pow_2k_add_dvd_sub_padic hp2 (2 * m + 1) hdvd2'
  obtain ⟨u, hu⟩ := hAA'_dvd
  have hu_congr : (p : ℤ_[p]) ∣ (2 * u - b ^ 2) := by
    have hmul : (p : ℤ_[p]) ^ (2 * m + 4) ∣ (p : ℤ_[p]) ^ (2 * m + 2) * (2 * u - b ^ 2) := by
      convert hdvd2 using 1
      rw [mul_pow, ← mul_assoc, hp2m2,
        show (p : ℤ_[p]) ^ (2 * m + 2) = (p : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * m + 1) by
          rw [← pow_succ']]
      calc (p : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * m + 1) * (2 * u - b ^ 2)
          = 2 * (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (2 * m + 1) * u) -
              (p : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * m + 1) * b ^ 2 := by ring
        _ = 2 * (p : ℤ_[p]) * (A - A') -
              (p : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * m + 1) * b ^ 2 := by rw [← hu]
        _ = _ := by ring
    rw [show 2 * m + 4 = (2 * m + 2) + 2 by omega, pow_add] at hmul
    exact (dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans
      ((mul_dvd_mul_iff_left (pow_ne_zero (2 * m + 2) hp0)).mp hmul)
  have hdvd0 := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hpoly 0
  rw [hc0_lhs, hc0_rhs] at hdvd0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hdvd0
  have hp_c : (p : ℤ_[p]) ^ (2 * m + 4) ∣
      (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1) * c₁) ^ 2 := by
    rw [show (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1) * c₁) ^ 2 =
      (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1)) ^ 2 * c₁ ^ 2 by ring,
      show (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1)) ^ 2 = (p : ℤ_[p]) ^ (2 * m + 4) by
        rw [← pow_mul, ← pow_add, show 2 + (m + 1) * 2 = 2 * m + 4 by omega]]
    exact dvd_mul_right _ _
  have hu_prod : (p : ℤ_[p]) ∣ u * (A + A') := by
    have hmul : (p : ℤ_[p]) ^ (2 * m + 4) ∣ (p : ℤ_[p]) ^ (2 * m + 3) * (u * (A + A')) := by
      have heq : (p : ℤ_[p]) ^ (2 * m + 3) * (u * (A + A')) =
          ((p : ℤ_[p]) ^ 2 * (A ^ 2 - ((p : ℤ_[p]) ^ (m + 1) * c₁) ^ 2) -
            (p : ℤ_[p]) ^ 2 * A' ^ 2) +
            (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (m + 1) * c₁) ^ 2 := by
        have hsub : A - A' = (p : ℤ_[p]) ^ (2 * m + 1) * u := hu
        calc (p : ℤ_[p]) ^ (2 * m + 3) * (u * (A + A'))
            = (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ (2 * m + 1) * u) * (A + A') := by
              rw [show 2 * m + 3 = 2 + (2 * m + 1) by omega, pow_add]; ring
          _ = (p : ℤ_[p]) ^ 2 * (A - A') * (A + A') := by rw [← hsub]
          _ = _ := by ring
      rw [heq]
      exact dvd_add hdvd0 hp_c
    rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, pow_succ] at hmul
    exact (mul_dvd_mul_iff_left (pow_ne_zero (2 * m + 3) hp0)).mp hmul
  have hAA'_not : ¬ (p : ℤ_[p]) ∣ (A + A') := by
    intro hadd
    apply hA
    have hsub1 : (p : ℤ_[p]) ∣ (A - A') := by
      rw [hu, show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_one, mul_assoc]
      exact dvd_mul_right _ _
    exact (isUnit_two_padicInt hp2).dvd_mul_left.mp
      (by simpa [show 2 * A = (A - A') + (A + A') by ring] using dvd_add hsub1 hadd)
  have hu_dvd : (p : ℤ_[p]) ∣ u := (PadicInt.prime_p.dvd_or_dvd hu_prod).resolve_right hAA'_not
  have hb_sq : (p : ℤ_[p]) ∣ b ^ 2 := by
    have hneg : (p : ℤ_[p]) ∣ -(b ^ 2) := by
      simpa using dvd_sub hu_congr (dvd_mul_of_dvd_right hu_dvd 2)
    exact dvd_neg.mp hneg
  exact hb_not (PadicInt.prime_p.dvd_of_dvd_pow hb_sq)

/-- If `c ∈ ambigSlopeSet p (2 * m + 2)` represents `quarticDiffSqPoly p 0 A B C'` with `p ∤ A`,
then `p ^ m ∣ B` and `p ^ m ∣ C'`. -/
theorem dvd_BC_of_mem_ambigSlopeSet_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (m : ℕ) {c : Fin 3 → ℤ_[p]} (hc : c ∈ ambigSlopeSet p (2 * m + 2))
    {A B C' : ℤ_[p]} (hA : ¬ (p : ℤ_[p]) ∣ A)
    (hpoly : tracelessMonicOfCoeff 4 c = quarticDiffSqPoly p 0 A B C') :
    (p : ℤ_[p]) ^ m ∣ B ∧ (p : ℤ_[p]) ^ m ∣ C' := by
  obtain ⟨A', _, hA'⟩ := hc
  rw [hpoly] at hA'
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hc2_lhs, _, hc0_lhs⟩ := coeff_quarticDiffSqPoly_zero A B C'
  obtain ⟨hc2_rhs, _, hc0_rhs⟩ := coeff_quarticDiffSqPoly_zero A' 0 0
  have hdvd0_raw := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hA' 0
  rw [hc0_lhs, hc0_rhs] at hdvd0_raw
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hdvd0_raw
  have h0 : (p : ℤ_[p]) ^ (2 * m) ∣ ((A ^ 2 - A' ^ 2) - C' ^ 2) := by
    rw [show (p : ℤ_[p]) ^ 2 * (A ^ 2 - C' ^ 2) - (p : ℤ_[p]) ^ 2 * A' ^ 2 =
      (p : ℤ_[p]) ^ 2 * ((A ^ 2 - A' ^ 2) - C' ^ 2) by ring,
      show 2 * m + 2 = 2 + 2 * m by omega, pow_add] at hdvd0_raw
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).mp hdvd0_raw
  have hdvd2_raw := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hA' 2
  rw [hc2_lhs, hc2_rhs] at hdvd2_raw
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    at hdvd2_raw
  have h2 : (p : ℤ_[p]) ^ (2 * m) ∣ (2 * (A - A') - (p : ℤ_[p]) * B ^ 2) := by
    rw [show 2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * B ^ 2 - 2 * (p : ℤ_[p]) * A' =
      (p : ℤ_[p]) * (2 * (A - A') - (p : ℤ_[p]) * B ^ 2) by ring,
      show 2 * m + 2 = 1 + (2 * m + 1) by omega, pow_add, pow_one] at hdvd2_raw
    exact (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * m ≤ 2 * m + 1)).trans
      ((mul_dvd_mul_iff_left hp0).mp hdvd2_raw)
  suffices h : ∀ r : ℕ, r ≤ m → (p : ℤ_[p]) ^ r ∣ B ∧ (p : ℤ_[p]) ^ r ∣ C' from h m le_rfl
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨⟨b, rfl⟩, ⟨c₁, rfl⟩⟩ := ih (by omega)
    have hAA'1 : (p : ℤ_[p]) ^ (2 * r + 1) ∣ (A - A') := by
      have hle := (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * r + 1 ≤ 2 * m)).trans h2
      have hpB : (p : ℤ_[p]) ^ (2 * r + 1) ∣ (p : ℤ_[p]) * ((p : ℤ_[p]) ^ r * b) ^ 2 := by
        rw [show (p : ℤ_[p]) * ((p : ℤ_[p]) ^ r * b) ^ 2 =
          (p : ℤ_[p]) ^ (2 * r + 1) * b ^ 2 by
          rw [show 2 * r + 1 = 1 + r + r by omega, pow_add, pow_add, pow_one]; ring]
        exact dvd_mul_right _ _
      exact (isUnit_two_padicInt hp2).dvd_mul_left.mp (by simpa using dvd_add hle hpB)
    have hC1 : (p : ℤ_[p]) ^ (r + 1) ∣ (p : ℤ_[p]) ^ r * c₁ := by
      have hle := (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * r + 1 ≤ 2 * m)).trans h0
      have hsq : (p : ℤ_[p]) ^ (2 * r + 1) ∣ (A ^ 2 - A' ^ 2) := by
        rw [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring]
        exact dvd_mul_of_dvd_left hAA'1 _
      have hc_sq : (p : ℤ_[p]) ^ (2 * r + 1) ∣ ((p : ℤ_[p]) ^ r * c₁) ^ 2 := by
        have hneg : (p : ℤ_[p]) ^ (2 * r + 1) ∣ -(((p : ℤ_[p]) ^ r * c₁) ^ 2) := by
          simpa using dvd_sub hle hsq
        exact dvd_neg.mp hneg
      rw [show ((p : ℤ_[p]) ^ r * c₁) ^ 2 = (p : ℤ_[p]) ^ (2 * r) * c₁ ^ 2 by
        rw [show 2 * r = r + r by omega, pow_add]; ring, pow_succ] at hc_sq
      have hc₁ : (p : ℤ_[p]) ∣ c₁ := PadicInt.prime_p.dvd_of_dvd_pow
        ((mul_dvd_mul_iff_left (pow_ne_zero (2 * r) hp0)).mp hc_sq)
      obtain ⟨v, rfl⟩ := hc₁
      exact ⟨v, by rw [pow_succ]; ring⟩
    have hAA'2 : (p : ℤ_[p]) ^ (2 * r + 2) ∣ (A - A') := by
      have hle := (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * r + 2 ≤ 2 * m)).trans h0
      have hc_sq : (p : ℤ_[p]) ^ (2 * r + 2) ∣ ((p : ℤ_[p]) ^ r * c₁) ^ 2 := by
        obtain ⟨v, hv⟩ := hC1
        rw [hv, show ((p : ℤ_[p]) ^ (r + 1) * v) ^ 2 = (p : ℤ_[p]) ^ (2 * r + 2) * v ^ 2 by
          rw [show 2 * r + 2 = (r + 1) + (r + 1) by omega, pow_add]; ring]
        exact dvd_mul_right _ _
      have hsq : (p : ℤ_[p]) ^ (2 * r + 2) ∣ (A - A') * (A + A') := by
        simpa [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring] using dvd_add hle hc_sq
      have hnot : ¬ (p : ℤ_[p]) ∣ (A + A') := by
        intro hadd
        apply hA
        have h1 : (p : ℤ_[p]) ∣ (A - A') :=
          (dvd_pow_self (p : ℤ_[p]) (by omega : 2 * r + 1 ≠ 0)).trans hAA'1
        exact (isUnit_two_padicInt hp2).dvd_mul_left.mp
          (by simpa [show 2 * A = (A - A') + (A + A') by ring] using dvd_add h1 hadd)
      exact pow_dvd_of_pow_dvd_mul_not_dvd_padic (2 * r + 2) hsq hnot
    refine ⟨?_, hC1⟩
    have hle := (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * r + 2 ≤ 2 * m)).trans h2
    have hpB : (p : ℤ_[p]) ^ (2 * r + 2) ∣ (p : ℤ_[p]) * ((p : ℤ_[p]) ^ r * b) ^ 2 := by
      have hneg : (p : ℤ_[p]) ^ (2 * r + 2) ∣ -((p : ℤ_[p]) * ((p : ℤ_[p]) ^ r * b) ^ 2) := by
        simpa using dvd_sub hle (dvd_mul_of_dvd_right hAA'2 2)
      exact dvd_neg.mp hneg
    rw [show (p : ℤ_[p]) * ((p : ℤ_[p]) ^ r * b) ^ 2 = (p : ℤ_[p]) ^ (2 * r + 1) * b ^ 2 by
      rw [show 2 * r + 1 = 1 + r + r by omega, pow_add, pow_add, pow_one]; ring, pow_succ] at hpB
    have hb : (p : ℤ_[p]) ∣ b := PadicInt.prime_p.dvd_of_dvd_pow
      ((mul_dvd_mul_iff_left (pow_ne_zero (2 * r + 1) hp0)).mp hpB)
    obtain ⟨v, rfl⟩ := hb
    exact ⟨v, by rw [pow_succ]; ring⟩

/-- If `c ∈ ambigSlopeSet p (2 * m + 3)` represents `quarticDiffSqPoly p 0 A B C'` with `p ∤ A`,
then `p ^ m ∣ B` and `p ^ (m + 1) ∣ C'`. -/
theorem dvd_BC_of_mem_ambigSlopeSet_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (m : ℕ) {c : Fin 3 → ℤ_[p]} (hc : c ∈ ambigSlopeSet p (2 * m + 3))
    {A B C' : ℤ_[p]} (hA : ¬ (p : ℤ_[p]) ∣ A)
    (hpoly : tracelessMonicOfCoeff 4 c = quarticDiffSqPoly p 0 A B C') :
    (p : ℤ_[p]) ^ m ∣ B ∧ (p : ℤ_[p]) ^ (m + 1) ∣ C' := by
  obtain ⟨⟨b, rfl⟩, ⟨c₁, rfl⟩⟩ :=
    dvd_BC_of_mem_ambigSlopeSet_even hp2 m (ambigSlopeSet_antitone (by omega) hc) hA hpoly
  refine ⟨dvd_mul_right _ _, ?_⟩
  obtain ⟨A', _, hA'⟩ := hc
  rw [hpoly] at hA'
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨hc2_lhs, _, hc0_lhs⟩ :=
    coeff_quarticDiffSqPoly_zero A ((p : ℤ_[p]) ^ m * b) ((p : ℤ_[p]) ^ m * c₁)
  obtain ⟨hc2_rhs, _, hc0_rhs⟩ := coeff_quarticDiffSqPoly_zero A' 0 0
  have hdvd2 := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hA' 2
  rw [hc2_lhs, hc2_rhs] at hdvd2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hdvd2
  have hAA' : (p : ℤ_[p]) ^ (2 * m + 1) ∣ (A - A') := by
    have hdvd2' : (p : ℤ_[p]) ^ ((2 * m + 1) + 1) ∣ 2 * (p : ℤ_[p]) * (A - A') := by
      have hle := (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * m + 2 ≤ 2 * m + 3)).trans hdvd2
      have hpB : (p : ℤ_[p]) ^ (2 * m + 2) ∣ (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 := by
        rw [show (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 =
          (p : ℤ_[p]) ^ (2 * m + 2) * b ^ 2 by
          rw [show 2 * m + 2 = 2 + m + m by omega, pow_add, pow_add]; ring]
        exact dvd_mul_right _ _
      rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega,
        show 2 * (p : ℤ_[p]) * (A - A') =
          (2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 -
            2 * (p : ℤ_[p]) * A') + (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ m * b) ^ 2 by ring]
      exact dvd_add hle hpB
    exact pow_2k_add_dvd_sub_padic hp2 (2 * m + 1) hdvd2'
  have hdvd0 := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hA' 0
  rw [hc0_lhs, hc0_rhs] at hdvd0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hdvd0
  have hp_AA' : (p : ℤ_[p]) ^ (2 * m + 3) ∣ (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) := by
    rw [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring,
      show 2 * m + 3 = 2 + (2 * m + 1) by omega, pow_add]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hAA' _)
  have hc_sq : (p : ℤ_[p]) ^ (2 * m + 3) ∣ (p : ℤ_[p]) ^ (2 * m + 2) * c₁ ^ 2 := by
    have heq : (p : ℤ_[p]) ^ (2 * m + 2) * c₁ ^ 2 =
        (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) -
          ((p : ℤ_[p]) ^ 2 * (A ^ 2 - ((p : ℤ_[p]) ^ m * c₁) ^ 2) -
            (p : ℤ_[p]) ^ 2 * A' ^ 2) := by
      rw [show 2 * m + 2 = 2 + m + m by omega, pow_add, pow_add]; ring
    rw [heq]
    exact dvd_sub hp_AA' hdvd0
  rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ] at hc_sq
  obtain ⟨v, rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow
    ((mul_dvd_mul_iff_left (pow_ne_zero (2 * m + 2) hp0)).mp hc_sq)
  exact ⟨v, by rw [pow_succ]; ring⟩

end Papers.arxiv_2408_10534

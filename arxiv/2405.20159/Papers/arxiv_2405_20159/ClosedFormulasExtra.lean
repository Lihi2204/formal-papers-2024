module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v1,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.ClosedFormulas
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition `\label{p=2q}`, Example `\label{ex:10401}`, and $S$-Chebyshev Remark

This module completes Section 4 and Example 2.6 of Siki Wang and Helen Wong,
*Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus* (`arXiv:2405.20159v1`),
inside `namespace Papers.arxiv_2405_20159`.

## Main declarations

* `Papers.arxiv_2405_20159.discrepancy_2q_q_0_1`:
  Proposition 4.3.
* `Papers.arxiv_2405_20159.ex_10401_corrected`,
  `Papers.arxiv_2405_20159.ex_10401_source_typo_counterexample`:
  Example 2.6 with exact sign $A^{+6} [2]_{A^4} \binom{6}{3}_T$ and formal counterexample
  refuting the printed $A^{-6}$ sign typo.
* `Papers.arxiv_2405_20159.torusCurveS`,
  `Papers.arxiv_2405_20159.torusCurveS_zero_zero`,
  `Papers.arxiv_2405_20159.torusCurveS_two_zero`,
  `Papers.arxiv_2405_20159.remark_S_chebyshev_counterexample`:
  $S$-Chebyshev curve family (Remark 4.4) using `Polynomial.Chebyshev.S` and formal
  counterexample refuting the displayed formula at $p = 2$.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-! ### Section 4.3: Proposition `\label{p=2q}` -/

private def gammaTwoOne : SL(2, ℤ) :=
  ⟨!![1, -1; -1, 2], by rw [Matrix.det_fin_two]; simp [Matrix.of_apply]⟩

private lemma sl2Act_gammaTwoOne_discrepancy (A : Rˣ) (r s : ℤ) :
    sl2Act (R := R) A gammaTwoOne (discrepancy A 2 1 r s) =
      discrepancy A 1 0 (r - s) (2 * s - r) := by
  rw [sl2Act_discrepancy]
  simp only [gammaTwoOne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  congr 1 <;> ring

private lemma sl2Act_gammaTwoOne_torusCurve (A : Rˣ) (p q : ℤ) :
    sl2Act (R := R) A gammaTwoOne (torusCurve A p q) =
      torusCurve A (p - q) (2 * q - p) := by
  rw [sl2Act_torusCurve]
  simp only [gammaTwoOne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  congr 1 <;> ring

private lemma discrepancy_2_1_2q_q_shift (A : Rˣ) (q : ℤ) :
    discrepancy (R := R) A 2 1 (2 * q) (q + 1) = (if Even q then 1 else 0) ∧
    discrepancy (R := R) A 2 1 (2 * q) (q - 1) = (if Even q then 1 else 0) := by
  have h1 : sl2Act (R := R) A gammaTwoOne (discrepancy A 2 1 (2 * q) (q + 1)) =
      if Even q then 1 else 0 := by
    rw [sl2Act_gammaTwoOne_discrepancy, show 2 * q - (q + 1) = q - 1 by ring,
      show 2 * (q + 1) - 2 * q = 2 by ring, discrepancy_1_0_k_2]
    by_cases hq : Even q
    · have hnot : ¬Even (q - 1) := by
        rcases hq with ⟨m, rfl⟩
        rw [Int.not_even_iff_odd]; exact ⟨m - 1, by ring⟩
      rw [ite_eq_right hnot, ite_eq_left hq]
    · have hev : Even (q - 1) := by
        rcases Int.not_even_iff_odd.mp hq with ⟨m, rfl⟩
        exact ⟨m, by ring⟩
      rw [ite_eq_left hev, ite_eq_right hq]
  have h2 : sl2Act (R := R) A gammaTwoOne (discrepancy A 2 1 (2 * q) (q - 1)) =
      if Even q then 1 else 0 := by
    rw [sl2Act_gammaTwoOne_discrepancy, show 2 * q - (q - 1) = q + 1 by ring,
      show 2 * (q - 1) - 2 * q = -2 by ring,
      show q + 1 = -(-q - 1) by ring, show (-2 : ℤ) = -2 by rfl,
      discrepancy_neg_right, discrepancy_1_0_k_2]
    by_cases hq : Even q
    · have hnot : ¬Even (-q - 1) := by
        rcases hq with ⟨m, rfl⟩
        rw [Int.not_even_iff_odd]; exact ⟨-m - 1, by ring⟩
      rw [ite_eq_right hnot, ite_eq_left hq]
    · have hev : Even (-q - 1) := by
        rcases Int.not_even_iff_odd.mp hq with ⟨m, rfl⟩
        exact ⟨-m - 1, by ring⟩
      rw [ite_eq_left hev, ite_eq_right hq]
  have hmap : ∀ c : PuncturedTorusSkein R A,
      (c = 0 ∨ c = 1) → sl2Act A gammaTwoOne c = c := by
    rintro _ (rfl | rfl) <;> simp
  have hc : (if Even q then (1 : PuncturedTorusSkein R A) else 0) = 0 ∨
      (if Even q then (1 : PuncturedTorusSkein R A) else 0) = 1 := by
    by_cases hq : Even q <;> simp [hq]
  exact ⟨(sl2Act A gammaTwoOne).injective (h1.trans (hmap _ hc).symm),
    (sl2Act A gammaTwoOne).injective (h2.trans (hmap _ hc).symm)⟩

private def pTwoQCoeff (A : Rˣ) (q j : ℕ) : R :=
  if q ≤ j ∨ (q - j) % 2 = 0 then 0 else qInt A (q - j)

private lemma pTwoQFormula_eq_sum_range (A : Rˣ) (q : ℕ) :
    ∑ k ∈ Finset.Icc 1 ((q + 1) / 2),
      qInt A (2 * k - 1) •
        torusCurvePrime A (2 * ((q : ℤ) - 2 * (k : ℤ) + 1)) ((q : ℤ) - 2 * (k : ℤ) + 1) =
    ∑ j ∈ Finset.range q,
      pTwoQCoeff A q j • torusCurvePrime A (2 * (j : ℤ)) (j : ℤ) := by
  classical
  set S : Finset ℕ := (Finset.range q).filter (fun j ↦ (q - j) % 2 = 1)
  have hbij : ∑ k ∈ Finset.Icc 1 ((q + 1) / 2),
      qInt A (2 * k - 1) •
        torusCurvePrime A (2 * ((q : ℤ) - 2 * (k : ℤ) + 1)) ((q : ℤ) - 2 * (k : ℤ) + 1) =
      ∑ j ∈ S, pTwoQCoeff A q j • torusCurvePrime A (2 * (j : ℤ)) (j : ℤ) := by
    refine Finset.sum_bij (fun k _ ↦ q + 1 - 2 * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨(q - j + 1) / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hcond : ¬(q ≤ q + 1 - 2 * k ∨ (q - (q + 1 - 2 * k)) % 2 = 0) := by omega
      rw [pTwoQCoeff, ite_eq_right hcond]
      congr 2
      · omega
      · omega
      · omega
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnotin ↦ ?_
  have hnotin' : ¬(j < q ∧ (q - j) % 2 = 1) := by
    simpa only [S, Finset.mem_filter, Finset.mem_range] using hnotin
  rw [Finset.mem_range] at hj
  rw [pTwoQCoeff, ite_eq_left (by omega), zero_smul]

/-- Proposition `\label{p=2q}` (L681): for all $q \in \mathbb{N}$ ($q \ge 1$ in the source, and
$0 = 0$ at $q = 0$),
$D\binom{2q\ 0}{q\ 1} = \sum_{k=1}^{\lfloor (q+1)/2 \rfloor} [2k - 1]_{A^4}
\binom{2(q - 2k + 1)}{q - 2k + 1}_{T'}$. -/
theorem discrepancy_2q_q_0_1 (A : Rˣ) (q : ℕ) :
    discrepancy (R := R) A (2 * (q : ℤ)) q 0 1 =
      ∑ k ∈ Finset.Icc 1 ((q + 1) / 2),
        qInt A (2 * k - 1) •
          torusCurvePrime A (2 * ((q : ℤ) - 2 * (k : ℤ) + 1)) ((q : ℤ) - 2 * (k : ℤ) + 1) := by
  rw [pTwoQFormula_eq_sum_range]
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases q with _ | _ | q₀
    · simp only [Nat.cast_zero, mul_zero, Finset.range_zero, Finset.sum_empty]
      exact discrepancy_eq_zero_of_det_le_one A (by decide)
    · rw [Finset.sum_range_one]
      simp [discrepancy_2_1_0_1, pTwoQCoeff]
    · set m : ℕ := q₀ + 1
      have hrec := recursion_rule (R := R) A 2 1 (2 * (m : ℤ)) m 0 1
      have hd0 : discrepancy (R := R) A 2 1 (2 * (m : ℤ)) m = 0 :=
        discrepancy_eq_zero_of_det_le_one A (by omega)
      have hdet1 : 2 * (m : ℤ) * 1 - 0 * (m : ℤ) = 2 * (m : ℤ) := by ring
      have hdet2 : (2 : ℤ) * m - 2 * (m : ℤ) * 1 = 0 := by ring
      have hneg : discrepancy (R := R) A (2 - 2 * (m : ℤ)) (1 - (m : ℤ)) 0 1 =
          discrepancy A (2 * (q₀ : ℤ)) q₀ 0 1 := by
        rw [← discrepancy_neg_left]; congr 1 <;> [dsimp [m]; dsimp [m]] <;> ring
      obtain ⟨hsh1, hsh2⟩ := discrepancy_2_1_2q_q_shift (R := R) A m
      set e : PuncturedTorusSkein R A := if Even (m : ℤ) then 1 else 0
      rw [hdet1, hdet2, add_zero, sub_zero, hd0, zero_mul, zero_add, neg_zero, zpow_zero, one_smul,
        one_smul,
        show (2 : ℤ) + 2 * (m : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        hneg, hsh1, hsh2] at hrec
      have hsol : discrepancy (R := R) A (2 * ((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) 0 1 =
          torusCurve A 2 1 * discrepancy A (2 * (m : ℤ)) m 0 1 -
          discrepancy A (2 * (q₀ : ℤ)) q₀ 0 1 +
          (A ^ (2 * (m : ℤ)) : Rˣ) • e +
          (A ^ (-(2 * (m : ℤ))) : Rˣ) • e := by
        have hrec' : torusCurve A 2 1 * discrepancy A (2 * (m : ℤ)) m 0 1 +
            (A ^ (2 * (m : ℤ)) : Rˣ) • e + (A ^ (-(2 * (m : ℤ))) : Rˣ) • e =
            discrepancy A (2 * ((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) 0 1 +
            discrepancy A (2 * (q₀ : ℤ)) q₀ 0 1 := hrec
        have := sub_eq_zero.mpr hrec'
        rw [← sub_eq_zero, ← neg_eq_zero, ← this]
        abel
      rw [hsol, ih m (by dsimp [m]; omega), ih q₀ (by omega), Finset.mul_sum]
      have hmul_terms : ∀ j ∈ Finset.range m,
          torusCurve (R := R) A 2 1 *
            (pTwoQCoeff A m j • torusCurvePrime A (2 * (j : ℤ)) (j : ℤ)) =
          pTwoQCoeff A m j • torusCurvePrime A (2 * ((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) +
          (if j = 0 then 0 else if j = 1 then (2 : R) * pTwoQCoeff A m 1
            else pTwoQCoeff A m j) •
            torusCurvePrime A (2 * ((j - 1 : ℕ) : ℤ)) ((j - 1 : ℕ) : ℤ) := by
        intro j _
        have hp := torusCurve_parallel_mul_prime (R := R) A 2 1 (Or.inr one_ne_zero) j
        rw [mul_one, mul_comm _ (2 : ℤ)] at hp
        rw [mul_smul_comm, hp]
        rcases j with _ | _ | j'
        · simp only [zero_add, Nat.cast_one, mul_one, ↓reduceIte, zero_smul, add_zero]
        · rw [show (0 + 1 : ℕ) = 1 by rfl]
          have hne1 : (1 : ℕ) ≠ 0 := one_ne_zero
          rw [ite_eq_right hne1, ite_eq_left rfl, ite_eq_right hne1, ite_eq_left rfl, smul_add,
            smul_smul, mul_comm (pTwoQCoeff A m 1) (2 : R)]
          rfl
        · rw [show j' + 1 + 1 = j' + 2 by rfl]
          have hne0 : j' + 2 ≠ 0 := by omega
          have hne1 : j' + 2 ≠ 1 := by omega
          rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hne0, ite_eq_right hne1, smul_add]
          have heq_a : torusCurvePrime (R := R) A ((↑(j' + 2) + 1) * 2) ((↑(j' + 2) + 1) * 1) =
              torusCurvePrime A (2 * ↑(j' + 2 + 1)) ↑(j' + 2 + 1) := by
            congr 1 <;> push_cast <;> ring
          have heq_b : torusCurvePrime (R := R) A ((↑(j' + 2) - 1) * 2) ((↑(j' + 2) - 1) * 1) =
              torusCurvePrime A (2 * ↑(j' + 2 - 1)) ↑(j' + 2 - 1) := by
            rw [show j' + 2 - 1 = j' + 1 by omega]
            congr 1 <;> push_cast <;> ring
          rw [heq_a, heq_b]
      rw [Finset.sum_congr rfl hmul_terms, Finset.sum_add_distrib]
      have hshift_up :
          ∑ j ∈ Finset.range m,
            pTwoQCoeff A m j •
              torusCurvePrime (R := R) A (2 * ((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (q₀ + 2),
            (if j = 0 then 0 else pTwoQCoeff A m (j - 1)) •
              torusCurvePrime A (2 * (j : ℤ)) (j : ℤ) := by
        symm
        rw [show q₀ + 2 = m + 1 by dsimp [m], Finset.sum_range_succ']
        rw [ite_eq_left rfl, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      have hshift_dn :
          ∑ j ∈ Finset.range m,
            (if j = 0 then 0 else if j = 1 then (2 : R) * pTwoQCoeff A m 1
              else pTwoQCoeff A m j) •
              torusCurvePrime (R := R) A (2 * ((j - 1 : ℕ) : ℤ)) ((j - 1 : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (q₀ + 2),
            (if j = 0 then (if 1 < m then (2 : R) * pTwoQCoeff A m 1 else 0)
              else if j + 1 < m then pTwoQCoeff A m (j + 1) else 0) •
              torusCurvePrime A (2 * (j : ℤ)) (j : ℤ) := by
        rw [show m = q₀ + 1 by rfl, Finset.sum_range_succ']
        rw [ite_eq_left rfl, zero_smul, add_zero]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hlast1 : ¬(q₀ + 1 = 0) := by omega
        have hlast2 : ¬(q₀ + 1 + 1 < q₀ + 1) := by omega
        rw [ite_eq_right hlast1, ite_eq_right hlast2, zero_smul, add_zero]
        have hpen : (if q₀ = 0 then if 1 < q₀ + 1 then (2 : R) * pTwoQCoeff A (q₀ + 1) 1 else 0
            else if q₀ + 1 < q₀ + 1 then pTwoQCoeff A (q₀ + 1) (q₀ + 1) else 0) = 0 := by
          by_cases hq0 : q₀ = 0
          · subst hq0; simp
          · rw [ite_eq_right hq0, ite_eq_right (lt_irrefl _)]
        rw [hpen, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        by_cases hj0 : j = 0
        · subst hj0
          have h1lt : 1 < q₀ + 1 := by omega
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left h1lt]
        · have hj1 : j + 1 ≠ 1 := by omega
          have hlt : j + 1 < q₀ + 1 := by omega
          rw [ite_eq_right hj1, ite_eq_right hj0, ite_eq_left hlt]
      have hq0_pad :
          ∑ j ∈ Finset.range q₀,
            pTwoQCoeff A q₀ j • torusCurvePrime (R := R) A (2 * (j : ℤ)) (j : ℤ) =
          ∑ j ∈ Finset.range (q₀ + 2),
            pTwoQCoeff A q₀ j • torusCurvePrime A (2 * (j : ℤ)) (j : ℤ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hz1 : pTwoQCoeff A q₀ q₀ = 0 := by rw [pTwoQCoeff, ite_eq_left (Or.inl le_rfl)]
        have hz2 : pTwoQCoeff A q₀ (q₀ + 1) = 0 := by
          rw [pTwoQCoeff, ite_eq_left (Or.inl (by omega))]
        rw [hz1, hz2, zero_smul, zero_smul, add_zero, add_zero]
      have hconst :
          (A ^ (2 * (m : ℤ)) : Rˣ) • e +
          (A ^ (-(2 * (m : ℤ))) : Rˣ) • e =
          ∑ j ∈ Finset.range (q₀ + 2),
            (if j = 0 ∧ Even (m : ℤ) then
              (A ^ (2 * (m : ℤ)) : Rˣ).val + (A ^ (-(2 * (m : ℤ))) : Rˣ).val else 0) •
              torusCurvePrime A (2 * (j : ℤ)) (j : ℤ) := by
        dsimp [e]
        rw [Finset.sum_range_succ']
        have htail : ∑ k ∈ Finset.range (q₀ + 1),
            (if k + 1 = 0 ∧ Even (m : ℤ) then
              (A ^ (2 * (m : ℤ)) : Rˣ).val + (A ^ (-(2 * (m : ℤ))) : Rˣ).val else 0) •
              torusCurvePrime (R := R) A (2 * ((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [ite_eq_right (by intro h; exact Nat.succ_ne_zero k h.1), zero_smul]
        rw [htail, zero_add]
        simp only [Nat.cast_zero, mul_zero, torusCurvePrime_zero_zero, true_and]
        by_cases hev : Even (m : ℤ)
        · rw [ite_eq_left hev, ite_eq_left hev, Units.smul_def, Units.smul_def, add_smul]
        · rw [ite_eq_right hev, ite_eq_right hev, smul_zero, smul_zero, zero_smul, add_zero]
      rw [hshift_up, hshift_dn, hq0_pad, add_assoc, hconst, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        show m + 1 = q₀ + 2 by rfl]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [← add_smul, ← sub_smul, ← add_smul]
      congr 1
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte, true_and, zero_add]
        have hq0_0 : pTwoQCoeff A q₀ 0 = if q₀ % 2 = 0 then 0 else qInt A q₀ := by
          by_cases h0 : q₀ = 0
          · subst h0; simp [pTwoQCoeff]
          · rw [pTwoQCoeff, Nat.sub_zero]
            by_cases hev : q₀ % 2 = 0
            · rw [ite_eq_left (Or.inr hev), ite_eq_left hev]
            · rw [ite_eq_right (by omega), ite_eq_right hev]
        have hq2_0 : pTwoQCoeff A (q₀ + 2) 0 = if q₀ % 2 = 0 then 0 else qInt A (q₀ + 2) := by
          rw [pTwoQCoeff, Nat.sub_zero]
          by_cases hev : q₀ % 2 = 0
          · rw [ite_eq_left (Or.inr (by omega)), ite_eq_left hev]
          · rw [ite_eq_right (by omega), ite_eq_right hev]
        rw [hq0_0, hq2_0]
        by_cases hev : q₀ % 2 = 0
        · have hnot_m : ¬Even (m : ℤ) := by
            dsimp [m]; rw [Int.even_iff]; omega
          have hm1 : (if 1 < m then (2 : R) * pTwoQCoeff A m 1 else 0) = 0 := by
            by_cases hlt : 1 < m
            · rw [ite_eq_left hlt, pTwoQCoeff, ite_eq_left (Or.inr (by dsimp [m]; omega)), mul_zero]
            · rw [ite_eq_right hlt]
          rw [ite_eq_left hev, ite_eq_left hev, ite_eq_right hnot_m, hm1]
          ring
        · have hev_m : Even (m : ℤ) := by
            dsimp [m]; rw [Int.even_iff]; omega
          have h1lt : 1 < m := by dsimp [m]; omega
          have hm1 : pTwoQCoeff A m 1 = qInt A q₀ := by
            rw [pTwoQCoeff, ite_eq_right (by dsimp [m]; omega)]
            congr 1
          rw [ite_eq_right hev, ite_eq_right hev, ite_eq_left hev_m, ite_eq_left h1lt, hm1]
          have hrec_q := qInt_add_two_eq (R := R) A q₀
          have hmq : (m : ℤ) = (q₀ : ℤ) + 1 := Nat.cast_add_one q₀
          rw [hmq, hrec_q]
          ring
      · have hj0_and : ¬(j = 0 ∧ Even (m : ℤ)) := fun h ↦ hj0 h.1
        rw [ite_eq_right hj0, ite_eq_right hj0, ite_eq_right hj0_and, add_zero]
        by_cases hpar : (q₀ + 2 - j) % 2 = 0
        · have h1 : pTwoQCoeff A (q₀ + 2) j = 0 := by rw [pTwoQCoeff, ite_eq_left (Or.inr hpar)]
          have h2 : pTwoQCoeff A m (j - 1) = 0 := by
            rw [pTwoQCoeff, ite_eq_left (by dsimp [m]; omega)]
          have h3 : (if j + 1 < m then pTwoQCoeff A m (j + 1) else 0) = 0 := by
            by_cases hlt : j + 1 < m
            · rw [ite_eq_left hlt, pTwoQCoeff, ite_eq_left (Or.inr (by dsimp [m]; omega))]
            · rw [ite_eq_right hlt]
          have h4 : pTwoQCoeff A q₀ j = 0 := by
            rw [pTwoQCoeff]
            by_cases hle : q₀ ≤ j
            · rw [ite_eq_left (Or.inl hle)]
            · rw [ite_eq_left (Or.inr (by omega))]
          rw [h1, h2, h3, h4]; ring
        · have h1 : pTwoQCoeff A (q₀ + 2) j = qInt A (q₀ + 2 - j) := by
            rw [pTwoQCoeff, ite_eq_right (by omega)]
          have h2 : pTwoQCoeff A m (j - 1) = qInt A (q₀ + 2 - j) := by
            rw [pTwoQCoeff, ite_eq_right (by dsimp [m]; omega)]
            congr 1; dsimp [m]; omega
          rw [h1, h2]
          by_cases hle : q₀ ≤ j
          · have hlt : ¬(j + 1 < m) := by dsimp [m]; omega
            have h4 : pTwoQCoeff A q₀ j = 0 := by rw [pTwoQCoeff, ite_eq_left (Or.inl hle)]
            rw [ite_eq_right hlt, h4]; ring
          · have hlt : j + 1 < m := by dsimp [m]; omega
            have hm1 : pTwoQCoeff A m (j + 1) = qInt A (q₀ - j) := by
              rw [pTwoQCoeff, ite_eq_right (by dsimp [m]; omega), Nat.succ_sub_succ_eq_sub]
            have hm2 : pTwoQCoeff A q₀ j = qInt A (q₀ - j) := by
              rw [pTwoQCoeff, ite_eq_right (by omega)]
            rw [ite_eq_left hlt, hm1, hm2]; ring

/-! ### Example `\label{ex:10401}` (L286) and Exponent Erratum Counterexample -/

private lemma unit_zpow_mul (A : Rˣ) (a b : ℤ) :
    (A ^ a : Rˣ).val * (A ^ b : Rˣ).val = (A ^ (a + b) : Rˣ).val := by
  rw [← Units.val_mul, ← zpow_add]

private lemma discrepancy_4_1_0_1 (A : Rˣ) :
    discrepancy (R := R) A 4 1 0 1 =
      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 2 0 +
        qInt A 2 • (1 : PuncturedTorusSkein R A) := by
  have h := discrepancy_p_1_0_1 (R := R) A 4
  rw [show ((4 : ℕ) : ℤ) = 4 by rfl, show (4 : ℕ) / 2 + 1 = 3 by rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, mul_zero, sub_zero, qInt_zero, zero_smul, zero_add,
    Nat.cast_one, mul_one, qInt_one, Nat.cast_ofNat,
    show (4 : ℤ) - 2 = 2 by rfl, show (4 : ℤ) - 2 * 2 = 0 by rfl, neg_zero, zpow_zero,
    Units.val_one, one_mul, torusCurvePrime_of_ne (Or.inl (by decide : (2 : ℤ) ≠ 0)),
    torusCurvePrime_zero_zero] at h
  exact h

private lemma discrepancy_4_3_0_1 (A : Rˣ) :
    discrepancy (R := R) A 4 3 0 1 =
      (A ^ (2 : ℤ) : Rˣ).val • torusCurve A 2 2 +
        qInt A 2 • (1 : PuncturedTorusSkein R A) := by
  have h := discrepancy_p_p_sub_1_0_1 (R := R) A 4
  rw [show ((4 : ℕ) : ℤ) - 1 = 3 by rfl, show (4 : ℕ) / 2 + 1 = 3 by rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, mul_zero, sub_zero, qInt_zero, zero_smul, zero_add,
    Nat.cast_one, mul_one, qInt_one, Nat.cast_ofNat,
    show (4 : ℤ) - 2 = 2 by rfl, show (4 : ℤ) - 2 * 2 = 0 by rfl, zpow_zero,
    Units.val_one, one_mul, torusCurvePrime_of_ne (Or.inl (by decide : (2 : ℤ) ≠ 0)),
    torusCurvePrime_zero_zero] at h
  exact h

private lemma discrepancy_6_2_0_1 (A : Rˣ) :
    discrepancy (R := R) A 6 2 0 1 =
      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 4 1 +
        ((A ^ (2 : ℤ) : Rˣ).val * qInt A 2) • torusCurve A 2 1 := by
  have h := discrepancy_p_2_0_1 (R := R) A (p := 6) (by decide)
  have hev6 : Even (6 : ℕ) := by decide
  rw [show (6 : ℕ) / 3 = 2 by rfl, ite_eq_left hev6, show (6 - 1) / 6 = 0 by rfl,
    Finset.Icc_eq_empty (by decide : ¬(1 ≤ 0)), Finset.sum_empty, add_zero,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, qInt_one,
    show -((6 : ℤ) - 4) = -2 by rfl, show (6 : ℤ) - 2 = 4 by rfl,
    show -((6 : ℤ) - 4 * 2) = 2 by rfl, show (6 : ℤ) - 2 * 2 = 2 by rfl] at h
  exact h

private lemma discrepancy_2_1_6_2 (A : Rˣ) :
    discrepancy (R := R) A 2 1 6 2 = 0 := by
  have h := sl2Act_gammaTwoOne_discrepancy (R := R) A 6 2
  rw [show (6 : ℤ) - 2 = 4 by rfl, show 2 * (2 : ℤ) - 6 = -2 by rfl,
    show (4 : ℤ) = -(-4) by rfl, show (-2 : ℤ) = -2 by rfl, discrepancy_neg_right,
    discrepancy_1_0_k_2, ite_eq_left ⟨-2, by ring⟩] at h
  exact (sl2Act A gammaTwoOne).injective (h.trans (map_zero _).symm)

private lemma discrepancy_2_1_4_1 (A : Rˣ) :
    discrepancy (R := R) A 2 1 4 1 = 1 := by
  have h := sl2Act_gammaTwoOne_discrepancy (R := R) A 4 1
  rw [show (4 : ℤ) - 1 = 3 by rfl, show 2 * (1 : ℤ) - 4 = -2 by rfl,
    show (3 : ℤ) = -(-3) by rfl, show (-2 : ℤ) = -2 by rfl, discrepancy_neg_right,
    discrepancy_1_0_k_2] at h
  have hnot : ¬Even (-3 : ℤ) := by rw [Int.not_even_iff_odd]; exact ⟨-2, by ring⟩
  rw [ite_eq_right hnot] at h
  exact (sl2Act A gammaTwoOne).injective (h.trans (map_one _).symm)

private lemma discrepancy_2_1_2_0 (A : Rˣ) :
    discrepancy (R := R) A 2 1 2 0 = 0 := by
  have h := sl2Act_gammaTwoOne_discrepancy (R := R) A 2 0
  rw [show (2 : ℤ) - 0 = 2 by rfl, show 2 * (0 : ℤ) - 2 = -2 by rfl,
    show discrepancy (R := R) A 1 0 2 (-2) = discrepancy A 1 0 (-2) 2 by
      rw [← discrepancy_neg_right A 1 0 (-2) 2]; norm_num,
    discrepancy_1_0_k_2, ite_eq_left ⟨-1, by ring⟩] at h
  exact (sl2Act A gammaTwoOne).injective (h.trans (map_zero _).symm)

private lemma discrepancy_2_1_6_1 (A : Rˣ) :
    discrepancy (R := R) A 2 1 6 1 =
      (A ^ (2 : ℤ) : Rˣ).val • torusCurve A 2 0 +
        qInt A 2 • (1 : PuncturedTorusSkein R A) := by
  have h := sl2Act_gammaTwoOne_discrepancy (R := R) A 6 1
  rw [show (6 : ℤ) - 1 = 5 by rfl, show 2 * (1 : ℤ) - 6 = -4 by rfl,
    show discrepancy (R := R) A 1 0 5 (-4) = discrepancy A 1 0 (-5) 4 by
      rw [← discrepancy_neg_right A 1 0 (-5) 4]; norm_num,
    discrepancy_1_0_p_q_eq_rev, show (-5 : ℤ) = (-2) * 4 + 3 by ring,
    ← tw_zpow_discrepancy_s (R := R) A (-2) 4 3 1, discrepancy_4_3_0_1] at h
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast, ← _root_.inv_pow,
    pow_two, AlgEquiv.mul_apply] at h
  change _ = rev A ((tw A).symm ((tw A).symm ((A ^ (2 : ℤ) : Rˣ).val • torusCurve A 2 2 +
    qInt A 2 • (1 : PuncturedTorusSkein R A)))) at h
  have hrev1 : rev (R := R) A 1 = 1 := by
    have hmul := rev_mul (R := R) A 1 (rev A 1)
    rw [one_mul, rev_invol, one_mul] at hmul
    exact hmul.symm
  simp only [map_add, map_smul, map_one, tw_symm_torusCurve, rev_torusCurve, hrev1,
    show (2 : ℤ) - 2 = 0 by rfl, show (0 : ℤ) - 2 = -2 by rfl] at h
  have htarget : sl2Act (R := R) A gammaTwoOne
      ((A ^ (2 : ℤ) : Rˣ).val • torusCurve A 2 0 + qInt A 2 • (1 : PuncturedTorusSkein R A)) =
      (A ^ (2 : ℤ) : Rˣ).val • torusCurve A (-2) 2 + qInt A 2 • (1 : PuncturedTorusSkein R A) := by
    simp only [map_add, map_smul, map_one, sl2Act_gammaTwoOne_torusCurve]
    rw [show (2 : ℤ) - 0 = 2 by rfl, show 2 * (0 : ℤ) - 2 = -2 by rfl,
      ← torusCurve_neg A (-2) 2]
    norm_num
  exact (sl2Act A gammaTwoOne).injective (h.trans htarget.symm)

private lemma discrepancy_2_1_8_2 (A : Rˣ) :
    discrepancy (R := R) A 2 1 8 2 = torusCurve A 4 1 := by
  have h := sl2Act_gammaTwoOne_discrepancy (R := R) A 8 2
  rw [show (8 : ℤ) - 2 = 6 by rfl, show 2 * (2 : ℤ) - 8 = -4 by rfl,
    show discrepancy (R := R) A 1 0 6 (-4) = discrepancy A 1 0 (-6) 4 by
      rw [← discrepancy_neg_right A 1 0 (-6) 4]; norm_num,
    discrepancy_1_0_p_q_eq_rev, show (-6 : ℤ) = (-2) * 4 + 2 by ring,
    ← tw_zpow_discrepancy_s (R := R) A (-2) 4 2 1] at h
  have h42 : discrepancy (R := R) A 4 2 0 1 = torusCurve A 2 1 := by
    have hq := discrepancy_2q_q_0_1 (R := R) A 2
    rw [show 2 * ((2 : ℕ) : ℤ) = 4 by rfl, show ((2 : ℕ) : ℤ) = 2 by rfl,
      show (2 + 1) / 2 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton] at hq
    simp only [mul_one, Nat.reduceSub, qInt_one, one_smul, Nat.cast_one] at hq
    rw [show (2 : ℤ) - 2 + 1 = 1 by rfl, show (2 : ℤ) * 1 = 2 by rfl,
      torusCurvePrime_of_ne (Or.inl (by decide : (2 : ℤ) ≠ 0))] at hq
    exact hq
  rw [h42, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast, ← _root_.inv_pow,
    pow_two, AlgEquiv.mul_apply] at h
  change _ = rev A ((tw A).symm ((tw A).symm (torusCurve A 2 1))) at h
  rw [tw_symm_torusCurve, tw_symm_torusCurve, rev_torusCurve] at h
  rw [show (1 : ℤ) - 2 = -1 by rfl, show (-1 : ℤ) - 2 = -3 by rfl] at h
  have htarget : sl2Act (R := R) A gammaTwoOne (torusCurve A 4 1) = torusCurve A (-3) 2 := by
    rw [sl2Act_gammaTwoOne_torusCurve, show (4 : ℤ) - 1 = 3 by rfl,
      show 2 * (1 : ℤ) - 4 = -2 by rfl, ← torusCurve_neg A (-3) 2]
    norm_num
  exact (sl2Act A gammaTwoOne).injective (h.trans htarget.symm)

private lemma discrepancy_2_1_8_3 (A : Rˣ) :
    discrepancy (R := R) A 2 1 8 3 = 1 := by
  have h := sl2Act_gammaTwoOne_discrepancy (R := R) A 8 3
  rw [show (8 : ℤ) - 3 = 5 by rfl, show 2 * (3 : ℤ) - 8 = -2 by rfl,
    show discrepancy (R := R) A 1 0 5 (-2) = discrepancy A 1 0 (-5) 2 by
      rw [← discrepancy_neg_right A 1 0 (-5) 2]; norm_num,
    discrepancy_1_0_k_2] at h
  have hnot : ¬Even (-5 : ℤ) := by rw [Int.not_even_iff_odd]; exact ⟨-3, by ring⟩
  rw [ite_eq_right hnot] at h
  exact (sl2Act A gammaTwoOne).injective (h.trans (map_one _).symm)

private lemma discrepancy_8_3_0_1 (A : Rˣ) :
    discrepancy (R := R) A 8 3 0 1 =
      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 6 2 +
        ((A ^ (4 : ℤ) : Rˣ).val * qInt A 2) • torusCurve A 4 2 +
        (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 2 0 +
        (eta A + qInt A 4 • (1 : PuncturedTorusSkein R A)) := by
  have hrec := recursion_rule (R := R) A 2 1 6 2 0 1
  have h63 : discrepancy (R := R) A 2 1 6 (2 + 1) = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by decide)
  have hneg : discrepancy (R := R) A (2 - 6) (1 - 2) 0 1 = discrepancy A 4 1 0 1 := by
    rw [← discrepancy_neg_left]; congr 1
  rw [show (6 : ℤ) * 1 - 0 * 2 = 6 by rfl, show (2 : ℤ) * 2 - 6 * 1 = -2 by rfl,
    add_zero, sub_zero, h63, smul_zero, add_zero, discrepancy_2_1_6_2, zero_mul, zero_add,
    show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) + 6 = 8 by rfl, show (1 : ℤ) + 2 = 3 by rfl,
    neg_neg, hneg] at hrec
  have hscale := congr_arg ((A ^ (2 : ℤ) : Rˣ).val • ·) hrec
  simp only [smul_add, Units.smul_def, smul_smul, unit_zpow_mul,
    show (2 : ℤ) + -6 = -4 by rfl, show (2 : ℤ) + -2 = 0 by rfl, show (2 : ℤ) + 2 = 4 by rfl,
    zpow_zero, Units.val_one, one_smul] at hscale
  have hsol : discrepancy (R := R) A 8 3 0 1 =
      (A ^ (2 : ℤ) : Rˣ).val • (torusCurve A 2 1 * discrepancy A 6 2 0 1) +
        (A ^ (-4 : ℤ) : Rˣ).val • discrepancy A 2 1 6 1 -
        (A ^ (4 : ℤ) : Rˣ).val • discrepancy A 4 1 0 1 := by
    have := sub_eq_zero.mpr hscale
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  have hprod1 : torusCurve (R := R) A 2 1 * torusCurve A 4 1 =
      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 6 2 +
        (A ^ (2 : ℤ) : Rˣ).val • torusCurve A 2 0 + eta A := by
    have hm := torusCurve_mul_eq_add_eta_mul_discrepancy (R := R) A 2 1 4 1
    rw [show (2 : ℤ) * 1 - 4 * 1 = -2 by rfl, neg_neg, show (2 : ℤ) + 4 = 6 by rfl,
      show (1 : ℤ) + 1 = 2 by rfl, show (2 : ℤ) - 4 = -2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
      show torusCurve (R := R) A (-2) 0 = torusCurve A 2 0 by
        rw [← torusCurve_neg A 2 0]; simp,
      discrepancy_2_1_4_1, mul_one, Units.smul_def, Units.smul_def] at hm
    exact hm
  have hprod2 : torusCurve (R := R) A 2 1 * torusCurve A 2 1 =
      torusCurve A 4 2 + (2 : R) • (1 : PuncturedTorusSkein R A) := by
    have hm := torusCurve_mul_det_zero (R := R) A (p := 2) (q := 1) (r := 2) (s := 1) (by decide)
    rw [show (2 : ℤ) + 2 = 4 by rfl, show (1 : ℤ) + 1 = 2 by rfl, show (2 : ℤ) - 2 = 0 by rfl,
      show (1 : ℤ) - 1 = 0 by rfl, torusCurve_zero_zero] at hm
    simpa only [two_smul, one_add_one_eq_two] using hm
  rw [hsol, discrepancy_6_2_0_1, discrepancy_2_1_6_1, discrepancy_4_1_0_1, mul_add,
    mul_smul_comm, mul_smul_comm, hprod1, hprod2]
  simp only [smul_add, smul_smul, ← mul_assoc, unit_zpow_mul,
    show (2 : ℤ) + -2 = 0 by rfl, show (2 : ℤ) + 2 = 4 by rfl, show (-4 : ℤ) + 2 = -2 by rfl,
    show (4 : ℤ) + -2 = 2 by rfl, zpow_zero, Units.val_one, one_smul]
  have h1c :
      qInt A 4 • (1 : PuncturedTorusSkein R A) =
      ((A ^ (4 : ℤ) : Rˣ).val * qInt A 2 * (2 : R)) • (1 : PuncturedTorusSkein R A) +
        ((A ^ (-4 : ℤ) : Rˣ).val * qInt A 2) • (1 : PuncturedTorusSkein R A) -
        ((A ^ (4 : ℤ) : Rˣ).val * qInt A 2) • (1 : PuncturedTorusSkein R A) := by
    rw [← add_smul, ← sub_smul]
    congr 1
    have hq4 := qInt_two_mul (R := R) A 2
    simp only [show 2 * 2 = 4 by rfl, show 2 * ((2 : ℕ) : ℤ) = 4 by rfl] at hq4
    rw [hq4]; ring
  rw [h1c, show (2 : ℤ) + (-2 + -2) = -2 by rfl, show (2 : ℤ) + (-2 + 2) = 2 by rfl]
  abel

/-- Example `\label{ex:10401}` (L286, corrected exponent $+6$ on $\binom{6}{3}_T$):
over any commutative ring $R$ and unit $A \in R^\times$,
$D\binom{10\ 0}{4\ 1} = A^{-2} \binom{8}{3}_T + A^{6} [2]_{A^4} \binom{6}{3}_T +
A^{-4} [2]_{A^4} \binom{4}{1}_T + A^2 (\eta + [4]_{A^4}) \binom{2}{1}_T$.
(The source prints $A^{-6}$ instead of $A^6$ on the second term; see
`ex_10401_source_typo_counterexample`.) -/
theorem ex_10401_corrected (A : Rˣ) :
    discrepancy (R := R) A 10 4 0 1 =
      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 8 3 +
        ((A ^ (6 : ℤ) : Rˣ).val * qInt A 2) • torusCurve A 6 3 +
        ((A ^ (-4 : ℤ) : Rˣ).val * qInt A 2) • torusCurve A 4 1 +
        (A ^ (2 : ℤ) : Rˣ).val •
          ((eta A + qInt A 4 • (1 : PuncturedTorusSkein R A)) * torusCurve A 2 1) := by
  have hrec := recursion_rule (R := R) A 2 1 8 3 0 1
  have h84 : discrepancy (R := R) A 2 1 8 (3 + 1) = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by decide)
  have hneg : discrepancy (R := R) A (2 - 8) (1 - 3) 0 1 = discrepancy A 6 2 0 1 := by
    rw [← discrepancy_neg_left]; congr 1
  rw [show (8 : ℤ) * 1 - 0 * 3 = 8 by rfl, show (2 : ℤ) * 3 - 8 * 1 = -2 by rfl,
    add_zero, sub_zero, h84, smul_zero, add_zero, discrepancy_2_1_8_3, one_mul,
    show (3 : ℤ) - 1 = 2 by rfl, show (2 : ℤ) + 8 = 10 by rfl, show (1 : ℤ) + 3 = 4 by rfl,
    neg_neg, hneg] at hrec
  have hscale := congr_arg ((A ^ (2 : ℤ) : Rˣ).val • ·) hrec
  simp only [smul_add, Units.smul_def, smul_smul, unit_zpow_mul,
    show (2 : ℤ) + -8 = -6 by rfl, show (2 : ℤ) + -2 = 0 by rfl, show (2 : ℤ) + 2 = 4 by rfl,
    zpow_zero, Units.val_one, one_smul] at hscale
  have hsol : discrepancy (R := R) A 10 4 0 1 =
      (A ^ (2 : ℤ) : Rˣ).val • (torusCurve A 2 1 * discrepancy A 8 3 0 1) +
        (A ^ (-6 : ℤ) : Rˣ).val • discrepancy A 2 1 8 2 -
        (A ^ (2 : ℤ) : Rˣ).val • torusCurve A 0 1 -
        (A ^ (4 : ℤ) : Rˣ).val • discrepancy A 6 2 0 1 := by
    have := sub_eq_zero.mpr hscale
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  have hp62 : torusCurve (R := R) A 2 1 * torusCurve A 6 2 =
      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 8 3 +
        (A ^ (2 : ℤ) : Rˣ).val • torusCurve A 4 1 := by
    have hm := torusCurve_mul_eq_add_eta_mul_discrepancy (R := R) A 2 1 6 2
    rw [show (2 : ℤ) * 2 - 6 * 1 = -2 by rfl, neg_neg, show (2 : ℤ) + 6 = 8 by rfl,
      show (1 : ℤ) + 2 = 3 by rfl, show (2 : ℤ) - 6 = -4 by rfl, show (1 : ℤ) - 2 = -1 by rfl,
      show torusCurve (R := R) A (-4) (-1) = torusCurve A 4 1 by
        rw [← torusCurve_neg A 4 1],
      discrepancy_2_1_6_2, mul_zero, add_zero, Units.smul_def, Units.smul_def] at hm
    exact hm
  have hp42 : torusCurve (R := R) A 2 1 * torusCurve A 4 2 =
      torusCurve A 6 3 + torusCurve A 2 1 := by
    have hm := torusCurve_mul_det_zero (R := R) A (p := 2) (q := 1) (r := 4) (s := 2) (by decide)
    rw [show (2 : ℤ) + 4 = 6 by rfl, show (1 : ℤ) + 2 = 3 by rfl, show (2 : ℤ) - 4 = -2 by rfl,
      show (1 : ℤ) - 2 = -1 by rfl,
      show torusCurve (R := R) A (-2) (-1) = torusCurve A 2 1 by
        rw [← torusCurve_neg A 2 1]] at hm
    exact hm
  have hp20 : torusCurve (R := R) A 2 1 * torusCurve A 2 0 =
      (A ^ (-2 : ℤ) : Rˣ).val • torusCurve A 4 1 +
        (A ^ (2 : ℤ) : Rˣ).val • torusCurve A 0 1 := by
    have hm := torusCurve_mul_eq_add_eta_mul_discrepancy (R := R) A 2 1 2 0
    rw [show (2 : ℤ) * 0 - 2 * 1 = -2 by rfl, neg_neg, show (2 : ℤ) + 2 = 4 by rfl,
      show (1 : ℤ) + 0 = 1 by rfl, show (2 : ℤ) - 2 = 0 by rfl, show (1 : ℤ) - 0 = 1 by rfl,
      discrepancy_2_1_2_0, mul_zero, add_zero, Units.smul_def, Units.smul_def] at hm
    exact hm
  have hcomm_eta : torusCurve (R := R) A 2 1 *
      (eta A + qInt A 4 • (1 : PuncturedTorusSkein R A)) =
      (eta A + qInt A 4 • (1 : PuncturedTorusSkein R A)) * torusCurve A 2 1 := by
    rw [mul_add, add_mul, ← (commute_eta A (torusCurve A 2 1)).eq, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
  rw [hsol, discrepancy_8_3_0_1, discrepancy_2_1_8_2, discrepancy_6_2_0_1, mul_add, mul_add,
    mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hp62, hp42, hp20, hcomm_eta]
  simp only [smul_add, smul_smul, ← mul_assoc, unit_zpow_mul,
    show (2 : ℤ) + 4 = 6 by rfl, show (4 : ℤ) + -2 = 2 by rfl, show (4 : ℤ) + 2 = 6 by rfl]
  rw [show (2 : ℤ) + (-2 + -2) = -2 by rfl, show (2 : ℤ) + (-2 + 2) = 2 by rfl]
  have h41_coeff :
      ((A ^ (-4 : ℤ) : Rˣ).val * qInt A 2) • torusCurve (R := R) A 4 1 =
      ((A ^ (-2 : ℤ) : Rˣ).val) • torusCurve (R := R) A 4 1 +
        ((A ^ (-6 : ℤ) : Rˣ).val) • torusCurve A 4 1 := by
    rw [← add_smul]
    congr 1
    rw [qInt_two, mul_add, unit_zpow_mul, unit_zpow_mul]
    norm_num
  rw [h41_coeff]
  abel

/-- **Erratum counterexample (Example `\label{ex:10401}`, L287)**:
the source prints $A^{-6} [2]_{A^4} \binom{6}{3}_T$ instead of $A^{+6} [2]_{A^4} \binom{6}{3}_T$.
Over `LaurentPolynomial ℤ` with `A = LaurentPolynomial.genericUnit ℤ`, the printed RHS differs
from `discrepancy A 10 4 0 1` at the $(0, (6, 3))$-coordinate ($A^8 + A^4 \neq A^{-4} + A^{-8}$). -/
theorem ex_10401_source_typo_counterexample :
    let A := LaurentPolynomial.genericUnit ℤ
    discrepancy A 10 4 0 1 ≠
      (A ^ (-2 : ℤ) : (LaurentPolynomial ℤ)ˣ).val • torusCurve A 8 3 +
        ((A ^ (-6 : ℤ) : (LaurentPolynomial ℤ)ˣ).val * qInt A 2) • torusCurve A 6 3 +
        ((A ^ (-4 : ℤ) : (LaurentPolynomial ℤ)ˣ).val * qInt A 2) • torusCurve A 4 1 +
        (A ^ (2 : ℤ) : (LaurentPolynomial ℤ)ˣ).val •
          ((eta A + qInt A 4 • (1 : PuncturedTorusSkein (LaurentPolynomial ℤ) A)) *
            torusCurve A 2 1) := by
  intro A heq
  rw [ex_10401_corrected A] at heq
  have hdiff : ((A ^ (6 : ℤ) : (LaurentPolynomial ℤ)ˣ).val * qInt A 2) • torusCurve A 6 3 -
      ((A ^ (-6 : ℤ) : (LaurentPolynomial ℤ)ˣ).val * qInt A 2) • torusCurve A 6 3 = 0 := by
    have hsub := sub_eq_zero.mpr heq
    rw [← hsub]
    abel
  let s63 : HalfPlane := ⟨6, 3, (isHalfPlane_iff 6 3).mpr (Or.inl (by omega))⟩
  have hs63_ne : s63 ≠ HalfPlane.zero := by
    intro h; have := congr_arg HalfPlane.p h; simp [s63] at this
  have hc63 : torusCurve A 6 3 = mtBasis A (0, s63) := by
    rw [mtBasis_apply, mtBasisElem_of_ne_zero A 0 hs63_ne, pow_zero, one_mul]
  rw [hc63] at hdiff
  have hcoord := congr_arg (fun u ↦ (mtBasis A).repr u (0, s63)) hdiff
  rw [map_sub, map_smul, map_smul, Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    map_zero, Finsupp.zero_apply, qInt_two, mul_add, mul_add,
    unit_zpow_mul, unit_zpow_mul, unit_zpow_mul, unit_zpow_mul] at hcoord
  simp only [show (6 : ℤ) + 2 = 8 by rfl, show (6 : ℤ) + -2 = 4 by rfl,
    show (-6 : ℤ) + 2 = -4 by rfl, show (-6 : ℤ) + -2 = -8 by rfl] at hcoord
  rw [LaurentPolynomial.genericUnit_zpow_val, LaurentPolynomial.genericUnit_zpow_val,
    LaurentPolynomial.genericUnit_zpow_val, LaurentPolynomial.genericUnit_zpow_val] at hcoord
  have hc8 := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff 8) hcoord
  simp [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add] at hc8

/-! ### $S$-Chebyshev Family and Counterexample (L706--712) -/

/-- The $S$-Chebyshev torus curve family $\binom{p}{q}_S =
S_{\gcd(p, q)}\bigl(\binom{p/\gcd(p, q)}{q/\gcd(p, q)}\bigr)$ (L706--707),
using Mathlib's `Polynomial.Chebyshev.S` ($S_0(x) = 1$, $S_1(x) = x$,
$S_k(x) = x S_{k-1}(x) - S_{k-2}(x)$). For $(p, q) = (0, 0)$, $\binom{0}{0}_S = S_0 = 1$. -/
noncomputable def torusCurveS (A : Rˣ) (p q : ℤ) : PuncturedTorusSkein R A :=
  if p = 0 ∧ q = 0 then 1
  else
    let g : ℕ := Int.gcd p q
    Polynomial.aeval (torusCurve A (p / g) (q / g)) (Polynomial.Chebyshev.S R g)

/-- At $(0, 0)$, the $S$-Chebyshev curve evaluates to $1$. -/
@[simp]
theorem torusCurveS_zero_zero (A : Rˣ) :
    torusCurveS (R := R) A 0 0 = 1 := by
  rw [torusCurveS, ite_eq_left ⟨rfl, rfl⟩]

/-- At $(2, 0)$, $\binom{2}{0}_S = \binom{2}{0}_T + 1$ since $S_2(x) = x^2 - 1$ while
$T_2(x) = x^2 - 2$. -/
theorem torusCurveS_two_zero (A : Rˣ) :
    torusCurveS (R := R) A 2 0 = torusCurve A 2 0 + 1 := by
  have hne : ¬((2 : ℤ) = 0 ∧ (0 : ℤ) = 0) := by omega
  rw [torusCurveS, ite_eq_right hne]
  have hg : Int.gcd (2 : ℤ) 0 = 2 := by decide
  simp only [hg, Nat.cast_ofNat, Polynomial.Chebyshev.S_two, map_sub, map_pow, map_one,
    Polynomial.aeval_X]
  rw [show (2 : ℤ) / 2 = 1 by rfl, show (0 : ℤ) / 2 = 0 by rfl]
  have h20 : torusCurve (R := R) A 2 0 = torusCurve A 1 0 ^ 2 - 2 := by
    have h := aeval_chebyshev_C_torusCurve (R := R) A 2 1 0
    norm_num at h
    rw [← h, Polynomial.Chebyshev.C_two]
    simp [map_ofNat]
  rw [h20, show (2 : PuncturedTorusSkein R A) = 1 + 1 by exact (one_add_one_eq_two).symm]
  abel

/-- **Erratum counterexample (L709--710)**:
Lines 709--710 write $D\binom{p\ 0}{1\ 1} = \sum_{k=0}^{\lfloor p/2 \rfloor} A^{-(p-2k)}
\binom{p - 2k}{0}_S$ (missing both the $[k]_{A^4}$ weight and the $k = 0$ cancellation).
At $p = 2$ over `LaurentPolynomial ℤ` with `A = LaurentPolynomial.genericUnit ℤ`, the LHS is
$D\binom{2\ 0}{1\ 1} = 1$, while the RHS is $A^{-2} \binom{2}{0}_S + 1 =
A^{-2} \binom{2}{0}_T + (1 + A^{-2}) \neq 1$. -/
theorem remark_S_chebyshev_counterexample :
    let A := LaurentPolynomial.genericUnit ℤ
    discrepancy A 2 1 0 1 ≠
      ∑ k ∈ Finset.range (2 / 2 + 1),
        (A ^ (-((2 : ℤ) - 2 * (k : ℤ))) : (LaurentPolynomial ℤ)ˣ) •
          torusCurveS A ((2 : ℤ) - 2 * (k : ℤ)) 0 := by
  intro A heq
  rw [discrepancy_2_1_0_1, show (2 : ℕ) / 2 + 1 = 2 by rfl, Finset.sum_range_succ,
    Finset.sum_range_one] at heq
  simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one, sub_self, neg_zero,
    zpow_zero, one_smul, torusCurveS_two_zero, torusCurveS_zero_zero, Units.smul_def,
    smul_add] at heq
  let s20 : HalfPlane := ⟨2, 0, (isHalfPlane_iff 2 0).mpr (Or.inl (by omega))⟩
  have hs20_ne : s20 ≠ HalfPlane.zero := by
    intro h; have := congr_arg HalfPlane.p h; simp [s20] at this
  have hne_pair : (0, HalfPlane.zero) ≠ (0, s20) := by
    intro h; exact hs20_ne (congr_arg Prod.snd h).symm
  have h1 : (1 : PuncturedTorusSkein (LaurentPolynomial ℤ) A) =
      mtBasis A (0, HalfPlane.zero) := by
    rw [mtBasis_apply, mtBasisElem_zero_slope, pow_zero]
  have hc20 : torusCurve A 2 0 = mtBasis A (0, s20) := by
    rw [mtBasis_apply, mtBasisElem_of_ne_zero A 0 hs20_ne, pow_zero, one_mul]
  rw [h1, hc20] at heq
  have hcoord := congr_arg (fun u ↦ (mtBasis A).repr u (0, s20)) heq
  rw [map_add, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne hne_pair.symm, Finsupp.single_eq_same, smul_zero, add_zero, add_zero,
    smul_eq_mul, mul_one, LaurentPolynomial.genericUnit_zpow_val] at hcoord
  have hc := congr_arg (fun p : LaurentPolynomial ℤ ↦ p.coeff (-2)) hcoord
  simp at hc

end Papers.arxiv_2405_20159

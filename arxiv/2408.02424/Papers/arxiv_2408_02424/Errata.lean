module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kessouri, Moussa Ahmia, Hasan Arslan,
   Salim Mesbahi, "Combinatorics of $q$-Mahonian numbers of type $B$ and log-concavity",
   arXiv:2408.02424, https://arxiv.org/abs/2408.02424v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02424.KnuthNetto
public import Papers.arxiv_2408_02424.QLogConcavity
public import Papers.arxiv_2408_02424.QMahonianTypeB
public import Papers.arxiv_2408_02424.SymmetricMahonian

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies and Machine-Checked Refutations

Machine-checked counterexamples and sharpness witnesses for the literal statement discrepancies in
Kessouri, Ahmia, Arslan, and Mesbahi (`arXiv:2408.02424v1`), paired with the repaired results
proved in the main modules.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.02424v1`):
- Symmetric $q$-Mahonian three-term recurrence (`\label{qrl2}`, line 216): `erratum_qrl2_poly`,
  `erratum_qrl2_counterexample`.
- Type-$B$ Knuth–Netto range and worked example (`\label{knuth-netto}`, lines 437 and 465):
  `erratum_example_knuthNetto_4_7`, `erratum_knuthNetto_sharp_range`.
- Type-$B$ $q$-Mahonian three-term recurrence (`\label{qrecb}`, line 1009): `erratum_qrecb_poly`,
  `erratum_qrecb_counterexample`.
- Sagan path-switching level bound (`\label{dfinv}`, lines 1294–1295): `dfinvCounterexampleP1`,
  `dfinvCounterexampleP2`, `dfinvSwitchedP1`, `dfinvSwitchedP2`,
  `erratum_dfinv_sum_bound_counterexample`, `erratum_dfinv_saganSwitch_witness`.

## Formalization Notes

See `README.md#formalization-notes` for full details on all four items formalized here.
-/

public section

namespace Papers.arxiv_2408_02424

open scoped Finset Polynomial

private lemma qSymmMahonian_two_eval {R : Type*} [CommSemiring R] (q : R) :
    qSymmMahonian q 2 0 = 1 ∧ qSymmMahonian q 2 1 = q ∧
      qSymmMahonian q 2 2 = 0 ∧ qSymmMahonian q 2 (-1) = 0 := by
  have h00 : qSymmMahonian q 0 0 = 1 := by
    have h := qSymmMahonian_natCast q 0 0
    rw [qSymmGF_zero, AddMonoidAlgebra.coeff_one_zero] at h; simpa using h
  have h10 : qSymmMahonian q 1 0 = 1 := by
    rw [qSymmMahonian_sum_rec q 0 0, Finset.range_one, Finset.sum_singleton]; simp [h00]
  have h11 : qSymmMahonian q 1 1 = 0 :=
    qSymmMahonian_eq_zero_of_choose_two_lt q (n := 1) (by decide)
  have h1m : qSymmMahonian q 1 (-1) = 0 := qSymmMahonian_eq_zero_of_lt_zero q 1 (by decide)
  refine ⟨?_, ?_, qSymmMahonian_eq_zero_of_choose_two_lt q (n := 2) (by decide),
    qSymmMahonian_eq_zero_of_lt_zero q 2 (by decide)⟩
  · rw [qSymmMahonian_sum_rec q 1 0, Finset.sum_range_succ, Finset.sum_range_one]; simp [h10, h1m]
  · rw [qSymmMahonian_sum_rec q 1 1, Finset.sum_range_succ, Finset.sum_range_one]; simp [h10, h11]

/-- Polynomial comparison at $(n, k) = (3, 2)$ for the symmetric $q$-Mahonian three-term
recurrence: $i_q(3, 2) = q^4 + q^3$, whereas replacing the middle term `i_q(3, 1)` by
`i_q(2, 1)` evaluates to $q^3$, and `qSymmMahonian_sub_rec` recovers $q^4 + q^3$. -/
theorem erratum_qrl2_poly {R : Type*} [CommRing R] (q : R) :
    qSymmMahonian q 3 2 = q ^ 4 + q ^ 3 ∧
      qSymmMahonian q 2 2 + q ^ (3 - 1) * qSymmMahonian q 2 (2 - 1) -
          q ^ (3 * (3 - 1)) * qSymmMahonian q 2 (2 - 3) = q ^ 3 ∧
      qSymmMahonian q 2 2 + q ^ (3 - 1) * qSymmMahonian q 3 (2 - 1) -
          q ^ (3 * (3 - 1)) * qSymmMahonian q 2 (2 - 3) = qSymmMahonian q 3 2 := by
  rcases qSymmMahonian_two_eval q with ⟨h20, h21, h22, h2m⟩
  refine ⟨?_, by norm_num [h21, h22, h2m]; ring, by simpa using (qSymmMahonian_sub_rec q 2 2).symm⟩
  rw [qSymmMahonian_sum_rec q 2 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [h20, h21, h22]; ring

/-- Machine-checked counterexample at $(n, k) = (3, 2)$ ($n > 1$ and $0 \le k \le \binom{n}{2}$)
refuting the three-term recurrence with middle term $q^{n-1} i_q(n - 1, k - 1)$, both at $q = 1$
(`symmMahonian` and `qSymmMahonian (1 : ℤ)`) and in `ℤ[X]` (`qSymmMahonian Polynomial.X`). -/
theorem erratum_qrl2_counterexample :
    (1 < 3 ∧ (0 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ (Nat.choose 3 2 : ℤ)) ∧
      symmMahonian 3 2 = 2 ∧
      (symmMahonian 2 1 : ℤ) + symmMahonian 2 2 - symmMahonian 2 (-1) = 1 ∧
      (symmMahonian 2 1 : ℤ) + symmMahonian 2 2 - symmMahonian 2 (-1) ≠ symmMahonian 3 2 ∧
      qSymmMahonian (1 : ℤ) 3 2 = 2 ∧
      qSymmMahonian (1 : ℤ) 2 2 + (1 : ℤ) ^ (3 - 1) * qSymmMahonian (1 : ℤ) 2 (2 - 1) -
          (1 : ℤ) ^ (3 * (3 - 1)) * qSymmMahonian (1 : ℤ) 2 (2 - 3) = 1 ∧
      qSymmMahonian (Polynomial.X : ℤ[X]) 3 2 = Polynomial.X ^ 4 + Polynomial.X ^ 3 ∧
      qSymmMahonian (Polynomial.X : ℤ[X]) 2 2 +
          Polynomial.X ^ (3 - 1) * qSymmMahonian (Polynomial.X : ℤ[X]) 2 (2 - 1) -
          Polynomial.X ^ (3 * (3 - 1)) * qSymmMahonian (Polynomial.X : ℤ[X]) 2 (2 - 3) =
        Polynomial.X ^ 3 ∧
      (Polynomial.X : ℤ[X]) ^ 3 ≠ qSymmMahonian (Polynomial.X : ℤ[X]) 3 2 := by
  have h1 := erratum_qrl2_poly (1 : ℤ)
  have hX := erratum_qrl2_poly (Polynomial.X : ℤ[X])
  have hs32 : (symmMahonian 3 2 : ℤ) = 2 := by
    rw [← qSymmMahonian_one (R := ℤ) 3 2, h1.1]; norm_num
  have hs21 : (symmMahonian 2 1 : ℤ) = 1 := by
    rw [← qSymmMahonian_one (R := ℤ) 2 1, (qSymmMahonian_two_eval (1 : ℤ)).2.1]
  have hs22 : symmMahonian 2 2 = 0 := symmMahonian_eq_zero_of_choose_two_lt (by decide)
  have hs2m : symmMahonian 2 (-1) = 0 := symmMahonian_eq_zero_of_lt_zero (by decide)
  have hne : (Polynomial.X : ℤ[X]) ^ 3 ≠ Polynomial.X ^ 4 + Polynomial.X ^ 3 := fun heq ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 4) heq; norm_num [Polynomial.coeff_X_pow] at hc
  refine ⟨by decide, by omega, by rw [hs21, hs22, hs2m]; norm_num, ?_,
    by rw [h1.1]; norm_num, by rw [h1.2.1]; norm_num, hX.1, hX.2.1, by rw [hX.1]; exact hne⟩
  rw [hs32, hs21, hs22, hs2m]; norm_num

/-- Machine-checked verification of the type-$B$ Knuth–Netto evaluation at $(n, k) = (4, 7)$:
`typeBMahonian 4 7 = 44` ($7 > 4$ yet $7 \le 2 \cdot 4 + 1$), while replacing the leading
binomial $\binom{10}{7} = 120$ by $\binom{9}{5} = 126$ gives $50 \ne 44$, and restoring
$\binom{10}{7}$ recovers $120 - 20 - 56 = 44 = i_B(4, 7)$. -/
theorem erratum_example_knuthNetto_4_7 :
    ¬ (7 ≤ 4) ∧ 7 ≤ 2 * 4 + 1 ∧ typeBMahonian 4 7 = 44 ∧
      Nat.choose 9 5 = 126 ∧ Nat.choose (4 + 7 - 1) 7 = 120 ∧
      Nat.choose 9 5 ≠ Nat.choose (4 + 7 - 1) 7 ∧
      (Nat.choose 9 5 : ℤ) - Nat.choose (8 - 2 * 1) (5 - 2 * 1) -
          Nat.choose (10 - 2 * 1) (7 - 2 * 1) = 50 ∧
      (Nat.choose 9 5 : ℤ) - Nat.choose 6 3 - Nat.choose 8 5 ≠ (typeBMahonian 4 7 : ℤ) ∧
      (Nat.choose 10 7 : ℤ) - Nat.choose 6 3 - Nat.choose 8 5 = (typeBMahonian 4 7 : ℤ) := by
  have h47 := typeBMahonian_four_seven
  have hc : Nat.choose 9 5 = 126 ∧ Nat.choose (4 + 7 - 1) 7 = 120 ∧
      Nat.choose 6 3 = 20 ∧ Nat.choose 8 5 = 56 := by decide
  refine ⟨by decide, by decide, h47, hc.1, hc.2.1, by omega, ?_,
    by rw [h47, hc.1, hc.2.2.1, hc.2.2.2]; norm_num,
    by rw [h47, hc.2.2.1, hc.2.2.2, show Nat.choose 10 7 = 120 from hc.2.1]; norm_num⟩
  rw [show (8 - 2 * 1 : ℕ) = 6 by decide, show (5 - 2 * 1 : ℕ) = 3 by decide,
    show (10 - 2 * 1 : ℕ) = 8 by decide, show (7 - 2 * 1 : ℕ) = 5 by decide,
    hc.1, hc.2.2.1, hc.2.2.2]
  norm_num

/-- Sharpness of `k ≤ 2 * n + 1` in `typeBMahonian_knuthNetto_of_le_two_mul_add_one`: at
$(n, k) = (1, 4)$ ($k = 2n + 2$), `typeBMahonian 1 4 = 0` whereas the Knuth–Netto alternating sum
evaluates to $-1 \ne 0$. -/
theorem erratum_knuthNetto_sharp_range :
    typeBMahonian 1 4 = 0 ∧
      knuthBinom (1 + 4 - 1) 4 +
          (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
            knuthBinom (1 + 4 - 2 * pentagonal (j : ℤ) - 2 * j - 1)
              (4 - 2 * pentagonal (j : ℤ) - 2 * j)) +
          (∑' j : ℕ, if j = 0 then 0 else (-1 : ℤ) ^ j *
            knuthBinom (1 + 4 - 2 * pentagonal (j : ℤ) - 1) (4 - 2 * pentagonal (j : ℤ))) = -1 ∧
      (-1 : ℤ) ≠ (typeBMahonian 1 4 : ℤ) := by
  have h14 : typeBMahonian 1 4 = 0 := typeBMahonian_eq_zero_of_sq_lt (by decide)
  have hs1 := (hasSum_knuthNetto_term 1 4 (c := 2) (d := 2) (by decide)).tsum_eq
  have hs2 := (hasSum_knuthNetto_term 1 4 (c := 2) (d := 0) (by decide)).tsum_eq
  simp only [Nat.cast_one, Nat.cast_ofNat] at hs1
  simp only [Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero] at hs2
  have hsum (f : ℕ → ℤ) : ∑ j ∈ Finset.Icc 1 4, f j = f 1 + f 2 + f 3 + f 4 := by
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 4), Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have hp : pentagonal 1 = 1 ∧ pentagonal 2 = 5 ∧ pentagonal 3 = 12 ∧ pentagonal 4 = 22 := by
    simp only [pentagonal_def]; decide
  have hb : knuthBinom 4 4 = 1 ∧ knuthBinom 0 0 = 1 ∧ knuthBinom 2 2 = 1 :=
    ⟨by simpa using knuthBinom_natCast 4 4, by simpa using knuthBinom_natCast 0 0,
      by simpa using knuthBinom_natCast 2 2⟩
  refine ⟨h14, ?_, by rw [h14]; norm_num⟩
  rw [hs1, hs2, hsum, hsum]; norm_num [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hb.1, hb.2.1, hb.2.2]

/-- Polynomial comparison at $(n, k) = (2, 2)$ for the type-$B$ $q$-Mahonian three-term
recurrence: $i_{B_q}(2, 2) = q^4 + q^3$, whereas replacing the middle term $i_{B_q}(2, 1)$ by
$i_{B_q}(1, 1)$ evaluates to $q^3$, and `qTypeBMahonian_sub_rec_of_one_le` recovers $q^4 + q^3$. -/
theorem erratum_qrecb_poly {R : Type*} [CommRing R] (q : R) :
    qTypeBMahonian q 2 2 = q ^ 4 + q ^ 3 ∧
      qTypeBMahonian q 1 2 + q ^ 2 * qTypeBMahonian q 1 1 -
          q ^ (2 * 2 ^ 2) * qTypeBMahonian q 1 (2 - 2 * 2) = q ^ 3 ∧
      qTypeBMahonian q 1 2 + q ^ 2 * qTypeBMahonian q 2 1 -
          q ^ (2 * 2 ^ 2) * qTypeBMahonian q 1 (2 - 2 * 2) = qTypeBMahonian q 2 2 := by
  have h12 : qTypeBMahonian q 1 2 = 0 := qTypeBMahonian_eq_zero_of_sq_lt q (by decide)
  have h1m : qTypeBMahonian q 1 (-2) = 0 := qTypeBMahonian_eq_zero_of_lt_zero q (by decide)
  refine ⟨(table2_row2 q).2.2.1,
    by rw [show (2 : ℤ) - 2 * 2 = -2 by decide, h12, qTypeBMahonian_one_one q, h1m]; ring, ?_⟩
  simpa using (qTypeBMahonian_sub_rec_of_one_le q (by decide : 1 ≤ 2) 2).symm

/-- Machine-checked counterexample at $(n, k) = (2, 2)$ ($n > 1$ and $0 \le k \le n^2$) refuting
the three-term type-$B$ $q$-Mahonian recurrence with middle term $q^n i_{B_q}(n - 1, k - 1)$, both
at $q = 1$ (`typeBMahonian` and `qTypeBMahonian (1 : ℤ)`) and in `ℤ[X]` (`polyQTypeBMahonian ℤ`).
-/
theorem erratum_qrecb_counterexample :
    (1 < 2 ∧ (0 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ (2 ^ 2 : ℤ)) ∧
      typeBMahonian 2 2 = 2 ∧
      (typeBMahonian 1 2 : ℤ) + typeBMahonian 1 1 - typeBMahonian 1 (-2) = 1 ∧
      (typeBMahonian 1 2 : ℤ) + typeBMahonian 1 1 - typeBMahonian 1 (-2) ≠ typeBMahonian 2 2 ∧
      polyQTypeBMahonian ℤ 2 2 = Polynomial.X ^ 4 + Polynomial.X ^ 3 ∧
      polyQTypeBMahonian ℤ 1 2 + Polynomial.X ^ 2 * polyQTypeBMahonian ℤ 1 1 -
          Polynomial.X ^ (2 * 2 ^ 2) * polyQTypeBMahonian ℤ 1 (2 - 2 * 2) = Polynomial.X ^ 3 ∧
      (Polynomial.X : ℤ[X]) ^ 3 ≠ polyQTypeBMahonian ℤ 2 2 ∧
      qTypeBMahonian (1 : ℤ) 2 2 = 2 ∧
      qTypeBMahonian (1 : ℤ) 1 2 + (1 : ℤ) ^ 2 * qTypeBMahonian (1 : ℤ) 1 1 -
          (1 : ℤ) ^ (2 * 2 ^ 2) * qTypeBMahonian (1 : ℤ) 1 (2 - 2 * 2) = 1 := by
  have h1 := erratum_qrecb_poly (1 : ℤ)
  have hX := erratum_qrecb_poly (Polynomial.X : ℤ[X])
  have ht22 : (typeBMahonian 2 2 : ℤ) = 2 := by
    rw [← qTypeBMahonian_at_one 2 2, h1.1]; norm_num
  have ht12 : typeBMahonian 1 2 = 0 := typeBMahonian_eq_zero_of_sq_lt (by decide)
  have ht1m : typeBMahonian 1 (-2) = 0 := typeBMahonian_eq_zero_of_lt_zero (by decide)
  have hne : (Polynomial.X : ℤ[X]) ^ 3 ≠ Polynomial.X ^ 4 + Polynomial.X ^ 3 := fun heq ↦ by
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 4) heq; norm_num [Polynomial.coeff_X_pow] at hc
  simp_rw [polyQTypeBMahonian_def]
  exact ⟨by decide, by omega, by rw [ht12, typeBMahonian_one_one, ht1m]; norm_num,
    by rw [ht22, ht12, typeBMahonian_one_one, ht1m]; norm_num, hX.1, hX.2.1,
    by rw [hX.1]; exact hne, by rw [h1.1]; norm_num, by rw [h1.2.1]; norm_num⟩

/-- Minus path $P_1 \in \mathcal{P}^B_{2, 4}(0)$ (`E N E N N N`) from `(0, 0)` to `(2, 4)` with
vertical level counts `(1, 3)` and weight `7`. -/
def dfinvCounterexampleP1 : ShiftedTypeBPath 0 2 4 :=
  ⟨⟨[.east, .north, .east, .north, .north, .north], by decide, by decide⟩, by decide⟩

/-- Minus path $P_2 \in \mathcal{P}^B_{2, 2}(1)$ (`E N E N`) from `(0, 1)` to `(2, 3)` with
vertical level counts `(1, 1)` and weight `3`. -/
def dfinvCounterexampleP2 : ShiftedTypeBPath 1 2 2 :=
  ⟨⟨[.east, .north, .east, .north], by decide, by decide⟩, by decide⟩

/-- Switched plus path $P'_1 \in \mathcal{P}^B_{2, 3}(0)$ (`E N E N N`) from `(0, 0)` to `(2, 3)`
with vertical level counts `(1, 2)` and weight `5`. -/
def dfinvSwitchedP1 : ShiftedTypeBPath 0 2 3 :=
  ⟨⟨[.east, .north, .east, .north, .north], by decide, by decide⟩, by decide⟩

/-- Switched plus path $P'_2 \in \mathcal{P}^B_{2, 3}(1)$ (`E N E N N`) from `(0, 1)` to `(2, 4)`
with vertical level counts `(1, 2)` and weight `5`. -/
def dfinvSwitchedP2 : ShiftedTypeBPath 1 2 3 :=
  ⟨⟨[.east, .north, .east, .north, .north], by decide, by decide⟩, by decide⟩

/-- Machine-checked witness disambiguating the Sagan switching condition *"of $P_1$ and $P_2$ all
together"* at vertical level $m$ as vertical-segment union cardinality rather than literal sum
$a_m + b_m \le 2m - 1$: for `(dfinvCounterexampleP1, dfinvCounterexampleP2)` at
$(n, l, k) = (2, 3, 3)$, every column `j : Fin 2` (and every intersection vertex `v ∈ P₁ ∩ P₂`)
violates $a_m + b_m \le 2m - 1$, whereas `IsValidSwitchCol P₁ P₂ 1` and the union cardinality and
post-switch bounds at $m = 2$ hold. -/
theorem erratum_dfinv_sum_bound_counterexample :
    dfinvCounterexampleP1.1.northCountAt 1 = 1 ∧ dfinvCounterexampleP1.1.northCountAt 2 = 3 ∧
      dfinvCounterexampleP2.1.northCountAt 1 = 1 ∧ dfinvCounterexampleP2.1.northCountAt 2 = 1 ∧
      (∀ j : Fin 2, 2 * (j.1 + 1) - 1 <
        dfinvCounterexampleP1.1.northCountAt (j.1 + 1) +
          dfinvCounterexampleP2.1.northCountAt (j.1 + 1)) ∧
      (∀ v : ℕ × ℕ, v ∈ dfinvCounterexampleP1.1.vertices →
        v ∈ dfinvCounterexampleP2.1.vertices →
        2 * v.1 - 1 < dfinvCounterexampleP1.1.northCountAt v.1 +
          dfinvCounterexampleP2.1.northCountAt v.1) ∧
      ¬ IsValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 0 ∧
      IsValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 1 ∧
      #(dfinvCounterexampleP1.1.verticalStepSet 2 ∪
          dfinvCounterexampleP2.1.verticalStepSet 2) ≤ 2 * (1 + 1) - 1 ∧
      dfinvSwitchedP1.1.northCountAt 2 ≤ 2 * 2 - 1 ∧
      dfinvSwitchedP2.1.northCountAt 2 ≤ 2 * 2 - 1 := by
  have hp : dfinvCounterexampleP1.1.northCountAt 1 = 1 ∧
      dfinvCounterexampleP1.1.northCountAt 2 = 3 ∧
      dfinvCounterexampleP2.1.northCountAt 1 = 1 ∧
      dfinvCounterexampleP2.1.northCountAt 2 = 1 := by
    unfold dfinvCounterexampleP1 dfinvCounterexampleP2; decide
  have hv0 : ¬ IsValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 0 := by
    rw [isValidSwitchCol_iff]; unfold dfinvCounterexampleP1 dfinvCounterexampleP2; decide
  have hv1 : IsValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 1 := by
    rw [isValidSwitchCol_iff]; unfold dfinvCounterexampleP1 dfinvCounterexampleP2; decide
  have hunion := ((isValidSwitchCol_iff_vertices_and_union_card dfinvCounterexampleP1
    dfinvCounterexampleP2 1).mp hv1).2
  have hver : ∀ v : ℕ × ℕ, v ∈ dfinvCounterexampleP1.1.vertices →
      v ∈ dfinvCounterexampleP2.1.vertices →
      2 * v.1 - 1 < dfinvCounterexampleP1.1.northCountAt v.1 +
        dfinvCounterexampleP2.1.northCountAt v.1 := fun v hv1m hv2m ↦ by
    rw [GridPath.mem_vertices_iff] at hv1m hv2m
    have hh : dfinvCounterexampleP1.1.heightAfterEast 0 = 0 ∧
        dfinvCounterexampleP2.1.heightAfterEast 0 = 1 ∧
        dfinvCounterexampleP1.1.heightAfterEast 1 = 0 ∧
        dfinvCounterexampleP2.1.heightAfterEast 1 = 1 := by
      unfold dfinvCounterexampleP1 dfinvCounterexampleP2; decide
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2) with h0 | h1 | h2
    · rw [h0, hh.1, hh.2.2.1] at hv1m; rw [h0, hh.2.1, hh.2.2.2] at hv2m; omega
    · rw [h1, hp.1, hp.2.2.1]; decide
    · rw [h2, hp.2.1, hp.2.2.2]; decide
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, fun j ↦ ?_, hver, hv0, hv1, hunion, ?_, ?_⟩
  · fin_cases j <;> dsimp
    · rw [hp.1, hp.2.2.1]; decide
    · rw [hp.2.1, hp.2.2.2]; decide
  · unfold dfinvSwitchedP1; decide
  · unfold dfinvSwitchedP2; decide

private lemma shiftedTypeBPath_two_three_weight_ge {y₀ : ℕ} (Q : ShiftedTypeBPath y₀ 2 3) :
    5 ≤ Q.1.weight ∧ (Q.1.weight = 5 → Q.1.northCountAt 1 = 1 ∧ Q.1.northCountAt 2 = 2) := by
  have hsum : Q.1.northCountAt 1 + Q.1.northCountAt 2 = 3 := by
    simpa [Fin.sum_univ_two] using Q.1.sum_northCountAt_succ_of_zero Q.2.1
  have h1 : Q.1.northCountAt 1 ≤ 1 := by simpa using Q.2.2 ⟨0, by decide⟩
  have h2 : Q.1.northCountAt 2 ≤ 3 := by simpa using Q.2.2 ⟨1, by decide⟩
  have hw : Q.1.weight = Q.1.northCountAt 1 + 2 * Q.1.northCountAt 2 := by
    simpa [Fin.sum_univ_two] using Q.1.weight_eq_sum
  omega

private lemma shiftedTypeBPath_eq_of_northCountAt {y₀ n k : ℕ} {Q R : ShiftedTypeBPath y₀ n k}
    (hQR : ∀ i : Fin (n + 1), Q.1.northCountAt i.1 = R.1.northCountAt i.1) : Q = R := by
  have hof : ∀ {c₁ c₂ : Fin (n + 1) → ℕ} (hc₁ : ∑ i, c₁ i = k) (hc₂ : ∑ i, c₂ i = k),
      c₁ = c₂ → GridPath.ofLevelCounts y₀ c₁ hc₁ = GridPath.ofLevelCounts y₀ c₂ hc₂ := by
    intro c₁ c₂ hc₁ hc₂ h; subst h; rfl
  exact Subtype.ext <| by
    rw [← Q.1.ofLevelCounts_northCountAt, ← R.1.ofLevelCounts_northCountAt]
    exact hof Q.1.sum_fin_northCountAt R.1.sum_fin_northCountAt (funext hQR)

/-- Complete Sagan-switching witness for `(dfinvCounterexampleP1, dfinvCounterexampleP2)`:
weights `7 + 3 = 5 + 5`, last valid switching column `1` ($m = 2$), switching vertex
$v_0 = (2, 3) \in P_1 \cap P_2$, and
`saganInjection (P₁, P₂) = (dfinvSwitchedP1, dfinvSwitchedP2)`. -/
theorem erratum_dfinv_saganSwitch_witness :
    let hv := exists_validSwitchCol_of_minusPair (n := 2) (l := 3) (k := 3) (by decide) le_rfl
      dfinvCounterexampleP1 dfinvCounterexampleP2
    dfinvCounterexampleP1.1.weight = 7 ∧ dfinvCounterexampleP2.1.weight = 3 ∧
      dfinvSwitchedP1.1.weight = 5 ∧ dfinvSwitchedP2.1.weight = 5 ∧
      lastValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 hv = 1 ∧
      saganSwitchVertex dfinvCounterexampleP1 dfinvCounterexampleP2 hv = (2, 3) ∧
      saganInjection (n := 2) (l := 3) (k := 3) (by decide) le_rfl
        (dfinvCounterexampleP1, dfinvCounterexampleP2) = (dfinvSwitchedP1, dfinvSwitchedP2) := by
  intro hv
  have hv1 : IsValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 1 :=
    erratum_dfinv_sum_bound_counterexample.2.2.2.2.2.2.2.1
  have hlast : lastValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 hv = 1 := by
    have hle := Fin.le_iff_val_le_val.mp (le_lastValidSwitchCol hv hv1)
    have hlt := (lastValidSwitchCol dfinvCounterexampleP1 dfinvCounterexampleP2 hv).2
    ext; dsimp at hle ⊢; omega
  have hw : dfinvCounterexampleP1.1.weight = 7 ∧ dfinvCounterexampleP2.1.weight = 3 ∧
      dfinvSwitchedP1.1.weight = 5 ∧ dfinvSwitchedP2.1.weight = 5 := by
    unfold dfinvCounterexampleP1 dfinvCounterexampleP2 dfinvSwitchedP1 dfinvSwitchedP2; decide
  have hvtx : saganSwitchVertex dfinvCounterexampleP1 dfinvCounterexampleP2 hv = (2, 3) := by
    have hspec := saganSwitchVertex_mem_and_max dfinvCounterexampleP1 dfinvCounterexampleP2 hv
    have hm2 := (GridPath.mem_vertices_iff _ _).mp hspec.2.1
    have hmem : (2, 3) ∈ dfinvCounterexampleP1.1.vertices ∧
        (2, 3) ∈ dfinvCounterexampleP2.1.vertices := by
      simp only [GridPath.mem_vertices_iff]; unfold dfinvCounterexampleP1 dfinvCounterexampleP2
      decide
    have hmax := hspec.2.2 1 3 hv1 hmem.1 hmem.2
    have hx : (saganSwitchVertex dfinvCounterexampleP1 dfinvCounterexampleP2 hv).1 = 2 := by omega
    have hh2 : dfinvCounterexampleP2.1.heightAfterEast (2 + 1) = 3 := by
      unfold dfinvCounterexampleP2; decide
    have hy := hmax.2 hx.symm; rw [hx, hh2] at hm2; exact Prod.ext hx (by omega)
  have hinj : saganInjection (n := 2) (l := 3) (k := 3) (by decide) le_rfl
      (dfinvCounterexampleP1, dfinvCounterexampleP2) = (dfinvSwitchedP1, dfinvSwitchedP2) := by
    set res := saganInjection (n := 2) (l := 3) (k := 3) (by decide) le_rfl
      (dfinvCounterexampleP1, dfinvCounterexampleP2)
    have hwt : res.1.1.weight + res.2.1.weight = 10 := by simp [res, hw.1, hw.2.1]
    have h1 := shiftedTypeBPath_two_three_weight_ge res.1
    have h2 := shiftedTypeBPath_two_three_weight_ge res.2
    obtain ⟨h1_1, h1_2⟩ := h1.2 (by omega)
    obtain ⟨h2_1, h2_2⟩ := h2.2 (by omega)
    refine Prod.ext (shiftedTypeBPath_eq_of_northCountAt fun i ↦ ?_)
      (shiftedTypeBPath_eq_of_northCountAt fun i ↦ ?_)
    · fin_cases i
      · exact res.1.2.1.trans dfinvSwitchedP1.2.1.symm
      · exact h1_1.trans (by unfold dfinvSwitchedP1; decide)
      · exact h1_2.trans (by unfold dfinvSwitchedP1; decide)
    · fin_cases i
      · exact res.2.2.1.trans dfinvSwitchedP2.2.1.symm
      · exact h2_1.trans (by unfold dfinvSwitchedP2; decide)
      · exact h2_2.trans (by unfold dfinvSwitchedP2; decide)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hlast, hvtx, hinj⟩

end Papers.arxiv_2408_02424

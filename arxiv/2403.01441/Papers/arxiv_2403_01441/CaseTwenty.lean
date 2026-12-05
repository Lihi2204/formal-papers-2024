module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01441.AsymptoticBounds
public import Papers.arxiv_2403_01441.Defs
public import Papers.arxiv_2403_01441.ExceptionClassification
public import Papers.arxiv_2403_01441.ExpPolyEngine
public import Papers.arxiv_2403_01441.ExpPolyTables
public import Papers.arxiv_2403_01441.IntExpPoly
public import Papers.arxiv_2403_01441.LeadingAsymptotics
public import Papers.arxiv_2403_01441.PartProductBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.2 and Case $n = 20$ Log-Convexity Threshold

Proof of Lemma 3.2 (three-term upper bound for $N_\ell(20)$ and two-term lower bounds for
$N_\ell(19)$ and $N_\ell(21)$ across all $\ell \ge 1$), the analytic Case $n = 20$ threshold
(`main.tex:804–829`), and the compiling counterexample refuting the missing factor `2` in
`main.tex:816` for Abdesselam–Heim–Neuhauser, *On a mod $3$ property of $\ell$-tuples of pairwise
commuting permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal* 2024). Proved under
standard Lean axioms.

## Main declarations

- Lemma 3.2 (`main.tex:750–802`):
  `Papers.arxiv_2403_01441.commutingPermNorm_twenty_le_three_terms`,
  `Papers.arxiv_2403_01441.two_terms_le_commutingPermNorm_nineteen`,
  `Papers.arxiv_2403_01441.two_terms_le_commutingPermNorm_twentyone`,
  `Papers.arxiv_2403_01441.lemma_three_two`.
- Case $n = 20$ (`main.tex:804–829`):
  `Papers.arxiv_2403_01441.caseTwentyConst`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_twenty_neg_of_pow_bound`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_twenty_neg_of_linear_bound`.
- Literal intermediate-step counterexample (`main.tex:816`):
  `Papers.arxiv_2403_01441.not_case_twenty_intermediate_literal`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 3.3 (`main.tex:750–802`): Lemma 3.2 (`N_ℓ(20)` 3-term upper bound, `N_ℓ(19, 21)`
    2-term lower bounds).
  - Section 3.3 (`main.tex:804–829`): Case $n = 20$ discriminant upper bound and $(16/15)^{\ell-1}$
    threshold.

## Formalization Notes

See `README.md#formalization-notes` for `main.tex:816` (omitted factor `2` in the intermediate
cross term `2 C_1(20) p(20) (M_1(20) M_3(20))^{ℓ - 1}`).
-/

public section

namespace Papers.arxiv_2403_01441

open Combinatorics

/-! ### Lemma 3.2 (`main.tex:750–802`) -/

private lemma checkNormLower19_21 :
    (List.range 21).all (fun i ↦
      let ℓ := i + 1
      let tbl := normNatTable ℓ 21
      let n19 := tbl.getD 2 0
      let n21 := tbl.getD 0 0
      decide (7 * 972 ^ i + 41 * 4 * 864 ^ i ≤ 23040 * n19) &&
        decide (2187 ^ i + 140 * 1944 ^ i ≤ 645120 * n21)) = true := by
  decide

private lemma checkBnd19_20_21 :
    ((bndEntry19.1.headD (0, 0)).1 = 972) ∧
    (23040 * (bndEntry19.1.headD (0, 0)).2 = 7 * (nPolyScale 19 : ℤ)) ∧
    (((bndEntry19.1.drop 1).headD (0, 0)).1 = 864) ∧
    (5760 * ((bndEntry19.1.drop 1).headD (0, 0)).2 = 41 * (nPolyScale 19 : ℤ)) ∧
    (IntExpPoly.dominatesFrom (bndEntry19.1.drop 2) 20 = true) ∧
    ((bndEntry21.1.headD (0, 0)).1 = 2187) ∧
    (645120 * (bndEntry21.1.headD (0, 0)).2 = (nPolyScale 21 : ℤ)) ∧
    (((bndEntry21.1.drop 1).headD (0, 0)).1 = 1944) ∧
    (4608 * ((bndEntry21.1.drop 1).headD (0, 0)).2 = (nPolyScale 21 : ℤ)) ∧
    (IntExpPoly.dominatesFrom (bndEntry21.1.drop 2) 22 = true) ∧
    (IntExpPoly.compressHi 2 bndEntry20.2).length = 3 ∧
    (((IntExpPoly.compressHi 2 bndEntry20.2).headD (0, 0)).1 = 1458) ∧
    (46080 * ((IntExpPoly.compressHi 2 bndEntry20.2).headD (0, 0)).2 = (nPolyScale 20 : ℤ)) ∧
    ((((IntExpPoly.compressHi 2 bndEntry20.2).drop 1).headD (0, 0)).1 = 1296) ∧
    (27648 * (((IntExpPoly.compressHi 2 bndEntry20.2).drop 1).headD (0, 0)).2 =
      43 * (nPolyScale 20 : ℤ)) ∧
    ((((IntExpPoly.compressHi 2 bndEntry20.2).drop 2).headD (0, 0)).1 = 1215) ∧
    ((((IntExpPoly.compressHi 2 bndEntry20.2).drop 2).headD (0, 0)).2 ≤
      627 * (nPolyScale 20 : ℤ)) := by
  decide

private lemma nScaledBoundLo_nineteen_eq : nScaledBoundLo 19 = bndEntry19.1 := by
  have h := nScaledBoundRev_getD_eq 21 (21 - 19) (by decide)
  rw [nScaledBoundRev_21_eq, show 21 - 19 = 2 by rfl] at h
  exact (Prod.mk.inj h.symm).1

private lemma nScaledBoundHi_twenty_eq : nScaledBoundHi 20 = bndEntry20.2 := by
  have h := nScaledBoundRev_getD_eq 21 (21 - 20) (by decide)
  rw [nScaledBoundRev_21_eq, show 21 - 20 = 1 by rfl] at h
  exact (Prod.mk.inj h.symm).2

private lemma nScaledBoundLo_twentyone_eq : nScaledBoundLo 21 = bndEntry21.1 := by
  have h := nScaledBoundRev_getD_eq 21 (21 - 21) (by decide)
  rw [nScaledBoundRev_21_eq, show 21 - 21 = 0 by rfl] at h
  exact (Prod.mk.inj h.symm).1

private lemma list_eq_three_heads {α : Type*} (d : α) (L : List α) (h : L.length = 3) :
    L = [L.headD d, (L.drop 1).headD d, (L.drop 2).headD d] := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, R⟩⟩⟩⟩ <;> simp at h ⊢

private lemma list_cons_two_heads {α : Type*} (d : α) (L : List α) (h : 2 ≤ L.length) :
    L = L.headD d :: (L.drop 1).headD d :: L.drop 2 := by
  rcases L with _ | ⟨a, _ | ⟨b, R⟩⟩ <;> simp at h ⊢

/-- Three-term upper bound at $n = 20$ (`main.tex:753–760`) for all $\ell \ge 1$. -/
theorem commutingPermNorm_twenty_le_three_terms {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermNorm ℓ 20 ≤
      leadingCoeffC1 20 * (maxPartProduct 20 : ℚ) ^ (ℓ - 1) +
        subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
        (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1) := by
  have hcomp := IntExpPoly.le_eval_compressHi 2 (pairwise_nScaledBound 20).2 ℓ
  have hbound := (nScaledBound_eval (by decide : 20 ≤ 21) hℓ).2
  have hcomp_q : (nPolyScale 20 : ℚ) * commutingPermNorm ℓ 20 ≤
      (((IntExpPoly.compressHi 2 bndEntry20.2).eval ℓ : ℤ) : ℚ) := by
    refine hbound.trans ?_
    rw [← nScaledBoundHi_twenty_eq]
    exact_mod_cast hcomp
  rcases checkBnd19_20_21 with
    ⟨_, _, _, _, _, _, _, _, _, _, hlen, h1b, h1c, h2b, h2c, h3b, h3c⟩
  let P := IntExpPoly.compressHi 2 bndEntry20.2
  have hsplit : P = [P.headD (0, 0), (P.drop 1).headD (0, 0), (P.drop 2).headD (0, 0)] :=
    list_eq_three_heads (0, 0) P hlen
  have hc1 : (((P.headD (0, 0)).2 : ℤ) : ℚ) = leadingCoeffC1 20 * (nPolyScale 20 : ℚ) := by
    have hq : (46080 : ℚ) * ((P.headD (0, 0)).2 : ℚ) = (nPolyScale 20 : ℚ) := by exact_mod_cast h1c
    rw [show (20 : ℕ) = 3 * 6 + 2 by rfl, leadingCoeffC1_three_mul_add_two,
      show Nat.factorial 6 = 720 by decide]
    norm_num at hq ⊢; linarith
  have hc2 : ((((P.drop 1).headD (0, 0)).2 : ℤ) : ℚ) =
      subleadingCoeffC2_20 * (nPolyScale 20 : ℚ) := by
    have hq : (27648 : ℚ) * (((P.drop 1).headD (0, 0)).2 : ℚ) = 43 * (nPolyScale 20 : ℚ) := by
      exact_mod_cast h2c
    rw [subleadingCoeffC2_20_def, show Nat.factorial 4 = 24 by decide,
      show Nat.factorial 3 = 6 by decide]
    norm_num at hq ⊢; linarith
  have hc3 : ((((P.drop 2).headD (0, 0)).2 : ℤ) : ℚ) ≤
      (Fintype.card (Nat.Partition 20) : ℚ) * (nPolyScale 20 : ℚ) := by
    rw [card_partition_le_twentyone (by decide)]
    have hq : (((P.drop 2).headD (0, 0)).2 : ℚ) ≤ 627 * (nPolyScale 20 : ℚ) := by exact_mod_cast h3c
    simpa using hq
  have ht20 : (thirdMaxPartProductTwenty : ℚ) = 1215 := by
    rw [thirdMaxPartProductTwenty_def]; norm_num
  have heval_le : ((P.eval ℓ : ℤ) : ℚ) ≤ (nPolyScale 20 : ℚ) *
      (leadingCoeffC1 20 * (maxPartProduct 20 : ℚ) ^ (ℓ - 1) +
        subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
        (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) := by
    conv_lhs => rw [hsplit]
    simp only [IntExpPoly.eval_cons, IntExpPoly.eval_nil, add_zero]
    rw [h1b, h2b, h3b, show maxPartProduct 20 = 1458 by decide,
      show secondMaxPartProduct 20 = 1296 by
        rw [show (20 : ℕ) = 3 * 4 + 8 by rfl, secondMaxPartProduct_three_mul_add_eight,
          secondMaxPartProductModTwo_def]; norm_num,
      ht20]
    push_cast
    rw [hc1, hc2]
    have hpow_nn : (0 : ℚ) ≤ (1215 : ℚ) ^ (ℓ - 1) := by positivity
    calc leadingCoeffC1 20 * (nPolyScale 20 : ℚ) * (1458 : ℚ) ^ (ℓ - 1) +
          (subleadingCoeffC2_20 * (nPolyScale 20 : ℚ) * (1296 : ℚ) ^ (ℓ - 1) +
            (((P.drop 2).headD (0, 0)).2 : ℚ) * (1215 : ℚ) ^ (ℓ - 1))
        ≤ leadingCoeffC1 20 * (nPolyScale 20 : ℚ) * (1458 : ℚ) ^ (ℓ - 1) +
            (subleadingCoeffC2_20 * (nPolyScale 20 : ℚ) * (1296 : ℚ) ^ (ℓ - 1) +
              (Fintype.card (Nat.Partition 20) : ℚ) * (nPolyScale 20 : ℚ) *
                (1215 : ℚ) ^ (ℓ - 1)) := by gcongr
      _ = _ := by ring
  have hsc : (0 : ℚ) < (nPolyScale 20 : ℚ) := Nat.cast_pos.mpr (nPolyScale_pos 20)
  exact le_of_mul_le_mul_left (hcomp_q.trans heval_le) hsc

/-- Two-term lower bound at $n = 19$ (`main.tex:763–769`) for all $\ell \ge 1$. -/
theorem two_terms_le_commutingPermNorm_nineteen {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    leadingCoeffC1 19 * (maxPartProduct 19 : ℚ) ^ (ℓ - 1) +
        subleadingCoeffC2_19 * (secondMaxPartProduct 19 : ℚ) ^ (ℓ - 1) ≤
      commutingPermNorm ℓ 19 := by
  have hm1 : (maxPartProduct 19 : ℚ) = 972 := by
    rw [show (19 : ℕ) = 3 * 5 + 4 by rfl, maxPartProduct_three_mul_add_four]; norm_num
  have hm2 : (secondMaxPartProduct 19 : ℚ) = 864 := by
    rw [show (19 : ℕ) = 3 * 3 + 10 by rfl, secondMaxPartProduct_three_mul_add_ten]; norm_num
  have hc1 : leadingCoeffC1 19 = 7 / 23040 := by
    rw [show (19 : ℕ) = 3 * 5 + 4 by rfl, leadingCoeffC1_three_mul_add_four,
      show Nat.factorial 5 = 120 by decide]; norm_num
  have hc2 : subleadingCoeffC2_19 = 41 / 5760 := by
    rw [subleadingCoeffC2_19_def, show Nat.factorial 6 = 720 by decide]; norm_num
  rw [hm1, hm2, hc1, hc2]
  by_cases h21 : ℓ ≤ 21
  · have hchk := checkNormLower19_21
    rw [List.all_eq_true] at hchk
    have hcell := hchk (ℓ - 1) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq, show ℓ - 1 + 1 = ℓ by omega] at hcell
    obtain ⟨_, hget⟩ := normNatTable_spec hℓ (by decide : 21 ≤ 31)
    have hn19 := hget 2 (by decide)
    rw [show 21 - 2 = 19 by rfl] at hn19
    have hnat := hcell.1
    rw [hn19] at hnat
    have hq : (7 : ℚ) * (972 : ℚ) ^ (ℓ - 1) + 41 * 4 * (864 : ℚ) ^ (ℓ - 1) ≤
        23040 * (commutingPermNormNat ℓ 19 : ℚ) := by
      have hcast : ((7 * 972 ^ (ℓ - 1) + 41 * 4 * 864 ^ (ℓ - 1) : ℕ) : ℚ) ≤
          ((23040 * commutingPermNormNat ℓ 19 : ℕ) : ℚ) := Nat.cast_le.mpr hnat
      push_cast at hcast; linarith
    rw [ratCast_commutingPermNormNat hℓ] at hq
    linarith
  · have h20 : 20 ≤ ℓ := by omega
    rcases checkBnd19_20_21 with ⟨h1b, h1c, h2b, h2c, hdom, _⟩
    have hbound := (nScaledBound_eval (by decide : 19 ≤ 21) hℓ).1
    rw [nScaledBoundLo_nineteen_eq] at hbound
    have hlen2 : 2 ≤ bndEntry19.1.length := by decide
    have hsplit := list_cons_two_heads (0, 0) bndEntry19.1 hlen2
    have hpos : (0 : ℤ) < IntExpPoly.eval (bndEntry19.1.drop 2) ℓ :=
      IntExpPoly.eval_pos_of_dominatesFrom hdom h20
    have hhead :
        ((nPolyScale 19 : ℚ) *
            (7 / 23040 * (972 : ℚ) ^ (ℓ - 1) + 41 / 5760 * (864 : ℚ) ^ (ℓ - 1))) ≤
          ((bndEntry19.1.eval ℓ : ℤ) : ℚ) := by
      have h1q : ((bndEntry19.1.headD (0, 0)).2 : ℚ) =
          (7 / 23040 : ℚ) * (nPolyScale 19 : ℚ) := by
        have h1' : (23040 : ℚ) * ((bndEntry19.1.headD (0, 0)).2 : ℚ) =
            7 * (nPolyScale 19 : ℚ) := by
          exact_mod_cast h1c
        linarith
      have h2q : (((bndEntry19.1.drop 1).headD (0, 0)).2 : ℚ) =
          (41 / 5760 : ℚ) * (nPolyScale 19 : ℚ) := by
        have h2' : (5760 : ℚ) * (((bndEntry19.1.drop 1).headD (0, 0)).2 : ℚ) =
            41 * (nPolyScale 19 : ℚ) := by
          exact_mod_cast h2c
        linarith
      have hpos_q : (0 : ℚ) < (IntExpPoly.eval (bndEntry19.1.drop 2) ℓ : ℚ) := by
        exact_mod_cast hpos
      conv_rhs => rw [hsplit]
      simp only [IntExpPoly.eval_cons]
      rw [h1b, h2b]
      push_cast
      rw [h1q, h2q]
      linarith
    have hsc : (0 : ℚ) < (nPolyScale 19 : ℚ) := Nat.cast_pos.mpr (nPolyScale_pos 19)
    exact le_of_mul_le_mul_left (hhead.trans hbound) hsc

/-- Two-term lower bound at $n = 21$ (`main.tex:763–769`) for all $\ell \ge 1$. -/
theorem two_terms_le_commutingPermNorm_twentyone {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    leadingCoeffC1 21 * (maxPartProduct 21 : ℚ) ^ (ℓ - 1) +
        subleadingCoeffC2_21 * (secondMaxPartProduct 21 : ℚ) ^ (ℓ - 1) ≤
      commutingPermNorm ℓ 21 := by
  have hm1 : (maxPartProduct 21 : ℚ) = 2187 := by
    rw [show (21 : ℕ) = 3 * 7 by rfl, maxPartProduct_three_mul]; norm_num
  have hm2 : (secondMaxPartProduct 21 : ℚ) = 1944 := by
    rw [show (21 : ℕ) = 3 * 5 + 6 by rfl, secondMaxPartProduct_three_mul_add_six]; norm_num
  have hc1 : leadingCoeffC1 21 = 1 / 645120 := by
    rw [show (21 : ℕ) = 3 * 7 by rfl, leadingCoeffC1_three_mul,
      show Nat.factorial 7 = 5040 by decide]; norm_num
  have hc2 : subleadingCoeffC2_21 = 1 / 4608 := by
    rw [subleadingCoeffC2_21_def, show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 4 = 24 by decide]; norm_num
  rw [hm1, hm2, hc1, hc2]
  by_cases h21 : ℓ ≤ 21
  · have hchk := checkNormLower19_21
    rw [List.all_eq_true] at hchk
    have hcell := hchk (ℓ - 1) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq, show ℓ - 1 + 1 = ℓ by omega] at hcell
    obtain ⟨_, hget⟩ := normNatTable_spec hℓ (by decide : 21 ≤ 31)
    have hn21 := hget 0 (by decide)
    rw [Nat.sub_zero] at hn21
    have hnat := hcell.2
    rw [hn21] at hnat
    have hq : (2187 : ℚ) ^ (ℓ - 1) + 140 * (1944 : ℚ) ^ (ℓ - 1) ≤
        645120 * (commutingPermNormNat ℓ 21 : ℚ) := by
      have hcast : ((2187 ^ (ℓ - 1) + 140 * 1944 ^ (ℓ - 1) : ℕ) : ℚ) ≤
          ((645120 * commutingPermNormNat ℓ 21 : ℕ) : ℚ) := Nat.cast_le.mpr hnat
      push_cast at hcast; exact hcast
    rw [ratCast_commutingPermNormNat hℓ] at hq
    linarith
  · have h22 : 22 ≤ ℓ := by omega
    rcases checkBnd19_20_21 with ⟨_, _, _, _, _, h1b, h1c, h2b, h2c, hdom, _⟩
    have hbound := (nScaledBound_eval (by decide : 21 ≤ 21) hℓ).1
    rw [nScaledBoundLo_twentyone_eq] at hbound
    have hlen2 : 2 ≤ bndEntry21.1.length := by decide
    have hsplit := list_cons_two_heads (0, 0) bndEntry21.1 hlen2
    have hpos : (0 : ℤ) < IntExpPoly.eval (bndEntry21.1.drop 2) ℓ :=
      IntExpPoly.eval_pos_of_dominatesFrom hdom h22
    have hhead :
        ((nPolyScale 21 : ℚ) * (1 / 645120 * (2187 : ℚ) ^ (ℓ - 1) +
            1 / 4608 * (1944 : ℚ) ^ (ℓ - 1))) ≤
          ((bndEntry21.1.eval ℓ : ℤ) : ℚ) := by
      have h1q : ((bndEntry21.1.headD (0, 0)).2 : ℚ) =
          (1 / 645120 : ℚ) * (nPolyScale 21 : ℚ) := by
        have h1' : (645120 : ℚ) * ((bndEntry21.1.headD (0, 0)).2 : ℚ) = (nPolyScale 21 : ℚ) := by
          exact_mod_cast h1c
        linarith
      have h2q : (((bndEntry21.1.drop 1).headD (0, 0)).2 : ℚ) =
          (1 / 4608 : ℚ) * (nPolyScale 21 : ℚ) := by
        have h2' : (4608 : ℚ) * (((bndEntry21.1.drop 1).headD (0, 0)).2 : ℚ) =
            (nPolyScale 21 : ℚ) := by
          exact_mod_cast h2c
        linarith
      have hpos_q : (0 : ℚ) < (IntExpPoly.eval (bndEntry21.1.drop 2) ℓ : ℚ) := by
        exact_mod_cast hpos
      conv_rhs => rw [hsplit]
      simp only [IntExpPoly.eval_cons]
      rw [h1b, h2b]
      push_cast
      rw [h1q, h2q]
      linarith
    have hsc : (0 : ℚ) < (nPolyScale 21 : ℚ) := Nat.cast_pos.mpr (nPolyScale_pos 21)
    exact le_of_mul_le_mul_left (hhead.trans hbound) hsc

/-- Three-term upper bound for $n = 20$ and two-term lower bounds for $n \in \{19, 21\}$ across
all $\ell \ge 1$. -/
theorem lemma_three_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermNorm ℓ 20 ≤
        leadingCoeffC1 20 * (maxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1) ∧
      leadingCoeffC1 19 * (maxPartProduct 19 : ℚ) ^ (ℓ - 1) +
          subleadingCoeffC2_19 * (secondMaxPartProduct 19 : ℚ) ^ (ℓ - 1) ≤
        commutingPermNorm ℓ 19 ∧
      leadingCoeffC1 21 * (maxPartProduct 21 : ℚ) ^ (ℓ - 1) +
          subleadingCoeffC2_21 * (secondMaxPartProduct 21 : ℚ) ^ (ℓ - 1) ≤
        commutingPermNorm ℓ 21 :=
  ⟨commutingPermNorm_twenty_le_three_terms hℓ, two_terms_le_commutingPermNorm_nineteen hℓ,
    two_terms_le_commutingPermNorm_twentyone hℓ⟩

/-! ### Case $n = 20$ (`main.tex:804–829`) and Literal Step Counterexample (`main.tex:816`) -/

/-- Corrected Case `n = 20` threshold constant (`main.tex:820–826`):
$\frac{3! 6! 7! 2^{10}}{211} \left((C_2(20) + p(20))^2 + 2 C_1(20) p(20)\right)$. -/
def caseTwentyConst : ℚ :=
  ((Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) * (Nat.factorial 7 : ℚ) * 2 ^ 10 / 211) *
    ((subleadingCoeffC2_20 + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
      2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ))

/-- Definitional unfolding of `caseTwentyConst`. -/
theorem caseTwentyConst_def :
    caseTwentyConst =
      ((Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) * (Nat.factorial 7 : ℚ) * 2 ^ 10 / 211) *
        ((subleadingCoeffC2_20 + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
          2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ)) := by
  rw [caseTwentyConst]

private lemma case_twenty_proxy_expansion (ℓ : ℕ) :
    (leadingCoeffC1 20 * (maxPartProduct 20 : ℚ) ^ (ℓ - 1) +
        subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
        (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 -
      (leadingCoeffC1 19 * (maxPartProduct 19 : ℚ) ^ (ℓ - 1) +
          subleadingCoeffC2_19 * (secondMaxPartProduct 19 : ℚ) ^ (ℓ - 1)) *
        (leadingCoeffC1 21 * (maxPartProduct 21 : ℚ) ^ (ℓ - 1) +
          subleadingCoeffC2_21 * (secondMaxPartProduct 21 : ℚ) ^ (ℓ - 1)) =
      -((211 : ℚ) / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) *
          2 ^ 10)) * ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) +
        (subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 +
        2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ) *
          ((maxPartProduct 20 * thirdMaxPartProductTwenty : ℕ) : ℚ) ^ (ℓ - 1) -
        subleadingCoeffC2_19 * subleadingCoeffC2_21 *
          ((secondMaxPartProduct 19 * secondMaxPartProduct 21 : ℕ) : ℚ) ^ (ℓ - 1) := by
  have hm20 : (maxPartProduct 20 : ℚ) = 1458 := by
    rw [show maxPartProduct 20 = 1458 by decide]; norm_num
  have hm19 : (maxPartProduct 19 : ℚ) = 972 := by
    rw [show (19 : ℕ) = 3 * 5 + 4 by rfl, maxPartProduct_three_mul_add_four]; norm_num
  have hm21 : (maxPartProduct 21 : ℚ) = 2187 := by
    rw [show (21 : ℕ) = 3 * 7 by rfl, maxPartProduct_three_mul]; norm_num
  have hs19 : (secondMaxPartProduct 19 : ℚ) = 864 := by
    rw [show (19 : ℕ) = 3 * 3 + 10 by rfl, secondMaxPartProduct_three_mul_add_ten]; norm_num
  have hs20 : (secondMaxPartProduct 20 : ℚ) = 1296 := by
    rw [show (20 : ℕ) = 3 * 4 + 8 by rfl, secondMaxPartProduct_three_mul_add_eight,
      secondMaxPartProductModTwo_def]; norm_num
  have hs21 : (secondMaxPartProduct 21 : ℚ) = 1944 := by
    rw [show (21 : ℕ) = 3 * 5 + 6 by rfl, secondMaxPartProduct_three_mul_add_six]; norm_num
  have hm3 : (thirdMaxPartProductTwenty : ℚ) = 1215 := by
    rw [thirdMaxPartProductTwenty_def]; norm_num
  have hc1_20 : leadingCoeffC1 20 = 1 / 46080 := by
    rw [show (20 : ℕ) = 3 * 6 + 2 by rfl, leadingCoeffC1_three_mul_add_two,
      show Nat.factorial 6 = 720 by decide]; norm_num
  have hc1_19 : leadingCoeffC1 19 = 7 / 23040 := by
    rw [show (19 : ℕ) = 3 * 5 + 4 by rfl, leadingCoeffC1_three_mul_add_four,
      show Nat.factorial 5 = 120 by decide]; norm_num
  have hc1_21 : leadingCoeffC1 21 = 1 / 645120 := by
    rw [show (21 : ℕ) = 3 * 7 by rfl, leadingCoeffC1_three_mul,
      show Nat.factorial 7 = 5040 by decide]; norm_num
  have hc2_19 : subleadingCoeffC2_19 = 41 / 5760 := by
    rw [subleadingCoeffC2_19_def, show Nat.factorial 6 = 720 by decide]; norm_num
  have hc2_20 : subleadingCoeffC2_20 = 43 / 27648 := by
    rw [subleadingCoeffC2_20_def, show Nat.factorial 4 = 24 by decide,
      show Nat.factorial 3 = 6 by decide]; norm_num
  have hc2_21 : subleadingCoeffC2_21 = 1 / 4608 := by
    rw [subleadingCoeffC2_21_def, show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 4 = 24 by decide]; norm_num
  have hp1 : ((1458 : ℚ) ^ (ℓ - 1)) ^ 2 = (972 : ℚ) ^ (ℓ - 1) * (2187 : ℚ) ^ (ℓ - 1) := by
    rw [← pow_mul, mul_comm (ℓ - 1) 2, pow_mul, ← mul_pow]; norm_num
  have hp2 : (1458 : ℚ) ^ (ℓ - 1) * (1296 : ℚ) ^ (ℓ - 1) =
      ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) := by
    rw [← mul_pow]; norm_num
  have hp3 : (972 : ℚ) ^ (ℓ - 1) * (1944 : ℚ) ^ (ℓ - 1) =
      ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) := by
    rw [← mul_pow]; norm_num
  have hp4 : (864 : ℚ) ^ (ℓ - 1) * (2187 : ℚ) ^ (ℓ - 1) =
      ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) := by
    rw [← mul_pow]; norm_num
  have hp5 : (1458 : ℚ) ^ (ℓ - 1) * (1215 : ℚ) ^ (ℓ - 1) =
      ((1458 * 1215 : ℕ) : ℚ) ^ (ℓ - 1) := by
    rw [← mul_pow]; norm_num
  have hp6 : (864 : ℚ) ^ (ℓ - 1) * (1944 : ℚ) ^ (ℓ - 1) =
      ((864 * 1944 : ℕ) : ℚ) ^ (ℓ - 1) := by
    rw [← mul_pow]; norm_num
  rw [hm20, hm19, hm21, hs19, hs20, hs21, hm3,
    show maxPartProduct 20 * thirdMaxPartProductTwenty = 1458 * 1215 by
      rw [show maxPartProduct 20 = 1458 by decide, thirdMaxPartProductTwenty_def]; norm_num,
    show secondMaxPartProduct 19 * secondMaxPartProduct 21 = 864 * 1944 by
      rw [show (19 : ℕ) = 3 * 3 + 10 by rfl, secondMaxPartProduct_three_mul_add_ten,
        show (21 : ℕ) = 3 * 5 + 6 by rfl, secondMaxPartProduct_three_mul_add_six]; norm_num,
    hc1_20, hc1_19, hc1_21, hc2_19, hc2_20, hc2_21,
    show Nat.factorial 7 = 5040 by decide, show Nat.factorial 3 = 6 by decide,
    show Nat.factorial 6 = 720 by decide]
  linear_combination
    (1 / 46080) ^ 2 * hp1 + (2 * (1 / 46080) * (43 / 27648)) * hp2 -
      ((7 / 23040) * (1 / 4608)) * hp3 - ((41 / 5760) * (1 / 645120)) * hp4 +
      (2 * (1 / 46080) * (Fintype.card (Nat.Partition 20) : ℚ)) * hp5 -
      ((41 / 5760) * (1 / 4608)) * hp6

/-- Analytic Case $n = 20$ criterion (`main.tex:804–829`) from the three-term/two-term bounds:
if `caseTwentyConst ≤ (16 / 15) ^ (ℓ - 1)`, then $\Delta_\ell(20) < 0$. -/
theorem commutingPermDiscr_twenty_neg_of_pow_bound {ℓ : ℕ}
    (hpow : caseTwentyConst ≤ (16 / 15 : ℚ) ^ (ℓ - 1)) :
    commutingPermDiscr ℓ 20 < 0 := by
  have h1lt : (1 : ℚ) < (16 / 15 : ℚ) ^ (ℓ - 1) := by
    have hK : (1 : ℚ) < caseTwentyConst := by
      rw [caseTwentyConst_def, subleadingCoeffC2_20_def,
        show (20 : ℕ) = 3 * 6 + 2 by rfl, leadingCoeffC1_three_mul_add_two,
        card_partition_le_twentyone (by decide), show Nat.factorial 3 = 6 by decide,
        show Nat.factorial 4 = 24 by decide, show Nat.factorial 6 = 720 by decide,
        show Nat.factorial 7 = 5040 by decide]
      norm_num
    linarith
  have hℓ1 : 1 ≤ ℓ := by
    by_contra hlt; have h0 : ℓ - 1 = 0 := by omega
    rw [h0, pow_zero] at h1lt; exact lt_irrefl (1 : ℚ) h1lt
  rcases lemma_three_two hℓ1 with ⟨hU20, hL19, hL21⟩
  have hproxy_le : commutingPermDiscr ℓ 20 ≤
      (leadingCoeffC1 20 * (maxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 -
        (leadingCoeffC1 19 * (maxPartProduct 19 : ℚ) ^ (ℓ - 1) +
            subleadingCoeffC2_19 * (secondMaxPartProduct 19 : ℚ) ^ (ℓ - 1)) *
          (leadingCoeffC1 21 * (maxPartProduct 21 : ℚ) ^ (ℓ - 1) +
            subleadingCoeffC2_21 * (secondMaxPartProduct 21 : ℚ) ^ (ℓ - 1)) := by
    rw [commutingPermDiscr_of_one_le _ (by decide : 1 ≤ 20), show 20 - 1 = 19 by rfl]
    have hsq := pow_le_pow_left₀ (commutingPermNorm_pos ℓ 20).le hU20 2
    have hL19_nn : 0 ≤ leadingCoeffC1 19 * (maxPartProduct 19 : ℚ) ^ (ℓ - 1) +
        subleadingCoeffC2_19 * (secondMaxPartProduct 19 : ℚ) ^ (ℓ - 1) := by
      rw [subleadingCoeffC2_19_def]; have := leadingCoeffC1_pos 19; positivity
    have hL21_nn : 0 ≤ leadingCoeffC1 21 * (maxPartProduct 21 : ℚ) ^ (ℓ - 1) +
        subleadingCoeffC2_21 * (secondMaxPartProduct 21 : ℚ) ^ (ℓ - 1) := by
      rw [subleadingCoeffC2_21_def]; have := leadingCoeffC1_pos 21; positivity
    have hprod := mul_le_mul hL19 hL21 hL21_nn (commutingPermNorm_pos ℓ 19).le
    linarith
  rw [case_twenty_proxy_expansion] at hproxy_le
  have hdrop_pos : 0 < subleadingCoeffC2_19 * subleadingCoeffC2_21 *
      ((secondMaxPartProduct 19 * secondMaxPartProduct 21 : ℕ) : ℚ) ^ (ℓ - 1) := by
    rw [subleadingCoeffC2_19_def, subleadingCoeffC2_21_def]
    have hs19 : 0 < secondMaxPartProduct 19 := secondMaxPartProduct_pos (by decide)
    have hs21 : 0 < secondMaxPartProduct 21 := secondMaxPartProduct_pos (by decide)
    positivity
  have hM_eq : ((maxPartProduct 20 * thirdMaxPartProductTwenty : ℕ) : ℚ) = (10 * 3 ^ 11 : ℚ) := by
    rw [show maxPartProduct 20 = 1458 by decide, thirdMaxPartProductTwenty_def]
    norm_num
  have h20_tail_le :
      (subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
        (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 ≤
      (subleadingCoeffC2_20 + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 *
        (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) := by
    have hs20 : (secondMaxPartProduct 20 : ℚ) = 1296 := by
      rw [show (20 : ℕ) = 3 * 4 + 8 by rfl, secondMaxPartProduct_three_mul_add_eight,
        secondMaxPartProductModTwo_def]; norm_num
    have ht20 : (thirdMaxPartProductTwenty : ℚ) = 1215 := by
      rw [thirdMaxPartProductTwenty_def]; norm_num
    have hc2_nn : 0 ≤ subleadingCoeffC2_20 := by rw [subleadingCoeffC2_20_def]; positivity
    have hp_nn : 0 ≤ (Fintype.card (Nat.Partition 20) : ℚ) := Nat.cast_nonneg _
    rw [hs20, ht20, add_sq, add_sq]
    have h1 : ((1296 : ℚ) ^ (ℓ - 1)) ^ 2 ≤ (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) := by
      rw [← pow_mul, mul_comm (ℓ - 1) 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h2 : (1296 : ℚ) ^ (ℓ - 1) * (1215 : ℚ) ^ (ℓ - 1) ≤ (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h3 : ((1215 : ℚ) ^ (ℓ - 1)) ^ 2 ≤ (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) := by
      rw [← pow_mul, mul_comm (ℓ - 1) 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    nlinarith [sq_nonneg subleadingCoeffC2_20, sq_nonneg (Fintype.card (Nat.Partition 20) : ℚ),
      mul_nonneg hc2_nn hp_nn]
  have h1615 : ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) =
      (16 / 15 : ℚ) ^ (ℓ - 1) * (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) := by
    rw [← mul_pow]; congr 1; norm_num
  have hmain_nonpos :
      -((211 : ℚ) / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) *
          2 ^ 10)) * ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) +
        ((subleadingCoeffC2_20 + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
          2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ)) *
          (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) ≤ 0 := by
    have hconst_le :
        (subleadingCoeffC2_20 + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
          2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ) ≤
        ((211 : ℚ) / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) *
          2 ^ 10)) * (16 / 15 : ℚ) ^ (ℓ - 1) := by
      rw [caseTwentyConst_def] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow
        (by positivity : (0 : ℚ) ≤ 211 / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) *
          (Nat.factorial 6 : ℚ) * 2 ^ 10))
      rw [show Nat.factorial 3 = 6 by decide, show Nat.factorial 6 = 720 by decide,
        show Nat.factorial 7 = 5040 by decide] at hmul ⊢
      linarith
    have hpow_pos : (0 : ℚ) < (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) := by positivity
    rw [h1615]
    nlinarith [mul_le_mul_of_nonneg_right hconst_le hpow_pos.le]
  rw [hM_eq] at hproxy_le
  have h1 : commutingPermDiscr ℓ 20 <
      -((211 : ℚ) / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) *
          2 ^ 10)) * ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) +
        (subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 +
        2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ) *
          (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) :=
    hproxy_le.trans_lt (sub_lt_self _ hdrop_pos)
  have h2 :
      -((211 : ℚ) / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) *
          2 ^ 10)) * ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) +
        (subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 +
        2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ) *
          (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) ≤
      -((211 : ℚ) / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) *
          2 ^ 10)) * ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) +
        ((subleadingCoeffC2_20 + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
          2 * leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ)) *
          (10 * 3 ^ 11 : ℚ) ^ (ℓ - 1) := by
    rw [add_mul, ← add_assoc]
    gcongr
  exact (h1.trans_le h2).trans_le hmain_nonpos

/-- Linear threshold for Case $n = 20$ (`main.tex:341` corrected with $C_2(20)$ from
`main.tex:820–826`): if `1 + 15 * (caseTwentyConst - 1) ≤ ℓ`, then $\Delta_\ell(20) < 0$. -/
theorem commutingPermDiscr_twenty_neg_of_linear_bound {ℓ : ℕ}
    (hℓ : 1 + 15 * (caseTwentyConst - 1) ≤ (ℓ : ℚ)) :
    commutingPermDiscr ℓ 20 < 0 := by
  have hK : (1 : ℚ) < caseTwentyConst := by
    rw [caseTwentyConst_def, subleadingCoeffC2_20_def,
      show (20 : ℕ) = 3 * 6 + 2 by rfl, leadingCoeffC1_three_mul_add_two,
      card_partition_le_twentyone (by decide), show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 4 = 24 by decide, show Nat.factorial 6 = 720 by decide,
      show Nat.factorial 7 = 5040 by decide]
    norm_num
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt; have : (ℓ : ℚ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
    linarith
  have hbern := one_add_mul_le_pow_rat (x := (1 / 15 : ℚ)) (by norm_num) (ℓ - 1)
  rw [show (1 : ℚ) + 1 / 15 = 16 / 15 by norm_num,
    show ((ℓ - 1 : ℕ) : ℚ) = (ℓ : ℚ) - 1 by exact_mod_cast Nat.cast_sub (by omega)] at hbern
  exact commutingPermDiscr_twenty_neg_of_pow_bound (by linarith)

/-- Counterexample refuting the intermediate step `main.tex:816`, where the factor `2` in front of
$C_1(20) p(20) (M_1(20) M_3(20))^{\ell - 1}$ is omitted: for every $\ell \in \mathbb{N}$, the
three-term upper vs. two-term lower proxy difference strictly exceeds the literal RHS. -/
theorem not_case_twenty_intermediate_literal (ℓ : ℕ) :
    ¬ ((leadingCoeffC1 20 * (maxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 -
        (leadingCoeffC1 19 * (maxPartProduct 19 : ℚ) ^ (ℓ - 1) +
            subleadingCoeffC2_19 * (secondMaxPartProduct 19 : ℚ) ^ (ℓ - 1)) *
          (leadingCoeffC1 21 * (maxPartProduct 21 : ℚ) ^ (ℓ - 1) +
            subleadingCoeffC2_21 * (secondMaxPartProduct 21 : ℚ) ^ (ℓ - 1)) <
      -((211 : ℚ) / ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) *
          2 ^ 10)) * ((2 ^ 5 * 3 ^ 10 : ℕ) : ℚ) ^ (ℓ - 1) +
        (subleadingCoeffC2_20 * (secondMaxPartProduct 20 : ℚ) ^ (ℓ - 1) +
          (Fintype.card (Nat.Partition 20) : ℚ) * (thirdMaxPartProductTwenty : ℚ) ^ (ℓ - 1)) ^ 2 +
        leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ) *
          ((maxPartProduct 20 * thirdMaxPartProductTwenty : ℕ) : ℚ) ^ (ℓ - 1)) := by
  rw [case_twenty_proxy_expansion]
  intro hlt
  have hC1 : leadingCoeffC1 20 * (Fintype.card (Nat.Partition 20) : ℚ) = 627 / 46080 := by
    rw [show (20 : ℕ) = 3 * 6 + 2 by rfl, leadingCoeffC1_three_mul_add_two,
      card_partition_le_twentyone (by decide), show Nat.factorial 6 = 720 by decide]
    norm_num
  have hC2 : subleadingCoeffC2_19 * subleadingCoeffC2_21 = 41 / 26542080 := by
    rw [subleadingCoeffC2_19_def, subleadingCoeffC2_21_def,
      show Nat.factorial 6 = 720 by decide, show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 4 = 24 by decide]
    norm_num
  have hM1 : ((maxPartProduct 20 * thirdMaxPartProductTwenty : ℕ) : ℚ) = 1771470 := by
    rw [show maxPartProduct 20 = 1458 by decide, thirdMaxPartProductTwenty_def]; norm_num
  have hM2 : ((secondMaxPartProduct 19 * secondMaxPartProduct 21 : ℕ) : ℚ) = 1679616 := by
    rw [show (19 : ℕ) = 3 * 3 + 10 by rfl, secondMaxPartProduct_three_mul_add_ten,
      show (21 : ℕ) = 3 * 5 + 6 by rfl, secondMaxPartProduct_three_mul_add_six]
    norm_num
  have hpow : (1679616 : ℚ) ^ (ℓ - 1) ≤ (1771470 : ℚ) ^ (ℓ - 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpos : (0 : ℚ) < (1679616 : ℚ) ^ (ℓ - 1) := by positivity
  rw [hC1, hC2, hM1, hM2] at hlt
  nlinarith

end Papers.arxiv_2403_01441

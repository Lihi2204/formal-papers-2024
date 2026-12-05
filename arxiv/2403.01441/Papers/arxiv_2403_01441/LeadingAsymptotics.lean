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

public import Papers.arxiv_2403_01441.BryanFulman
public import Papers.arxiv_2403_01441.Defs
public import Papers.arxiv_2403_01441.PartProductBounds

import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading Asymptotics, Partition Evaluations, and Two-Sided Bounds for $N_\ell(n)$

Small partition evaluations $p(0), \dots, p(21)$, the coarse two-sided bounds
$A_\ell(n) \le N_\ell(n) \le p(n) M_1(n)^{\ell - 1}$, counterexamples to the unamended literal
statement of the leading-asymptotic lemma, and the repaired two-sided inequality
$B_\ell(n) \le N_\ell(n) \le B_\ell(n) + p(n) M_2(n)^{\ell - 1}$ for
Abdesselam–Heim–Neuhauser, *On a mod $3$ property of $\ell$-tuples of pairwise commuting
permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal* 2024). Proved under standard Lean
axioms.

## Main declarations

- Small partition numbers: `Papers.arxiv_2403_01441.card_partition_le_twentyone`,
  `Papers.arxiv_2403_01441.card_partition_small_values`.
- Coarse two-sided bounds: `Papers.arxiv_2403_01441.lowerTermA_le_commutingPermNorm`,
  `Papers.arxiv_2403_01441.commutingPermNorm_le_commutingPermNorm_two_mul_maxPartProduct`,
  `Papers.arxiv_2403_01441.commutingPermNorm_le_partition_mul_maxPartProduct`.
- Literal-statement counterexamples:
  `Papers.arxiv_2403_01441.not_lemma_three_one_literal_at_three_four`,
  `Papers.arxiv_2403_01441.not_leadingTermB_le_commutingPermNorm_at_one_four`.
- Repaired two-sided leading-term bounds:
  `Papers.arxiv_2403_01441.commutingPermNorm_le_leadingTermB_add_partition_mul_secondMax`,
  `Papers.arxiv_2403_01441.leadingTermB_le_commutingPermNorm`,
  `Papers.arxiv_2403_01441.lemma_three_one`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 3 (`main.tex:552–572`): coarse two-sided bounds $A_\ell(n) \le N_\ell(n) \le
    N_2(n) M_1(n)^{\ell - 1}$.
  - Section 3.3 (`main.tex:612–685`): leading-term bounds $B_\ell(n) \le N_\ell(n) \le
    B_\ell(n) + p(n) M_2(n)^{\ell - 1}$ and small partition counts $p(0), \dots, p(21)$.

## Formalization Notes

In Section 3.3 (`main.tex:646–650`, Lemma 3.1), the upper bound omits the exponent $\ell - 1$ on
$M_2(n)$ (refuted under the standing assumptions at $n = 3, \ell = 4$ by
`not_lemma_three_one_literal_at_three_four`). Note also that the lower bound
$B_\ell(n) \le N_\ell(n)$ relies on Section 3's standing assumption $\ell \ge 2$ (`main.tex:512`),
failing outside that range at $\ell = 1, n = 4$
(`not_leadingTermB_le_commutingPermNorm_at_one_four`).
Both hypotheses and bounds are formulated sharply in `lemma_three_one`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_01441

open Combinatorics

/-! ### Exact Partition Numbers $p(0), \dots, p(21)$ -/

private def partitionSmallTable : List ℕ :=
  [792, 627, 490, 385, 297, 231, 176, 135, 101, 77, 56, 42, 30, 22, 15, 11, 7, 5, 3, 2, 1, 1]

private lemma weightedPartitionRevList_step {k : ℕ} {L : List ℕ}
    (hL : weightedPartitionRevList (fun _ ↦ 1) k = L) {v : ℕ}
    (hv : weightedDivisorDot (fun _ ↦ 1) 1 L 0 / (k + 1) = v) :
    weightedPartitionRevList (fun _ ↦ 1) (k + 1) = v :: L := by
  have hdef : weightedPartitionRevList (fun _ ↦ 1) (k + 1) =
      (weightedDivisorDot (fun _ ↦ 1) 1 (weightedPartitionRevList (fun _ ↦ 1) k) 0 / (k + 1)) ::
        weightedPartitionRevList (fun _ ↦ 1) k := rfl
  rw [hdef, hL, hv]

private lemma weightedPartitionRevList_const_one_21 :
    weightedPartitionRevList (fun _ ↦ 1) 21 = partitionSmallTable := by
  have h10 : weightedPartitionRevList (fun _ ↦ 1) 10 =
      [42, 30, 22, 15, 11, 7, 5, 3, 2, 1, 1] := by decide
  have h11 := weightedPartitionRevList_step h10 (v := 56) (by decide)
  have h12 := weightedPartitionRevList_step h11 (v := 77) (by decide)
  have h13 := weightedPartitionRevList_step h12 (v := 101) (by decide)
  have h14 := weightedPartitionRevList_step h13 (v := 135) (by decide)
  have h15 := weightedPartitionRevList_step h14 (v := 176) (by decide)
  have h16 := weightedPartitionRevList_step h15 (v := 231) (by decide)
  have h17 := weightedPartitionRevList_step h16 (v := 297) (by decide)
  have h18 := weightedPartitionRevList_step h17 (v := 385) (by decide)
  have h19 := weightedPartitionRevList_step h18 (v := 490) (by decide)
  have h20 := weightedPartitionRevList_step h19 (v := 627) (by decide)
  exact weightedPartitionRevList_step h20 (v := 792) (by decide)

/-- Lookup table for the partition numbers $p(n) = |\mathrm{Partition}(n)|$ for all $n \le 21$. -/
theorem card_partition_le_twentyone {n : ℕ} (hn : n ≤ 21) :
    Fintype.card (Nat.Partition n) =
      [792, 627, 490, 385, 297, 231, 176, 135, 101, 77, 56, 42, 30, 22, 15, 11, 7, 5, 3, 2, 1,
        1].getD (21 - n) 0 := by
  have hspec := (weightedPartitionRevList_spec (fun _ ↦ 1) 21).2 (21 - n) (by omega)
  rw [weightedPartitionRevList_const_one_21, show 21 - (21 - n) = n by omega,
    weightedPartitionCount_const_one] at hspec
  exact hspec.symm

private lemma card_partition_eq_of_getD (n v : ℕ) (hn : n ≤ 21)
    (hv : partitionSmallTable.getD (21 - n) 0 = v) :
    Fintype.card (Nat.Partition n) = v :=
  (card_partition_le_twentyone hn).trans hv

/-- Explicit evaluations of $p(n) = |\mathrm{Partition}(n)|$ for every $0 \le n \le 21$. -/
theorem card_partition_small_values :
    Fintype.card (Nat.Partition 0) = 1 ∧ Fintype.card (Nat.Partition 1) = 1 ∧
    Fintype.card (Nat.Partition 2) = 2 ∧ Fintype.card (Nat.Partition 3) = 3 ∧
    Fintype.card (Nat.Partition 4) = 5 ∧ Fintype.card (Nat.Partition 5) = 7 ∧
    Fintype.card (Nat.Partition 6) = 11 ∧ Fintype.card (Nat.Partition 7) = 15 ∧
    Fintype.card (Nat.Partition 8) = 22 ∧ Fintype.card (Nat.Partition 9) = 30 ∧
    Fintype.card (Nat.Partition 10) = 42 ∧ Fintype.card (Nat.Partition 11) = 56 ∧
    Fintype.card (Nat.Partition 12) = 77 ∧ Fintype.card (Nat.Partition 13) = 101 ∧
    Fintype.card (Nat.Partition 14) = 135 ∧ Fintype.card (Nat.Partition 15) = 176 ∧
    Fintype.card (Nat.Partition 16) = 231 ∧ Fintype.card (Nat.Partition 17) = 297 ∧
    Fintype.card (Nat.Partition 18) = 385 ∧ Fintype.card (Nat.Partition 19) = 490 ∧
    Fintype.card (Nat.Partition 20) = 627 ∧ Fintype.card (Nat.Partition 21) = 792 :=
  ⟨card_partition_eq_of_getD 0 1 (by decide) rfl, card_partition_eq_of_getD 1 1 (by decide) rfl,
   card_partition_eq_of_getD 2 2 (by decide) rfl, card_partition_eq_of_getD 3 3 (by decide) rfl,
   card_partition_eq_of_getD 4 5 (by decide) rfl, card_partition_eq_of_getD 5 7 (by decide) rfl,
   card_partition_eq_of_getD 6 11 (by decide) rfl, card_partition_eq_of_getD 7 15 (by decide) rfl,
   card_partition_eq_of_getD 8 22 (by decide) rfl, card_partition_eq_of_getD 9 30 (by decide) rfl,
   card_partition_eq_of_getD 10 42 (by decide) rfl, card_partition_eq_of_getD 11 56 (by decide) rfl,
   card_partition_eq_of_getD 12 77 (by decide) rfl,
   card_partition_eq_of_getD 13 101 (by decide) rfl,
   card_partition_eq_of_getD 14 135 (by decide) rfl,
   card_partition_eq_of_getD 15 176 (by decide) rfl,
   card_partition_eq_of_getD 16 231 (by decide) rfl,
   card_partition_eq_of_getD 17 297 (by decide) rfl,
   card_partition_eq_of_getD 18 385 (by decide) rfl,
   card_partition_eq_of_getD 19 490 (by decide) rfl,
   card_partition_eq_of_getD 20 627 (by decide) rfl,
   card_partition_eq_of_getD 21 792 (by decide) rfl⟩

/-! ### Coarse Two-Sided Bounds on $N_\ell(n)$ -/

private lemma list_prod_pow_sub_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {K : List ℕ}
    (hpos : ∀ m ∈ K, 1 ≤ m) :
    (K.prod : ℚ) ^ (ℓ - 2) ≤
      (K.map fun m ↦ (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod := by
  induction K with
  | nil => simp
  | cons m L ih =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hstep : (m : ℚ) ^ (ℓ - 2) ≤
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), ← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
      exact_mod_cast Group.pow_pred_le_subgroupGrowth_freeAbelian (by omega) (by omega : m ≠ 0)
    rw [List.prod_cons, Nat.cast_mul, mul_pow, List.map_cons, List.prod_cons]
    exact mul_le_mul hstep (ih fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      (by positivity) (by positivity)

private lemma list_prod_subgroupGrowth_div_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {K : List ℕ}
    (hpos : ∀ m ∈ K, 1 ≤ m) :
    (K.map fun m ↦ (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod ≤
      (K.map fun m ↦ (Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod *
        (K.prod : ℚ) ^ (ℓ - 1) := by
  induction K with
  | nil => simp
  | cons m L ih =>
    have hm : 1 ≤ m := hpos m List.mem_cons_self
    have hstep : (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ) ≤
        ((Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) m : ℚ) / (m : ℚ)) *
          (m : ℚ) ^ (ℓ - 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast subgroupGrowth_freeAbelian_le_two_mul_pow_pred hℓ hm
    have hnonneg : 0 ≤ (L.map fun x ↦
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) x : ℚ) / (x : ℚ)).prod :=
      List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity
    have hmul := mul_le_mul hstep (ih fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      hnonneg (by positivity)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Nat.cast_mul, mul_pow]
    linarith

/-- Coarse lower bound $A_\ell(n) \le N_\ell(n)$ for all $\ell \ge 2$ and $n \ge 2$. -/
theorem lowerTermA_le_commutingPermNorm {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    lowerTermA ℓ n ≤ commutingPermNorm ℓ n := by
  rw [← lowerTermA_eq_sum_weighted_maxPartProduct ℓ hn,
    commutingPermNorm_eq_sum_Icc ℓ (by omega), Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (#((posCompositionsOfLength k n).filter fun K ↦ K.prod = maxPartProduct n) : ℚ) *
        (maxPartProduct n : ℚ) ^ (ℓ - 2) =
      ∑ _K ∈ (posCompositionsOfLength k n).filter fun K ↦ K.prod = maxPartProduct n,
        (maxPartProduct n : ℚ) ^ (ℓ - 2) by rw [Finset.sum_const, nsmul_eq_mul]]
  refine (Finset.sum_le_sum fun K hK ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun K _ _ ↦
      List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
  rcases Finset.mem_filter.mp hK with ⟨hKmem, hprod⟩
  rw [← hprod]
  exact list_prod_pow_sub_two_le hℓ (mem_posCompositionsOfLength_iff.mp hKmem).2.1

/-- Coarse upper bound $N_\ell(n) \le N_2(n) \, M_1(n)^{\ell - 1}$ for all $\ell \ge 1, n \ge 1$. -/
theorem commutingPermNorm_le_commutingPermNorm_two_mul_maxPartProduct {ℓ n : ℕ}
    (hℓ : 1 ≤ ℓ) (_hn : 1 ≤ n) :
    commutingPermNorm ℓ n ≤ commutingPermNorm 2 n * (maxPartProduct n : ℚ) ^ (ℓ - 1) := by
  rw [commutingPermNorm_eq_sum_posCompositions ℓ n, commutingPermNorm_eq_sum_posCompositions 2 n,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := list_prod_subgroupGrowth_div_le hℓ (mem_posCompositions_iff.mp hK).1
  have h2 : (K.prod : ℚ) ^ (ℓ - 1) ≤ (maxPartProduct n : ℚ) ^ (ℓ - 1) :=
    pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (prod_le_maxPartProduct_of_mem_posCompositions hK)) _
  have hprod2 : 0 ≤ (K.map fun m ↦
      (Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod :=
    List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hprod2)

/-- Partition-number form $N_\ell(n) \le p(n) \, M_1(n)^{\ell - 1}$ for $\ell \ge 1, n \ge 1$. -/
theorem commutingPermNorm_le_partition_mul_maxPartProduct {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    commutingPermNorm ℓ n ≤
      (Fintype.card (Nat.Partition n) : ℚ) * (maxPartProduct n : ℚ) ^ (ℓ - 1) := by
  rw [← commutingPermNorm_two]
  exact commutingPermNorm_le_commutingPermNorm_two_mul_maxPartProduct hℓ hn

/-! ### Counterexamples to the Literal Unamended Statement -/

/-- Counterexample at $n = 3, \ell = 4$ showing the missing exponent $\ell - 1$ on $M_2(n)$ in the
literal upper bound: $N_4(3) = 21 > 39 / 2 = B_4(3) + p(3) M_2(3)$. -/
theorem not_lemma_three_one_literal_at_three_four :
    ¬ (commutingPermNorm 4 3 ≤
      leadingTermB 4 3 +
        (Fintype.card (Nat.Partition 3) : ℚ) * (secondMaxPartProduct 3 : ℚ)) := by
  rw [commutingPermNorm_three_right (by decide), leadingTermB_def,
    show leadingCoeffC1 3 = 1 / 2 by
      rw [show (3 : ℕ) = 3 * 1 by rfl, leadingCoeffC1_three_mul]; norm_num,
    show maxPartProduct 3 = 3 by decide, card_partition_le_twentyone (by decide),
    secondMaxPartProduct_three]
  norm_num

/-- Counterexample at $\ell = 1, n = 4$ showing the lower bound $B_\ell(n) \le N_\ell(n)$ fails
at $\ell = 1$: $B_1(4) = 7 / 6 > 1 = N_1(4)$. -/
theorem not_leadingTermB_le_commutingPermNorm_at_one_four :
    ¬ (leadingTermB 1 4 ≤ commutingPermNorm 1 4) := by
  rw [commutingPermNorm_one_left, leadingTermB_def,
    show leadingCoeffC1 4 = 7 / 6 by
      rw [show (4 : ℕ) = 3 * 0 + 4 by rfl, leadingCoeffC1_three_mul_add_four]; norm_num]
  norm_num

/-! ### Repaired Upper Bound $N_\ell(n) \le B_\ell(n) + p(n) M_2(n)^{\ell - 1}$ -/

private lemma ratCast_subgroupGrowth_three (d : ℕ) :
    (Group.subgroupGrowth (Fin d → Multiplicative ℤ) 3 : ℚ) = ((3 : ℚ) ^ d - 1) / 2 := by
  have hc := congrArg (Nat.cast (R := ℚ)) (two_mul_subgroupGrowth_freeAbelian_three_index d)
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d 3 (by decide))] at hc
  push_cast at hc; linarith

private lemma ratCast_subgroupGrowth_four (d : ℕ) :
    (Group.subgroupGrowth (Fin d → Multiplicative ℤ) 4 : ℚ) =
      ((2 : ℚ) ^ d - 1) * (2 * (2 : ℚ) ^ d - 1) / 3 := by
  have hc := congrArg (Nat.cast (R := ℚ)) (three_mul_subgroupGrowth_freeAbelian_four_index d)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d 2 (by decide)),
    Nat.cast_sub (Nat.one_le_pow (d + 1) 2 (by decide))] at hc
  push_cast at hc; rw [pow_succ' (2 : ℚ) d] at hc; linarith

private lemma ratCast_subgroupGrowth_two_div_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 2 : ℚ) / 2 ≤ (2 : ℚ) ^ (ℓ - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, subgroupGrowth_freeAbelian_two_index,
    Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    pow_succ']; linarith

private lemma ratCast_subgroupGrowth_three_div_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 3 : ℚ) / 3 ≤
      (1 / 2 : ℚ) * (3 : ℚ) ^ (ℓ - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, ratCast_subgroupGrowth_three, pow_succ']; linarith

private lemma ratCast_subgroupGrowth_four_div_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 4 : ℚ) / 4 ≤
      (2 / 3 : ℚ) * (4 : ℚ) ^ (ℓ - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, ratCast_subgroupGrowth_four, pow_succ' (2 : ℚ) d,
    show (4 : ℚ) ^ d = ((2 : ℚ) ^ d) ^ 2 by rw [sq, ← mul_pow]; norm_num]
  have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
  linarith

private lemma sum_filter_posCompositions_eq_sum_range {α : Type*} [AddCommMonoid α]
    (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] (f : List ℕ → α) :
    ∑ K ∈ (posCompositions n).filter P, f K =
      ∑ m ∈ Finset.range (n + 1), ∑ K ∈ (posCompositionsOfLength m n).filter P, f K := by
  simp only [Finset.sum_filter, sum_posCompositions_eq_sum_posCompositionsOfLength]

private lemma prod_map_replicate_three_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    ((List.replicate k 3).map fun m ↦
      (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod ≤
      (1 / (2 : ℚ) ^ k) * ((3 ^ k : ℕ) : ℚ) ^ (ℓ - 1) := by
  rw [List.map_replicate, List.prod_replicate]
  refine (pow_le_pow_left₀ (by positivity) (ratCast_subgroupGrowth_three_div_le hℓ) k).trans_eq ?_
  rw [mul_pow, one_div_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul,
    mul_comm (ℓ - 1) k]

private lemma maximizer_sum_le_leadingTermB {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 2 ≤ n) :
    ∑ K ∈ (posCompositions n).filter (fun K ↦ K.prod = maxPartProduct n),
        (1 / (K.length.factorial : ℚ)) *
          (K.map fun m ↦ (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod ≤
      leadingTermB ℓ n := by
  let g : ℕ → ℚ := fun m ↦ (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)
  have hg2 : g 2 ≤ (2 : ℚ) ^ (ℓ - 1) := ratCast_subgroupGrowth_two_div_le hℓ
  have hg4 : g 4 ≤ (2 / 3 : ℚ) * (4 : ℚ) ^ (ℓ - 1) := ratCast_subgroupGrowth_four_div_le hℓ
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by positivity
  change ∑ K ∈ (posCompositions n).filter (fun K ↦ K.prod = maxPartProduct n),
      (1 / (K.length.factorial : ℚ)) * (K.map g).prod ≤ leadingTermB ℓ n
  rw [sum_filter_posCompositions_eq_sum_range]
  have hmod_lt := Nat.mod_lt n (by decide : 0 < 3)
  rcases hmod : n % 3 with _ | _ | _
  · set k := n / 3; have hn_eq : n = 3 * k := by omega
    rw [hn_eq, leadingTermB_def, leadingCoeffC1_three_mul, maxPartProduct_three_mul,
      Finset.sum_eq_single k]
    · refine (Finset.sum_le_card_nsmul _ _
          (1 / ((2 : ℚ) ^ k * (k.factorial : ℚ)) * ((3 ^ k : ℕ) : ℚ) ^ (ℓ - 1))
          fun K hK ↦ ?_).trans_eq ?_
      · rcases Finset.mem_filter.mp hK with ⟨hKlen, hprod⟩
        have hKmem : K ∈ posCompositions (3 * k) := by
          rw [posCompositionsOfLength_def] at hKlen; exact (Finset.mem_filter.mp hKlen).1
        rw [(prod_eq_three_pow_iff_of_mem_posCompositions hKmem).mp hprod, List.length_replicate]
        exact (mul_le_mul_of_nonneg_left (prod_map_replicate_three_le hℓ k)
          (by positivity)).trans_eq (by ring)
      · rw [card_filter_prod_eq_three_pow, one_nsmul]
    · intro m _ hne; rw [filter_prod_eq_three_pow_of_ne hne, Finset.sum_empty]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · set k := (n - 4) / 3; have hn_eq : n = 3 * k + 4 := by omega
    rw [hn_eq, leadingTermB_def, leadingCoeffC1_three_mul_add_four,
      maxPartProduct_three_mul_add_four]
    have hsub : ({k + 1, k + 2} : Finset ℕ) ⊆ Finset.range (3 * k + 4 + 1) := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega)]
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      have hterm1 : ∑ K ∈ (posCompositionsOfLength (k + 1) (3 * k + 4)).filter
            (fun K ↦ K.prod = 4 * 3 ^ k), (1 / (K.length.factorial : ℚ)) * (K.map g).prod ≤
          (2 / 3 : ℚ) * (1 / ((2 : ℚ) ^ k * (k.factorial : ℚ))) *
            ((4 * 3 ^ k : ℕ) : ℚ) ^ (ℓ - 1) := by
        refine (Finset.sum_le_card_nsmul _ _
            ((1 / ((k + 1).factorial : ℚ)) *
              ((2 / 3 : ℚ) * (1 / (2 : ℚ) ^ k) * ((4 * 3 ^ k : ℕ) : ℚ) ^ (ℓ - 1)))
            fun K hK ↦ ?_).trans_eq ?_
        · rcases Finset.mem_filter.mp hK with ⟨hKlen, hprod⟩
          have hlen : K.length = k + 1 := (mem_posCompositionsOfLength_iff.mp hKlen).1
          have hKmem : K ∈ posCompositions (3 * k + 4) := by
            rw [posCompositionsOfLength_def] at hKlen; exact (Finset.mem_filter.mp hKlen).1
          have hperm : K.Perm (4 :: List.replicate k 3) :=
            ((prod_eq_four_mul_three_pow_iff_of_mem_posCompositions hKmem).mp hprod).resolve_right
              fun hp ↦ by have := hp.length_eq; simp at this; omega
          rw [hlen, (hperm.map g).prod_eq, List.map_cons, List.prod_cons]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (mul_le_mul hg4 (prod_map_replicate_three_le hℓ k)
            (List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
            (by positivity)).trans_eq ?_
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
        · rw [card_filter_prod_eq_four_mul_three_pow_succ, nsmul_eq_mul,
            Nat.factorial_succ, Nat.cast_mul]
          field_simp
      have hterm2 : ∑ K ∈ (posCompositionsOfLength (k + 2) (3 * k + 4)).filter
            (fun K ↦ K.prod = 4 * 3 ^ k), (1 / (K.length.factorial : ℚ)) * (K.map g).prod ≤
          (1 / 2 : ℚ) * (1 / ((2 : ℚ) ^ k * (k.factorial : ℚ))) *
            ((4 * 3 ^ k : ℕ) : ℚ) ^ (ℓ - 1) := by
        refine (Finset.sum_le_card_nsmul _ _
            ((1 / ((k + 2).factorial : ℚ)) *
              ((1 / (2 : ℚ) ^ k) * ((4 * 3 ^ k : ℕ) : ℚ) ^ (ℓ - 1)))
            fun K hK ↦ ?_).trans_eq ?_
        · rcases Finset.mem_filter.mp hK with ⟨hKlen, hprod⟩
          have hlen : K.length = k + 2 := (mem_posCompositionsOfLength_iff.mp hKlen).1
          have hKmem : K ∈ posCompositions (3 * k + 4) := by
            rw [posCompositionsOfLength_def] at hKlen; exact (Finset.mem_filter.mp hKlen).1
          have hperm : K.Perm (2 :: 2 :: List.replicate k 3) :=
            ((prod_eq_four_mul_three_pow_iff_of_mem_posCompositions hKmem).mp hprod).resolve_left
              fun hp ↦ by have := hp.length_eq; simp at this; omega
          rw [hlen, (hperm.map g).prod_eq, List.map_cons, List.map_cons, List.prod_cons,
            List.prod_cons, ← mul_assoc (g 2)]
          have hfac_nn : (0 : ℚ) ≤ 1 / ((k + 2).factorial : ℚ) := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hfac_nn
          have h22 : g 2 * g 2 ≤ (4 : ℚ) ^ (ℓ - 1) :=
            (mul_le_mul hg2 hg2 (hg_nonneg 2) (by positivity)).trans_eq
              (by rw [← mul_pow]; norm_num)
          refine (mul_le_mul h22 (prod_map_replicate_three_le hℓ k)
            (List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
            (by positivity)).trans_eq ?_
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
        · rw [card_filter_prod_eq_four_mul_three_pow_add_two, nsmul_eq_mul]
          have hch : ((k + 2).choose 2 : ℚ) = ((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) / 2 := by
            have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ k + 2)
            rw [show k + 2 - 2 = k by omega, show (2 : ℕ).factorial = 2 by rfl] at h2
            have h2q : ((k + 2).choose 2 : ℚ) * 2 * (k.factorial : ℚ) =
                ((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
              have hc : ((k + 2).choose 2 : ℚ) * 2 * (k.factorial : ℚ) =
                  ((k + 2).factorial : ℚ) := by exact_mod_cast h2
              rw [hc, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
            have hcancel := mul_right_cancel₀ hkf h2q
            linarith
          have hfac2 : ((k + 2).factorial : ℚ) =
              ((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          rw [hch, hfac2]; field_simp
      exact (add_le_add hterm1 hterm2).trans_eq (by ring)
    · intro m _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [filter_prod_eq_four_mul_three_pow_of_ne hnot.1 hnot.2, Finset.sum_empty]
  · set k := (n - 2) / 3; have hn_eq : n = 3 * k + 2 := by omega
    rw [hn_eq, leadingTermB_def, leadingCoeffC1_three_mul_add_two,
      maxPartProduct_three_mul_add_two, Finset.sum_eq_single (k + 1)]
    · refine (Finset.sum_le_card_nsmul _ _
          ((1 / ((k + 1).factorial : ℚ)) *
            ((1 / (2 : ℚ) ^ k) * ((2 * 3 ^ k : ℕ) : ℚ) ^ (ℓ - 1)))
          fun K hK ↦ ?_).trans_eq ?_
      · rcases Finset.mem_filter.mp hK with ⟨hKlen, hprod⟩
        have hlen : K.length = k + 1 := (mem_posCompositionsOfLength_iff.mp hKlen).1
        have hKmem : K ∈ posCompositions (3 * k + 2) := by
          rw [posCompositionsOfLength_def] at hKlen; exact (Finset.mem_filter.mp hKlen).1
        have hperm := (prod_eq_two_mul_three_pow_iff_of_mem_posCompositions hKmem).mp hprod
        rw [hlen, (hperm.map g).prod_eq, List.map_cons, List.prod_cons]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (mul_le_mul hg2 (prod_map_replicate_three_le hℓ k)
          (List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
          (by positivity)).trans_eq ?_
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
      · rw [card_filter_prod_eq_two_mul_three_pow, nsmul_eq_mul,
          Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp
    · intro m _ hne; rw [filter_prod_eq_two_mul_three_pow_of_ne hne, Finset.sum_empty]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Repaired upper bound $N_\ell(n) \le B_\ell(n) + p(n) M_2(n)^{\ell - 1}$ for $\ell \ge 1$ and
$n \ge 2$. -/
theorem commutingPermNorm_le_leadingTermB_add_partition_mul_secondMax {ℓ n : ℕ}
    (hℓ : 1 ≤ ℓ) (hn : 2 ≤ n) :
    commutingPermNorm ℓ n ≤
      leadingTermB ℓ n +
        (Fintype.card (Nat.Partition n) : ℚ) * (secondMaxPartProduct n : ℚ) ^ (ℓ - 1) := by
  rw [commutingPermNorm_eq_sum_posCompositions ℓ n,
    ← Finset.sum_filter_add_sum_filter_not (posCompositions n)
      (fun K ↦ K.prod = maxPartProduct n)]
  refine add_le_add (maximizer_sum_le_leadingTermB hℓ hn) ?_
  rw [← commutingPermNorm_two, commutingPermNorm_eq_sum_posCompositions 2 n, Finset.sum_mul]
  refine (Finset.sum_le_sum fun K hK ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun K _ _ ↦ by
      refine mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
      exact List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity)
  rcases Finset.mem_filter.mp hK with ⟨hKmem, hne⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := list_prod_subgroupGrowth_div_le hℓ (mem_posCompositions_iff.mp hKmem).1
  have hlt := lt_of_le_of_ne (prod_le_maxPartProduct_of_mem_posCompositions hKmem) hne
  have h2 : (K.prod : ℚ) ^ (ℓ - 1) ≤ (secondMaxPartProduct n : ℚ) ^ (ℓ - 1) :=
    pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (prod_le_secondMaxPartProduct_of_mem_posCompositions hn hKmem hlt)) _
  have hprod2 : 0 ≤ (K.map fun m ↦
      (Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod :=
    List.prod_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; positivity
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hprod2)

/-! ### Repaired Lower Bound $B_\ell(n) \le N_\ell(n)$ for $\ell \ge 2, n \ge 2$ -/

private lemma weightedPartitionCount_singleton {m : ℕ} (hm : 1 ≤ m) {c : ℕ} (hc : 1 ≤ c)
    (a : ℕ) :
    weightedPartitionCount (fun k ↦ if k = m then c else 0) (m * a) =
      Nat.choose (c + a - 1) a := by
  have hm0 : m ≠ 0 := by omega
  apply Nat.cast_injective (R := ℤ)
  rw [← PowerSeries.coeff_weightedPartitionSeries ℤ _ (m * a),
    PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (R := ℤ) _ (N := max (m * a) m)
      (le_max_left _ _)]
  have hprod_m : ∏ i ∈ Finset.range (max (m * a) m),
      (((PowerSeries.oneSubXPowUnit ℤ (i + 1) i.succ_ne_zero)⁻¹ ^
        (if i + 1 = m then c else 0) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (((PowerSeries.oneSubXPowUnit ℤ m hm0)⁻¹ ^ (c : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
    rw [Finset.prod_eq_single (m - 1)]
    · have hmeq : m - 1 + 1 = m := Nat.sub_add_cancel hm
      simp only [hmeq, ↓reduceIte, zpow_natCast]
    · intro i _ hne; simp [show i + 1 ≠ m by omega]
    · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by omega)
        (le_max_right _ _))) hnot
  rw [hprod_m, PowerSeries.expand_oneSubXPowUnit_inv_zpow m hm0 (c : ℤ),
    PowerSeries.coeff_expand_mul]
  have hprod_1 : ∏ i ∈ Finset.range (max a 1),
      (((PowerSeries.oneSubXPowUnit ℤ (i + 1) i.succ_ne_zero)⁻¹ ^
        (if i + 1 = 1 then c else 0) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ ^ (c : ℤ) : (PowerSeries ℤ)ˣ) :
        PowerSeries ℤ) := by
    rw [Finset.prod_eq_single 0]
    · simp [zpow_natCast]
    · intro i _ hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), pow_zero, Units.val_one]
    · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (by decide)
        (le_max_right _ _))) hnot
  rw [← hprod_1, ← PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (R := ℤ)
      (fun k ↦ if k = 1 then c else 0) (le_max_left a 1),
    PowerSeries.coeff_weightedPartitionSeries, weightedPartitionCount_singleton_one hc a]

private noncomputable def W3 (ℓ k : ℕ) : ℚ :=
  (Nat.choose (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 3 + k - 1) k : ℚ)

private noncomputable def alpha3 (ℓ m : ℕ) : ℕ :=
  if m = 3 then Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 3 else 0

private noncomputable def alpha12 (ℓ m : ℕ) : ℕ :=
  if m = 1 ∨ m = 2 then Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) m else 0

private noncomputable def alpha124 (ℓ m : ℕ) : ℕ :=
  if m = 1 ∨ m = 2 ∨ m = 4 then Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) m else 0

private lemma base_le_pow_pred {b : ℚ} (hb : 1 ≤ b) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : b ≤ b ^ (ℓ - 1) := by
  calc b = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ (ℓ - 1) := pow_le_pow_right₀ hb (by omega)

private lemma subgroupGrowth_three_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    1 ≤ Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 3 := by
  have h := two_mul_subgroupGrowth_freeAbelian_three_index (ℓ - 1)
  have h3 : 3 ≤ 3 ^ (ℓ - 1) :=
    (pow_one 3).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  omega

private lemma W3_eq_weightedPartitionCount {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) :
    W3 ℓ k = (weightedPartitionCount (alpha3 ℓ) (3 * k) : ℚ) := by
  rw [W3, show alpha3 ℓ = fun m ↦ if m = 3 then
      Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 3 else 0 from rfl,
    weightedPartitionCount_singleton (by decide) (subgroupGrowth_three_pos hℓ) k]

private lemma W3_mul_two_pow_mul_factorial {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) :
    W3 ℓ k * (2 : ℚ) ^ k * (k.factorial : ℚ) =
      ∏ j ∈ Finset.range k, ((3 : ℚ) ^ (ℓ - 1) + 2 * (j : ℚ) - 1) := by
  set c := Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 3
  have hc1 : 1 ≤ c := subgroupGrowth_three_pos hℓ
  have h2c : (2 : ℚ) * (c : ℚ) = (3 : ℚ) ^ (ℓ - 1) - 1 := by
    have h := ratCast_subgroupGrowth_three (ℓ - 1); linarith
  induction k with
  | zero => simp [W3]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, W3, W3]
    have hch : (c + k) * Nat.choose (c + k - 1) k = Nat.choose (c + k) (k + 1) * (k + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ c + k)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ c + k - 1)
      rw [show c + k - (k + 1) = c - 1 by omega] at h1
      rw [show c + k - 1 - k = c - 1 by omega] at h2
      have hfac : (c + k).factorial = (c + k) * (c + k - 1).factorial := by
        conv_lhs => rw [show c + k = (c + k - 1) + 1 by omega, Nat.factorial_succ]
        rw [show c + k - 1 + 1 = c + k by omega]
      rw [hfac, ← h2, Nat.factorial_succ] at h1
      have hpos : 0 < k.factorial * (c - 1).factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (c - 1))
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      linarith
    have hchq : ((c : ℚ) + (k : ℚ)) * (Nat.choose (c + k - 1) k : ℚ) =
        (Nat.choose (c + k) (k + 1) : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hch
    rw [show c + (k + 1) - 1 = c + k by omega, pow_succ, Nat.factorial_succ]
    push_cast
    calc (Nat.choose (c + k) (k + 1) : ℚ) * ((2 : ℚ) ^ k * 2) *
            (((k : ℚ) + 1) * (k.factorial : ℚ))
        = ((Nat.choose (c + k) (k + 1) : ℚ) * ((k : ℚ) + 1)) * 2 * (2 : ℚ) ^ k *
            (k.factorial : ℚ) := by ring
      _ = (((c : ℚ) + (k : ℚ)) * (Nat.choose (c + k - 1) k : ℚ)) * 2 * (2 : ℚ) ^ k *
            (k.factorial : ℚ) := by rw [← hchq]
      _ = (Nat.choose (c + k - 1) k : ℚ) * (2 : ℚ) ^ k * (k.factorial : ℚ) *
            ((2 : ℚ) * (c : ℚ) + 2 * (k : ℚ)) := by ring
      _ = (Nat.choose (c + k - 1) k : ℚ) * (2 : ℚ) ^ k * (k.factorial : ℚ) *
            ((3 : ℚ) ^ (ℓ - 1) + 2 * (k : ℚ) - 1) := by rw [h2c]; ring

private lemma W3_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : W3 ℓ 1 = ((3 : ℚ) ^ (ℓ - 1) - 1) / 2 := by
  have h := W3_mul_two_pow_mul_factorial hℓ 1
  simp only [Finset.prod_range_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
    Nat.cast_zero, mul_zero, add_zero] at h; linarith

private lemma W3_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : W3 ℓ 2 = (((3 : ℚ) ^ (ℓ - 1)) ^ 2 - 1) / 8 := by
  have h := W3_mul_two_pow_mul_factorial hℓ 2
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h; norm_num at h; linarith

private lemma W3_three {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    W3 ℓ 3 = (((3 : ℚ) ^ (ℓ - 1)) ^ 2 - 1) * ((3 : ℚ) ^ (ℓ - 1) + 3) / 48 := by
  have h := W3_mul_two_pow_mul_factorial hℓ 3
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
    show Nat.factorial 3 = 6 by decide] at h
  norm_num at h; linarith

private lemma W3_succ_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) :
    W3 ℓ (k + 1) =
      W3 ℓ k * ((3 : ℚ) ^ (ℓ - 1) + 2 * (k : ℚ) - 1) / (2 * ((k : ℚ) + 1)) := by
  have h1 := W3_mul_two_pow_mul_factorial hℓ (k + 1)
  have h0 := W3_mul_two_pow_mul_factorial hℓ k
  rw [Finset.prod_range_succ, ← h0, pow_succ, Nat.factorial_succ] at h1
  push_cast at h1
  have hne : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hcancel : W3 ℓ (k + 1) * (2 * ((k : ℚ) + 1)) =
      W3 ℓ k * ((3 : ℚ) ^ (ℓ - 1) + 2 * (k : ℚ) - 1) :=
    mul_right_cancel₀ hne (by linarith)
  rw [eq_div_iff (by positivity)]; exact hcancel

private lemma pow_add_quad_le_prod_range {X : ℚ} (hX : 3 ≤ X) {k : ℕ} (hk : 3 ≤ k) :
    X ^ k + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) * X ^ (k - 1) ≤
      ∏ j ∈ Finset.range k, (X + 2 * (j : ℚ) - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num; nlinarith
  | succ k hk ih =>
    rw [Finset.prod_range_succ, Nat.add_sub_cancel]
    have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ X + 2 * (k : ℚ) - 1)
    have hquad : 0 ≤ ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) * (2 * (k : ℚ) - 1) * X ^ (k - 1) := by
      have h1 : 0 ≤ (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1 := by nlinarith
      have h2 : 0 ≤ 2 * (k : ℚ) - 1 := by linarith
      positivity
    have hpk : X ^ (k - 1) * X = X ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpk1 : X ^ k * X = X ^ (k + 1) := by rw [← pow_succ]
    have hexp : (X ^ k + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) * X ^ (k - 1)) *
          (X + 2 * (k : ℚ) - 1) =
        X ^ (k + 1) + ((((k + 1 : ℕ) : ℚ) ^ 2 - 2 * ((k + 1 : ℕ) : ℚ) - 1) * X ^ k) +
          ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) * (2 * (k : ℚ) - 1) * X ^ (k - 1) := by
      push_cast; linear_combination hpk1 + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) * hpk
    linarith

private lemma leadingTermB_three_mul_lower_W3 {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 3 ≤ k) :
    (1 + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / (3 : ℚ) ^ (ℓ - 1)) * leadingTermB ℓ (3 * k) ≤
      W3 ℓ k := by
  set X : ℚ := (3 : ℚ) ^ (ℓ - 1)
  have hX3 : 3 ≤ X := base_le_pow_pred (by norm_num) hℓ
  have hprod := pow_add_quad_le_prod_range hX3 hk
  rw [← W3_mul_two_pow_mul_factorial hℓ k] at hprod
  rw [leadingTermB_def, leadingCoeffC1_three_mul, maxPartProduct_three_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_mul, mul_comm k (ℓ - 1), pow_mul]
  have hden : 0 < (2 : ℚ) ^ k * (k.factorial : ℚ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hXpos : X ≠ 0 := by linarith
  have hXpow : X ^ (k - 1) * X = X ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hlhs : (1 + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / X) *
      (1 / ((2 : ℚ) ^ k * (k.factorial : ℚ)) * X ^ k) =
      (X ^ k + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) * X ^ (k - 1)) /
        ((2 : ℚ) ^ k * (k.factorial : ℚ)) := by
    rw [← mul_right_inj' hXpos]
    field_simp
    linear_combination ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) * hXpow.symm
  rw [hlhs, div_le_iff₀ hden]; linarith

private lemma leadingTermB_three_mul_le_W3 {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 3 ≤ k) :
    leadingTermB ℓ (3 * k) ≤ W3 ℓ k := by
  have h := leadingTermB_three_mul_lower_W3 hℓ hk
  have hk3 : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hnum : 0 ≤ (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1 := by nlinarith
  have hB : 0 ≤ leadingTermB ℓ (3 * k) := by
    rw [leadingTermB_def]
    exact mul_nonneg (leadingCoeffC1_pos _).le (pow_nonneg (Nat.cast_nonneg _) _)
  have h1 : 1 ≤ 1 + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / (3 : ℚ) ^ (ℓ - 1) := by
    have : 0 ≤ ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / (3 : ℚ) ^ (ℓ - 1) := by positivity
    linarith
  nlinarith

private lemma weightedPartition_split_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) {β : ℕ → ℕ}
    (hβ : ∀ m, 1 ≤ m → m ≤ n →
      β m + alpha3 ℓ m ≤ Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) m)
    {s : Finset (ℕ × ℕ)} (hs : s ⊆ Finset.antidiagonal n) :
    (∑ ij ∈ s, (weightedPartitionCount β ij.1 : ℚ) *
      (weightedPartitionCount (alpha3 ℓ) ij.2 : ℚ)) ≤ commutingPermNorm ℓ n := by
  rw [commutingPermNorm_eq_weightedPartitionCount (by omega)]
  have hle : ∑ ij ∈ s, weightedPartitionCount β ij.1 * weightedPartitionCount (alpha3 ℓ) ij.2 ≤
      weightedPartitionCount (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ)) n := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.zero_le _).trans ?_
    rw [← weightedPartitionCount_add]
    exact weightedPartitionCount_mono hβ
  exact_mod_cast hle

private lemma alpha12_add_alpha3_le (ℓ m : ℕ) :
    alpha12 ℓ m + alpha3 ℓ m ≤ Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) m := by
  simp only [alpha12, alpha3]; split_ifs with h1 h2 <;> simp_all

private lemma alpha124_add_alpha3_le (ℓ m : ℕ) :
    alpha124 ℓ m + alpha3 ℓ m ≤ Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) m := by
  simp only [alpha124, alpha3]; split_ifs with h1 h2 <;> simp_all

private lemma weightedPartitionCount_alpha12_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    weightedPartitionCount (alpha12 ℓ) 2 = 2 ^ (ℓ - 1) := by
  rw [weightedPartitionCount_congr (β := Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ))
      (fun m hm1 hm2 ↦ by simp only [alpha12]; rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]),
    ← commutingPermNormNat_eq_weightedPartitionCount (by omega),
    commutingPermNormNat_two_right (by omega)]

private lemma weightedPartitionCount_alpha124_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    weightedPartitionCount (alpha124 ℓ) 2 = 2 ^ (ℓ - 1) := by
  rw [weightedPartitionCount_congr (β := alpha12 ℓ) (fun m hm1 hm2 ↦ by
      simp only [alpha124, alpha12]; split_ifs <;> omega),
    weightedPartitionCount_alpha12_two hℓ]

private lemma weightedPartitionCount_alpha12_three {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    weightedPartitionCount (alpha12 ℓ) 3 = 2 ^ (ℓ - 1) := by
  have hrec := mul_weightedPartitionCount_eq_sum_Icc (alpha12 ℓ) 3
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hrec
  have hw1 : weightedDivisorSum (alpha12 ℓ) 1 = 1 := by
    rw [weightedDivisorSum_one, alpha12]; simp [Group.subgroupGrowth_one]
  have hw2 : weightedDivisorSum (alpha12 ℓ) 2 = 2 * 2 ^ (ℓ - 1) - 1 := by
    rw [weightedDivisorSum_two, alpha12, alpha12]
    simp only [true_or, or_true, ↓reduceIte, Group.subgroupGrowth_one,
      subgroupGrowth_freeAbelian_two_index]
    have := Nat.one_le_pow (ℓ - 1) 2 (by decide); omega
  have hw3 : weightedDivisorSum (alpha12 ℓ) 3 = 1 := by
    rw [weightedDivisorSum_def, show (3 : ℕ).divisors = {1, 3} by decide,
      Finset.sum_pair (by decide), alpha12, alpha12]; simp [Group.subgroupGrowth_one]
  have hp1 : weightedPartitionCount (alpha12 ℓ) 1 = 1 := by
    rw [weightedPartitionCount_one, alpha12]; simp [Group.subgroupGrowth_one]
  simp only [Nat.reduceSub, hw1, hw2, hw3, weightedPartitionCount_zero, hp1,
    weightedPartitionCount_alpha12_two hℓ, one_mul, mul_one] at hrec
  have := Nat.one_le_pow (ℓ - 1) 2 (by decide); omega

private lemma ratCast_weightedPartitionCount_alpha124_four {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (weightedPartitionCount (alpha124 ℓ) 4 : ℚ) =
      (7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) + 1 / 3 := by
  have hrec := congrArg (Nat.cast (R := ℚ)) (mul_weightedPartitionCount_eq_sum_Icc (alpha124 ℓ) 4)
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hrec
  have hp1 : weightedPartitionCount (alpha124 ℓ) 1 = 1 := by
    rw [weightedPartitionCount_one, alpha124]; simp [Group.subgroupGrowth_one]
  have hp3 : weightedPartitionCount (alpha124 ℓ) 3 = 2 ^ (ℓ - 1) := by
    rw [weightedPartitionCount_congr (β := alpha12 ℓ) (fun m hm1 hm2 ↦ by
        simp only [alpha124, alpha12]; split_ifs <;> omega),
      weightedPartitionCount_alpha12_three hℓ]
  have hw1 : weightedDivisorSum (alpha124 ℓ) 1 = 1 := by
    rw [weightedDivisorSum_one, alpha124]; simp [Group.subgroupGrowth_one]
  have hw2 : weightedDivisorSum (alpha124 ℓ) 2 = 2 * 2 ^ (ℓ - 1) - 1 := by
    rw [weightedDivisorSum_two, alpha124, alpha124]
    simp only [true_or, or_true, ↓reduceIte, Group.subgroupGrowth_one,
      subgroupGrowth_freeAbelian_two_index]
    have := Nat.one_le_pow (ℓ - 1) 2 (by decide); omega
  have hw3 : weightedDivisorSum (alpha124 ℓ) 3 = 1 := by
    rw [weightedDivisorSum_def, show (3 : ℕ).divisors = {1, 3} by decide,
      Finset.sum_pair (by decide), alpha124, alpha124]; simp [Group.subgroupGrowth_one]
  have hw4 : (weightedDivisorSum (alpha124 ℓ) 4 : ℚ) =
      2 * (2 : ℚ) ^ (ℓ - 1) - 1 +
        4 * (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 : ℚ) := by
    rw [weightedDivisorSum_def, show (4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), alpha124, alpha124, alpha124]
    simp only [true_or, or_true, ↓reduceIte, Group.subgroupGrowth_one,
      subgroupGrowth_freeAbelian_two_index]
    have h2 := Nat.one_le_pow (ℓ - 1) 2 (by decide)
    push_cast [Nat.cast_sub h2]; ring
  simp only [Nat.reduceSub, weightedPartitionCount_zero, hp1,
    weightedPartitionCount_alpha124_two hℓ, hp3, hw1, hw2, hw3,
    one_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hrec
  rw [hw4, ratCast_subgroupGrowth_four (ℓ - 1),
    Nat.cast_sub (by have := Nat.one_le_pow (ℓ - 1) 2 (by decide); omega : 1 ≤ 2 * 2 ^ (ℓ - 1))]
    at hrec
  push_cast at hrec
  rw [show (4 : ℚ) ^ (ℓ - 1) = ((2 : ℚ) ^ (ℓ - 1)) ^ 2 by rw [sq, ← mul_pow]; norm_num]
  linarith

private lemma subgroupGrowth_four_pred_ge_half_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) ≤
      (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 : ℚ) := by
  rw [ratCast_subgroupGrowth_four (ℓ - 1)]
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := base_le_pow_pred (by norm_num) hℓ
  nlinarith

private lemma subgroupGrowth_four_pred_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    1 ≤ Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 := by
  have h1 := subgroupGrowth_four_pred_ge_half_pow hℓ
  have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := base_le_pow_pred (by norm_num) hℓ
  exact_mod_cast
    (by linarith : (1 : ℚ) ≤ (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 : ℚ))

private lemma leadingTermB_le_commutingPermNorm_mod_zero {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : 1 ≤ k) :
    leadingTermB ℓ (3 * k) ≤ commutingPermNorm ℓ (3 * k) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [leadingTermB_def, leadingCoeffC1_three_mul, maxPartProduct_three_mul,
      show 3 * 1 = 3 by rfl, commutingPermNorm_three_right (by omega)]
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := base_le_pow_pred (by norm_num) hℓ
    norm_num; linarith
  · by_cases hk2 : k = 2
    · subst hk2
      have hle := weightedPartition_split_le hℓ (fun m _ _ ↦ alpha12_add_alpha3_le ℓ m)
        (by decide : ({(3, 3), (0, 6)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal 6)
      rw [Finset.sum_pair (by decide), weightedPartitionCount_zero,
        weightedPartitionCount_alpha12_three hℓ, show (3 : ℕ) = 3 * 1 by rfl,
        show (6 : ℕ) = 3 * 2 by rfl, ← W3_eq_weightedPartitionCount hℓ 1,
        ← W3_eq_weightedPartitionCount hℓ 2, W3_one hℓ, W3_two hℓ] at hle
      rw [leadingTermB_def, leadingCoeffC1_three_mul, maxPartProduct_three_mul,
        show 3 * 2 = 6 by rfl]
      push_cast at hle ⊢
      have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := base_le_pow_pred (by norm_num) hℓ
      have h3 : (3 : ℚ) ≤ (3 : ℚ) ^ (ℓ - 1) := base_le_pow_pred (by norm_num) hℓ
      rw [show (9 : ℚ) ^ (ℓ - 1) = ((3 : ℚ) ^ (ℓ - 1)) ^ 2 by rw [sq, ← mul_pow]; norm_num]
      norm_num at hle ⊢; nlinarith
    · have hle := weightedPartition_split_le hℓ (fun m _ _ ↦ alpha12_add_alpha3_le ℓ m)
        (s := {(0, 3 * k)}) (fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx, Finset.mem_antidiagonal, zero_add])
      rw [Finset.sum_singleton, weightedPartitionCount_zero, Nat.cast_one, one_mul,
        ← W3_eq_weightedPartitionCount hℓ k] at hle
      exact (leadingTermB_three_mul_le_W3 hℓ (by omega)).trans (by simpa [zero_add] using hle)

private lemma leadingTermB_le_commutingPermNorm_mod_two {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) :
    leadingTermB ℓ (3 * k + 2) ≤ commutingPermNorm ℓ (3 * k + 2) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [leadingTermB_def, leadingCoeffC1_three_mul_add_two, maxPartProduct_three_mul_add_two,
      show 3 * 0 + 2 = 2 by rfl, commutingPermNorm_two_right (by omega)]; norm_num
  · by_cases hk1 : k = 1
    · subst hk1
      have hle := weightedPartition_split_le hℓ (fun m _ _ ↦ alpha124_add_alpha3_le ℓ m)
        (by decide : ({(2, 3), (5, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal 5)
      rw [Finset.sum_pair (by decide), weightedPartitionCount_zero, Nat.cast_one, mul_one,
        weightedPartitionCount_alpha124_two hℓ, show (3 : ℕ) = 3 * 1 by rfl,
        ← W3_eq_weightedPartitionCount hℓ 1, W3_one hℓ] at hle
      have hp5 : Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 ≤
          weightedPartitionCount (alpha124 ℓ) 5 := by
        let β1 : ℕ → ℕ := fun m ↦ if m = 1 then 1 else 0
        let β4 : ℕ → ℕ := fun m ↦ if m = 4 then
          Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 else 0
        have hmono : weightedPartitionCount (fun m ↦ β1 m + β4 m) 5 ≤
            weightedPartitionCount (alpha124 ℓ) 5 :=
          weightedPartitionCount_mono fun m _ _ ↦ by
            simp only [β1, β4, alpha124]; split_ifs <;> simp_all [Group.subgroupGrowth_one]
        have hterm : weightedPartitionCount β1 1 * weightedPartitionCount β4 4 ≤
            weightedPartitionCount (fun m ↦ β1 m + β4 m) 5 := by
          rw [weightedPartitionCount_add]
          exact Finset.single_le_sum (f := fun ij ↦ weightedPartitionCount β1 ij.1 *
            weightedPartitionCount β4 ij.2) (fun _ _ ↦ Nat.zero_le _)
            (by decide : (1, 4) ∈ Finset.antidiagonal 5)
        have hb1 : weightedPartitionCount β1 1 = 1 := by rw [weightedPartitionCount_one]; rfl
        have hb4 : weightedPartitionCount β4 4 =
            Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 := by
          simpa [β4] using weightedPartitionCount_singleton (by decide : 1 ≤ 4)
            (subgroupGrowth_four_pred_pos hℓ) 1
        rw [hb1, hb4, one_mul] at hterm; exact hterm.trans hmono
      have hp5q : (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) ≤ (weightedPartitionCount (alpha124 ℓ) 5 : ℚ) :=
        (subgroupGrowth_four_pred_ge_half_pow hℓ).trans (Nat.cast_le.mpr hp5)
      rw [leadingTermB_def, leadingCoeffC1_three_mul_add_two, maxPartProduct_three_mul_add_two,
        show 3 * 1 + 2 = 5 by rfl]
      push_cast at hle ⊢
      rw [show (6 : ℚ) ^ (ℓ - 1) = (2 : ℚ) ^ (ℓ - 1) * (3 : ℚ) ^ (ℓ - 1) by
        rw [← mul_pow]; norm_num]
      norm_num at hle ⊢; linarith
    · by_cases hk2 : k = 2
      · subst hk2
        have hle := weightedPartition_split_le hℓ (fun m _ _ ↦ alpha124_add_alpha3_le ℓ m)
          (by decide : ({(2, 6), (8, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal 8)
        rw [Finset.sum_pair (by decide), weightedPartitionCount_zero, Nat.cast_one, mul_one,
          weightedPartitionCount_alpha124_two hℓ, show (6 : ℕ) = 3 * 2 by rfl,
          ← W3_eq_weightedPartitionCount hℓ 2, W3_two hℓ] at hle
        have hp8 : Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 ≤
            weightedPartitionCount (alpha124 ℓ) 8 := by
          let β4 : ℕ → ℕ := fun m ↦ if m = 4 then
            Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 else 0
          have hmono : weightedPartitionCount β4 8 ≤ weightedPartitionCount (alpha124 ℓ) 8 :=
            weightedPartitionCount_mono fun m _ _ ↦ by
              simp only [β4, alpha124]; split_ifs <;> simp_all
          have hval : weightedPartitionCount β4 8 =
              Nat.choose (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4 + 1) 2 := by
            simpa [β4] using weightedPartitionCount_singleton (by decide : 1 ≤ 4)
              (subgroupGrowth_four_pred_pos hℓ) 2
          set c := Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) 4
          have hch : c ≤ Nat.choose (c + 1) 2 := by
            rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.le_div_iff_mul_le (by decide)]
            have hc1 : 2 ≤ c + 1 := by have := subgroupGrowth_four_pred_pos hℓ; omega
            have := Nat.mul_le_mul_right c hc1; linarith
          exact hch.trans (hval ▸ hmono)
        have hp8q : (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) ≤
            (weightedPartitionCount (alpha124 ℓ) 8 : ℚ) :=
          (subgroupGrowth_four_pred_ge_half_pow hℓ).trans (Nat.cast_le.mpr hp8)
        rw [leadingTermB_def, leadingCoeffC1_three_mul_add_two, maxPartProduct_three_mul_add_two,
          show 3 * 2 + 2 = 8 by rfl]
        push_cast at hle ⊢
        rw [show (18 : ℚ) ^ (ℓ - 1) = (2 : ℚ) ^ (ℓ - 1) * ((3 : ℚ) ^ (ℓ - 1)) ^ 2 by
          rw [sq, ← mul_pow, ← mul_pow]; norm_num]
        norm_num at hle ⊢; linarith
      · have hle := weightedPartition_split_le hℓ (fun m _ _ ↦ alpha12_add_alpha3_le ℓ m)
          (s := {(2, 3 * k)}) (fun x hx ↦ by
            rw [Finset.mem_singleton.mp hx, Finset.mem_antidiagonal, add_comm])
        rw [Finset.sum_singleton, weightedPartitionCount_alpha12_two hℓ,
          ← W3_eq_weightedPartitionCount hℓ k] at hle
        have hB : leadingTermB ℓ (3 * k + 2) = (2 : ℚ) ^ (ℓ - 1) * leadingTermB ℓ (3 * k) := by
          rw [leadingTermB_def, leadingTermB_def, leadingCoeffC1_three_mul_add_two,
            leadingCoeffC1_three_mul, maxPartProduct_three_mul_add_two, maxPartProduct_three_mul,
            Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
        rw [hB]
        exact (mul_le_mul_of_nonneg_left (leadingTermB_three_mul_le_W3 hℓ (by omega))
          (by positivity)).trans (by simpa [add_comm 2 (3 * k)] using hle)

private lemma mod_four_lower_S {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) :
    ((7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) + 1 / 3) * W3 ℓ k +
        W3 ℓ (k + 1) ≤
      commutingPermNorm ℓ (3 * k + 4) := by
  have hle := weightedPartition_split_le (n := 3 * k + 4) hℓ
    (fun m _ _ ↦ alpha124_add_alpha3_le ℓ m)
    (s := {(4, 3 * k), (1, 3 * (k + 1))}) fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> (rw [Finset.mem_antidiagonal]; omega)
  rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega),
    ratCast_weightedPartitionCount_alpha124_four hℓ, ← W3_eq_weightedPartitionCount hℓ k,
    ← W3_eq_weightedPartitionCount hℓ (k + 1)] at hle
  have hp1 : weightedPartitionCount (alpha124 ℓ) 1 = 1 := by
    rw [weightedPartitionCount_one, alpha124]; simp [Group.subgroupGrowth_one]
  simpa [hp1] using hle

private lemma seven_ineq_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    14 * (4 : ℚ) ^ d + 6 * (6 : ℚ) ^ d + 7 ≤ 3 * (9 : ℚ) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d _ ih =>
    rw [pow_succ' (4 : ℚ), pow_succ' (6 : ℚ), pow_succ' (9 : ℚ)]
    have : (0 : ℚ) ≤ (4 : ℚ) ^ d := by positivity
    have : (0 : ℚ) ≤ (9 : ℚ) ^ d := by positivity
    nlinarith

private lemma ten_ineq_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    3 * (18 : ℚ) ^ d + 7 * (4 : ℚ) ^ d + (3 : ℚ) ^ d + 5 ≤ (27 : ℚ) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d _ ih =>
    rw [pow_succ' (18 : ℚ), pow_succ' (4 : ℚ), pow_succ' (3 : ℚ), pow_succ' (27 : ℚ)]
    have : (0 : ℚ) ≤ (4 : ℚ) ^ d := by positivity
    have : (0 : ℚ) ≤ (3 : ℚ) ^ d := by positivity
    have : (0 : ℚ) ≤ (27 : ℚ) ^ d := by positivity
    nlinarith

private lemma four_mul_two_pow_le_three_pow {d : ℕ} (hd : 4 ≤ d) :
    4 * (2 : ℚ) ^ d ≤ (3 : ℚ) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d _ ih =>
    rw [pow_succ' (2 : ℚ), pow_succ' (3 : ℚ)]
    have : (0 : ℚ) ≤ (3 : ℚ) ^ d := by positivity
    linarith

private lemma leadingTermB_le_commutingPermNorm_seven {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    leadingTermB ℓ 7 ≤ commutingPermNorm ℓ 7 := by
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    rw [commutingPermNorm_two, card_partition_le_twentyone (by decide), leadingTermB_def,
      show (7 : ℕ) = 3 * 1 + 4 by rfl, leadingCoeffC1_three_mul_add_four,
      maxPartProduct_three_mul_add_four]; norm_num
  · by_cases hℓ3 : ℓ = 3
    · subst hℓ3
      let α1245 : ℕ → ℕ := fun m ↦ if m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 then
        Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) m else 0
      have hle := weightedPartition_split_le (by decide : 2 ≤ 3) (β := α1245)
        (fun m _ _ ↦ by
          simp only [α1245, alpha3]
          rw [show (3 : ℕ) - 1 = 2 by rfl]
          split_ifs <;> simp_all)
        (by decide : ({(4, 3), (1, 6), (7, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal 7)
      have h4eq : weightedPartitionCount α1245 4 = weightedPartitionCount (alpha124 3) 4 :=
        weightedPartitionCount_congr fun m hm1 hm4 ↦ by
          simp only [α1245, alpha124]
          rw [show (3 : ℕ) - 1 = 2 by rfl]
          split_ifs <;> omega
      have h1eq : weightedPartitionCount α1245 1 = 1 := by
        rw [weightedPartitionCount_one]; simp [α1245, Group.subgroupGrowth_one]
      have h7ge : 18 ≤ weightedPartitionCount α1245 7 := by
        let β2 : ℕ → ℕ := fun m ↦ if m = 2 then 3 else 0
        let β5 : ℕ → ℕ := fun m ↦ if m = 5 then 6 else 0
        have hg2 : Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) 2 = 3 := by
          rw [subgroupGrowth_freeAbelian_two_index]; decide
        have hg5 : Group.subgroupGrowth (Fin 2 → Multiplicative ℤ) 5 = 6 := by
          rw [Group.subgroupGrowth_freeAbelian_prime 2 Nat.prime_five]; decide
        have hm' : weightedPartitionCount (fun m ↦ β2 m + β5 m) 7 ≤
            weightedPartitionCount α1245 7 :=
          weightedPartitionCount_mono fun m _ _ ↦ by
            simp only [β2, β5, α1245]; split_ifs <;> simp_all
        have ht : weightedPartitionCount β2 2 * weightedPartitionCount β5 5 ≤
            weightedPartitionCount (fun m ↦ β2 m + β5 m) 7 := by
          rw [weightedPartitionCount_add]
          exact Finset.single_le_sum (f := fun ij ↦ weightedPartitionCount β2 ij.1 *
            weightedPartitionCount β5 ij.2) (fun _ _ ↦ Nat.zero_le _)
            (by decide : (2, 5) ∈ Finset.antidiagonal 7)
        have hb2 : weightedPartitionCount β2 2 = 3 := by
          simpa [β2] using
            weightedPartitionCount_singleton (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) 1
        have hb5 : weightedPartitionCount β5 5 = 6 := by
          simpa [β5] using
            weightedPartitionCount_singleton (by decide : 1 ≤ 5) (by decide : 1 ≤ 6) 1
        rw [hb2, hb5] at ht; exact ht.trans hm'
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hle
      dsimp only at hle
      rw [h4eq, h1eq, weightedPartitionCount_zero, Nat.cast_one, one_mul, mul_one,
        show (3 : ℕ) = 3 * 1 by rfl, show (6 : ℕ) = 3 * 2 by rfl,
        ← W3_eq_weightedPartitionCount (by decide : 2 ≤ 3) 1,
        ← W3_eq_weightedPartitionCount (by decide : 2 ≤ 3) 2,
        ratCast_weightedPartitionCount_alpha124_four (by decide),
        W3_one (by decide), W3_two (by decide)] at hle
      have h7q : (18 : ℚ) ≤ (weightedPartitionCount α1245 7 : ℚ) := by exact_mod_cast h7ge
      rw [leadingTermB_def, show (7 : ℕ) = 3 * 1 + 4 by rfl, leadingCoeffC1_three_mul_add_four,
        maxPartProduct_three_mul_add_four]
      norm_num at hle ⊢; linarith
    · have hS := mod_four_lower_S hℓ (k := 1)
      rw [W3_one hℓ, W3_two hℓ] at hS
      rw [leadingTermB_def, show (7 : ℕ) = 3 * 1 + 4 by rfl, leadingCoeffC1_three_mul_add_four,
        maxPartProduct_three_mul_add_four]
      set d := ℓ - 1
      have h12 : ((4 * 3 ^ 1 : ℕ) : ℚ) ^ d = (4 : ℚ) ^ d * (3 : ℚ) ^ d := by
        rw [← mul_pow]; norm_num
      have h6 : (2 : ℚ) ^ d * (3 : ℚ) ^ d = (6 : ℚ) ^ d := by rw [← mul_pow]; norm_num
      have h9 : ((3 : ℚ) ^ d) ^ 2 = (9 : ℚ) ^ d := by rw [sq, ← mul_pow]; norm_num
      by_cases hd3 : d = 3
      · rw [hd3] at hS ⊢; norm_num at hS ⊢; linarith
      · have hineq := seven_ineq_of_four_le (by omega : 4 ≤ d)
        have : (0 : ℚ) ≤ (2 : ℚ) ^ d := by positivity
        have : (0 : ℚ) ≤ (3 : ℚ) ^ d := by positivity
        rw [h9] at hS; rw [h12]; norm_num at hS ⊢; nlinarith

private lemma leadingTermB_le_commutingPermNorm_ten {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    leadingTermB ℓ 10 ≤ commutingPermNorm ℓ 10 := by
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    rw [commutingPermNorm_two, card_partition_le_twentyone (by decide), leadingTermB_def,
      show (10 : ℕ) = 3 * 2 + 4 by rfl, leadingCoeffC1_three_mul_add_four,
      maxPartProduct_three_mul_add_four]; norm_num
  · have hS := mod_four_lower_S hℓ (k := 2)
    rw [W3_two hℓ, W3_three hℓ] at hS
    rw [leadingTermB_def, show (10 : ℕ) = 3 * 2 + 4 by rfl, leadingCoeffC1_three_mul_add_four,
      maxPartProduct_three_mul_add_four]
    set d := ℓ - 1
    have h9 : ((3 : ℚ) ^ d) ^ 2 = (9 : ℚ) ^ d := by rw [sq, ← mul_pow]; norm_num
    have h27 : (9 : ℚ) ^ d * (3 : ℚ) ^ d = (27 : ℚ) ^ d := by rw [← mul_pow]; norm_num
    have h18 : (2 : ℚ) ^ d * (9 : ℚ) ^ d = (18 : ℚ) ^ d := by rw [← mul_pow]; norm_num
    have h36 : ((4 * 3 ^ 2 : ℕ) : ℚ) ^ d = (4 : ℚ) ^ d * (9 : ℚ) ^ d := by
      rw [← mul_pow]; norm_num
    by_cases hd2 : d = 2
    · rw [hd2] at hS ⊢; norm_num at hS ⊢; linarith
    · have hineq := ten_ineq_of_three_le (by omega : 3 ≤ d)
      have : (0 : ℚ) ≤ (2 : ℚ) ^ d := by positivity
      have : (0 : ℚ) ≤ (9 : ℚ) ^ d := by positivity
      rw [h9] at hS; rw [h36]; norm_num at hS ⊢; nlinarith

private lemma leadingTermB_le_commutingPermNorm_mod_one {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) :
    leadingTermB ℓ (3 * k + 4) ≤ commutingPermNorm ℓ (3 * k + 4) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [leadingTermB_def, leadingCoeffC1_three_mul_add_four, maxPartProduct_three_mul_add_four,
      show 3 * 0 + 4 = 4 by rfl, commutingPermNorm_four_right (by omega)]
    have hlt : 2 ^ (ℓ - 1) + 1 ≤ 3 ^ (ℓ - 1) := Nat.pow_lt_pow_left (by decide) (by omega)
    have hq : ((2 ^ (ℓ - 1) + 1 : ℕ) : ℚ) ≤ ((3 ^ (ℓ - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hlt
    push_cast at hq; norm_num; linarith
  · by_cases hk1 : k = 1
    · subst hk1; exact leadingTermB_le_commutingPermNorm_seven hℓ
    · by_cases hk2 : k = 2
      · subst hk2; exact leadingTermB_le_commutingPermNorm_ten hℓ
      · have hk3 : 3 ≤ k := by omega
        have hS := mod_four_lower_S hℓ (k := k)
        have hB : leadingTermB ℓ (3 * k + 4) =
            (7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) * leadingTermB ℓ (3 * k) := by
          rw [leadingTermB_def, leadingTermB_def, leadingCoeffC1_three_mul_add_four,
            leadingCoeffC1_three_mul, maxPartProduct_three_mul_add_four, maxPartProduct_three_mul,
            Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
        have hW3_nonneg : 0 ≤ W3 ℓ k := by rw [W3]; exact Nat.cast_nonneg _
        have hW3s_nonneg : 0 ≤ W3 ℓ (k + 1) := by rw [W3]; exact Nat.cast_nonneg _
        by_cases hcmp : ((k : ℚ) + 1) * (2 : ℚ) ^ (ℓ - 1) ≤ (3 : ℚ) ^ (ℓ - 1)
        · have hWsucc : (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) * W3 ℓ k ≤ W3 ℓ (k + 1) := by
            rw [W3_succ_eq hℓ k, le_div_iff₀ (by positivity)]
            have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
            nlinarith
          have hWge := leadingTermB_three_mul_le_W3 hℓ hk3
          have h4pos : (0 : ℚ) ≤ (4 : ℚ) ^ (ℓ - 1) := by positivity
          rw [hB]; nlinarith
        · push Not at hcmp
          by_cases hk4 : 4 ≤ k
          · have hWlow := leadingTermB_three_mul_lower_W3 hℓ hk3
            have hBpos : 0 ≤ leadingTermB ℓ (3 * k) := by
              rw [leadingTermB_def]
              exact mul_nonneg (leadingCoeffC1_pos _).le (pow_nonneg (Nat.cast_nonneg _) _)
            have h2ge : (2 : ℚ) ≤ (2 : ℚ) ^ (ℓ - 1) := base_le_pow_pred (by norm_num) hℓ
            have h4pow : (4 : ℚ) ^ (ℓ - 1) = (2 : ℚ) ^ (ℓ - 1) * (2 : ℚ) ^ (ℓ - 1) := by
              rw [← mul_pow]; norm_num
            have hcoef : (11 / 12 : ℚ) * (4 : ℚ) ^ (ℓ - 1) ≤
                (7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) := by nlinarith
            have h4pos : (0 : ℚ) ≤ (4 : ℚ) ^ (ℓ - 1) := by positivity
            have hcoef_pos : 0 ≤ (7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) -
                (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) := by linarith
            have hk4q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
            have hquad : 6 * ((k : ℚ) + 1) ≤ 11 * ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) := by nlinarith
            have hfrac : (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) ≤
                ((7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1)) *
                  (((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / (3 : ℚ) ^ (ℓ - 1)) := by
              rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
              have : (0 : ℚ) ≤ (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1 := by nlinarith
              nlinarith
            have hstep1 : (7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) * leadingTermB ℓ (3 * k) ≤
                ((7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1)) * W3 ℓ k := by
              calc (7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) * leadingTermB ℓ (3 * k)
                  ≤ ((7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1)) *
                      (1 + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / (3 : ℚ) ^ (ℓ - 1)) *
                      leadingTermB ℓ (3 * k) :=
                    mul_le_mul_of_nonneg_right (by linarith) hBpos
                _ = ((7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1)) *
                      ((1 + ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / (3 : ℚ) ^ (ℓ - 1)) *
                        leadingTermB ℓ (3 * k)) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hWlow hcoef_pos
            rw [hB]; linarith
          · have hk3eq : k = 3 := by omega
            subst hk3eq
            have hd_le : ℓ - 1 ≤ 3 := by
              by_contra hgt
              have := four_mul_two_pow_le_three_pow (by omega : 4 ≤ ℓ - 1)
              norm_num at hcmp; linarith
            rw [W3_succ_eq hℓ 3, W3_three hℓ] at hS
            rw [hB, leadingTermB_def, leadingCoeffC1_three_mul, maxPartProduct_three_mul,
              show Nat.factorial 3 = 6 by decide]
            have hℓ_le : ℓ ≤ 4 := by omega
            interval_cases ℓ <;> (norm_num at hS ⊢; linarith)

/-- Repaired lower bound $B_\ell(n) \le N_\ell(n)$ for all $\ell \ge 2$ and $n \ge 2$. -/
theorem leadingTermB_le_commutingPermNorm {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    leadingTermB ℓ n ≤ commutingPermNorm ℓ n := by
  have hmod_lt := Nat.mod_lt n (by decide : 0 < 3)
  rcases hmod : n % 3 with _ | _ | _
  · rw [show n = 3 * (n / 3) by omega]
    exact leadingTermB_le_commutingPermNorm_mod_zero hℓ (by omega)
  · rw [show n = 3 * ((n - 4) / 3) + 4 by omega]
    exact leadingTermB_le_commutingPermNorm_mod_one hℓ
  · rw [show n = 3 * ((n - 2) / 3) + 2 by omega]
    exact leadingTermB_le_commutingPermNorm_mod_two hℓ

/-- Repaired two-sided leading-term bound
$B_\ell(n) \le N_\ell(n) \le B_\ell(n) + p(n) M_2(n)^{\ell - 1}$ for all $\ell \ge 2, n \ge 2$. -/
theorem lemma_three_one {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    leadingTermB ℓ n ≤ commutingPermNorm ℓ n ∧
      commutingPermNorm ℓ n ≤
        leadingTermB ℓ n +
          (Fintype.card (Nat.Partition n) : ℚ) * (secondMaxPartProduct n : ℚ) ^ (ℓ - 1) :=
  ⟨leadingTermB_le_commutingPermNorm hℓ hn,
    commutingPermNorm_le_leadingTermB_add_partition_mul_secondMax (by omega) hn⟩

end Papers.arxiv_2403_01441

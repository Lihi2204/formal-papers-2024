module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Shannon M. Tefft, "Ducci on
   $\mathbb{Z}_m^n$ and the Maximum Length for $n$ Odd", arXiv:2403.05319,
   https://arxiv.org/abs/2403.05319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DucciSequence.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.DucciSequence.Coefficients
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_05319.Predecessors

import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2403_05319.MainTheorems
import Papers.arxiv_2403_05319.PeriodCoefficients

/-!
# Worked Examples and Concrete Witnesses

This module verifies the concrete examples from Lewis and Tefft, *Ducci on $\mathbb{Z}_m^n$ and
the Maximum Length for $n$ Odd* (`arXiv:2403.05319`), together with non-degenerate intended-domain
instantiations of the main theorems for odd `n ≥ 3` and composite even moduli `m = 2 ^ l * m₁`:

1. **The `(3, 0, 3) ∈ (ZMod 4)^3` example** (`main.tex:54`, `169-171`): explicit first eight
   iterates, Ducci cycle set, `Ducci.len 3 4 ![3, 0, 3] = 1`, `Ducci.per 3 4 ![3, 0, 3] = 6`,
   `Ducci.maxLen 3 4 = 2`, and the exact predecessor pair `{![3, 0, 0], ![1, 2, 2]}`.
2. **Intended-domain instantiations**: maximal tail length on `(ZMod 6)^3` (`L_6(3) = 1`) and
   `(ZMod 12)^5` (`L_12(5) = 2`), odd-sum tail-length witnesses, cycle-subgroup membership and
   non-membership witnesses on `(ZMod 4)^3` and `(ZMod 12)^5`, and a concrete period-coefficient
   congruence check on `(ZMod 4)^3`.

## Main declarations

* `Papers.arxiv_2403_05319.iterate_three_zero_three_vals`
* `Papers.arxiv_2403_05319.cycle_three_zero_three`
* `Papers.arxiv_2403_05319.predecessors_three_zero_three`
* `Papers.arxiv_2403_05319.maxLen_three_six`, `Papers.arxiv_2403_05319.maxLen_five_twelve`
* `Papers.arxiv_2403_05319.len_odd_sum_example_four`,
  `Papers.arxiv_2403_05319.len_odd_sum_example_twelve`
* `Papers.arxiv_2403_05319.mem_cycleSubgroup_three_four_example`,
  `Papers.arxiv_2403_05319.notMem_cycleSubgroup_three_four_example`,
  `Papers.arxiv_2403_05319.mem_cycleSubgroup_five_twelve_example`,
  `Papers.arxiv_2403_05319.notMem_cycleSubgroup_five_twelve_example`
* `Papers.arxiv_2403_05319.coeff_at_period_three_four_example`

## Source correspondence

`main.tex` (`arXiv:2403.05319`):

* `main.tex:54`: `iterate_three_zero_three_vals`, `cycle_three_zero_three`.
* `main.tex:169-171`: `predecessors_three_zero_three` (and `Ducci.len_three_four_witness`,
  `Ducci.maxLen_three_four`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05319

open PaperLib

/-! ### Worked Example `(3, 0, 3) ∈ (ZMod 4)^3` -/

private theorem step_three_four_eq (a b c : ZMod 4) :
    Ducci.step 3 (ZMod 4) ![a, b, c] = ![a + b, b + c, c + a] := by
  ext i
  rw [Ducci.step_apply, finRotate_apply]
  fin_cases i <;> rfl

private theorem step_three_zero_three_0 :
    (Ducci.step 3 (ZMod 4))^[0] ![3, 0, 3] = ![3, 0, 3] := rfl

private theorem step_three_zero_three_1 :
    (Ducci.step 3 (ZMod 4))^[1] ![3, 0, 3] = ![3, 3, 2] := by
  rw [Function.iterate_one, step_three_four_eq]
  decide

private theorem step_three_zero_three_2 :
    (Ducci.step 3 (ZMod 4))^[2] ![3, 0, 3] = ![2, 1, 1] := by
  rw [Function.iterate_succ_apply', step_three_zero_three_1, step_three_four_eq]
  decide

private theorem step_three_zero_three_3 :
    (Ducci.step 3 (ZMod 4))^[3] ![3, 0, 3] = ![3, 2, 3] := by
  rw [Function.iterate_succ_apply', step_three_zero_three_2, step_three_four_eq]
  decide

private theorem step_three_zero_three_4 :
    (Ducci.step 3 (ZMod 4))^[4] ![3, 0, 3] = ![1, 1, 2] := by
  rw [Function.iterate_succ_apply', step_three_zero_three_3, step_three_four_eq]
  decide

private theorem step_three_zero_three_5 :
    (Ducci.step 3 (ZMod 4))^[5] ![3, 0, 3] = ![2, 3, 3] := by
  rw [Function.iterate_succ_apply', step_three_zero_three_4, step_three_four_eq]
  decide

private theorem step_three_zero_three_6 :
    (Ducci.step 3 (ZMod 4))^[6] ![3, 0, 3] = ![1, 2, 1] := by
  rw [Function.iterate_succ_apply', step_three_zero_three_5, step_three_four_eq]
  decide

private theorem step_three_zero_three_7 :
    (Ducci.step 3 (ZMod 4))^[7] ![3, 0, 3] = ![3, 3, 2] := by
  rw [Function.iterate_succ_apply', step_three_zero_three_6, step_three_four_eq]
  decide

private theorem step_three_zero_three_add_six (k : ℕ) :
    (Ducci.step 3 (ZMod 4))^[k + 1 + 6] ![3, 0, 3] =
      (Ducci.step 3 (ZMod 4))^[k + 1] ![3, 0, 3] := by
  rw [show k + 1 + 6 = k + 7 by omega, Function.iterate_add_apply, step_three_zero_three_7,
    ← step_three_zero_three_1, ← Function.iterate_add_apply]

private theorem len_three_four_witness :
    Ducci.len 3 4 ![3, 0, 3] = 1 := by
  have hle : Ducci.len 3 4 ![3, 0, 3] ≤ 1 :=
    Ducci.len_le (by decide : 0 < 6) (step_three_zero_three_add_six 0)
  have hne : Ducci.len 3 4 ![3, 0, 3] ≠ 0 := by
    intro h0
    rw [Ducci.len_eq_zero_iff,
      cycleSet_eq_of_odd (l := 2) (m₁ := 1) (by decide) (by decide) (by decide) (by norm_num)]
      at h0
    exact absurd h0 (by decide)
  omega

private theorem per_three_four_witness :
    Ducci.per 3 4 ![3, 0, 3] = 6 := by
  have hle : Ducci.per 3 4 ![3, 0, 3] ≤ 6 :=
    Ducci.per_le (by decide : 0 < 6) (step_three_zero_three_add_six 0)
  have hpos : 0 < Ducci.per 3 4 ![3, 0, 3] := Ducci.per_pos ![3, 0, 3]
  have hspec := Ducci.iterate_len_add_per (n := 3) (m := 4) ![3, 0, 3]
  rw [len_three_four_witness] at hspec
  have h1 : Ducci.per 3 4 ![3, 0, 3] ≠ 1 := fun h ↦ by
    rw [h, step_three_zero_three_2, step_three_zero_three_1] at hspec
    exact absurd hspec (by decide)
  have h2 : Ducci.per 3 4 ![3, 0, 3] ≠ 2 := fun h ↦ by
    rw [h, step_three_zero_three_3, step_three_zero_three_1] at hspec
    exact absurd hspec (by decide)
  have h3 : Ducci.per 3 4 ![3, 0, 3] ≠ 3 := fun h ↦ by
    rw [h, step_three_zero_three_4, step_three_zero_three_1] at hspec
    exact absurd hspec (by decide)
  have h4 : Ducci.per 3 4 ![3, 0, 3] ≠ 4 := fun h ↦ by
    rw [h, step_three_zero_three_5, step_three_zero_three_1] at hspec
    exact absurd hspec (by decide)
  have h5 : Ducci.per 3 4 ![3, 0, 3] ≠ 5 := fun h ↦ by
    rw [h, step_three_zero_three_6, step_three_zero_three_1] at hspec
    exact absurd hspec (by decide)
  omega

/-- The first eight terms in the Ducci sequence of `(3, 0, 3) ∈ (ZMod 4)^3`:
`(3,0,3), (3,3,2), (2,1,1), (3,2,3), (1,1,2), (2,3,3), (1,2,1), (3,3,2)`. -/
theorem iterate_three_zero_three_vals :
    (Ducci.step 3 (ZMod 4))^[0] ![3, 0, 3] = ![3, 0, 3] ∧
    (Ducci.step 3 (ZMod 4))^[1] ![3, 0, 3] = ![3, 3, 2] ∧
    (Ducci.step 3 (ZMod 4))^[2] ![3, 0, 3] = ![2, 1, 1] ∧
    (Ducci.step 3 (ZMod 4))^[3] ![3, 0, 3] = ![3, 2, 3] ∧
    (Ducci.step 3 (ZMod 4))^[4] ![3, 0, 3] = ![1, 1, 2] ∧
    (Ducci.step 3 (ZMod 4))^[5] ![3, 0, 3] = ![2, 3, 3] ∧
    (Ducci.step 3 (ZMod 4))^[6] ![3, 0, 3] = ![1, 2, 1] ∧
    (Ducci.step 3 (ZMod 4))^[7] ![3, 0, 3] = ![3, 3, 2] := by
  exact ⟨step_three_zero_three_0, step_three_zero_three_1, step_three_zero_three_2,
    step_three_zero_three_3, step_three_zero_three_4, step_three_zero_three_5,
    step_three_zero_three_6, step_three_zero_three_7⟩

/-- The Ducci cycle of `(3, 0, 3) ∈ (ZMod 4)^3` consists of the six repeating tuples
`(3,3,2), (2,1,1), (3,2,3), (1,1,2), (2,3,3), (1,2,1)`. -/
theorem cycle_three_zero_three :
    Ducci.cycle 3 4 ![3, 0, 3] =
      {![3, 3, 2], ![2, 1, 1], ![3, 2, 3], ![1, 1, 2], ![2, 3, 3], ![1, 2, 1]} := by
  ext v
  rw [Ducci.mem_cycle_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, β, hβ, hrep, rfl⟩
    have hle : 1 ≤ α := by
      have hlen := Ducci.len_le hβ hrep
      rw [len_three_four_witness] at hlen
      exact hlen
    have hmod : (Ducci.step 3 (ZMod 4))^[α] ![3, 0, 3] =
        (Ducci.step 3 (ZMod 4))^[1 + (α - 1) % 6] ![3, 0, 3] := by
      have hq : α = (1 + (α - 1) % 6) + 6 * ((α - 1) / 6) := by omega
      conv_lhs => rw [hq]
      refine Ducci.iterate_eq_of_len_le_of_per_dvd ?_ ?_
      · rw [len_three_four_witness]
        omega
      · rw [per_three_four_witness]
        exact dvd_mul_right 6 _
    rw [hmod]
    have hlt : (α - 1) % 6 < 6 := Nat.mod_lt _ (by decide)
    set r : ℕ := (α - 1) % 6
    match r with
    | 0 => left; exact step_three_zero_three_1
    | 1 => right; left; exact step_three_zero_three_2
    | 2 => right; right; left; exact step_three_zero_three_3
    | 3 => right; right; right; left; exact step_three_zero_three_4
    | 4 => right; right; right; right; left; exact step_three_zero_three_5
    | 5 => right; right; right; right; right; exact step_three_zero_three_6
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, 6, by decide, (step_three_zero_three_add_six 0).trans step_three_zero_three_1,
        step_three_zero_three_1⟩
    · exact ⟨2, 6, by decide, (step_three_zero_three_add_six 1).trans step_three_zero_three_2,
        step_three_zero_three_2⟩
    · exact ⟨3, 6, by decide, (step_three_zero_three_add_six 2).trans step_three_zero_three_3,
        step_three_zero_three_3⟩
    · exact ⟨4, 6, by decide, (step_three_zero_three_add_six 3).trans step_three_zero_three_4,
        step_three_zero_three_4⟩
    · exact ⟨5, 6, by decide, (step_three_zero_three_add_six 4).trans step_three_zero_three_5,
        step_three_zero_three_5⟩
    · exact ⟨6, 6, by decide, (step_three_zero_three_add_six 5).trans step_three_zero_three_6,
        step_three_zero_three_6⟩

/-- The two predecessors of `(3, 0, 3) ∈ (ZMod 4)^3` are `(3, 0, 0)` and `(1, 2, 2)`. -/
theorem predecessors_three_zero_three :
    predecessors (![3, 0, 3] : Fin 3 → ZMod 4) = {![3, 0, 0], ![1, 2, 2]} := by
  have hx : IsPredecessor (![3, 0, 0] : Fin 3 → ZMod 4) ![3, 0, 3] := by
    rw [isPredecessor_iff, step_three_four_eq]
    decide
  rw [predecessors_eq_pair_of_odd_even (by decide) (by decide) hx]
  have hshift : halfShift (![3, 0, 0] : Fin 3 → ZMod 4) = ![1, 2, 2] := by
    ext i
    rw [halfShift_apply]
    fin_cases i <;> decide
  rw [hshift]

/-! ### Non-Degenerate Intended-Domain Instantiations of the Main Theorems -/

/-- On `(ZMod 6)^3` (`n = 3`, `l = 1`, `m₁ = 3`), the maximal Ducci tail length is `L_6(3) = 1`. -/
theorem maxLen_three_six : Ducci.maxLen 3 6 = 1 :=
  maxLen_eq_of_odd (l := 1) (m₁ := 3) (by decide) (by decide) (by norm_num)

/-- On `(ZMod 12)^5` (`n = 5`, `l = 2`, `m₁ = 3`), the maximal Ducci tail length is `L_12(5) = 2`.
-/
theorem maxLen_five_twelve : Ducci.maxLen 5 12 = 2 :=
  maxLen_eq_of_odd (l := 2) (m₁ := 3) (by decide) (by decide) (by norm_num)

/-- The odd-sum tuple `(1, 2, 2) ∈ (ZMod 4)^3` has tail length `2`. -/
theorem len_odd_sum_example_four : Ducci.len 3 4 ![1, 2, 2] = 2 :=
  len_eq_of_odd_val_sum (l := 2) (m₁ := 1) (by decide) (by decide) (by decide) (by norm_num)
    ![1, 2, 2] (by decide)

/-- The odd-sum tuple `(1, 0, 0, 0, 0) ∈ (ZMod 12)^5` has tail length `2`. -/
theorem len_odd_sum_example_twelve : Ducci.len 5 12 ![1, 0, 0, 0, 0] = 2 :=
  len_eq_of_odd_val_sum (l := 2) (m₁ := 3) (by decide) (by decide) (by decide) (by norm_num)
    ![1, 0, 0, 0, 0] (by decide)

/-- `(3, 3, 2) ∈ (ZMod 4)^3` has coordinate sum `8 ≡ 0 [MOD 4]` and lies in the cycle subgroup. -/
theorem mem_cycleSubgroup_three_four_example :
    (![3, 3, 2] : Fin 3 → ZMod 4) ∈ Ducci.cycleSubgroup 3 4 := by
  rw [Ducci.mem_cycleSubgroup_iff,
    cycleSet_eq_of_odd (l := 2) (m₁ := 1) (by decide) (by decide) (by decide) (by norm_num)]
  decide

/-- `(3, 0, 3) ∈ (ZMod 4)^3` has coordinate sum `6 ≢ 0 [MOD 4]` and does not lie in the cycle
subgroup. -/
theorem notMem_cycleSubgroup_three_four_example :
    (![3, 0, 3] : Fin 3 → ZMod 4) ∉ Ducci.cycleSubgroup 3 4 := by
  rw [Ducci.mem_cycleSubgroup_iff,
    cycleSet_eq_of_odd (l := 2) (m₁ := 1) (by decide) (by decide) (by decide) (by norm_num)]
  decide

/-- `(4, 0, 0, 0, 0) ∈ (ZMod 12)^5` has coordinate sum `4 ≡ 0 [MOD 4]` and lies in the cycle
subgroup. -/
theorem mem_cycleSubgroup_five_twelve_example :
    (![4, 0, 0, 0, 0] : Fin 5 → ZMod 12) ∈ Ducci.cycleSubgroup 5 12 := by
  rw [Ducci.mem_cycleSubgroup_iff,
    cycleSet_eq_of_odd (l := 2) (m₁ := 3) (by decide) (by decide) (by decide) (by norm_num)]
  decide

/-- `(2, 0, 0, 0, 0) ∈ (ZMod 12)^5` has coordinate sum `2 ≢ 0 [MOD 4]` and does not lie in the
cycle subgroup. -/
theorem notMem_cycleSubgroup_five_twelve_example :
    (![2, 0, 0, 0, 0] : Fin 5 → ZMod 12) ∉ Ducci.cycleSubgroup 5 12 := by
  rw [Ducci.mem_cycleSubgroup_iff,
    cycleSet_eq_of_odd (l := 2) (m₁ := 3) (by decide) (by decide) (by decide) (by norm_num)]
  decide

/-- Concrete check of `exists_odd_pos_coeff_modEq` at `n = 3`, `m = 4` (`l = 2`, `m₁ = 1`),
`d = 6 > L_4(3) = 2` with `P_4(3) = 6 ∣ 6`, satisfied by `z = 1`. -/
theorem coeff_at_period_three_four_example :
    ∃ z : ℕ, 0 < z ∧ Odd z ∧
      Ducci.coeff 3 6 0 ≡ z * 1 + 1 [MOD 4] ∧
      ∀ s : Fin 3, s ≠ 0 → Ducci.coeff 3 6 s ≡ z * 1 [MOD 4] :=
  exists_odd_pos_coeff_modEq (n := 3) (m := 4) (l := 2) (m₁ := 1) (d := 6)
    (by decide) (by decide) (by decide) (by norm_num)
    (by rw [Ducci.maxLen_three_four]; decide)
    (by rw [Ducci.maxPer_three_four])

end Papers.arxiv_2403_05319

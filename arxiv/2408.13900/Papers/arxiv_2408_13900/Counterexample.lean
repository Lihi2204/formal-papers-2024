module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Gitin, "Undecidability of expansions of
   Laurent series fields by cyclic discrete subgroups", arXiv:2408.13900 (v1),
   https://arxiv.org/abs/2408.13900v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13900.PDivCoding
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 4 Counterexample, Witness Erratum, and Parameter `N = 2`

This module formalizes Example 4 and the remark following Lemma 7 in Leo Gitin,
*Undecidability of expansions of Laurent series fields by cyclic discrete subgroups*
(`arXiv:2408.13900v1`), proved under standard Lean axioms.

In `LaurentSeries (ZMod 3)`, the element `α = (t ^ (-3) + 1 + t + t ^ 2)⁻¹` has `t`-adic order
`3` divisible by `3`, is not a cube, and satisfies `pOmitVal 3 α⁻¹ = 1`. Consequently, the naive
`N = 1` coding fails (`1 ∣₃ 2` is false, yet `α ^ (-2) - α ^ (-1) = a ^ 3 - a` has a solution).
We also record the sign erratum in the printed series of `main.tex` line 163 (the alternating factor
`(-1) ^ i` produces a nonzero `t ^ 12` coefficient), prove the repaired witness identity without
`(-1) ^ i`, and show via `pDvd_iff_exists_artinSchreier_of_dvd` that parameter `N = 2` suffices
for `α`.

## Source correspondence

- Example 4 (`expl:counter`, `main.tex`, lines 156–166): `counterAlphaInv`, `counterAlpha`,
  `counterAlphaInv_ne_zero`, `counterAlpha_ne_zero`, `counterAlphaInv_order`,
  `counterAlpha_order`, `dvd_counterAlpha_order`, `counterAlpha_not_mem_range_frobenius`,
  `pOmitVal_counterAlphaInv`, the printed-witness refutation (`printedWitnessTail`,
  `printedWitness`, `printedWitness_ne_artinSchreier`), the repaired witness
  (`repairedWitnessTail`, `repairedWitness`, `repairedWitness_artinSchreier`),
  `not_pDvd_three_one_two`, and `example4_coding_fails`.
- Remark following Lemma 7 (`main.tex`, line 247): `example4_param_two_suffices`.
-/

public section

namespace Papers.arxiv_2408_13900

open scoped Papers.arxiv_2408_13900

/-! ### 1. The Counterexample Element `α` over `ZMod 3` -/

/-- Reciprocal `t ^ (-3) + 1 + t + t ^ 2` of the counterexample element `counterAlpha` in
`LaurentSeries (ZMod 3)`. -/
noncomputable def counterAlphaInv : LaurentSeries (ZMod 3) :=
  laurentT (ZMod 3) ^ (-3 : ℤ) + 1 + laurentT (ZMod 3) + laurentT (ZMod 3) ^ 2

/-- Definitional unfolding of `counterAlphaInv`. -/
theorem counterAlphaInv_def :
    counterAlphaInv =
      laurentT (ZMod 3) ^ (-3 : ℤ) + 1 + laurentT (ZMod 3) + laurentT (ZMod 3) ^ 2 := by
  rfl

/-- The counterexample element `α = (t ^ (-3) + 1 + t + t ^ 2)⁻¹` in `LaurentSeries (ZMod 3)`. -/
noncomputable def counterAlpha : LaurentSeries (ZMod 3) :=
  counterAlphaInv⁻¹

/-- Definitional unfolding of `counterAlpha`. -/
theorem counterAlpha_def : counterAlpha = counterAlphaInv⁻¹ := by
  rfl

/-- Coefficient formula for `counterAlphaInv`. -/
@[simp, grind =]
theorem coeff_counterAlphaInv (k : ℤ) :
    counterAlphaInv.coeff k = if k = -3 ∨ k = 0 ∨ k = 1 ∨ k = 2 then 1 else 0 := by
  rw [counterAlphaInv_def]
  simp only [HahnSeries.coeff_add, laurentT_zpow, laurentT_pow, Nat.cast_ofNat,
    HahnSeries.coeff_single, HahnSeries.coeff_one, coeff_laurentT]
  by_cases h3 : k = -3
  · subst h3; norm_num
  · by_cases h0 : k = 0
    · subst h0; norm_num
    · by_cases h1 : k = 1
      · subst h1; norm_num
      · by_cases h2 : k = 2
        · subst h2; norm_num
        · simp [h3, h0, h1, h2]

/-- `counterAlphaInv` is nonzero. -/
theorem counterAlphaInv_ne_zero : counterAlphaInv ≠ 0 := by
  intro h
  have hc := congrArg (fun x : LaurentSeries (ZMod 3) ↦ x.coeff (-3)) h
  simp at hc

/-- `counterAlpha` is nonzero. -/
theorem counterAlpha_ne_zero : counterAlpha ≠ 0 := by
  rw [counterAlpha_def]
  exact inv_ne_zero counterAlphaInv_ne_zero

/-- The `t`-adic order of `counterAlphaInv` is `-3`. -/
theorem counterAlphaInv_order : counterAlphaInv.order = -3 := by
  have htop : counterAlphaInv.orderTop = ((-3 : ℤ) : WithTop ℤ) := by
    refine HahnSeries.orderTop_eq_of_le (by simp [HahnSeries.mem_support]) fun g hg ↦ ?_
    rw [HahnSeries.mem_support, coeff_counterAlphaInv] at hg
    split_ifs at hg with h
    · rcases h with rfl | rfl | rfl | rfl <;> omega
    · exact (hg rfl).elim
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero counterAlphaInv_ne_zero, WithTop.coe_eq_coe] at htop
  exact htop

/-- The `t`-adic order of `counterAlpha` is `3`. -/
theorem counterAlpha_order : counterAlpha.order = 3 := by
  have hmul : (counterAlphaInv * counterAlpha).order =
      counterAlphaInv.order + counterAlpha.order :=
    HahnSeries.order_mul counterAlphaInv_ne_zero counterAlpha_ne_zero
  have hmul_one : (counterAlphaInv * counterAlpha).order = 0 := by
    rw [counterAlpha_def, mul_inv_cancel₀ counterAlphaInv_ne_zero]
    simp
  rw [hmul_one, counterAlphaInv_order] at hmul
  omega

/-- `3` divides the `t`-adic order of `counterAlpha`. -/
theorem dvd_counterAlpha_order : (3 : ℤ) ∣ counterAlpha.order := by
  rw [counterAlpha_order]

/-- `pOmitVal 3 counterAlphaInv = 1`. -/
theorem pOmitVal_counterAlphaInv : pOmitVal 3 counterAlphaInv = (1 : WithTop ℤ) := by
  refine pOmitVal_eq_coe_iff.mpr ⟨⟨by simp, by decide⟩, fun i hi hndvd ↦ ?_⟩
  rw [coeff_counterAlphaInv]
  split_ifs with h
  · exfalso
    rcases h with rfl | rfl | rfl | rfl
    · exact hndvd (by decide)
    · exact hndvd (by decide)
    · omega
    · omega
  · rfl

/-- `counterAlpha` does not lie in the image of the Frobenius endomorphism on
`LaurentSeries (ZMod 3)`. -/
theorem counterAlpha_not_mem_range_frobenius :
    counterAlpha ∉ Set.range (frobenius (LaurentSeries (ZMod 3)) 3) := by
  intro ⟨y, hy⟩
  have hy' : (y⁻¹) ^ 3 = counterAlphaInv := by
    have : y ^ 3 = counterAlpha := hy
    rw [inv_pow, this, counterAlpha_def, inv_inv]
  have h1 : counterAlphaInv.coeff 1 = 0 := by
    rw [← hy']
    exact coeff_pow_char_of_not_dvd y⁻¹ (by decide)
  simp at h1

/-! ### 2. Witness Tails, Printed Witness Erratum, and Repaired Witness -/

private noncomputable def tailTerm (i : ℕ) : LaurentSeries (ZMod 3) :=
  -laurentT (ZMod 3) ^ (4 * 3 ^ i) + laurentT (ZMod 3) ^ (6 * 3 ^ i)

private lemma coeff_tailTerm (i : ℕ) (g : ℤ) :
    (tailTerm i).coeff g =
      -(if g = ((4 * 3 ^ i : ℕ) : ℤ) then (1 : ZMod 3) else 0) +
        (if g = ((6 * 3 ^ i : ℕ) : ℤ) then 1 else 0) := by
  simp only [tailTerm, HahnSeries.coeff_add, HahnSeries.coeff_neg, laurentT_pow,
    HahnSeries.coeff_single]
  split_ifs <;> simp_all

private lemma lt_of_coeff_tailTerm_ne_zero {i : ℕ} {g : ℤ} (hg : (tailTerm i).coeff g ≠ 0) :
    (i : ℤ) < g ∧ (g = ((4 * 3 ^ i : ℕ) : ℤ) ∨ g = ((6 * 3 ^ i : ℕ) : ℤ)) := by
  rw [coeff_tailTerm] at hg
  have hipow : i < 3 ^ i := Nat.lt_pow_self (by decide : 1 < 3)
  by_cases h4 : g = ((4 * 3 ^ i : ℕ) : ℤ)
  · refine ⟨?_, Or.inl h4⟩
    rw [h4]
    exact_mod_cast (by omega : i < 4 * 3 ^ i)
  · by_cases h6 : g = ((6 * 3 ^ i : ℕ) : ℤ)
    · refine ⟨?_, Or.inr h6⟩
      rw [h6]
      exact_mod_cast (by omega : i < 6 * 3 ^ i)
    · simp only [h4, ↓reduceIte, neg_zero, h6, add_zero, ne_eq, not_true_eq_false] at hg

private noncomputable def repairedTailFamily : HahnSeries.SummableFamily ℤ (ZMod 3) ℕ where
  toFun := tailTerm
  isPWO_iUnion_support' := by
    have hnat : Set.IsPWO (Set.range ((↑) : ℕ → ℤ)) := by
      rw [← Set.image_univ]
      exact (Set.IsPWO.of_linearOrder (Set.univ : Set ℕ)).image_of_monotone
        fun _ _ h ↦ Int.ofNat_le.mpr h
    refine hnat.mono fun g hg ↦ ?_
    simp only [Set.mem_iUnion, HahnSeries.mem_support] at hg
    obtain ⟨i, hi⟩ := hg
    rcases (lt_of_coeff_tailTerm_ne_zero hi).2 with rfl | rfl
    · exact ⟨4 * 3 ^ i, rfl⟩
    · exact ⟨6 * 3 ^ i, rfl⟩
  finite_co_support' g := by
    refine (Finset.range (g.natAbs + 1)).finite_toSet.subset fun i hi ↦ ?_
    have hlt := (lt_of_coeff_tailTerm_ne_zero hi).1
    simp only [Finset.mem_coe, Finset.mem_range]
    omega

private noncomputable def printedTailFamily : HahnSeries.SummableFamily ℤ (ZMod 3) ℕ :=
  HahnSeries.SummableFamily.smulFamily (fun i ↦ (-1 : ZMod 3) ^ i) repairedTailFamily

/-- Infinite tail series appearing in the printed Artin–Schreier witness of Example 4
(with the alternating sign `(-1) ^ i`). -/
noncomputable def printedWitnessTail : LaurentSeries (ZMod 3) :=
  printedTailFamily.hsum

/-- Printed Artin–Schreier witness series from Example 4 (with alternating sign `(-1) ^ i`). -/
noncomputable def printedWitness : LaurentSeries (ZMod 3) :=
  laurentT (ZMod 3) ^ (-2 : ℤ) + laurentT (ZMod 3) ^ (-1 : ℤ) - laurentT (ZMod 3) +
    laurentT (ZMod 3) ^ 2 + printedWitnessTail

/-- Definitional unfolding of `printedWitness`. -/
theorem printedWitness_def :
    printedWitness =
      laurentT (ZMod 3) ^ (-2 : ℤ) + laurentT (ZMod 3) ^ (-1 : ℤ) - laurentT (ZMod 3) +
        laurentT (ZMod 3) ^ 2 + printedWitnessTail := by
  rfl

/-- Infinite tail series for the repaired Artin–Schreier witness (without `(-1) ^ i`). -/
noncomputable def repairedWitnessTail : LaurentSeries (ZMod 3) :=
  repairedTailFamily.hsum

/-- Repaired Artin–Schreier witness in `LaurentSeries (ZMod 3)`. -/
noncomputable def repairedWitness : LaurentSeries (ZMod 3) :=
  laurentT (ZMod 3) ^ (-2 : ℤ) + laurentT (ZMod 3) ^ (-1 : ℤ) - laurentT (ZMod 3) +
    laurentT (ZMod 3) ^ 2 + repairedWitnessTail

/-- Definitional unfolding of `repairedWitness`. -/
theorem repairedWitness_def :
    repairedWitness =
      laurentT (ZMod 3) ^ (-2 : ℤ) + laurentT (ZMod 3) ^ (-1 : ℤ) - laurentT (ZMod 3) +
        laurentT (ZMod 3) ^ 2 + repairedWitnessTail := by
  rfl

private noncomputable def witnessHead : LaurentSeries (ZMod 3) :=
  laurentT (ZMod 3) ^ (-2 : ℤ) + laurentT (ZMod 3) ^ (-1 : ℤ) - laurentT (ZMod 3) +
    laurentT (ZMod 3) ^ 2

private lemma coeff_repairedWitnessTail_eq_sum {g : ℤ} {K : ℕ} (hK : g < (K : ℤ)) :
    repairedWitnessTail.coeff g = (∑ i ∈ Finset.range K, tailTerm i).coeff g := by
  rw [repairedWitnessTail,
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := Finset.range K)]
  · rw [HahnSeries.coeff_sum]
    rfl
  · intro i hi
    have hlt := (lt_of_coeff_tailTerm_ne_zero hi).1
    simp only [Finset.mem_coe, Finset.mem_range]
    omega

private lemma coeff_printedWitnessTail_eq_sum {g : ℤ} {K : ℕ} (hK : g < (K : ℤ)) :
    printedWitnessTail.coeff g =
      ∑ i ∈ Finset.range K, ((-1 : ZMod 3) ^ i) • (tailTerm i).coeff g := by
  rw [printedWitnessTail,
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := Finset.range K)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [printedTailFamily, HahnSeries.SummableFamily.smulFamily_toFun, repairedTailFamily,
      HahnSeries.coeff_smul]
  · intro i hi
    simp only [Set.mem_ofPred_eq, printedTailFamily, HahnSeries.SummableFamily.smulFamily_toFun,
      repairedTailFamily, HahnSeries.coeff_smul] at hi
    have hne : (tailTerm i).coeff g ≠ 0 := right_ne_zero_of_smul hi
    have hlt := (lt_of_coeff_tailTerm_ne_zero hne).1
    simp only [Finset.mem_coe, Finset.mem_range]
    omega

/-- Coefficient formula for `printedWitnessTail`. -/
theorem coeff_printedWitnessTail (g : ℤ) :
    printedWitnessTail.coeff g =
      ∑ i ∈ Finset.range (g.natAbs + 1),
        ((-1 : ZMod 3) ^ i) •
          (-laurentT (ZMod 3) ^ (4 * 3 ^ i) + laurentT (ZMod 3) ^ (6 * 3 ^ i)).coeff g :=
  coeff_printedWitnessTail_eq_sum (by omega)

/-- Coefficient formula for `repairedWitnessTail`. -/
theorem coeff_repairedWitnessTail (g : ℤ) :
    repairedWitnessTail.coeff g =
      ∑ i ∈ Finset.range (g.natAbs + 1),
        (-laurentT (ZMod 3) ^ (4 * 3 ^ i) + laurentT (ZMod 3) ^ (6 * 3 ^ i)).coeff g := by
  simpa [tailTerm, HahnSeries.coeff_sum] using
    coeff_repairedWitnessTail_eq_sum (K := g.natAbs + 1) (by omega)

private lemma tailTerm_pow_three (i : ℕ) : (tailTerm i) ^ 3 = tailTerm (i + 1) := by
  dsimp [tailTerm]
  rw [add_pow_char]
  have hneg : (-laurentT (ZMod 3) ^ (4 * 3 ^ i)) ^ 3 =
      -(laurentT (ZMod 3) ^ (4 * 3 ^ (i + 1))) := by
    rw [neg_pow, show (-1 : LaurentSeries (ZMod 3)) ^ 3 = -1 by norm_num, neg_one_mul,
      ← pow_mul, show 4 * 3 ^ i * 3 = 4 * 3 ^ (i + 1) by rw [pow_succ]; ring]
  have hpos : (laurentT (ZMod 3) ^ (6 * 3 ^ i)) ^ 3 = laurentT (ZMod 3) ^ (6 * 3 ^ (i + 1)) := by
    rw [← pow_mul, show 6 * 3 ^ i * 3 = 6 * 3 ^ (i + 1) by rw [pow_succ]; ring]
  rw [hneg, hpos]

private lemma repairedWitnessTail_artinSchreier :
    repairedWitnessTail ^ 3 - repairedWitnessTail =
      laurentT (ZMod 3) ^ 4 - laurentT (ZMod 3) ^ 6 := by
  ext g
  let K : ℕ := g.natAbs + 1
  have hgK : g < (K : ℤ) := by omega
  have hgK1 : g < ((K + 1 : ℕ) : ℤ) := by omega
  have hsub : repairedWitnessTail.coeff g = (∑ i ∈ Finset.range (K + 1), tailTerm i).coeff g :=
    coeff_repairedWitnessTail_eq_sum hgK1
  have hpow : (repairedWitnessTail ^ 3).coeff g =
      ((∑ i ∈ Finset.range K, tailTerm i) ^ 3).coeff g := by
    by_cases hdvd : (3 : ℤ) ∣ g
    · obtain ⟨q, rfl⟩ := hdvd
      have hqK : q < (K : ℤ) := by omega
      have h1 := coeff_pow_char (p := 3) repairedWitnessTail q
      have h2 := coeff_pow_char (p := 3) (∑ i ∈ Finset.range K, tailTerm i) q
      simp only [Nat.cast_ofNat] at h1 h2
      rw [h1, h2, coeff_repairedWitnessTail_eq_sum hqK]
    · rw [coeff_pow_char_of_not_dvd _ hdvd, coeff_pow_char_of_not_dvd _ hdvd]
  have htel : (∑ i ∈ Finset.range K, tailTerm i) ^ 3 - ∑ i ∈ Finset.range (K + 1), tailTerm i =
      laurentT (ZMod 3) ^ 4 - laurentT (ZMod 3) ^ 6 := by
    rw [sum_pow_char]
    have hcongr : ∑ i ∈ Finset.range K, (tailTerm i) ^ 3 =
        ∑ i ∈ Finset.range K, tailTerm (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ tailTerm_pow_three i
    rw [hcongr, Finset.sum_range_succ' tailTerm K]
    have h0 : tailTerm 0 = -laurentT (ZMod 3) ^ 4 + laurentT (ZMod 3) ^ 6 := by
      simp [tailTerm]
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, h0]
    ring
  rw [HahnSeries.coeff_sub, hpow, hsub, ← HahnSeries.coeff_sub, htel]

private lemma head_mul_sq_identity :
    witnessHead * laurentT (ZMod 3) ^ 2 =
      1 + laurentT (ZMod 3) - laurentT (ZMod 3) ^ 3 + laurentT (ZMod 3) ^ 4 := by
  let t : LaurentSeries (ZMod 3) := laurentT (ZMod 3)
  have ht_inv : t ^ (-1 : ℤ) * t = 1 := by
    rw [zpow_neg_one, inv_mul_cancel₀ (laurentT_ne_zero (ZMod 3))]
  have ht_inv2 : t ^ (-2 : ℤ) * t ^ 2 = 1 := by
    rw [← zpow_natCast t 2, ← zpow_add₀ (laurentT_ne_zero (ZMod 3))]
    simp
  change (t ^ (-2 : ℤ) + t ^ (-1 : ℤ) - t + t ^ 2) * t ^ 2 = 1 + t - t ^ 3 + t ^ 4
  calc (t ^ (-2 : ℤ) + t ^ (-1 : ℤ) - t + t ^ 2) * t ^ 2
      = t ^ (-2 : ℤ) * t ^ 2 + (t ^ (-1 : ℤ) * t) * t - t ^ 3 + t ^ 4 := by ring
    _ = 1 + t - t ^ 3 + t ^ 4 := by rw [ht_inv2, ht_inv, one_mul]

private lemma poly_counterexample_identity :
    (counterAlphaInv ^ 2 - counterAlphaInv) * laurentT (ZMod 3) ^ 6 =
      (witnessHead ^ 3 - witnessHead + (laurentT (ZMod 3) ^ 4 - laurentT (ZMod 3) ^ 6)) *
        laurentT (ZMod 3) ^ 6 := by
  let t : LaurentSeries (ZMod 3) := laurentT (ZMod 3)
  have ht_inv3 : t ^ (-3 : ℤ) * t ^ 3 = 1 := by
    rw [← zpow_natCast t 3, ← zpow_add₀ (laurentT_ne_zero (ZMod 3))]
    simp
  have hinv_mul : counterAlphaInv * t ^ 3 = 1 + t ^ 3 + t ^ 4 + t ^ 5 := by
    change (t ^ (-3 : ℤ) + 1 + t + t ^ 2) * t ^ 3 = 1 + t ^ 3 + t ^ 4 + t ^ 5
    calc (t ^ (-3 : ℤ) + 1 + t + t ^ 2) * t ^ 3
        = t ^ (-3 : ℤ) * t ^ 3 + t ^ 3 + t ^ 4 + t ^ 5 := by ring
      _ = 1 + t ^ 3 + t ^ 4 + t ^ 5 := by rw [ht_inv3]
  have hhead_mul := head_mul_sq_identity
  have hlhs : (counterAlphaInv ^ 2 - counterAlphaInv) * t ^ 6 =
      (1 + t ^ 3 + t ^ 4 + t ^ 5) ^ 2 - (1 + t ^ 3 + t ^ 4 + t ^ 5) * t ^ 3 := by
    calc (counterAlphaInv ^ 2 - counterAlphaInv) * t ^ 6
        = (counterAlphaInv * t ^ 3) ^ 2 - (counterAlphaInv * t ^ 3) * t ^ 3 := by ring
      _ = (1 + t ^ 3 + t ^ 4 + t ^ 5) ^ 2 - (1 + t ^ 3 + t ^ 4 + t ^ 5) * t ^ 3 := by
          rw [hinv_mul]
  have hrhs : (witnessHead ^ 3 - witnessHead + (t ^ 4 - t ^ 6)) * t ^ 6 =
      1 + t ^ 3 - t ^ 9 + t ^ 12 - (1 + t - t ^ 3 + t ^ 4) * t ^ 4 + t ^ 10 - t ^ 12 := by
    have hpow : (1 + t - t ^ 3 + t ^ 4) ^ 3 = 1 + t ^ 3 - t ^ 9 + t ^ 12 := by
      rw [add_pow_char, sub_pow_char, add_pow_char, one_pow, ← pow_mul, ← pow_mul]
    calc (witnessHead ^ 3 - witnessHead + (t ^ 4 - t ^ 6)) * t ^ 6
        = (witnessHead * t ^ 2) ^ 3 - (witnessHead * t ^ 2) * t ^ 4 + t ^ 10 - t ^ 12 := by ring
      _ = (1 + t - t ^ 3 + t ^ 4) ^ 3 - (1 + t - t ^ 3 + t ^ 4) * t ^ 4 + t ^ 10 - t ^ 12 := by
          rw [hhead_mul]
      _ = 1 + t ^ 3 - t ^ 9 + t ^ 12 - (1 + t - t ^ 3 + t ^ 4) * t ^ 4 + t ^ 10 - t ^ 12 := by
          rw [hpow]
  have h3 : (3 : LaurentSeries (ZMod 3)) = 0 := CharP.cast_eq_zero (LaurentSeries (ZMod 3)) 3
  rw [hlhs, hrhs]
  apply sub_eq_zero.mp
  calc (1 + t ^ 3 + t ^ 4 + t ^ 5) ^ 2 - (1 + t ^ 3 + t ^ 4 + t ^ 5) * t ^ 3 -
        (1 + t ^ 3 - t ^ 9 + t ^ 12 - (1 + t - t ^ 3 + t ^ 4) * t ^ 4 + t ^ 10 - t ^ 12)
      = 3 * (t ^ 4 + t ^ 5 + t ^ 8 + t ^ 9) := by ring
    _ = 0 := by rw [h3, zero_mul]

private lemma counterAlpha_lhs_eq :
    counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ) =
      counterAlphaInv ^ 2 - counterAlphaInv := by
  have h1 : counterAlpha ^ (-1 : ℤ) = counterAlphaInv := by
    rw [counterAlpha_def, zpow_neg_one, inv_inv]
  have h2 : counterAlpha ^ (-2 : ℤ) = counterAlphaInv ^ 2 := by
    rw [counterAlpha_def, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow,
      inv_inv]
  rw [h1, h2]

private lemma counterAlpha_lhs_eq_head_add :
    counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ) =
      witnessHead ^ 3 - witnessHead + (laurentT (ZMod 3) ^ 4 - laurentT (ZMod 3) ^ 6) := by
  rw [counterAlpha_lhs_eq]
  exact mul_right_cancel₀ (pow_ne_zero 6 (laurentT_ne_zero (ZMod 3))) poly_counterexample_identity

/-- **Repaired Example 4 Artin–Schreier witness**: removing the alternating `(-1) ^ i` factor
from the tail yields a true solution to `α ^ (-2) - α ^ (-1) = a ^ 3 - a` in
`LaurentSeries (ZMod 3)`. -/
theorem repairedWitness_artinSchreier :
    counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ) =
      repairedWitness ^ 3 - repairedWitness := by
  have hdecomp : repairedWitness = witnessHead + repairedWitnessTail := rfl
  rw [hdecomp, ← artinSchreierMap_apply (p := 3), map_add, artinSchreierMap_apply,
    artinSchreierMap_apply, repairedWitnessTail_artinSchreier, counterAlpha_lhs_eq_head_add]

private lemma coeff_lhs_twelve :
    (counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ)).coeff 12 = 0 := by
  have hmul : ((counterAlphaInv ^ 2 - counterAlphaInv) * laurentT (ZMod 3) ^ 6).coeff 18 =
      (counterAlphaInv ^ 2 - counterAlphaInv).coeff 12 := by
    rw [laurentT_pow, HahnSeries.coeff_mul_single]
    simp
  rw [counterAlpha_lhs_eq, ← hmul, poly_counterexample_identity]
  let t : LaurentSeries (ZMod 3) := laurentT (ZMod 3)
  have hpow : (1 + t - t ^ 3 + t ^ 4) ^ 3 = 1 + t ^ 3 - t ^ 9 + t ^ 12 := by
    rw [add_pow_char, sub_pow_char, add_pow_char, one_pow, ← pow_mul, ← pow_mul]
  have hexp : (witnessHead ^ 3 - witnessHead + (t ^ 4 - t ^ 6)) * t ^ 6 =
      1 + t ^ 3 - t ^ 4 - t ^ 5 + t ^ 7 - t ^ 8 - t ^ 9 + t ^ 10 := by
    calc (witnessHead ^ 3 - witnessHead + (t ^ 4 - t ^ 6)) * t ^ 6
        = (witnessHead * t ^ 2) ^ 3 - (witnessHead * t ^ 2) * t ^ 4 + t ^ 10 - t ^ 12 := by ring
      _ = (1 + t - t ^ 3 + t ^ 4) ^ 3 - (1 + t - t ^ 3 + t ^ 4) * t ^ 4 + t ^ 10 - t ^ 12 := by
          rw [head_mul_sq_identity]
      _ = 1 + t ^ 3 - t ^ 9 + t ^ 12 - (1 + t - t ^ 3 + t ^ 4) * t ^ 4 + t ^ 10 - t ^ 12 := by
          rw [hpow]
      _ = 1 + t ^ 3 - t ^ 4 - t ^ 5 + t ^ 7 - t ^ 8 - t ^ 9 + t ^ 10 := by ring
  change ((witnessHead ^ 3 - witnessHead + (t ^ 4 - t ^ 6)) * t ^ 6).coeff 18 = 0
  rw [hexp]
  simp [t, laurentT_pow]

private lemma coeff_head_twelve :
    (witnessHead ^ 3 - witnessHead).coeff 12 = 0 := by
  have h : witnessHead ^ 3 - witnessHead =
      (counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ)) -
        (laurentT (ZMod 3) ^ 4 - laurentT (ZMod 3) ^ 6) := by
    rw [counterAlpha_lhs_eq_head_add]; ring
  rw [h, HahnSeries.coeff_sub, coeff_lhs_twelve, HahnSeries.coeff_sub]
  simp [laurentT_pow]

/-- **Printed-witness refutation**: the printed witness with alternating sign `(-1) ^ i`
does not solve `α ^ (-2) - α ^ (-1) = a ^ 3 - a`, as witnessed by the `t ^ 12` coefficient (`0`
on the left-hand side versus `1` on the right-hand side). -/
theorem printedWitness_ne_artinSchreier :
    counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ) ≠
      printedWitness ^ 3 - printedWitness := by
  intro heq
  have hc4 : printedWitnessTail.coeff 4 = -1 := by
    rw [coeff_printedWitnessTail_eq_sum (K := 5) (by decide)]
    simp [Finset.sum_range_succ, coeff_tailTerm]
  have hc12 : printedWitnessTail.coeff 12 = 1 := by
    rw [coeff_printedWitnessTail_eq_sum (K := 13) (by decide)]
    simp [Finset.sum_range_succ, coeff_tailTerm]
  have hpow12 : (printedWitnessTail ^ 3).coeff 12 = -1 := by
    have h := coeff_pow_char (p := 3) printedWitnessTail 4
    norm_num at h
    rw [h, hc4]
    decide
  have hdecomp : printedWitness = witnessHead + printedWitnessTail := rfl
  have hrhs12 : (printedWitness ^ 3 - printedWitness).coeff 12 = 1 := by
    have hsplit : printedWitness ^ 3 - printedWitness =
        (witnessHead ^ 3 - witnessHead) + (printedWitnessTail ^ 3 - printedWitnessTail) := by
      rw [hdecomp, ← artinSchreierMap_apply (p := 3), map_add, artinSchreierMap_apply,
        artinSchreierMap_apply]
    rw [hsplit, HahnSeries.coeff_add, coeff_head_twelve, zero_add, HahnSeries.coeff_sub,
      hpow12, hc12]
    decide
  have h12 := congrArg (fun x : LaurentSeries (ZMod 3) ↦ x.coeff 12) heq
  rw [coeff_lhs_twelve, hrhs12] at h12
  exact absurd h12 (by decide)

/-! ### 3. Failure of `N = 1` Coding in Example 4 and Sufficiency of `N = 2` -/

/-- `1` does not `3`-divide `2`. -/
theorem not_pDvd_three_one_two : ¬ Nat.PDvd 3 1 2 := by
  rw [Nat.pDvd_iff]
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk
  · have h3 : 3 ≤ 3 ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_pos k)
    omega

/-- **Example 4** (`expl:counter`): the `N = 1` Artin–Schreier coding equivalence fails for
`counterAlpha` at `(n, m) = (1, 2)`. -/
theorem example4_coding_fails :
    ¬ (Nat.PDvd 3 1 2 ↔
      1 ≤ 2 ∧ ∃ a : LaurentSeries (ZMod 3),
        counterAlpha ^ (-2 : ℤ) - counterAlpha ^ (-1 : ℤ) = a ^ 3 - a) := by
  intro h
  exact not_pDvd_three_one_two (h.mpr ⟨by decide, repairedWitness, repairedWitness_artinSchreier⟩)

/-- **Parameter `N = 2` sufficiency for Example 4**: taking `N = 2` suffices to code `n ∣₃ m` via
`counterAlpha ^ (-(m * 2)) - counterAlpha ^ (-(n * 2)) = a ^ 3 - a` for all `m, n > 0`. -/
theorem example4_param_two_suffices :
    ∀ m n : ℕ, 0 < m → 0 < n → (Nat.PDvd 3 n m ↔
      n ≤ m ∧ ∃ a : LaurentSeries (ZMod 3),
        counterAlpha ^ (-(m * 2 : ℤ)) - counterAlpha ^ (-(n * 2 : ℤ)) = a ^ 3 - a) := by
  intro m n hm hn
  have hpos : 0 < counterAlpha.order := by rw [counterAlpha_order]; decide
  have hinv_val : pOmitVal 3 counterAlpha⁻¹ = (1 : WithTop ℤ) := by
    rw [counterAlpha_def, inv_inv]
    exact pOmitVal_counterAlphaInv
  have hgt : (1 : ℚ) / (counterAlpha.order : ℚ) + 1 < (2 : ℚ) := by
    rw [counterAlpha_order]
    norm_num
  exact pDvd_iff_exists_artinSchreier_of_dvd hpos dvd_counterAlpha_order
    counterAlpha_not_mem_range_frobenius hinv_val (by decide) hgt (by decide) hm hn

end Papers.arxiv_2408_13900

end

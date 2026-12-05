module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.BinomialEstimators
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paired Elementary Symmetric U-Statistics for Two-Channel Distance Estimation

This module develops the paired U-statistic `pairedSymmEst` (`pairedSymmCoeff`) for estimating
`(p - q)^r` from independent paired draws `(x, y) ~ (iid P N, iid Q N)` in Section 3.4 of Trinh
and Yu (`arXiv:2403.09033`):

- `pairedSymmCoeff r A B = [t^r] (1 + t)^A (1 - t)^B` and `pairedSymmEst N r A B = coeff / C(N, r)`;
- Exact Pascal unit-increment identities (`pairedSymmCoeff_succ_left`/`right`,
  `pairedSymmEst_succ_left`/`right`);
- Exact unbiasedness (`sum_paired_iid_mul_pairedSymmEst`):
  `E[pairedSymmEst N r (pairedPosCount x y a) (pairedNegCount x y a)] = (P a - Q a)^r`;
- Finite-DFT Cauchy magnitude bound (`abs_pairedSymmCoeff_le_exp`, `abs_pairedSymmEst_le_pow`).
-/

open scoped BigOperators Polynomial
open Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-- Coefficient `[t^r] (1 + t)^A (1 - t)^B = ∑_{j=0}^r (-1)^{r-j} C(A, j) C(B, r - j)`. -/
def pairedSymmCoeff (r A B : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    (-1 : ℝ) ^ (r - j) * (A.choose j : ℝ) * (B.choose (r - j) : ℝ)

/-- Unbiased paired U-statistic estimating `(p - q)^r` from `N` paired samples with `A` net `+1`
outcomes and `B` net `-1` outcomes: `pairedSymmCoeff r A B / C(N, r)`. -/
noncomputable def pairedSymmEst (N r A B : ℕ) : ℝ :=
  pairedSymmCoeff r A B / (N.choose r : ℝ)

private lemma coeff_one_add_X_pow : ∀ (A j : ℕ),
    ((1 + Polynomial.X : ℝ[X]) ^ A).coeff j = (A.choose j : ℝ)
  | 0, j => by cases j <;> simp [Polynomial.coeff_one]
  | A + 1, 0 => by
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
      add_zero, coeff_one_add_X_pow A 0]
    simp
  | A + 1, j + 1 => by
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X,
      coeff_one_add_X_pow A (j + 1), coeff_one_add_X_pow A j, Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma coeff_one_sub_X_pow : ∀ (B j : ℕ),
    ((1 - Polynomial.X : ℝ[X]) ^ B).coeff j = (-1 : ℝ) ^ j * (B.choose j : ℝ)
  | 0, j => by cases j <;> simp [Polynomial.coeff_one]
  | B + 1, 0 => by
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero,
      sub_zero, coeff_one_sub_X_pow B 0]
    simp
  | B + 1, j + 1 => by
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      coeff_one_sub_X_pow B (j + 1), coeff_one_sub_X_pow B j, Nat.choose_succ_succ, Nat.cast_add,
      pow_succ]
    ring

theorem coeff_one_add_X_pow_mul_one_sub_X_pow (r A B : ℕ) :
    (((1 + Polynomial.X : ℝ[X]) ^ A * (1 - Polynomial.X : ℝ[X]) ^ B)).coeff r =
      pairedSymmCoeff r A B := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((1 + Polynomial.X : ℝ[X]) ^ A).coeff i *
      ((1 - Polynomial.X : ℝ[X]) ^ B).coeff j)]
  unfold pairedSymmCoeff
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_one_add_X_pow, coeff_one_sub_X_pow]; ring

/-- Exact Pascal unit-increment identities for `pairedSymmCoeff`. -/
theorem pairedSymmCoeff_succ_left (r A B : ℕ) :
    pairedSymmCoeff (r + 1) (A + 1) B - pairedSymmCoeff (r + 1) A B = pairedSymmCoeff r A B := by
  rw [← coeff_one_add_X_pow_mul_one_sub_X_pow, ← coeff_one_add_X_pow_mul_one_sub_X_pow,
    ← coeff_one_add_X_pow_mul_one_sub_X_pow, ← Polynomial.coeff_sub]
  have hpoly : (1 + Polynomial.X : ℝ[X]) ^ (A + 1) * (1 - Polynomial.X) ^ B -
      (1 + Polynomial.X) ^ A * (1 - Polynomial.X) ^ B =
      Polynomial.X * ((1 + Polynomial.X) ^ A * (1 - Polynomial.X) ^ B) := by
    rw [pow_succ]; ring
  rw [hpoly, Polynomial.coeff_X_mul]

theorem pairedSymmCoeff_succ_right (r A B : ℕ) :
    pairedSymmCoeff (r + 1) A (B + 1) - pairedSymmCoeff (r + 1) A B = -pairedSymmCoeff r A B := by
  rw [← coeff_one_add_X_pow_mul_one_sub_X_pow, ← coeff_one_add_X_pow_mul_one_sub_X_pow,
    ← coeff_one_add_X_pow_mul_one_sub_X_pow, ← Polynomial.coeff_sub, ← Polynomial.coeff_neg]
  have hpoly : (1 + Polynomial.X : ℝ[X]) ^ A * (1 - Polynomial.X) ^ (B + 1) -
      (1 + Polynomial.X) ^ A * (1 - Polynomial.X) ^ B =
      Polynomial.X * (-((1 + Polynomial.X) ^ A * (1 - Polynomial.X) ^ B)) := by
    rw [pow_succ]; ring
  rw [hpoly, Polynomial.coeff_X_mul]

theorem pairedSymmCoeff_zero (A B : ℕ) : pairedSymmCoeff 0 A B = 1 := by
  simp [pairedSymmCoeff]

theorem pairedSymmEst_zero (N A B : ℕ) : pairedSymmEst N 0 A B = 1 := by
  simp [pairedSymmEst, pairedSymmCoeff_zero]

private lemma choose_succ_mul_eq (N r : ℕ) (hr : r + 1 ≤ N) :
    (N.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) = (N : ℝ) * ((N - 1).choose r : ℝ) := by
  have hN1 : N = (N - 1) + 1 := by omega
  have h := Nat.add_one_mul_choose_eq (N - 1) r
  have hnat : N.choose (r + 1) * (r + 1) = N * (N - 1).choose r := by
    conv_lhs => rw [hN1]
    conv_rhs => rw [hN1]
    exact h.symm
  exact_mod_cast hnat

theorem pairedSymmEst_succ_left {N r : ℕ} (hr : r + 1 ≤ N) (A B : ℕ) :
    pairedSymmEst N (r + 1) (A + 1) B - pairedSymmEst N (r + 1) A B =
      ((r + 1 : ℕ) : ℝ) / (N : ℝ) * pairedSymmEst (N - 1) r A B := by
  unfold pairedSymmEst
  rw [← sub_div, pairedSymmCoeff_succ_left]
  have hch := choose_succ_mul_eq N r hr
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc1 : (N.choose (r + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hc2 : ((N - 1).choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hN0, hr0, hc1, hc2]
  linear_combination -pairedSymmCoeff r A B * hch

theorem pairedSymmEst_succ_right {N r : ℕ} (hr : r + 1 ≤ N) (A B : ℕ) :
    pairedSymmEst N (r + 1) A (B + 1) - pairedSymmEst N (r + 1) A B =
      -(((r + 1 : ℕ) : ℝ) / (N : ℝ) * pairedSymmEst (N - 1) r A B) := by
  unfold pairedSymmEst
  rw [← sub_div, pairedSymmCoeff_succ_right, neg_div]
  have hch := choose_succ_mul_eq N r hr
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc1 : (N.choose (r + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  have hc2 : ((N - 1).choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hN0, hr0, hc1, hc2]
  linear_combination pairedSymmCoeff r A B * hch

/-- Net `+1` count `#{i | x i = a ∧ y i ≠ a}` of paired samples `(x, y)` at symbol `a`. -/
def pairedPosCount {α : Type*} [DecidableEq α] {N : ℕ} (x y : Fin N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin N => x i = a ∧ y i ≠ a).card

/-- Net `-1` count `#{i | x i ≠ a ∧ y i = a}` of paired samples `(x, y)` at symbol `a`. -/
def pairedNegCount {α : Type*} [DecidableEq α] {N : ℕ} (x y : Fin N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin N => x i ≠ a ∧ y i = a).card

theorem pairedPosCount_sub_pairedNegCount {α : Type*} [DecidableEq α] {N : ℕ}
    (x y : Fin N → α) (a : α) :
    (pairedPosCount x y a : ℝ) - (pairedNegCount x y a : ℝ) =
      (occurrenceCount x a : ℝ) - (occurrenceCount y a : ℝ) := by
  rw [occurrenceCount_eq_sum, occurrenceCount_eq_sum]
  simp only [pairedPosCount, pairedNegCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x i = a <;> by_cases hy : y i = a <;> simp [hx, hy]

theorem pairedPosCount_add_pairedNegCount_le {α : Type*} [DecidableEq α] {N : ℕ}
    (x y : Fin N → α) (a : α) :
    pairedPosCount x y a + pairedNegCount x y a ≤ occurrenceCount x a + occurrenceCount y a := by
  suffices h : ((pairedPosCount x y a + pairedNegCount x y a : ℕ) : ℝ) ≤
      ((occurrenceCount x a + occurrenceCount y a : ℕ) : ℝ) from Nat.cast_le.mp h
  rw [Nat.cast_add, Nat.cast_add, occurrenceCount_eq_sum, occurrenceCount_eq_sum]
  simp only [pairedPosCount, pairedNegCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x i = a <;> by_cases hy : y i = a <;> simp [hx, hy]

theorem pairedPosCount_swap {α : Type*} [DecidableEq α] {N : ℕ}
    (x y : Fin N → α) (a : α) :
    pairedPosCount x y a = pairedNegCount y x a := by
  dsimp only [pairedPosCount, pairedNegCount]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm

theorem paired_counts_update_left {α : Type*} [DecidableEq α] {N : ℕ}
    (x y : Fin N → α) (i : Fin N) (c a : α) :
    (pairedPosCount (Function.update x i c) y a = pairedPosCount x y a ∧
      pairedNegCount (Function.update x i c) y a = pairedNegCount x y a) ∨
    (pairedPosCount (Function.update x i c) y a = pairedPosCount x y a + 1 ∧
      pairedNegCount (Function.update x i c) y a = pairedNegCount x y a) ∨
    (pairedPosCount x y a = pairedPosCount (Function.update x i c) y a + 1 ∧
      pairedNegCount (Function.update x i c) y a = pairedNegCount x y a) ∨
    (pairedPosCount (Function.update x i c) y a = pairedPosCount x y a ∧
      pairedNegCount (Function.update x i c) y a = pairedNegCount x y a + 1) ∨
    (pairedPosCount (Function.update x i c) y a = pairedPosCount x y a ∧
      pairedNegCount x y a = pairedNegCount (Function.update x i c) y a + 1) := by
  have hsplit_card : ∀ (p q : Fin N → Prop) [DecidablePred p] [DecidablePred q],
      (∀ j ≠ i, p j ↔ q j) →
      (Finset.univ.filter p).card + (if q i then 1 else 0) =
        (Finset.univ.filter q).card + (if p i then 1 else 0) := by
    intro p q _ _ heq
    have h1 : (Finset.univ.filter p).card =
        ((Finset.univ.erase i).filter p).card + (if p i then 1 else 0) := by
      have hs : Finset.univ.filter p =
          (Finset.univ.erase i).filter p ∪ (if p i then {i} else ∅) := by
        ext j; by_cases hji : j = i
        · subst hji; by_cases hp : p j <;> simp [hp]
        · by_cases hp : p i <;> simp [hji, hp]
      rw [hs, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro j hj1 hj2
        have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj1).1).1
        split_ifs at hj2 with hp
        · exact hne (Finset.mem_singleton.mp hj2)
        · exact (Finset.notMem_empty j hj2).elim
    have h2 : (Finset.univ.filter q).card =
        ((Finset.univ.erase i).filter q).card + (if q i then 1 else 0) := by
      have hs : Finset.univ.filter q =
          (Finset.univ.erase i).filter q ∪ (if q i then {i} else ∅) := by
        ext j; by_cases hji : j = i
        · subst hji; by_cases hq : q j <;> simp [hq]
        · by_cases hq : q i <;> simp [hji, hq]
      rw [hs, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro j hj1 hj2
        have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj1).1).1
        split_ifs at hj2 with hq
        · exact hne (Finset.mem_singleton.mp hj2)
        · exact (Finset.notMem_empty j hj2).elim
    have hrest : (Finset.univ.erase i).filter p = (Finset.univ.erase i).filter q := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨hne, hp⟩ => ⟨hne, (heq j hne).mp hp⟩, fun ⟨hne, hq⟩ => ⟨hne, (heq j hne).mpr hq⟩⟩
    rw [h1, h2, hrest]; omega
  have hpos := hsplit_card (fun j => Function.update x i c j = a ∧ y j ≠ a)
    (fun j => x j = a ∧ y j ≠ a) (fun j hne => by simp [Function.update, hne])
  have hneg := hsplit_card (fun j => Function.update x i c j ≠ a ∧ y j = a)
    (fun j => x j ≠ a ∧ y j = a) (fun j hne => by simp [Function.update, hne])
  simp only [Function.update_self] at hpos hneg
  change pairedPosCount (Function.update x i c) y a + _ = pairedPosCount x y a + _ at hpos
  change pairedNegCount (Function.update x i c) y a + _ = pairedNegCount x y a + _ at hneg
  set p1 := pairedPosCount (Function.update x i c) y a
  set p0 := pairedPosCount x y a
  set n1 := pairedNegCount (Function.update x i c) y a
  set n0 := pairedNegCount x y a
  by_cases hy : y i = a <;> by_cases hx : x i = a <;> by_cases hc : c = a <;>
    simp [hy, hx, hc] at hpos hneg <;> omega

theorem paired_counts_update_right {α : Type*} [DecidableEq α] {N : ℕ}
    (x y : Fin N → α) (i : Fin N) (c a : α) :
    (pairedPosCount x (Function.update y i c) a = pairedPosCount x y a ∧
      pairedNegCount x (Function.update y i c) a = pairedNegCount x y a) ∨
    (pairedPosCount x (Function.update y i c) a = pairedPosCount x y a + 1 ∧
      pairedNegCount x (Function.update y i c) a = pairedNegCount x y a) ∨
    (pairedPosCount x y a = pairedPosCount x (Function.update y i c) a + 1 ∧
      pairedNegCount x (Function.update y i c) a = pairedNegCount x y a) ∨
    (pairedPosCount x (Function.update y i c) a = pairedPosCount x y a ∧
      pairedNegCount x (Function.update y i c) a = pairedNegCount x y a + 1) ∨
    (pairedPosCount x (Function.update y i c) a = pairedPosCount x y a ∧
      pairedNegCount x y a = pairedNegCount x (Function.update y i c) a + 1) := by
  have h1 : pairedPosCount x (Function.update y i c) a =
      pairedNegCount (Function.update y i c) x a := pairedPosCount_swap _ _ _
  have h2 : pairedPosCount x y a = pairedNegCount y x a := pairedPosCount_swap _ _ _
  have h3 : pairedNegCount x (Function.update y i c) a =
      pairedPosCount (Function.update y i c) x a := (pairedPosCount_swap _ _ _).symm
  have h4 : pairedNegCount x y a = pairedPosCount y x a := (pairedPosCount_swap _ _ _).symm
  simp only [h1, h2, h3, h4]
  rcases paired_counts_update_left y x i c a with h | h | h | h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩)))
  · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))

theorem paired_counts_update_eq_left {α : Type*} [DecidableEq α] {N : ℕ}
    (u v : Fin N → α) (i : Fin N) (c a : α) (h1 : a ≠ u i) (h2 : a ≠ c) :
    pairedPosCount (Function.update u i c) v a = pairedPosCount u v a ∧
    pairedNegCount (Function.update u i c) v a = pairedNegCount u v a := by
  constructor
  · dsimp only [pairedPosCount]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji; simp [Function.update, h1.symm, h2.symm]
    · simp [Function.update, hji]
  · dsimp only [pairedNegCount]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji; simp [Function.update, h1.symm, h2.symm]
    · simp [Function.update, hji]

theorem paired_counts_update_eq_right {α : Type*} [DecidableEq α] {N : ℕ}
    (u v : Fin N → α) (i : Fin N) (c a : α) (h1 : a ≠ v i) (h2 : a ≠ c) :
    pairedPosCount u (Function.update v i c) a = pairedPosCount u v a ∧
    pairedNegCount u (Function.update v i c) a = pairedNegCount u v a := by
  have h := paired_counts_update_eq_left v u i c a h1 h2
  refine ⟨by rw [pairedPosCount_swap, pairedPosCount_swap]; exact h.2,
    by rw [← pairedPosCount_swap, ← pairedPosCount_swap]; exact h.1⟩

private lemma coeff_prod_one_add_C_mul_X {ι : Type*} (s : Finset ι) (z : ι → ℝ) (r : ℕ) :
    (∏ i ∈ s, (1 + Polynomial.C (z i) * Polynomial.X)).coeff r =
      ∑ t ∈ s.powersetCard r, ∏ i ∈ t, z i := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r =>
      have hempty : Finset.powersetCard (r + 1) (∅ : Finset ι) = ∅ := by
        rw [Finset.powersetCard_eq_empty]; simp
      simp [Polynomial.coeff_one, hempty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul]
    cases r with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, ih 0,
        Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
    | succ r =>
      rw [Polynomial.coeff_X_mul, ih (r + 1), ih r, Finset.powersetCard_succ_insert ha,
        Finset.sum_union]
      · congr 1
        have hinj : Set.InjOn (insert a) (s.powersetCard r : Set (Finset ι)) := by
          intro t₁ ht₁ t₂ ht₂ h
          have h1 : a ∉ t₁ := fun ha' => ha ((Finset.mem_powersetCard.mp ht₁).1 ha')
          have h2 : a ∉ t₂ := fun ha' => ha ((Finset.mem_powersetCard.mp ht₂).1 ha')
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [h1, h2]
          · have hx := Finset.ext_iff.mp h x
            simp only [Finset.mem_insert, hxa, false_or] at hx
            exact hx
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
        rw [Finset.prod_insert hat]
      · rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rw [Finset.mem_image] at hu₂
        rcases hu₂ with ⟨t, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hu₁).1 (Finset.mem_insert_self a t))

private lemma pairedSymmCoeff_eq_sum_powersetCard {α : Type*} [DecidableEq α] {N r : ℕ}
    (x y : Fin N → α) (a : α) :
    pairedSymmCoeff r (pairedPosCount x y a) (pairedNegCount x y a) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
        ∏ i ∈ S, ((if x i = a then (1 : ℝ) else 0) - (if y i = a then 1 else 0)) := by
  let Z : Fin N → ℝ := fun i => (if x i = a then (1 : ℝ) else 0) - (if y i = a then 1 else 0)
  change _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ∏ i ∈ S, Z i
  rw [← coeff_one_add_X_pow_mul_one_sub_X_pow, ← coeff_prod_one_add_C_mul_X]
  congr 1
  let sPos := Finset.univ.filter fun i : Fin N => x i = a ∧ y i ≠ a
  let sNeg := Finset.univ.filter fun i : Fin N => x i ≠ a ∧ y i = a
  let sZero := Finset.univ.filter fun i : Fin N => ¬ (x i = a ∧ y i ≠ a) ∧ ¬ (x i ≠ a ∧ y i = a)
  have hunion : (Finset.univ : Finset (Fin N)) = sPos ∪ (sNeg ∪ sZero) := by
    ext i; simp only [sPos, sNeg, sZero, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]; tauto
  have hd1 : Disjoint sPos (sNeg ∪ sZero) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [sPos, sNeg, sZero, Finset.mem_union, Finset.mem_filter] at h1 h2
    tauto
  have hd2 : Disjoint sNeg sZero := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [sNeg, sZero, Finset.mem_filter] at h1 h2
    tauto
  conv_rhs => rw [hunion, Finset.prod_union hd1, Finset.prod_union hd2]
  have hp1 : ∏ i ∈ sPos, (1 + Polynomial.C (Z i) * Polynomial.X) =
      (1 + Polynomial.X) ^ pairedPosCount x y a := by
    calc ∏ i ∈ sPos, (1 + Polynomial.C (Z i) * Polynomial.X)
        = ∏ _i ∈ sPos, (1 + Polynomial.X) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp only [sPos, Finset.mem_filter] at hi
          simp [Z, hi.2]
      _ = (1 + Polynomial.X) ^ pairedPosCount x y a := by simp [pairedPosCount, sPos]
  have hp2 : ∏ i ∈ sNeg, (1 + Polynomial.C (Z i) * Polynomial.X) =
      (1 - Polynomial.X) ^ pairedNegCount x y a := by
    calc ∏ i ∈ sNeg, (1 + Polynomial.C (Z i) * Polynomial.X)
        = ∏ _i ∈ sNeg, (1 - Polynomial.X) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp only [sNeg, Finset.mem_filter] at hi
          simp [Z, hi.2, sub_eq_add_neg]
      _ = (1 - Polynomial.X) ^ pairedNegCount x y a := by simp [pairedNegCount, sNeg]
  have hp3 : ∏ i ∈ sZero, (1 + Polynomial.C (Z i) * Polynomial.X) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [sZero, Finset.mem_filter] at hi
    by_cases hx : x i = a <;> by_cases hy : y i = a <;> simp [Z, hx, hy] at hi ⊢
  rw [hp1, hp2, hp3, mul_one]

/-- Exact unbiasedness of `pairedSymmEst`: under independent `(x, y) ~ (iid P N, iid Q N)`,
`E[pairedSymmEst N r (pairedPosCount x y a) (pairedNegCount x y a)] = (P a - Q a)^r` for `r ≤ N`. -/
theorem sum_paired_iid_mul_pairedSymmEst {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : PMF α) (a : α) {N r : ℕ} (hr : r ≤ N) :
    ∑ x : Fin N → α, ∑ y : Fin N → α,
        (iid P N x).toReal * (iid Q N y).toReal *
          pairedSymmEst N r (pairedPosCount x y a) (pairedNegCount x y a) =
      ((P a).toReal - (Q a).toReal) ^ r := by
  let Z : (Fin N → α) → (Fin N → α) → Fin N → ℝ :=
    fun x y i => (if x i = a then (1 : ℝ) else 0) - (if y i = a then 1 else 0)
  have hprod_eq : ∀ x y : Fin N → α,
      pairedSymmCoeff r (pairedPosCount x y a) (pairedNegCount x y a) =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ∏ i ∈ S, Z x y i := fun x y =>
    pairedSymmCoeff_eq_sum_powersetCard x y a
  have hS_exp : ∀ S : Finset (Fin N),
      ∑ x : Fin N → α, ∑ y : Fin N → α,
          (iid P N x).toReal * (iid Q N y).toReal * (∏ i ∈ S, Z x y i) =
        ((P a).toReal - (Q a).toReal) ^ S.card := fun S => by
    let f : Fin N → (α × α) → ℝ := fun i p =>
      (P p.1).toReal * (Q p.2).toReal *
        (if i ∈ S then (if p.1 = a then (1 : ℝ) else 0) - (if p.2 = a then 1 else 0) else 1)
    let ePair : (Fin N → α × α) ≃ (Fin N → α) × (Fin N → α) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hprod_sum :
        ∑ x : Fin N → α, ∑ y : Fin N → α,
            (iid P N x).toReal * (iid Q N y).toReal * (∏ i ∈ S, Z x y i) =
        ∑ z : Fin N → α × α, ∏ i : Fin N, f i (z i) := by
      rw [← Fintype.sum_prod_type', ← ePair.sum_comp]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [ePair, Equiv.coe_fn_mk, iid_apply, ENNReal.toReal_prod,
        f, Z, Finset.prod_mul_distrib]
      have hite : ∏ i : Fin N, (if i ∈ S then (if (z i).1 = a then (1 : ℝ) else 0) -
            (if (z i).2 = a then 1 else 0) else 1) =
          ∏ i ∈ S, ((if (z i).1 = a then (1 : ℝ) else 0) - (if (z i).2 = a then 1 else 0)) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext i; simp
      rw [hite]
    rw [hprod_sum, ← Fintype.prod_sum]
    have hcoord : ∀ i : Fin N, ∑ p : α × α, f i p =
        if i ∈ S then (P a).toReal - (Q a).toReal else 1 := fun i => by
      simp only [f]
      split_ifs with hi
      · simp_rw [mul_sub, Fintype.sum_prod_type, Finset.sum_sub_distrib]
        have h1 : ∑ b : α, ∑ c : α, (P b).toReal * (Q c).toReal *
            (if b = a then (1 : ℝ) else 0) = (P a).toReal := by
          trans ∑ b : α, (P b).toReal * (if b = a then (1 : ℝ) else 0) * ∑ c : α, (Q c).toReal
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          · simp [sum_toReal]
        have h2 : ∑ b : α, ∑ c : α, (P b).toReal * (Q c).toReal *
            (if c = a then (1 : ℝ) else 0) = (Q a).toReal := by
          trans (∑ b : α, (P b).toReal) * ∑ c : α, (Q c).toReal * (if c = a then (1 : ℝ) else 0)
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          · simp [sum_toReal]
        rw [h1, h2]
      · simp_rw [mul_one, Fintype.sum_prod_type, ← Finset.mul_sum, sum_toReal, mul_one]
        exact sum_toReal P
    simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : (Finset.univ.filter fun i : Fin N => i ∈ S) = S := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt]
  have hch_ne : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
  unfold pairedSymmEst
  simp_rw [hprod_eq, ← mul_div_assoc, ← Finset.sum_div]
  have hswap :
      ∑ x : Fin N → α, ∑ y : Fin N → α,
          (iid P N x).toReal * (iid Q N y).toReal *
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ∏ i ∈ S, Z x y i =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
        ∑ x : Fin N → α, ∑ y : Fin N → α,
          (iid P N x).toReal * (iid Q N y).toReal * ∏ i ∈ S, Z x y i := by
    simp_rw [Finset.mul_sum]
    trans ∑ x : Fin N → α, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
        ∑ y : Fin N → α, (iid P N x).toReal * (iid Q N y).toReal * ∏ i ∈ S, Z x y i
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  have hsum_val :
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
        ∑ x : Fin N → α, ∑ y : Fin N → α,
          (iid P N x).toReal * (iid Q N y).toReal * ∏ i ∈ S, Z x y i =
      (N.choose r : ℝ) * ((P a).toReal - (Q a).toReal) ^ r := by
    trans ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ((P a).toReal - (Q a).toReal) ^ r
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [hS_exp S, (Finset.mem_powersetCard.mp hS).2]
    · simp [Finset.card_powersetCard]
  rw [hsum_val, mul_div_cancel_left₀ _ hch_ne]

private lemma descFactorial_add_eq (N a b : ℕ) :
    N.descFactorial (a + b) = N.descFactorial a * (N - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih,
      show N - (a + b) = N - a - b by omega]
    ring

private lemma descFactorial_mono_left {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    m.descFactorial k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma choose_sub_div_choose_le {N r t : ℕ} (hN : 1 ≤ N) (h2r : 2 * r ≤ N) (ht : t ≤ r) :
    ((N - r).choose (r - t) : ℝ) / (N.choose r : ℝ) ≤ (2 * (r : ℝ) / (N : ℝ)) ^ t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hch_pos : (0 : ℝ) < (N.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdesc_b_ge : ((N : ℝ) / 2) ^ t ≤ ((N - (r - t)).descFactorial t : ℝ) := by
    induction t with
    | zero => simp
    | succ t' ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      have h1 : (N : ℝ) / 2 ≤ ((N - (r - (t' + 1)) - t' : ℕ) : ℝ) := by
        have hnat : N ≤ 2 * (N - (r - (t' + 1)) - t') := by omega
        have hreal : (N : ℝ) ≤ 2 * ((N - (r - (t' + 1)) - t' : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hih : ((N : ℝ) / 2) ^ t' ≤ ((N - (r - (t' + 1))).descFactorial t' : ℝ) := by
        refine (ih (by omega)).trans ?_
        exact_mod_cast descFactorial_mono_left (by omega : N - (r - t') ≤ N - (r - (t' + 1))) t'
      calc ((N : ℝ) / 2) ^ t' * ((N : ℝ) / 2)
          ≤ ((N - (r - (t' + 1))).descFactorial t' : ℝ) * ((N - (r - (t' + 1)) - t' : ℕ) : ℝ) :=
            mul_le_mul hih h1 (by positivity) (Nat.cast_nonneg _)
        _ = ((N - (r - (t' + 1)) - t' : ℕ) : ℝ) * ((N - (r - (t' + 1))).descFactorial t' : ℝ) :=
            mul_comm _ _
  have hdesc_a_pos : (0 : ℝ) < (N.descFactorial (r - t) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hrfac : (r.factorial : ℝ) = (r.descFactorial t : ℝ) * ((r - t).factorial : ℝ) := by
    exact_mod_cast (descFactorial_mul_factorial_sub_eq r t ht).symm
  have hNdesc : (N.descFactorial r : ℝ) =
      (N.descFactorial (r - t) : ℝ) * ((N - (r - t)).descFactorial t : ℝ) := by
    have h := descFactorial_add_eq N (r - t) t
    rw [show r - t + t = r by omega] at h
    exact_mod_cast h
  have hch1 : ((N - r).choose (r - t) : ℝ) * ((r - t).factorial : ℝ) =
      ((N - r).descFactorial (r - t) : ℝ) := by
    exact_mod_cast choose_mul_factorial_eq_descFactorial_nat (N - r) (r - t)
  have hch2 : (N.choose r : ℝ) * (r.factorial : ℝ) = (N.descFactorial r : ℝ) := by
    exact_mod_cast choose_mul_factorial_eq_descFactorial_nat N r
  have hfac_pos : (0 : ℝ) < ((r - t).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hrfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hratio_eq : ((N - r).choose (r - t) : ℝ) / (N.choose r : ℝ) =
      ((r.descFactorial t : ℝ) * ((N - r).descFactorial (r - t) : ℝ)) /
        ((N.descFactorial (r - t) : ℝ) * ((N - (r - t)).descFactorial t : ℝ)) := by
    have hdesc_b_pos : (0 : ℝ) < ((N - (r - t)).descFactorial t : ℝ) :=
      lt_of_lt_of_le (by positivity) hdesc_b_ge
    rw [div_eq_div_iff hch_pos.ne' (mul_pos hdesc_a_pos hdesc_b_pos).ne', ← hNdesc, ← hch2]
    calc ((N - r).choose (r - t) : ℝ) * ((N.choose r : ℝ) * (r.factorial : ℝ))
        = (N.choose r : ℝ) * (((N - r).choose (r - t) : ℝ) * ((r - t).factorial : ℝ)) *
            (r.descFactorial t : ℝ) := by rw [hrfac]; ring
      _ = (r.descFactorial t : ℝ) * ((N - r).descFactorial (r - t) : ℝ) * (N.choose r : ℝ) := by
            rw [hch1]; ring
  rw [hratio_eq]
  have hle_num : ((N - r).descFactorial (r - t) : ℝ) ≤ (N.descFactorial (r - t) : ℝ) := by
    exact_mod_cast descFactorial_mono_left (Nat.sub_le N r) (r - t)
  have hle_r : (r.descFactorial t : ℝ) ≤ (r : ℝ) ^ t := descFactorial_le_pow r t
  calc ((r.descFactorial t : ℝ) * ((N - r).descFactorial (r - t) : ℝ)) /
          ((N.descFactorial (r - t) : ℝ) * ((N - (r - t)).descFactorial t : ℝ))
      ≤ ((r : ℝ) ^ t * (N.descFactorial (r - t) : ℝ)) /
          ((N.descFactorial (r - t) : ℝ) * ((N : ℝ) / 2) ^ t) :=
        div_le_div₀ (by positivity)
          (mul_le_mul hle_r hle_num (Nat.cast_nonneg _) (by positivity))
          (by positivity) (mul_le_mul_of_nonneg_left hdesc_b_ge hdesc_a_pos.le)
    _ = (2 * (r : ℝ) / (N : ℝ)) ^ t := by
        rw [div_pow, div_pow, mul_pow]
        field_simp [hdesc_a_pos.ne', hNpos.ne']

/-- **Scale-invariant second-moment bound for `pairedSymmEst`**:
For `N ≥ 1` and `2 * r ≤ N`, under independent `(x, y) ~ (iid P N, iid Q N)`,
`E[(pairedSymmEst N r A B)²] ≤ ((P a - Q a)² + 2 * r * (P a + Q a) / N) ^ r`. -/
theorem sum_paired_iid_mul_pairedSymmEst_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : PMF α) (a : α) {N r : ℕ} (hN : 1 ≤ N) (h2r : 2 * r ≤ N) :
    ∑ x : Fin N → α, ∑ y : Fin N → α,
        (iid P N x).toReal * (iid Q N y).toReal *
          (pairedSymmEst N r (pairedPosCount x y a) (pairedNegCount x y a)) ^ 2 ≤
      (((P a).toReal - (Q a).toReal) ^ 2 +
        2 * (r : ℝ) * ((P a).toReal + (Q a).toReal) / (N : ℝ)) ^ r := by
  classical
  let Z : (Fin N → α) → (Fin N → α) → Fin N → ℝ :=
    fun x y i => (if x i = a then (1 : ℝ) else 0) - (if y i = a then 1 else 0)
  let p : ℝ := (P a).toReal
  let q : ℝ := (Q a).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P a)
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one Q a)
  let v₂ : ℝ := p * (1 - q) + q * (1 - p)
  have hv₂_nn : 0 ≤ v₂ := by dsimp only [v₂]; nlinarith
  have hv₂_le : v₂ ≤ p + q := by dsimp only [v₂]; nlinarith
  have hST_exp : ∀ S T : Finset (Fin N), S.card = r → T.card = r →
      ∑ x : Fin N → α, ∑ y : Fin N → α,
          (iid P N x).toReal * (iid Q N y).toReal *
            ((∏ i ∈ S, Z x y i) * (∏ i ∈ T, Z x y i)) =
        v₂ ^ (S ∩ T).card * ((p - q) ^ 2) ^ (r - (S ∩ T).card) := by
    intro S T hS hT
    let f : Fin N → (α × α) → ℝ := fun i uv =>
      (P uv.1).toReal * (Q uv.2).toReal *
        (if i ∈ S ∩ T then ((if uv.1 = a then (1 : ℝ) else 0) - (if uv.2 = a then 1 else 0)) ^ 2
          else if i ∈ (S \ T) ∪ (T \ S) then
            (if uv.1 = a then (1 : ℝ) else 0) - (if uv.2 = a then 1 else 0)
          else 1)
    let ePair : (Fin N → α × α) ≃ (Fin N → α) × (Fin N → α) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun uv i => (uv.1 i, uv.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hprod_ST : ∀ x y : Fin N → α,
        (∏ i ∈ S, Z x y i) * (∏ i ∈ T, Z x y i) =
        ∏ i : Fin N,
          (if i ∈ S ∩ T then (Z x y i) ^ 2
            else if i ∈ (S \ T) ∪ (T \ S) then Z x y i else 1) := fun x y => by
      have hS_split : S = (S ∩ T) ∪ (S \ T) := by ext i; simp
      have hT_split : T = (S ∩ T) ∪ (T \ S) := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hd1 : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hd2 : Disjoint (S ∩ T) (T \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hd4 : Disjoint (S ∩ T) ((S \ T) ∪ (T \ S)) := Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩
      have h1 : (∏ i ∈ S, Z x y i) * (∏ i ∈ T, Z x y i) =
          (∏ i ∈ S ∩ T, (Z x y i) ^ 2) * (∏ i ∈ (S \ T) ∪ (T \ S), Z x y i) := by
        have hpS : ∏ i ∈ S, Z x y i = (∏ i ∈ S ∩ T, Z x y i) * (∏ i ∈ S \ T, Z x y i) := by
          conv_lhs => rw [hS_split]
          exact Finset.prod_union hd1
        have hpT : ∏ i ∈ T, Z x y i = (∏ i ∈ S ∩ T, Z x y i) * (∏ i ∈ T \ S, Z x y i) := by
          conv_lhs => rw [hT_split]
          exact Finset.prod_union hd2
        rw [hpS, hpT, Finset.prod_union hd3]
        have hsq : (∏ i ∈ S ∩ T, Z x y i) * (∏ i ∈ S ∩ T, Z x y i) =
          ∏ i ∈ S ∩ T, (Z x y i) ^ 2 := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => (sq _).symm
        calc ((∏ i ∈ S ∩ T, Z x y i) * (∏ i ∈ S \ T, Z x y i)) *
              ((∏ i ∈ S ∩ T, Z x y i) * (∏ i ∈ T \ S, Z x y i))
            = ((∏ i ∈ S ∩ T, Z x y i) * (∏ i ∈ S ∩ T, Z x y i)) *
                ((∏ i ∈ S \ T, Z x y i) * (∏ i ∈ T \ S, Z x y i)) := by ring
          _ = (∏ i ∈ S ∩ T, (Z x y i) ^ 2) *
                ((∏ i ∈ S \ T, Z x y i) * (∏ i ∈ T \ S, Z x y i)) := by rw [hsq]
      rw [h1]
      let U : Finset (Fin N) := (S ∩ T) ∪ ((S \ T) ∪ (T \ S))
      have huniv : (Finset.univ : Finset (Fin N)) = U ∪ (Finset.univ \ U) := by
        ext i; simp
      conv_rhs => rw [huniv, Finset.prod_union Finset.disjoint_sdiff,
        Finset.prod_union hd4]
      have ha : ∏ i ∈ S ∩ T, (if i ∈ S ∩ T then Z x y i ^ 2
            else if i ∈ S \ T ∪ T \ S then Z x y i else 1) = ∏ i ∈ S ∩ T, (Z x y i) ^ 2 :=
        Finset.prod_congr rfl fun i hi => by simp [hi]
      have hb : ∏ i ∈ S \ T ∪ T \ S, (if i ∈ S ∩ T then Z x y i ^ 2
            else if i ∈ S \ T ∪ T \ S then Z x y i else 1) = ∏ i ∈ S \ T ∪ T \ S, Z x y i :=
        Finset.prod_congr rfl fun i hi => by
          have hnot : i ∉ S ∩ T := fun h => Finset.disjoint_left.mp hd4 h hi
          simp [hnot, hi]
      have hc : ∏ i ∈ Finset.univ \ U, (if i ∈ S ∩ T then Z x y i ^ 2
            else if i ∈ S \ T ∪ T \ S then Z x y i else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hnotU : i ∉ U := (Finset.mem_sdiff.mp hi).2
          have hnot1 : i ∉ S ∩ T := fun h => hnotU (Finset.mem_union_left _ h)
          have hnot2 : i ∉ S \ T ∪ T \ S := fun h => hnotU (Finset.mem_union_right _ h)
          simp [hnot1, hnot2]
      rw [ha, hb, hc, mul_one]
    have hprod_sum :
        ∑ x : Fin N → α, ∑ y : Fin N → α,
            (iid P N x).toReal * (iid Q N y).toReal * ((∏ i ∈ S, Z x y i) * (∏ i ∈ T, Z x y i)) =
        ∑ z : Fin N → α × α, ∏ i : Fin N, f i (z i) := by
      rw [← Fintype.sum_prod_type', ← ePair.sum_comp]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [ePair, Equiv.coe_fn_mk, hprod_ST, iid_apply, ENNReal.toReal_prod,
        f, Z, Finset.prod_mul_distrib]
    rw [hprod_sum, ← Fintype.prod_sum]
    have hcoord : ∀ i : Fin N, ∑ uv : α × α, f i uv =
        if i ∈ S ∩ T then v₂ else if i ∈ (S \ T) ∪ (T \ S) then p - q else 1 := fun i => by
      simp only [f]
      have hsumP : ∑ b : α, (P b).toReal * (if b = a then (1 : ℝ) else 0) = p := by simp [p]
      have hsumQ : ∑ c : α, (Q c).toReal * (if c = a then (1 : ℝ) else 0) = q := by simp [q]
      split_ifs with h1 h2
      · have hsq_pt : ∀ b c : α,
            (P b).toReal * (Q c).toReal *
              ((if b = a then (1 : ℝ) else 0) - (if c = a then 1 else 0)) ^ 2 =
            ((P b).toReal * (if b = a then (1 : ℝ) else 0)) * (Q c).toReal +
            (P b).toReal * ((Q c).toReal * (if c = a then (1 : ℝ) else 0)) -
            2 * (((P b).toReal * (if b = a then (1 : ℝ) else 0)) *
              ((Q c).toReal * (if c = a then (1 : ℝ) else 0))) := fun b c => by
          by_cases hb : b = a <;> by_cases hc : c = a <;> simp [hb, hc]
          ring
        rw [Fintype.sum_prod_type]
        simp_rw [hsq_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sum_toReal P, sum_toReal Q, hsumP, hsumQ]
        dsimp only [v₂]; ring
      · have hlin_pt : ∀ b c : α,
            (P b).toReal * (Q c).toReal *
              ((if b = a then (1 : ℝ) else 0) - (if c = a then 1 else 0)) =
            ((P b).toReal * (if b = a then (1 : ℝ) else 0)) * (Q c).toReal -
            (P b).toReal * ((Q c).toReal * (if c = a then (1 : ℝ) else 0)) := fun b c => by ring
        rw [Fintype.sum_prod_type]
        simp_rw [hlin_pt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_toReal P, sum_toReal Q, hsumP, hsumQ]
        ring
      · rw [Fintype.sum_prod_type]
        simp_rw [mul_one, ← Finset.mul_sum, sum_toReal Q, mul_one]
        exact sum_toReal P
    simp_rw [hcoord]
    have hd1 : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint (S ∩ T) (T \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hd4 : Disjoint (S ∩ T) ((S \ T) ∪ (T \ S)) := Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩
    let U : Finset (Fin N) := (S ∩ T) ∪ ((S \ T) ∪ (T \ S))
    have huniv : (Finset.univ : Finset (Fin N)) = U ∪ (Finset.univ \ U) := by ext i; simp
    rw [huniv, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hd4]
    have ha : ∏ i ∈ S ∩ T, (if i ∈ S ∩ T then v₂ else if i ∈ S \ T ∪ T \ S then p - q else 1) =
        v₂ ^ (S ∩ T).card := by
      trans ∏ _i ∈ S ∩ T, v₂
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
      · simp
    have hb : ∏ i ∈ S \ T ∪ T \ S,
          (if i ∈ S ∩ T then v₂ else if i ∈ S \ T ∪ T \ S then p - q else 1) =
        (p - q) ^ ((S \ T ∪ T \ S).card) := by
      trans ∏ _i ∈ S \ T ∪ T \ S, (p - q)
      · exact Finset.prod_congr rfl fun i hi => by
          have hnot : i ∉ S ∩ T := fun h => Finset.disjoint_left.mp hd4 h hi
          simp [hnot, hi]
      · simp
    have hc : ∏ i ∈ Finset.univ \ U,
          (if i ∈ S ∩ T then v₂ else if i ∈ S \ T ∪ T \ S then p - q else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hnotU : i ∉ U := (Finset.mem_sdiff.mp hi).2
        have hnot1 : i ∉ S ∩ T := fun h => hnotU (Finset.mem_union_left _ h)
        have hnot2 : i ∉ S \ T ∪ T \ S := fun h => hnotU (Finset.mem_union_right _ h)
        simp [hnot1, hnot2]
    have hcard_symm : (S \ T ∪ T \ S).card = 2 * (r - (S ∩ T).card) := by
      rw [Finset.card_union_of_disjoint hd3]
      have h1 := Finset.card_sdiff_add_card_inter S T
      have h2 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at h2
      omega
    rw [ha, hb, hc, mul_one, hcard_symm, pow_mul]
  have hch_pos : (0 : ℝ) < (N.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let P_r : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard r
  have hexp_eq :
      ∑ x : Fin N → α, ∑ y : Fin N → α,
          (iid P N x).toReal * (iid Q N y).toReal *
            (pairedSymmEst N r (pairedPosCount x y a) (pairedNegCount x y a)) ^ 2 =
      (∑ S ∈ P_r, ∑ T ∈ P_r, v₂ ^ (S ∩ T).card * ((p - q) ^ 2) ^ (r - (S ∩ T).card)) /
        (N.choose r : ℝ) ^ 2 := by
    unfold pairedSymmEst
    have hsq_pt : ∀ x y : Fin N → α,
        (iid P N x).toReal * (iid Q N y).toReal *
          (pairedSymmCoeff r (pairedPosCount x y a) (pairedNegCount x y a) / (N.choose r : ℝ)) ^ 2 =
        (∑ S ∈ P_r, ∑ T ∈ P_r,
          (iid P N x).toReal * (iid Q N y).toReal *
            ((∏ i ∈ S, Z x y i) * (∏ i ∈ T, Z x y i))) / (N.choose r : ℝ) ^ 2 := fun x y => by
      rw [pairedSymmCoeff_eq_sum_powersetCard, div_pow, ← mul_div_assoc, sq, Finset.sum_mul_sum,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq_pt, ← Finset.sum_div]
    congr 1
    trans ∑ x : Fin N → α, ∑ S ∈ P_r, ∑ T ∈ P_r, ∑ y : Fin N → α,
        (iid P N x).toReal * (iid Q N y).toReal * ((∏ i ∈ S, Z x y i) * (∏ i ∈ T, Z x y i))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      exact hST_exp S T (Finset.mem_powersetCard.mp hS).2 (Finset.mem_powersetCard.mp hT).2
  rw [hexp_eq]
  have hinner : ∀ S ∈ P_r,
      ∑ T ∈ P_r, v₂ ^ (S ∩ T).card * ((p - q) ^ 2) ^ (r - (S ∩ T).card) =
      ∑ t ∈ Finset.range (r + 1),
        ((r.choose t : ℝ) * ((N - r).choose (r - t) : ℝ)) * (v₂ ^ t * ((p - q) ^ 2) ^ (r - t)) := by
    intro S hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := P_r) (t := Finset.range (r + 1))
      (g := fun T => (S ∩ T).card)
      (fun T _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_card Finset.inter_subset_left).trans_eq hScard)))
      (fun T => v₂ ^ (S ∩ T).card * ((p - q) ^ 2) ^ (r - (S ∩ T).card))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hconst : ∑ T ∈ P_r.filter (fun T => (S ∩ T).card = t),
          v₂ ^ (S ∩ T).card * ((p - q) ^ 2) ^ (r - (S ∩ T).card) =
        ((P_r.filter (fun T => (S ∩ T).card = t)).card : ℝ) *
          (v₂ ^ t * ((p - q) ^ 2) ^ (r - t)) := by
      trans ∑ _T ∈ P_r.filter (fun T => (S ∩ T).card = t), (v₂ ^ t * ((p - q) ^ 2) ^ (r - t))
      · refine Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
      · simp
    rw [hconst]
    congr 1
    have hcard_eq : (P_r.filter (fun T => (S ∩ T).card = t)).card =
        r.choose t * (N - r).choose (r - t) := by
      have hbij : (P_r.filter (fun T => (S ∩ T).card = t)).card =
          (S.powersetCard t ×ˢ (Finset.univ \ S).powersetCard (r - t)).card := by
        refine Finset.card_bij (fun T _ => (S ∩ T, T \ S))
          (fun T hT => ?_) (fun T₁ hT₁ T₂ hT₂ h => ?_) (fun IJ hIJ => ?_)
        · rw [Finset.mem_filter] at hT
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          refine ⟨⟨Finset.inter_subset_left, hT.2⟩, ⟨fun i hi => by
            rw [Finset.mem_sdiff] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩, ?_⟩⟩
          have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT.1).2
          have hsp := Finset.card_sdiff_add_card_inter T S
          rw [Finset.inter_comm] at hsp
          dsimp only; omega
        · have h1 : S ∩ T₁ = S ∩ T₂ := congrArg Prod.fst h
          have h2 : T₁ \ S = T₂ \ S := congrArg Prod.snd h
          ext i
          by_cases hi : i ∈ S
          · have : i ∈ S ∩ T₁ ↔ i ∈ S ∩ T₂ := by rw [h1]
            simp only [Finset.mem_inter, hi, true_and] at this; exact this
          · have : i ∈ T₁ \ S ↔ i ∈ T₂ \ S := by rw [h2]
            simp only [Finset.mem_sdiff, hi, not_false_eq_true, and_true] at this; exact this
        · rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hIJ
          have hdisj : Disjoint IJ.1 IJ.2 := Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_sdiff.mp (hIJ.2.1 h2)).2 (hIJ.1.1 h1)
          refine ⟨IJ.1 ∪ IJ.2, ?_, Prod.ext ?_ ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            have hinter : S ∩ (IJ.1 ∪ IJ.2) = IJ.1 := by
              ext i; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hiS, h1 | h2⟩
                · exact h1
                · exact ((Finset.mem_sdiff.mp (hIJ.2.1 h2)).2 hiS).elim
              · intro h1; exact ⟨hIJ.1.1 h1, Or.inl h1⟩
            refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hinter, hIJ.1.2]⟩
            rw [Finset.card_union_of_disjoint hdisj, hIJ.1.2, hIJ.2.2]; omega
          · ext i; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hiS, h1 | h2⟩
              · exact h1
              · exact ((Finset.mem_sdiff.mp (hIJ.2.1 h2)).2 hiS).elim
            · intro h1; exact ⟨hIJ.1.1 h1, Or.inl h1⟩
          · ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hiS⟩
              · exact (hiS (hIJ.1.1 h1)).elim
              · exact h2
            · intro h2; exact ⟨Or.inr h2, (Finset.mem_sdiff.mp (hIJ.2.1 h2)).2⟩
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hScard,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
    rw [hcard_eq, Nat.cast_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sq (N.choose r : ℝ), mul_div_mul_left _ _ hch_pos.ne',
    Finset.sum_div]
  calc ∑ t ∈ Finset.range (r + 1),
          ((r.choose t : ℝ) * ((N - r).choose (r - t) : ℝ)) * (v₂ ^ t * ((p - q) ^ 2) ^ (r - t)) /
            (N.choose r : ℝ)
      ≤ ∑ t ∈ Finset.range (r + 1),
          (2 * (r : ℝ) * (p + q) / (N : ℝ)) ^ t * ((p - q) ^ 2) ^ (r - t) * (r.choose t : ℝ) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hch_le := choose_sub_div_choose_le hN h2r (by omega : t ≤ r)
        have hv_pow : v₂ ^ t ≤ (p + q) ^ t := pow_le_pow_left₀ hv₂_nn hv₂_le t
        have hrew1 : ((r.choose t : ℝ) * ((N - r).choose (r - t) : ℝ)) *
              (v₂ ^ t * ((p - q) ^ 2) ^ (r - t)) / (N.choose r : ℝ) =
            (((N - r).choose (r - t) : ℝ) / (N.choose r : ℝ)) * v₂ ^ t *
              (((p - q) ^ 2) ^ (r - t) * (r.choose t : ℝ)) := by ring
        have hrew2 : (2 * (r : ℝ) * (p + q) / (N : ℝ)) ^ t * ((p - q) ^ 2) ^ (r - t) *
              (r.choose t : ℝ) =
            ((2 * (r : ℝ) / (N : ℝ)) ^ t * (p + q) ^ t) *
              (((p - q) ^ 2) ^ (r - t) * (r.choose t : ℝ)) := by
          rw [← mul_pow, show 2 * (r : ℝ) / (N : ℝ) * (p + q) = 2 * (r : ℝ) * (p + q) / (N : ℝ)
            by ring, mul_assoc]
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hch_le hv_pow (pow_nonneg hv₂_nn t) (by positivity)) (by positivity)
    _ = ((p - q) ^ 2 + 2 * (r : ℝ) * (p + q) / (N : ℝ)) ^ r := by
        rw [add_comm ((p - q) ^ 2), add_pow]

/-- Finite-DFT Cauchy bound on `pairedSymmCoeff`: for EVERY `ρ > 0` and all `r, A, B : ℕ`,
`|pairedSymmCoeff r A B| ≤ (ρ ^ r)⁻¹ * exp(|A - B| * ρ + (A + B) / 2 * ρ²)`. -/
theorem abs_pairedSymmCoeff_le_exp (r A B : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    |pairedSymmCoeff r A B| ≤
      (ρ ^ r)⁻¹ * Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) := by
  let P : ℝ[X] := (1 + Polynomial.X) ^ A * (1 - Polynomial.X) ^ B
  have hdeg : P.natDegree ≤ A + B := by
    refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ?_)
    · refine Polynomial.natDegree_pow_le.trans ?_
      have h1 : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left A h1).trans (by simp)
    · refine Polynomial.natDegree_pow_le.trans ?_
      have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left B h1).trans (by simp)
  by_cases hrM : A + B < r
  · have hz : pairedSymmCoeff r A B = 0 := by
      rw [← coeff_one_add_X_pow_mul_one_sub_X_pow]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hrM)
    rw [hz, abs_zero]; positivity
  push Not at hrM
  set M : ℕ := A + B + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))
  have hω_pow_M : ω ^ M = 1 := by
    simp only [ω, ← Complex.exp_nat_mul]
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    rw [show (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I by field_simp [hMc]]
    exact Complex.exp_two_pi_mul_I
  have horth : ∀ k ∈ Finset.range M,
      ∑ m ∈ Finset.range M, (ω ^ m) ^ k * (ω⁻¹ ^ m) ^ r = if k = r then (M : ℂ) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    have hterm : ∀ m : ℕ, (ω ^ m) ^ k * (ω⁻¹ ^ m) ^ r = (ω ^ ((k : ℤ) - r)) ^ m := fun m => by
      rw [← pow_mul, ← pow_mul, ← zpow_natCast ω (m * k), inv_pow, ← zpow_natCast ω (m * r),
        ← zpow_neg, ← zpow_add₀ hω_ne, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    split_ifs with hkr
    · subst hkr; simp
    · let ζ : ℂ := ω ^ ((k : ℤ) - r)
      have hζM : ζ ^ M = 1 := by
        calc ζ ^ M = (ω ^ ((k : ℤ) - r)) ^ (M : ℤ) := by rw [zpow_natCast]
          _ = ω ^ (((k : ℤ) - r) * (M : ℤ)) := (zpow_mul ω _ _).symm
          _ = ω ^ ((M : ℤ) * ((k : ℤ) - r)) := by rw [mul_comm]
          _ = (ω ^ (M : ℤ)) ^ ((k : ℤ) - r) := zpow_mul ω _ _
          _ = (ω ^ M) ^ ((k : ℤ) - r) := by rw [zpow_natCast]
          _ = 1 := by rw [hω_pow_M, one_zpow]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        have harg : ζ = Complex.exp ((((k : ℝ) - (r : ℝ)) * (2 * Real.pi / (M : ℝ)) : ℝ) *
            Complex.I) := by
          simp only [ζ, ω, ← Complex.exp_int_mul]
          congr 1; push_cast; ring
        rw [harg, Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have him := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re] at him
        have hdiv : ((k : ℝ) - (r : ℝ)) = (n : ℝ) * (M : ℝ) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi, hMreal.ne'] at him
          exact him.trans (mul_comm _ _)
        have hint : (k : ℤ) - (r : ℤ) = n * (M : ℤ) := by
          have hcast : (((k : ℤ) - (r : ℤ) : ℤ) : ℝ) = ((n * (M : ℤ) : ℤ) : ℝ) := by
            push_cast; exact hdiv
          exact Int.cast_injective hcast
        have hlt : |(k : ℤ) - (r : ℤ)| < (M : ℤ) := by rw [abs_lt]; constructor <;> omega
        rw [hint, abs_mul, abs_of_pos (by exact_mod_cast hMpos : (0 : ℤ) < M)] at hlt
        have hn0 : n = 0 := by
          by_contra hne
          have h1 : 1 ≤ |n| := Int.one_le_abs hne
          have hM1 : (0 : ℤ) < M := by exact_mod_cast hMpos
          nlinarith
        rw [hn0, zero_mul] at hint
        omega
      have hgeom := geom_sum_mul ζ M
      rw [hζM, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hdft : (pairedSymmCoeff r A B : ℂ) * (ρ : ℂ) ^ r =
      (M : ℂ)⁻¹ * ∑ m ∈ Finset.range M,
        (ω⁻¹ ^ m) ^ r *
          ((1 + (ρ : ℂ) * ω ^ m) ^ A * (1 - (ρ : ℂ) * ω ^ m) ^ B) := by
    have heval : ∀ m : ℕ, (1 + (ρ : ℂ) * ω ^ m) ^ A * (1 - (ρ : ℂ) * ω ^ m) ^ B =
        ∑ k ∈ Finset.range M, (P.coeff k : ℂ) * (ρ : ℂ) ^ k * (ω ^ m) ^ k := fun m => by
      have h1 : P.eval₂ (algebraMap ℝ ℂ) ((ρ : ℂ) * ω ^ m) =
          (1 + (ρ : ℂ) * ω ^ m) ^ A * (1 - (ρ : ℂ) * ω ^ m) ^ B := by
        simp [P, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
          Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
      rw [← h1, Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ) (Nat.lt_succ_of_le hdeg)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_pow, mul_assoc]
    have hsum_k :
        ∑ m ∈ Finset.range M,
            (ω⁻¹ ^ m) ^ r * ((1 + (ρ : ℂ) * ω ^ m) ^ A * (1 - (ρ : ℂ) * ω ^ m) ^ B) =
        (M : ℂ) * ((P.coeff r : ℂ) * (ρ : ℂ) ^ r) := by
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k ∈ Finset.range M,
          ∑ m ∈ Finset.range M, (ω⁻¹ ^ m) ^ r * ((P.coeff k : ℂ) * (ρ : ℂ) ^ k * (ω ^ m) ^ k) =
          (P.coeff k : ℂ) * (ρ : ℂ) ^ k * (if k = r then (M : ℂ) else 0) := fun k hk => by
        rw [← horth k hk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_eq_single r]
      · simp [mul_comm]
      · intro k _ hkr; simp [hkr]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum_k, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hMpos.ne'),
      ← coeff_one_add_X_pow_mul_one_sub_X_pow]
  have hnorm_m : ∀ m : ℕ,
      ‖(ω⁻¹ ^ m) ^ r * ((1 + (ρ : ℂ) * ω ^ m) ^ A * (1 - (ρ : ℂ) * ω ^ m) ^ B)‖ ≤
        Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) := fun m => by
    set θ : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
    have hωm : ω ^ m = Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [ω, θ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hnorm_ω : ‖ω‖ = 1 := by
      have : ω = Complex.exp (((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
        simp only [ω]; congr 1; push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h1_sq : ‖(1 : ℂ) + (ρ : ℂ) * ω ^ m‖ ^ 2 = 1 + 2 * ρ * Real.cos θ + ρ ^ 2 := by
      rw [hωm, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have h2_sq : ‖(1 : ℂ) - (ρ : ℂ) * ω ^ m‖ ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
      rw [hωm, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.sub_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, zero_sub]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have h1_le : ‖(1 : ℂ) + (ρ : ℂ) * ω ^ m‖ ^ 2 ≤ Real.exp (2 * ρ * Real.cos θ + ρ ^ 2) := by
      rw [h1_sq]; linarith [Real.add_one_le_exp (2 * ρ * Real.cos θ + ρ ^ 2)]
    have h2_le : ‖(1 : ℂ) - (ρ : ℂ) * ω ^ m‖ ^ 2 ≤ Real.exp (-2 * ρ * Real.cos θ + ρ ^ 2) := by
      rw [h2_sq]; linarith [Real.add_one_le_exp (-2 * ρ * Real.cos θ + ρ ^ 2)]
    have h1_norm : ‖(1 : ℂ) + (ρ : ℂ) * ω ^ m‖ ≤ Real.exp (ρ * Real.cos θ + ρ ^ 2 / 2) := by
      have hsq : (Real.exp (ρ * Real.cos θ + ρ ^ 2 / 2)) ^ 2 =
          Real.exp (2 * ρ * Real.cos θ + ρ ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [← hsq] at h1_le
      nlinarith [norm_nonneg ((1 : ℂ) + (ρ : ℂ) * ω ^ m), Real.exp_pos (ρ * Real.cos θ + ρ ^ 2 / 2)]
    have h2_norm : ‖(1 : ℂ) - (ρ : ℂ) * ω ^ m‖ ≤ Real.exp (-ρ * Real.cos θ + ρ ^ 2 / 2) := by
      have hsq : (Real.exp (-ρ * Real.cos θ + ρ ^ 2 / 2)) ^ 2 =
          Real.exp (-2 * ρ * Real.cos θ + ρ ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [← hsq] at h2_le
      nlinarith [norm_nonneg ((1 : ℂ) - (ρ : ℂ) * ω ^ m),
        Real.exp_pos (-ρ * Real.cos θ + ρ ^ 2 / 2)]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_inv, hnorm_ω,
      inv_one, one_pow, one_pow, one_mul]
    calc ‖(1 : ℂ) + (ρ : ℂ) * ω ^ m‖ ^ A * ‖(1 : ℂ) - (ρ : ℂ) * ω ^ m‖ ^ B
        ≤ (Real.exp (ρ * Real.cos θ + ρ ^ 2 / 2)) ^ A *
            (Real.exp (-ρ * Real.cos θ + ρ ^ 2 / 2)) ^ B :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1_norm A)
            (pow_le_pow_left₀ (norm_nonneg _) h2_norm B) (by positivity) (by positivity)
      _ = Real.exp (((A : ℝ) - (B : ℝ)) * Real.cos θ * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hcos : ((A : ℝ) - (B : ℝ)) * Real.cos θ ≤ |(A : ℝ) - (B : ℝ)| := by
            calc ((A : ℝ) - (B : ℝ)) * Real.cos θ
                ≤ |((A : ℝ) - (B : ℝ)) * Real.cos θ| := le_abs_self _
              _ = |(A : ℝ) - (B : ℝ)| * |Real.cos θ| := abs_mul _ _
              _ ≤ |(A : ℝ) - (B : ℝ)| * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
              _ = |(A : ℝ) - (B : ℝ)| := mul_one _
          nlinarith
  have hnorm_lhs : |pairedSymmCoeff r A B| * ρ ^ r =
      ‖(pairedSymmCoeff r A B : ℂ) * (ρ : ℂ) ^ r‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hρ]
  have hbound : |pairedSymmCoeff r A B| * ρ ^ r ≤
      Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) := by
    rw [hnorm_lhs, hdft, norm_mul, norm_inv, Complex.norm_natCast]
    calc (M : ℝ)⁻¹ * ‖∑ m ∈ Finset.range M, _‖
        ≤ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
            ‖(ω⁻¹ ^ m) ^ r * ((1 + (ρ : ℂ) * ω ^ m) ^ A * (1 - (ρ : ℂ) * ω ^ m) ^ B)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (M : ℝ)⁻¹ * ∑ _m ∈ Finset.range M,
            Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hnorm_m m) (by positivity)
      _ = Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hMreal.ne', one_mul]
  calc |pairedSymmCoeff r A B|
      = (ρ ^ r)⁻¹ * (|pairedSymmCoeff r A B| * ρ ^ r) := by field_simp [(pow_pos hρ r).ne']
    _ ≤ (ρ ^ r)⁻¹ * Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)

/-- Specialized bound on `pairedSymmEst`: when `2 * r ≤ N`, `W > 0`, `|A - B| ≤ N * W`, and
`(A + B) * r ≤ N^2 * W^2`, we have `|pairedSymmEst N r A B| ≤ (12 * W)^r`. -/
theorem abs_pairedSymmEst_le_pow {N r A B : ℕ} {W : ℝ} (hN : 1 ≤ N) (hr : 2 * r ≤ N)
    (hW : 0 < W) (hdiff : |(A : ℝ) - (B : ℝ)| ≤ (N : ℝ) * W)
    (hsum : ((A : ℝ) + (B : ℝ)) * (r : ℝ) ≤ (N : ℝ) ^ 2 * W ^ 2) :
    |pairedSymmEst N r A B| ≤ (12 * W) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [pairedSymmEst_zero]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrpos_r : (0 : ℝ) < r := Nat.cast_pos.mpr hrpos
  set ρ : ℝ := (r : ℝ) / ((N : ℝ) * W)
  have hρ : 0 < ρ := by positivity
  have h1 : |(A : ℝ) - (B : ℝ)| * ρ ≤ (r : ℝ) := by
    calc |(A : ℝ) - (B : ℝ)| * ρ ≤ ((N : ℝ) * W) * ((r : ℝ) / ((N : ℝ) * W)) :=
          mul_le_mul_of_nonneg_right hdiff hρ.le
      _ = (r : ℝ) := by field_simp [hNpos.ne', hW.ne']
  have h2 : ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2 ≤ (r : ℝ) / 2 := by
    have hmul : ((A : ℝ) + (B : ℝ)) * (r : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * W ^ 2 * (r : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsum hrpos_r.le
      linarith [show ((A : ℝ) + (B : ℝ)) * (r : ℝ) * (r : ℝ) = ((A : ℝ) + (B : ℝ)) * (r : ℝ) ^ 2 by
        ring]
    calc ((A : ℝ) + (B : ℝ)) / 2 * ((r : ℝ) / ((N : ℝ) * W)) ^ 2
        = ((A : ℝ) + (B : ℝ)) * (r : ℝ) ^ 2 / (2 * ((N : ℝ) ^ 2 * W ^ 2)) := by ring
      _ ≤ ((N : ℝ) ^ 2 * W ^ 2 * (r : ℝ)) / (2 * ((N : ℝ) ^ 2 * W ^ 2)) :=
          div_le_div_of_nonneg_right hmul (by positivity)
      _ = (r : ℝ) / 2 := by field_simp [hNpos.ne', hW.ne']
  have hc := abs_pairedSymmCoeff_le_exp r A B hρ
  have hexp : Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2) ≤
      6 ^ r := by
    have h6 : Real.exp (3 / 2 : ℝ) ≤ 6 := by
      have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have h27 : (Real.exp 1) ^ 3 ≤ 27 := by
        calc (Real.exp 1) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he3 3
          _ = 27 := by norm_num
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    calc Real.exp (|(A : ℝ) - (B : ℝ)| * ρ + ((A : ℝ) + (B : ℝ)) / 2 * ρ ^ 2)
        ≤ Real.exp ((r : ℝ) * (3 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (3 / 2 : ℝ)) ^ r := by rw [Real.exp_nat_mul]
      _ ≤ 6 ^ r := pow_le_pow_left₀ (Real.exp_pos _).le h6 r
  have hch_ge : ((N : ℝ) / (2 * (r : ℝ))) ^ r ≤ (N.choose r : ℝ) := by
    have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by
      have : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
      exact_mod_cast this
    have hden_eq : (N.choose r : ℝ) * (r.factorial : ℝ) = (N.descFactorial r : ℝ) := by
      exact_mod_cast choose_mul_factorial_eq_descFactorial_nat N r
    have hdesc : ((N : ℝ) / 2) ^ r ≤ (N.descFactorial r : ℝ) := descFactorial_ge_half_pow hr
    rw [div_pow, div_le_iff₀ (pow_pos (by positivity : (0 : ℝ) < 2 * (r : ℝ)) r)]
    calc (N : ℝ) ^ r = ((N : ℝ) / 2) ^ r * 2 ^ r := by rw [div_pow]; field_simp
      _ ≤ (N.descFactorial r : ℝ) * 2 ^ r := mul_le_mul_of_nonneg_right hdesc (by positivity)
      _ = (N.choose r : ℝ) * ((r.factorial : ℝ) * 2 ^ r) := by rw [← hden_eq]; ring
      _ ≤ (N.choose r : ℝ) * ((r : ℝ) ^ r * 2 ^ r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfac_le (by positivity)) (Nat.cast_nonneg _)
      _ = (N.choose r : ℝ) * (2 * (r : ℝ)) ^ r := by rw [mul_pow]; ring
  have hch_pos : (0 : ℝ) < (N.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold pairedSymmEst
  rw [abs_div, abs_of_pos hch_pos]
  calc |pairedSymmCoeff r A B| / (N.choose r : ℝ)
      ≤ ((ρ ^ r)⁻¹ * 6 ^ r) / ((N : ℝ) / (2 * (r : ℝ))) ^ r :=
        div_le_div₀ (by positivity)
          (hc.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
          (by positivity) hch_ge
    _ = (12 * W) ^ r := by
        simp only [ρ, div_pow, inv_div]
        have : (12 * W) ^ r = 6 ^ r * 2 ^ r * W ^ r := by rw [← mul_pow, ← mul_pow]; ring_nf
        rw [this]
        field_simp [hNpos.ne', hrpos_r.ne', hW.ne']; ring

end

end Papers.arxiv_2403_09033

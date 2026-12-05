module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoshana Abramovich, "On Jensen Functional,
   Convexity and Uniform Convexity", arXiv:2405.15681, https://arxiv.org/abs/2405.15681v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15681.RearrangementBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convexity Refinements of the Jensen Functional

This file formalizes Section 2 (, , , eqs. `(2.1)`–`(2.5)`)
of Shoshana Abramovich, *On Jensen Functional, Convexity and Uniform Convexity*
(`arXiv:2405.15681v1`):
- `jensenFunctional_le_endpointAugMaxRatio_mul`, `endpointAugMaxRatio_eq_two`,
  `jensenFunctional_lt_two_mul_midpoint_gap`, and `theorem4_strict_counterexample`
  (Theorem 4, , eqs. `(2.1)`–`(2.2)`);
- `two_point_jensen_midpoint_bounds` (Theorem 5, , eq. `(2.3)`);
- `jensenFunctional_uniform_weight_bounds` and `jensenFunctional_uniform_weight_chain`
  (Theorem 6, , eqs. `(2.4)`–`(2.5)`).
-/

/-
Source paper attribution (adapted work):
- Title: On Jensen Functional, Convexity and Uniform Convexity
- Author: Shoshana Abramovich
- Source: https://arxiv.org/abs/2405.15681v1 (arXiv:2405.15681v1, 2024-05-22)
- Copyright: Copyright (c) 2024 Shoshana Abramovich
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Warranty disclaimer: Provided "as-is" without warranties of any kind (CC BY 4.0 Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
  no endorsement by the original author is implied.
-/

public section

open Finset Set

namespace Papers.arxiv_2405_15681

/-! ### Theorem 4: Endpoint-Augmented Midpoint Upper Bound (, eqs. `(2.1)`–`(2.2)`) -/

section Theorem4

/-- Augmented point tuple `(a, x_0, ..., x_{n-1}, b) : Fin (n + 2) → ℝ` used in Theorem 4. -/
def endpointAugPoints {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons a (Fin.snoc x b)

/-- Augmented weight tuple `(0, p_0, ..., p_{n-1}, 0) : Fin (n + 2) → ℝ` used in Theorem 4. -/
def endpointAugWeightsP {n : ℕ} (p : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc p 0)

/-- Augmented endpoint-midpoint weight tuple `(1/2, 0, ..., 0, 1/2) : Fin (n + 2) → ℝ`
used in Theorem 4. -/
noncomputable def endpointAugWeightsQ (n : ℕ) : Fin (n + 2) → ℝ :=
  Fin.cons (1 / 2) (Fin.snoc (fun _ : Fin n ↦ 0) (1 / 2))

/-- Maximum prefix/suffix ratio `M*` of `(0, p_0, ..., p_{n-1}, 0)` over `(1/2, 0, ..., 0, 1/2)`
in Theorem 4. -/
noncomputable def endpointAugMaxRatio {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  max
    (univ.sup' univ_nonempty fun i ↦
      prefixWeightRatio (endpointAugWeightsP p) (endpointAugWeightsQ n) i)
    (univ.sup' univ_nonempty fun i ↦
      suffixWeightRatio (endpointAugWeightsP p) (endpointAugWeightsQ n) i)

private lemma sum_endpointAugWeightsP {n : ℕ} (p : Fin n → ℝ) :
    ∑ k, endpointAugWeightsP p k = ∑ i, p i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [endpointAugWeightsP]

private lemma sum_endpointAugWeightsQ (n : ℕ) :
    ∑ k, endpointAugWeightsQ n k = 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [endpointAugWeightsQ, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.snoc_last, sum_const_zero]
  norm_num

private lemma jensenFunctional_endpointAugWeightsP {n : ℕ} (f : ℝ → ℝ) (a b : ℝ)
    (x p : Fin n → ℝ) :
    jensenFunctional f (endpointAugPoints a b x) (endpointAugWeightsP p) =
      jensenFunctional f x p := by
  rw [jensenFunctional_real_apply, jensenFunctional_real_apply,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [endpointAugPoints, endpointAugWeightsP]

private lemma jensenFunctional_endpointAugWeightsQ {n : ℕ} (f : ℝ → ℝ) (a b : ℝ)
    (x : Fin n → ℝ) :
    jensenFunctional f (endpointAugPoints a b x) (endpointAugWeightsQ n) =
      (f a + f b) / 2 - f ((a + b) / 2) := by
  rw [jensenFunctional_real_apply,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [endpointAugPoints, endpointAugWeightsQ, Fin.cons_zero, Fin.cons_succ,
    Fin.snoc_castSucc, Fin.snoc_last, zero_mul, sum_const_zero]
  congr 1
  · ring
  · congr 1
    ring

private lemma monotone_endpointAugPoints {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} (hab : a ≤ b)
    (hx_mem : ∀ i, x i ∈ Set.Icc a b) (hx_mono : Monotone x) :
    Monotone (endpointAugPoints a b x) := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
  · exact le_rfl
  · refine Fin.lastCases ?_ (fun j'' ↦ ?_) j'
    · simpa [endpointAugPoints] using hab
    · simpa [endpointAugPoints] using (hx_mem j'').1
  · exfalso
    exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
  · have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
    revert hij'
    refine Fin.lastCases ?_ (fun j'' ↦ ?_) j' <;> intro hij'
    · refine Fin.lastCases le_rfl (fun i'' ↦ ?_) i'
      simpa [endpointAugPoints] using (hx_mem i'').2
    · revert hij'
      refine Fin.lastCases ?_ (fun i'' ↦ ?_) i' <;> intro hij'
      · exfalso
        exact absurd hij' (not_le_of_gt (Fin.castSucc_lt_last j''))
      · simpa [endpointAugPoints] using hx_mono (Fin.castSucc_le_castSucc_iff.mp hij')

private lemma sum_Iic_succ_eq {m : ℕ} (w : Fin (m + 1) → ℝ) (k : Fin m) :
    ∑ j ∈ Finset.Iic k.succ, w j = w 0 + ∑ j ∈ Finset.Iic k, w j.succ := by
  have h0mem : (0 : Fin (m + 1)) ∈ Finset.Iic k.succ := Finset.mem_Iic.mpr (Fin.zero_le _)
  rw [← Finset.add_sum_erase _ _ h0mem]
  congr 1
  symm
  refine Finset.sum_bij (s := Finset.Iic k) (t := (Finset.Iic k.succ).erase 0)
    (f := fun j ↦ w j.succ) (g := w) (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase, Finset.mem_Iic]
    exact ⟨Fin.succ_ne_zero j, Fin.succ_le_succ_iff.mpr (Finset.mem_Iic.mp hj)⟩
  · intro j₁ _ j₂ _ h
    exact Fin.succ_injective _ h
  · intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hj0, hjle⟩
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
    exact ⟨j', Finset.mem_Iic.mpr (Fin.succ_le_succ_iff.mp (Finset.mem_Iic.mp hjle)), rfl⟩
  · intro _ _
    rfl

private lemma endpointAug_weights_hypotheses {n : ℕ} {p : Fin n → ℝ}
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, p j)
    (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, p j ≤ 1)
    (hp₁ : ∑ i, p i = 1) :
    (∀ k, 0 ≤ ∑ j ∈ Finset.Iic k, endpointAugWeightsP p j) ∧
      (∀ k, ∑ j ∈ Finset.Iic k, endpointAugWeightsP p j ≤ 1) ∧
      (∀ k : Fin (n + 1),
        0 < ∑ j ∈ Finset.Iic ⟨k.1, Nat.lt_of_lt_pred k.2⟩, endpointAugWeightsQ n j ∧
        ∑ j ∈ Finset.Iic ⟨k.1, Nat.lt_of_lt_pred k.2⟩, endpointAugWeightsQ n j < 1) := by
  have hp_iic : ∀ k : Fin (n + 2),
      ∑ j ∈ Finset.Iic k, endpointAugWeightsP p j =
        if hk0 : k.1 = 0 then 0
        else if hkn : k.1 ≤ n then ∑ j ∈ Finset.Iic ⟨k.1 - 1, by omega⟩, p j
        else 1 := by
    intro k
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · have hset : Finset.Iic (0 : Fin (n + 2)) = {0} := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_zero]
        omega
      simp [hset, endpointAugWeightsP]
    · rw [sum_Iic_succ_eq]
      simp only [endpointAugWeightsP, Fin.cons_zero, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      refine Fin.lastCases ?_ (fun k'' ↦ ?_) k'
      · have huniv : Finset.Iic (Fin.last n) = Finset.univ := by
          ext j
          simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, Fin.val_last]
          omega
        simp [huniv, hp₁]
      · simp only [Fin.val_castSucc]
        rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_le_of_lt k''.2))]
        refine Finset.sum_bij (s := Finset.Iic k''.castSucc)
          (t := Finset.Iic (⟨k''.1, k''.2⟩ : Fin n))
          (f := fun j ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.snoc (α := fun _ ↦ ℝ) p 0) j.succ) (g := p)
          (fun j hj ↦ ⟨j.1, Nat.lt_of_le_of_lt ((Finset.mem_Iic (a := k''.castSucc) (x := j)).mp hj)
            k''.2⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Iic, Fin.le_def] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro j hj
          simp only [Finset.mem_Iic, Fin.le_def] at hj
          refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc]
          exact hj
        · intro j hj
          simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc] at hj
          rw [Fin.cons_succ]
          unfold Fin.snoc
          simp [Nat.lt_of_le_of_lt hj k''.2]
          rfl
  have hq_iic : ∀ k : Fin (n + 1),
      ∑ j ∈ Finset.Iic ⟨k.1, Nat.lt_of_lt_pred k.2⟩, endpointAugWeightsQ n j = 1 / 2 := by
    intro k
    have hk_le : k.1 ≤ n := by have := k.2; omega
    have hsplit : (∑ j ∈ Finset.Iic ⟨k.1, Nat.lt_of_lt_pred k.2⟩, endpointAugWeightsQ n j) +
        (∑ j ∈ Finset.Ici ⟨k.1 + 1, by omega⟩, endpointAugWeightsQ n j) = 1 := by
      rw [← sum_union, ← sum_endpointAugWeightsQ n]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ici, Finset.mem_univ, iff_true,
          Fin.le_def]
        omega
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Iic, Finset.mem_Ici, Fin.le_def] at hj1 hj2
        omega
    have hpref_ge :
        1 / 2 ≤ ∑ j ∈ Finset.Iic ⟨k.1, Nat.lt_of_lt_pred k.2⟩, endpointAugWeightsQ n j := by
      have h0mem : (0 : Fin (n + 2)) ∈ Finset.Iic ⟨k.1, Nat.lt_of_lt_pred k.2⟩ :=
        Finset.mem_Iic.mpr (Fin.zero_le _)
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hnonneg : ∀ j ∈ (Finset.Iic ⟨k.1, Nat.lt_of_lt_pred k.2⟩).erase 0,
          0 ≤ endpointAugWeightsQ n j := by
        intro j _
        refine Fin.cases (by simp [endpointAugWeightsQ]) (fun j' ↦ ?_) j
        refine Fin.lastCases (by simp [endpointAugWeightsQ]) (fun _ ↦ ?_) j'
        simp [endpointAugWeightsQ]
      have h0val : endpointAugWeightsQ n 0 = 1 / 2 := by simp [endpointAugWeightsQ]
      linarith [sum_nonneg hnonneg]
    have hsuff_ge : 1 / 2 ≤ ∑ j ∈ Finset.Ici ⟨k.1 + 1, by omega⟩, endpointAugWeightsQ n j := by
      have hlastmem : Fin.last (n + 1) ∈ Finset.Ici ⟨k.1 + 1, by omega⟩ := by
        simp only [Finset.mem_Ici, Fin.le_def, Fin.val_last]
        omega
      rw [← Finset.add_sum_erase _ _ hlastmem]
      have hnonneg : ∀ j ∈ (Finset.Ici ⟨k.1 + 1, by omega⟩).erase (Fin.last (n + 1)),
          0 ≤ endpointAugWeightsQ n j := by
        intro j _
        refine Fin.cases (by simp [endpointAugWeightsQ]) (fun j' ↦ ?_) j
        refine Fin.lastCases (by simp [endpointAugWeightsQ]) (fun _ ↦ ?_) j'
        simp [endpointAugWeightsQ]
      have hlastval : endpointAugWeightsQ n (Fin.last (n + 1)) = 1 / 2 := by
        simp [endpointAugWeightsQ, ← Fin.succ_last]
      linarith [sum_nonneg hnonneg]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [hp_iic]
    split_ifs
    · exact le_rfl
    · exact hp_pref _
    · exact zero_le_one
  · intro k
    rw [hp_iic]
    split_ifs
    · exact zero_le_one
    · exact hp_pref1 _
    · exact le_rfl
  · intro k
    rw [hq_iic]
    constructor <;> norm_num

private lemma mem_convex_of_mem_Icc {I : Set ℝ} (hI : Convex ℝ I) {a b t : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (ht : t ∈ Set.Icc a b) : t ∈ I := by
  by_cases hab : a = b
  · have hta : t = a := le_antisymm (hab ▸ ht.2) ht.1
    rwa [hta]
  · have hden : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (ht.1.trans ht.2) hab)
    let c : ℝ := (b - t) / (b - a)
    let d : ℝ := (t - a) / (b - a)
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr ht.2) hden.le
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht.1) hden.le
    have hcd : c + d = 1 := by
      dsimp [c, d]
      rw [← add_div]
      have : b - t + (t - a) = b - a := by ring
      rw [this, div_self hden.ne']
    have hcomb : c • a + d • b = t := by
      rw [smul_eq_mul, smul_eq_mul]
      dsimp [c, d]
      field_simp [hden.ne']
      ring
    rw [← hcomb]
    exact hI ha hb hc hd hcd

/-- Two-sided inequality `(2.1)` of Theorem 4 for monotone `x` under Steffensen
prefix-weight bounds `0 ≤ ∑_{j ≤ i} p_j ≤ 1` and `∑ p_i = 1`:
`0 ≤ J_n(f, x, p) ≤ M* * ((f(a) + f(b)) / 2 - f((a + b) / 2))`. -/
theorem jensenFunctional_le_endpointAugMaxRatio_mul_of_monotone {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ I) (hb : b ∈ I)
    {x p : Fin n → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b) (hx_mono : Monotone x)
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, p j)
    (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, p j ≤ 1)
    (hp₁ : ∑ i, p i = 1) :
    0 ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤ endpointAugMaxRatio p * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  have haug_mem : ∀ k : Fin (n + 2), endpointAugPoints a b x k ∈ I := by
    intro k
    refine Fin.cases ha (fun k' ↦ ?_) k
    refine Fin.lastCases ?_ (fun k'' ↦ ?_) k'
    · simpa [endpointAugPoints] using hb
    · simp only [endpointAugPoints, Fin.cons_succ, Fin.snoc_castSucc]
      exact mem_convex_of_mem_Icc hf.1 ha hb (hx_mem k'')
  obtain ⟨hp_p, hp_p1, hq_p⟩ := endpointAug_weights_hypotheses hp_pref hp_pref1 hp₁
  have hsum_aug : ∑ j : Fin (n + 2), endpointAugWeightsP p j = 1 :=
    (sum_endpointAugWeightsP p).trans hp₁
  have hbounds := jensenFunctional_bounds_monotone hf haug_mem
    (monotone_endpointAugPoints hab hx_mem hx_mono) hp_p hp_p1 hsum_aug hq_p
    (sum_endpointAugWeightsQ n)
  rw [jensenFunctional_endpointAugWeightsP, jensenFunctional_endpointAugWeightsQ] at hbounds
  refine ⟨?_, hbounds.2⟩
  have hsum_q_aug : ∑ j : Fin (n + 2), endpointAugWeightsQ n j = 1 := sum_endpointAugWeightsQ n
  have hm_nonneg :
      0 ≤ min
        (univ.inf' univ_nonempty fun i ↦
          prefixWeightRatio (endpointAugWeightsP p) (endpointAugWeightsQ n) i)
        (univ.inf' univ_nonempty fun i ↦
          suffixWeightRatio (endpointAugWeightsP p) (endpointAugWeightsQ n) i) := by
    refine le_min ?_ ?_
    · rw [le_inf'_iff]
      intro i _
      rw [prefixWeightRatio_apply]
      refine div_nonneg (hp_p i) ?_
      by_cases hi : i.1 < n + 1
      · exact (hq_p ⟨i.1, hi⟩).1.le
      · have hilast : i = Fin.last (n + 1) := by
          ext
          simp only [Fin.val_last]
          have := i.2
          omega
        have huniv : Finset.Iic i = Finset.univ := by
          ext j
          simp [hilast, Fin.le_last]
        rw [huniv, hsum_q_aug]
        exact zero_le_one
    · rw [le_inf'_iff]
      intro i _
      rw [suffixWeightRatio_apply]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hi_zero : i = 0 := Fin.ext hi0
        have huniv : Finset.Ici i = Finset.univ := by
          ext j
          simp [hi_zero]
        rw [huniv, hsum_aug, hsum_q_aug]
        norm_num
      · let prev : Fin (n + 1) := ⟨i.1 - 1, by have := i.2; omega⟩
        let prev2 : Fin (n + 2) := ⟨i.1 - 1, by have := i.2; omega⟩
        have hdisj : Disjoint (Finset.Iic prev2) (Finset.Ici i) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_Iic, Finset.mem_Ici, Fin.le_def, prev2] at hj1 hj2
          omega
        have hunion : Finset.Iic prev2 ∪ Finset.Ici i = Finset.univ := by
          ext j
          simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ici, Fin.le_def, Finset.mem_univ,
            iff_true, prev2]
          omega
        have hp_part :
            ∑ j ∈ Finset.Iic prev2, endpointAugWeightsP p j +
              ∑ j ∈ Finset.Ici i, endpointAugWeightsP p j = 1 := by
          rw [← Finset.sum_union hdisj, hunion, hsum_aug]
        have hq_part :
            ∑ j ∈ Finset.Iic prev2, endpointAugWeightsQ n j +
              ∑ j ∈ Finset.Ici i, endpointAugWeightsQ n j = 1 := by
          rw [← Finset.sum_union hdisj, hunion, hsum_q_aug]
        have hp_num : 0 ≤ ∑ j ∈ Finset.Ici i, endpointAugWeightsP p j := by
          linarith [hp_p1 prev2]
        have hq_den : 0 < ∑ j ∈ Finset.Ici i, endpointAugWeightsQ n j := by
          linarith [(hq_p prev).2]
        exact div_nonneg hp_num hq_den.le
  have hgap_nonneg : 0 ≤ (f a + f b) / 2 - f ((a + b) / 2) := by
    have hmid := hf.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hmid
    have hmid1 : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
    have hmid2 : 1 / 2 * f a + 1 / 2 * f b = (f a + f b) / 2 := by ring
    rw [hmid1, hmid2] at hmid
    linarith
  exact (mul_nonneg hm_nonneg hgap_nonneg).trans hbounds.1

/-- General two-sided inequality `(2.1)` of Theorem 4 without pre-sorting `x`,
stated via the increasing rearrangement `rearrangedWeights p x`. -/
theorem jensenFunctional_le_endpointAugMaxRatio_mul {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ I) (hb : b ∈ I)
    {x p : Fin n → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, rearrangedWeights p x j)
    (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, rearrangedWeights p x j ≤ 1)
    (hp₁ : ∑ i, p i = 1) :
    0 ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤
        endpointAugMaxRatio (rearrangedWeights p x) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  rw [← jensenFunctional_sortedPoints f x p]
  have hp_re₁ : ∑ i, rearrangedWeights p x i = 1 := by
    simpa using (Equiv.sum_comp (rearrangementPerm x) p).trans hp₁
  exact jensenFunctional_le_endpointAugMaxRatio_mul_of_monotone hf hab ha hb
    (fun i ↦ by simpa using hx_mem (rearrangementPerm x i)) (monotone_sortedPoints x)
    hp_pref hp_pref1 hp_re₁

/-- Non-strict bound `M* ≤ 2` when `p_i ≥ 0` and `∑ p_i = 1`. -/
theorem endpointAugMaxRatio_le_two {n : ℕ} {p : Fin n → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    endpointAugMaxRatio p ≤ 2 := by
  have hp_aug₀ : ∀ k, 0 ≤ endpointAugWeightsP p k := by
    intro k
    refine Fin.cases (by simp [endpointAugWeightsP]) (fun k' ↦ ?_) k
    refine Fin.lastCases (by simp [endpointAugWeightsP]) (fun k'' ↦ ?_) k'
    simpa [endpointAugWeightsP] using hp₀ k''
  have hq_aug₀ : ∀ k, 0 ≤ endpointAugWeightsQ n k := by
    intro k
    refine Fin.cases (by simp [endpointAugWeightsQ]) (fun k' ↦ ?_) k
    refine Fin.lastCases (by simp [endpointAugWeightsQ]) (fun _ ↦ ?_) k'
    simp [endpointAugWeightsQ]
  refine max_le ?_ ?_
  · rw [sup'_le_iff]
    intro i _
    have hq_ge : 1 / 2 ≤ ∑ j ∈ Finset.Iic i, endpointAugWeightsQ n j := by
      have h0mem : (0 : Fin (n + 2)) ∈ Finset.Iic i := Finset.mem_Iic.mpr (Fin.zero_le i)
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0val : endpointAugWeightsQ n 0 = 1 / 2 := by simp [endpointAugWeightsQ]
      have hrest : 0 ≤ ∑ j ∈ (Finset.Iic i).erase 0, endpointAugWeightsQ n j :=
        sum_nonneg fun j _ ↦ hq_aug₀ j
      linarith
    have hq_pos : 0 < ∑ j ∈ Finset.Iic i, endpointAugWeightsQ n j := by linarith
    rw [prefixWeightRatio_apply, div_le_iff₀ hq_pos]
    have hp_le1 : ∑ j ∈ Finset.Iic i, endpointAugWeightsP p j ≤ 1 :=
      (sum_le_univ_sum_of_nonneg hp_aug₀).trans_eq ((sum_endpointAugWeightsP p).trans hp₁)
    linarith
  · rw [sup'_le_iff]
    intro i _
    have hq_ge : 1 / 2 ≤ ∑ j ∈ Finset.Ici i, endpointAugWeightsQ n j := by
      have hlastmem : Fin.last (n + 1) ∈ Finset.Ici i := Finset.mem_Ici.mpr (Fin.le_last i)
      rw [← Finset.add_sum_erase _ _ hlastmem]
      have hlastval : endpointAugWeightsQ n (Fin.last (n + 1)) = 1 / 2 := by
        simp [endpointAugWeightsQ, ← Fin.succ_last]
      have hrest : 0 ≤ ∑ j ∈ (Finset.Ici i).erase (Fin.last (n + 1)), endpointAugWeightsQ n j :=
        sum_nonneg fun j _ ↦ hq_aug₀ j
      linarith
    have hq_pos : 0 < ∑ j ∈ Finset.Ici i, endpointAugWeightsQ n j := by linarith
    rw [suffixWeightRatio_apply, div_le_iff₀ hq_pos]
    have hp_le1 : ∑ j ∈ Finset.Ici i, endpointAugWeightsP p j ≤ 1 :=
      (sum_le_univ_sum_of_nonneg hp_aug₀).trans_eq ((sum_endpointAugWeightsP p).trans hp₁)
    linarith

/-- Exact identity `M* = 2` for the endpoint-augmented weights `(0, p_0, ..., p_{n-1}, 0)` and
`(1/2, 0, ..., 0, 1/2)` whenever `p_i ≥ 0` and `∑ p_i = 1` (since `n ≥ 1` follows from
`∑ p_i = 1`, the `n`-th prefix sum of `p` is `1` while that of `q` is `1/2`, giving ratio `2`). -/
theorem endpointAugMaxRatio_eq_two {n : ℕ} {p : Fin n → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    endpointAugMaxRatio p = 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hp₁
  · apply le_antisymm (endpointAugMaxRatio_le_two hp₀ hp₁)
    let k : Fin (n + 2) := (Fin.last n).castSucc
    have huniv : Finset.Iic k = Finset.univ.erase (Fin.last (n + 1)) := by
      ext j
      simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, Fin.val_last, k,
        Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, and_true]
      have := j.2
      omega
    have hp_iic : ∑ j ∈ Finset.Iic k, endpointAugWeightsP p j = 1 := by
      have hsum_p : ∑ j : Fin (n + 2), endpointAugWeightsP p j = 1 :=
        (sum_endpointAugWeightsP p).trans hp₁
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (n + 1))),
        show endpointAugWeightsP p (Fin.last (n + 1)) = 0 by
          simp [endpointAugWeightsP, ← Fin.succ_last],
        zero_add] at hsum_p
      rw [huniv]
      exact hsum_p
    have hq_iic : ∑ j ∈ Finset.Iic k, endpointAugWeightsQ n j = 1 / 2 := by
      have hsum_q := sum_endpointAugWeightsQ n
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (n + 1))),
        show endpointAugWeightsQ n (Fin.last (n + 1)) = 1 / 2 by
          simp [endpointAugWeightsQ, ← Fin.succ_last]] at hsum_q
      rw [huniv]
      linarith
    have hle : prefixWeightRatio (endpointAugWeightsP p) (endpointAugWeightsQ n) k ≤
        endpointAugMaxRatio p :=
      (le_sup' (fun j ↦ prefixWeightRatio (endpointAugWeightsP p) (endpointAugWeightsQ n) j)
        (Finset.mem_univ k)).trans (le_max_left _ _)
    rw [prefixWeightRatio_apply, hp_iic, hq_iic] at hle
    norm_num at hle
    exact hle

/-- Counterexample to the strict second inequality in `(2.2)` of Theorem 4:
even when `n = 2`, `a < b`, `x = (0, 1)`, `p = (1/2, 1/2)` (with `0 < p_i < 1`), and `f(t) = t^2`
has strictly positive midpoint gap `1/4 > 0`, we have `M* = 2`, so
`M* * ((f(a) + f(b))/2 - f((a+b)/2)) = 2 * ((f(a) + f(b))/2 - f((a+b)/2))` rather than `<`. -/
theorem theorem4_strict_counterexample :
    let a : ℝ := 0
    let b : ℝ := 1
    let x : Fin 2 → ℝ := ![0, 1]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    ConvexOn ℝ (Set.Icc a b) f ∧
      (∀ i, x i ∈ Set.Icc a b) ∧ (∀ i, 0 < p i) ∧ (∀ i, p i < 1) ∧ ∑ i, p i = 1 ∧
      0 < (f a + f b) / 2 - f ((a + b) / 2) ∧
      endpointAugMaxRatio p * ((f a + f b) / 2 - f ((a + b) / 2)) =
        2 * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  intro a b x p f
  have hconv : ConvexOn ℝ (Set.Icc a b) f := by
    refine ⟨convex_Icc a b, fun u _ v _ c d hc hd hcd ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hid :
        c * u ^ 2 + d * v ^ 2 - (c * u + d * v) ^ 2 =
          c * d * (u - v) ^ 2 + (1 - (c + d)) * (c * u ^ 2 + d * v ^ 2) := by ring
    rw [hcd, sub_self, zero_mul, add_zero] at hid
    have hsq : 0 ≤ c * d * (u - v) ^ 2 := mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
    linarith
  have hx_mem : ∀ i, x i ∈ Set.Icc a b := fun i ↦ by fin_cases i <;> simp [x, a, b]
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> simp [p]
  have hp_lt1 : ∀ i, p i < 1 := fun i ↦ by fin_cases i <;> simp [p] <;> norm_num
  have hp₁ : ∑ i, p i = 1 := by simp [Fin.sum_univ_two, p]; norm_num
  have hgap : (f a + f b) / 2 - f ((a + b) / 2) = 1 / 4 := by
    simp [f, a, b]
    norm_num
  have hM : endpointAugMaxRatio p = 2 :=
    endpointAugMaxRatio_eq_two (fun i ↦ (hp_pos i).le) hp₁
  refine ⟨hconv, hx_mem, hp_pos, hp_lt1, hp₁, ?_, ?_⟩
  · rw [hgap]
    norm_num
  · rw [hM]

end Theorem4

/-! ### Theorem 5: Two-Point Midpoint Bounds (, eq. `(2.3)`) -/

section Theorem5

/-- Theorem 5 (, eq. `(2.3)`): Simić–Almohsen two-point midpoint comparison
for convex `f`, derived as the `n = 2` special case of Theorem 1. -/
theorem two_point_jensen_midpoint_bounds {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    min p q * (f a + f b - 2 * f ((a + b) / 2)) ≤ p * f a + q * f b - f (p * a + q * b) ∧
      p * f a + q * f b - f (p * a + q * b) ≤ max p q * (f a + f b - 2 * f ((a + b) / 2)) := by
  let x : Fin 2 → ℝ := ![a, b]
  let w : Fin 2 → ℝ := ![p, q]
  let u : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hx : ∀ i, x i ∈ I := fun i ↦ by fin_cases i <;> simp [x, ha, hb]
  have hw₀ : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w, hp.le, hq.le]
  have hu₀ : ∀ i, 0 < u i := fun i ↦ by fin_cases i <;> simp [u]
  have hw₁ : ∑ i, w i = 1 := by simp [Fin.sum_univ_two, w, hpq]
  have hu₁ : ∑ i, u i = 1 := by simp [Fin.sum_univ_two, u]; norm_num
  obtain ⟨hlo, hhi⟩ := jensenFunctional_bounds_of_ratio hf hx hw₀ hu₀ hw₁ hu₁
  have hJw : jensenFunctional f x w = p * f a + q * f b - f (p * a + q * b) := by
    simp [Fin.sum_univ_two, x, w]
  have hJu : jensenFunctional f x u = (f a + f b) / 2 - f ((a + b) / 2) := by
    simp only [jensenFunctional_real_apply, Fin.sum_univ_two, x, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    · ring
    · congr 1
      ring
  have hm : 2 * min p q ≤ ratioMin w u := by
    refine le_ratioMin fun i ↦ ?_
    fin_cases i <;> simp [w, u] <;> linarith [min_le_left p q, min_le_right p q]
  have hM : ratioMax w u ≤ 2 * max p q := by
    refine ratioMax_le fun i ↦ ?_
    fin_cases i <;> simp [w, u] <;> linarith [le_max_left p q, le_max_right p q]
  have hJu_nonneg : 0 ≤ jensenFunctional f x u :=
    jensenFunctional_nonneg hf hx (fun i ↦ (hu₀ i).le) hu₁
  have hscale_min :
      2 * min p q * ((f a + f b) / 2 - f ((a + b) / 2)) =
        min p q * (f a + f b - 2 * f ((a + b) / 2)) := by ring
  have hscale_max :
      2 * max p q * ((f a + f b) / 2 - f ((a + b) / 2)) =
        max p q * (f a + f b - 2 * f ((a + b) / 2)) := by ring
  rw [hJw, hJu] at hlo hhi
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hm hJu_nonneg
    rw [hJu, hscale_min] at h1
    exact h1.trans hlo
  · have h2 := mul_le_mul_of_nonneg_right hM hJu_nonneg
    rw [hJu, hscale_max] at h2
    exact hhi.trans h2

/-- Repaired strict upper bound `(2.2)` of Theorem 4: whenever `p_i ≥ 0`,
`∑ p_i = 1`, and `(f(a) + f(b))/2 - f((a + b)/2) > 0`, we have
`J_n(f, x, p) < 2 * ((f(a) + f(b))/2 - f((a + b)/2))`. -/
theorem jensenFunctional_lt_two_mul_midpoint_gap {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ I) (hb : b ∈ I)
    {x p : Fin n → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1)
    (hgap_pos : 0 < (f a + f b) / 2 - f ((a + b) / 2)) :
    jensenFunctional f x p < 2 * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  by_cases hab_eq : a = b
  · subst hab_eq
    simp at hgap_pos
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have hden_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hlin_pt : ∀ i, f (x i) ≤
        ((b - x i) / (b - a)) * f a + ((x i - a) / (b - a)) * f b := by
      intro i
      let c : ℝ := (b - x i) / (b - a)
      let d : ℝ := (x i - a) / (b - a)
      have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (hx_mem i).2) hden_pos.le
      have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (hx_mem i).1) hden_pos.le
      have hcd : c + d = 1 := by
        dsimp [c, d]
        rw [← add_div]
        have : b - x i + (x i - a) = b - a := by ring
        rw [this, div_self hden_pos.ne']
      have hcomb : c • a + d • b = x i := by
        rw [smul_eq_mul, smul_eq_mul]
        dsimp [c, d]
        field_simp [hden_pos.ne']
        ring
      have hc2 := hf.2 ha hb hc hd hcd
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hc2
      exact hc2
    set xbar : ℝ := ∑ i, p i * x i
    let α : ℝ := (b - xbar) / (b - a)
    let β : ℝ := (xbar - a) / (b - a)
    have hαβ : α + β = 1 := by
      dsimp [α, β]
      rw [← add_div]
      have : b - xbar + (xbar - a) = b - a := by ring
      rw [this, div_self hden_pos.ne']
    have hxbar_ge : a ≤ xbar := by
      calc
        a = ∑ i, p i * a := by rw [← sum_mul, hp₁, one_mul]
        _ ≤ xbar := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_mem i).1 (hp₀ i)
    have hxbar_le : xbar ≤ b := by
      calc
        xbar ≤ ∑ i, p i * b := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_mem i).2 (hp₀ i)
        _ = b := by rw [← sum_mul, hp₁, one_mul]
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hxbar_le) hden_pos.le
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hxbar_ge) hden_pos.le
    have hxbar_eq : α * a + β * b = xbar := by
      dsimp [α, β]
      field_simp [hden_pos.ne']
      ring
    have hsum_le : ∑ i, p i * f (x i) ≤ α * f a + β * f b := by
      calc
        ∑ i, p i * f (x i) ≤
            ∑ i, p i * (((b - x i) / (b - a)) * f a + ((x i - a) / (b - a)) * f b) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlin_pt i) (hp₀ i)
        _ = α * f a + β * f b := by
          simp_rw [mul_add, sum_add_distrib]
          have h1 : ∑ i, p i * (((b - x i) / (b - a)) * f a) = α * f a := by
            have h1a : ∀ i, p i * (((b - x i) / (b - a)) * f a) =
                (p i * b - p i * x i) * ((b - a)⁻¹ * f a) := fun i ↦ by
              rw [div_eq_mul_inv]
              ring
            simp_rw [h1a, ← sum_mul, sum_sub_distrib, ← sum_mul, hp₁, one_mul]
            dsimp [α, xbar]
            ring
          have h2 : ∑ i, p i * (((x i - a) / (b - a)) * f b) = β * f b := by
            simp_rw [div_eq_mul_inv, sub_mul, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul,
              hp₁, one_mul]
            dsimp [β, xbar]
            ring
          rw [h1, h2]
    have hJ_le : jensenFunctional f x p ≤ α * f a + β * f b - f (α * a + β * b) := by
      rw [jensenFunctional_real_apply, hxbar_eq]
      exact sub_le_sub_right hsum_le (f xbar)
    by_cases hα0 : α = 0
    · have hβ1 : β = 1 := by linarith
      rw [hα0, hβ1] at hJ_le
      simp at hJ_le
      rw [jensenFunctional_real_apply]
      linarith
    · by_cases hβ0 : β = 0
      · have hα1 : α = 1 := by linarith
        rw [hα1, hβ0] at hJ_le
        simp at hJ_le
        rw [jensenFunctional_real_apply]
        linarith
      · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
        have hth5 := (two_point_jensen_midpoint_bounds hf ha hb hα_pos hβ_pos hαβ).2
        have hmax_lt1 : max α β < 1 := max_lt (by linarith) (by linarith)
        have h2gap_pos : 0 < f a + f b - 2 * f ((a + b) / 2) := by linarith
        have hstrict := mul_lt_mul_of_pos_right hmax_lt1 h2gap_pos
        linarith

end Theorem5

/-! ### Theorem 6: Uniform-Weight Rearrangement Chain (, eqs. `(2.4)`–`(2.5)`) -/

section Theorem6

/-- First part `(2.4)` of Theorem 6: comparison of `J_n(f, x, p)` against the
equally weighted Jensen functional `∑ f(x_i)/n - f(∑ x_i/n)` using `m*` and `M*`. -/
theorem jensenFunctional_uniform_weight_bounds {n : ℕ} [NeZero n] {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x p : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, rearrangedWeights p x j)
    (hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, rearrangedWeights p x j ≤ 1)
    (hp₁ : ∑ i, p i = 1) :
    let q : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
    rearrangedMinRatio p q x * (∑ i, f (x i) / (n : ℝ) - f ((∑ i, x i) / (n : ℝ))) ≤
        jensenFunctional f x p ∧
      jensenFunctional f x p ≤
        rearrangedMaxRatio p q x * (∑ i, f (x i) / (n : ℝ) - f ((∑ i, x i) / (n : ℝ))) := by
  intro q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hq₁ : ∑ i : Fin n, q i = 1 := by
    simp [q, hn_pos.ne']
  have hq_pref : ∀ i : Fin (n - 1),
      0 < ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j ∧
      ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j < 1 := by
    intro i
    have hsum_val :
        ∑ j ∈ Finset.Iic ⟨i.1, Nat.lt_of_lt_pred i.2⟩, rearrangedWeights q x j =
          ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ) := by
      simp [q, Fin.card_Iic, div_eq_mul_inv]
    rw [hsum_val]
    refine ⟨div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hn_pos, ?_⟩
    rw [div_lt_one hn_pos]
    exact Nat.cast_lt.mpr (by have := i.2; omega)
  have hJq : jensenFunctional f x q = ∑ i, f (x i) / (n : ℝ) - f ((∑ i, x i) / (n : ℝ)) := by
    simp [q, div_eq_mul_inv, mul_comm, ← sum_mul]
  refine ⟨?_, ?_⟩
  · rw [← hJq]
    exact jensenFunctional_ge_rearrangedMinRatio_mul hf hx hp_pref hp_pref1 hp₁ hq_pref hq₁
  · rw [← hJq]
    exact jensenFunctional_le_rearrangedMaxRatio_mul hf hx hp_pref hp_pref1 hp₁ hq_pref hq₁

/-- Full 5-term refinement chain `(2.5)` of Theorem 6 when `p_i ≥ 0`:
`(min_i p_i) [∑ f(x_i) - n f(∑ x_i / n)] ≤ m* [∑ f(x_i)/n - f(∑ x_i/n)] ≤ J_n(f, x, p)`
`≤ M* [∑ f(x_i)/n - f(∑ x_i/n)] ≤ (max_i p_i) [∑ f(x_i) - n f(∑ x_i/n)]`. -/
theorem jensenFunctional_uniform_weight_chain {n : ℕ} [NeZero n] {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {x p : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    let q : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
    let avgGap : ℝ := ∑ i, f (x i) / (n : ℝ) - f ((∑ i, x i) / (n : ℝ))
    let totalGap : ℝ := ∑ i, f (x i) - (n : ℝ) * f ((∑ i, x i) / (n : ℝ))
    (univ.inf' univ_nonempty p) * totalGap ≤ rearrangedMinRatio p q x * avgGap ∧
      rearrangedMinRatio p q x * avgGap ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤ rearrangedMaxRatio p q x * avgGap ∧
      rearrangedMaxRatio p q x * avgGap ≤ (univ.sup' univ_nonempty p) * totalGap := by
  intro q avgGap totalGap
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hq₀ : ∀ i : Fin n, 0 < q i := fun _ ↦ div_pos zero_lt_one hn_pos
  have hq₁ : ∑ i : Fin n, q i = 1 := by simp [q, hn_pos.ne']
  have hp_re₀ : ∀ i, 0 ≤ rearrangedWeights p x i := fun i ↦ by simpa using hp₀ _
  have hp_re₁ : ∑ i, rearrangedWeights p x i = 1 := by
    simpa using (Equiv.sum_comp (rearrangementPerm x) p).trans hp₁
  have hp_pref : ∀ i, 0 ≤ ∑ j ∈ Finset.Iic i, rearrangedWeights p x j := fun i ↦
    sum_nonneg fun j _ ↦ hp_re₀ j
  have hp_pref1 : ∀ i, ∑ j ∈ Finset.Iic i, rearrangedWeights p x j ≤ 1 := fun i ↦
    (sum_le_univ_sum_of_nonneg hp_re₀).trans_eq hp_re₁
  obtain ⟨hmid_lo, hmid_hi⟩ := jensenFunctional_uniform_weight_bounds hf hx hp_pref hp_pref1 hp₁
  have hJq : jensenFunctional f x q = avgGap := by
    simp [q, avgGap, div_eq_mul_inv, mul_comm, ← sum_mul]
  have havg_nonneg : 0 ≤ avgGap := by
    rw [← hJq]
    exact jensenFunctional_nonneg hf hx (fun i ↦ (hq₀ i).le) hq₁
  have htotal_eq : totalGap = (n : ℝ) * avgGap := by
    dsimp [totalGap, avgGap]
    rw [mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    field_simp [hn_pos.ne']
  have hm_rel : (univ.inf' univ_nonempty p) * (n : ℝ) ≤ ratioMin p q := by
    refine le_ratioMin fun i ↦ ?_
    have hi : univ.inf' univ_nonempty p ≤ p i := inf'_le _ (mem_univ i)
    have hqi : p i / q i = p i * (n : ℝ) := by simp [q]
    rw [hqi]
    exact mul_le_mul_of_nonneg_right hi hn_pos.le
  have hM_rel : ratioMax p q ≤ (univ.sup' univ_nonempty p) * (n : ℝ) := by
    refine ratioMax_le fun i ↦ ?_
    have hi : p i ≤ univ.sup' univ_nonempty p := le_sup' p (mem_univ i)
    have hqi : p i / q i = p i * (n : ℝ) := by simp [q]
    rw [hqi]
    exact mul_le_mul_of_nonneg_right hi hn_pos.le
  refine ⟨?_, hmid_lo, hmid_hi, ?_⟩
  · have h1 := hm_rel.trans (ratioMin_le_rearrangedMinRatio (x := x) hq₀)
    have h2 := mul_le_mul_of_nonneg_right h1 havg_nonneg
    rw [htotal_eq, ← mul_assoc]
    exact h2
  · have h1 := (rearrangedMaxRatio_le_ratioMax (x := x) hq₀).trans hM_rel
    have h2 := mul_le_mul_of_nonneg_right h1 havg_nonneg
    rw [htotal_eq, ← mul_assoc]
    exact h2

end Theorem6

end Papers.arxiv_2405_15681

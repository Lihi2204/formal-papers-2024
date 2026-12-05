module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Simplex Lattice Lower Bound and Distinct-Prime Cofactor Helpers

This module provides the combinatorial lattice-point and elementary symmetric-sum lower bounds
used in the lower-bound proof of the Robert--Tenenbaum asymptotic for $\sum_{m \le x} m /
\mathrm{rad}(m)$:
* `Nat.card_simplex_piFinset_ge`: inductive volume-to-lattice lower bound on the weighted discrete
  simplex $\{a \in \mathbb{N}^K : \sum_j a_j w_j \le L\}$;
* `Nat.factorial_mul_sum_powersetCard_ge`: elementary symmetric-sum lower bound
  $(M - K Q)^K \le K! \sum_{|I| = K} \prod_{p \in I} f(p)$;
* `Nat.prod_log_le_rpow_sum_of_simplex`: specialization to prime-logarithm weights;
* `Nat.sum_Ioi_inv_sq_le_two_div`: telescoping upper bound $\sum_{n > z} 1 / n^2 \le 2 / z$.

## Main declarations

- `Nat.card_simplex_piFinset_ge`: weighted discrete simplex cardinality lower bound.
- `Nat.factorial_mul_sum_powersetCard_ge`: $K$-subset elementary symmetric lower bound.
- `Nat.prod_log_le_rpow_sum_of_simplex`: prime-exponent simplex cardinality lower bound.
- `Nat.sum_Ioi_inv_sq_le_two_div`: tail reciprocal-square bound.

## Source correspondence

Combinatorial simplex and distinct-prime cofactor primitives supporting `\label{advancedthm}` in
Section 4 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat

namespace Papers.arxiv_2401_10497



/-- Volume-to-lattice-point lower bound on a weighted discrete simplex in `ℕ ^ K`. -/
theorem Nat.card_simplex_piFinset_ge (K : ℕ) (w : Fin K → ℝ) (hw : ∀ j, 0 < w j)
    {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (hN : ∀ j, L / w j ≤ (N : ℝ)) :
    L ^ K / ((K ! : ℝ) * ∏ j, w j) ≤
      (((Fintype.piFinset fun _ : Fin K ↦ Finset.range (N + 1)).filter
        (fun a ↦ ∑ j, (a j : ℝ) * w j ≤ L)).card : ℝ) := by
  induction K generalizing L with
  | zero =>
    have hcard :
        ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (N + 1)).filter
          (fun a ↦ ∑ j, (a j : ℝ) * w j ≤ L)).card = 1 := by
      have huniq :
          (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (N + 1)).filter
            (fun a ↦ ∑ j, (a j : ℝ) * w j ≤ L) = {![]} := by
        ext a
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton,
          Finset.univ_eq_empty, Finset.sum_empty, hL, and_true]
        constructor
        · intro _
          exact Subsingleton.elim a ![]
        · rintro rfl j
          exact Fin.elim0 j
      rw [huniq, Finset.card_singleton]
    rw [hcard]
    simp only [Nat.cast_one, pow_zero, Nat.factorial_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, div_one, le_refl]
  | succ K ih =>
    let w' : Fin K → ℝ := fun j ↦ w j.succ
    have hw' : ∀ j, 0 < w' j := fun j ↦ hw j.succ
    let S := (Fintype.piFinset fun _ : Fin (K + 1) ↦ Finset.range (N + 1)).filter
      (fun a ↦ ∑ j, (a j : ℝ) * w j ≤ L)
    let S' : ℕ → Finset (Fin K → ℕ) := fun k ↦
      (Fintype.piFinset fun _ : Fin K ↦ Finset.range (N + 1)).filter
        (fun b ↦ ∑ j, (b j : ℝ) * w' j ≤ L - (k : ℝ) * w 0)
    let consEmb (k : ℕ) : (Fin K → ℕ) ↪ (Fin (K + 1) → ℕ) :=
      ⟨fun b ↦ Fin.cons (α := fun _ ↦ ℕ) k b, fun b₁ b₂ h ↦ funext fun j ↦ by
        have h' := congr_fun h j.succ
        simpa using h'⟩
    have hdisj :
        (Finset.range (⌊L / w 0⌋₊ + 1) : Set ℕ).PairwiseDisjoint
          fun k ↦ (S' k).map (consEmb k) := by
      intro k₁ _ k₂ _ hk
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_map.mp ha1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_map.mp ha2 with ⟨b₂, _, h2⟩
      have h0 : k₂ = k₁ := by
        have h' : (consEmb k₂ b₂) 0 = (consEmb k₁ b₁) 0 := congr_fun h2 0
        change Fin.cons (α := fun _ ↦ ℕ) k₂ b₂ 0 = Fin.cons (α := fun _ ↦ ℕ) k₁ b₁ 0 at h'
        simpa using h'
      exact hk h0.symm
    have hsub :
        (Finset.range (⌊L / w 0⌋₊ + 1)).biUnion (fun k ↦ (S' k).map (consEmb k)) ⊆ S := by
      intro a ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨k, hk, ha_map⟩
      rcases Finset.mem_map.mp ha_map with ⟨b, hb, rfl⟩
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hb
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun i ↦ hb.1 i) j
        change Fin.cons (α := fun _ ↦ ℕ) k b 0 ∈ Finset.range (N + 1)
        rw [Fin.cons_zero, Finset.mem_range]
        have hk_le : (k : ℝ) ≤ L / w 0 := by
          have hk' : k ≤ ⌊L / w 0⌋₊ := Nat.lt_succ_iff.mp hk
          exact (Nat.le_floor_iff (div_nonneg hL (hw 0).le)).mp hk'
        have hkN : (k : ℝ) ≤ (N : ℝ) := hk_le.trans (hN 0)
        exact Nat.lt_succ_of_le (Nat.cast_le.mp hkN)
      · change ∑ j : Fin (K + 1), ((Fin.cons (α := fun _ ↦ ℕ) k b j : ℕ) : ℝ) * w j ≤ L
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith [hb.2]
    have hcard_sum :
        ∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), ((S' k).card : ℝ) ≤ (S.card : ℝ) := by
      have hcard_nat :
          ∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), (S' k).card ≤ S.card := by
        calc ∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), (S' k).card
            = ∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), ((S' k).map (consEmb k)).card := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.card_map]
          _ = ((Finset.range (⌊L / w 0⌋₊ + 1)).biUnion
                (fun k ↦ (S' k).map (consEmb k))).card := (Finset.card_biUnion hdisj).symm
          _ ≤ S.card := Finset.card_le_card hsub
      exact_mod_cast hcard_nat
    have hbound_k : ∀ k ∈ Finset.range (⌊L / w 0⌋₊ + 1),
        (L - (k : ℝ) * w 0) ^ K / ((K ! : ℝ) * ∏ j, w' j) ≤ ((S' k).card : ℝ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_le : (k : ℝ) ≤ L / w 0 :=
        (Nat.le_floor_iff (div_nonneg hL (hw 0).le)).mp (Nat.lt_succ_iff.mp hk)
      have hLk : 0 ≤ L - (k : ℝ) * w 0 := by
        have := (le_div_iff₀ (hw 0)).mp hk_le
        linarith
      have hNk : ∀ j, (L - (k : ℝ) * w 0) / w' j ≤ (N : ℝ) := fun j ↦ by
        calc (L - (k : ℝ) * w 0) / w' j
            ≤ L / w' j := div_le_div_of_nonneg_right
                (sub_le_self L (mul_nonneg (Nat.cast_nonneg k) (hw 0).le)) (hw' j).le
          _ ≤ (N : ℝ) := hN j.succ
      exact ih w' hw' hLk hNk
    let D : ℝ := (K ! : ℝ) * ∏ j, w' j
    have hD_pos : 0 < D := by
      have : 0 < (K ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
      have : 0 < ∏ j, w' j := Finset.prod_pos fun j _ ↦ hw' j
      positivity
    have hint_le_sum :
        ∫ t in (0 : ℝ)..(L / w 0), (L - t * w 0) ^ K ≤
          ∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), (L - (k : ℝ) * w 0) ^ K := by
      let b : ℝ := L / w 0
      have hb0 : 0 ≤ b := div_nonneg hL (hw 0).le
      have hf_cont : ContinuousOn (fun t : ℝ ↦ (L - t * w 0) ^ K) (Set.uIcc 0 b) :=
        Continuous.continuousOn (by fun_prop)
      have hf_int : IntervalIntegrable (fun t : ℝ ↦ (L - t * w 0) ^ K) volume 0 b :=
        hf_cont.intervalIntegrable
      let g : ℝ → ℝ := fun t ↦ (max 0 (L - (⌊t⌋₊ : ℝ) * w 0)) ^ K
      have hg_mono : ∀ t ∈ Set.Icc 0 b, (L - t * w 0) ^ K ≤ g t := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
        have htb : 0 ≤ L - t * w 0 := by
          have := (le_div_iff₀ (hw 0)).mp ht.2
          linarith
        have hle : L - t * w 0 ≤ max 0 (L - (⌊t⌋₊ : ℝ) * w 0) := by
          refine le_max_of_le_right ?_
          have hw0 : 0 ≤ w 0 := (hw 0).le
          have hmul : (⌊t⌋₊ : ℝ) * w 0 ≤ t * w 0 := mul_le_mul_of_nonneg_right hfl_le hw0
          linarith
        exact pow_le_pow_left₀ htb hle K
      have hterm_eq : ∀ k ∈ Finset.range (⌊b⌋₊ + 1),
          (max 0 (L - (k : ℝ) * w 0)) ^ K = (L - (k : ℝ) * w 0) ^ K := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hk_le : (k : ℝ) ≤ b := (Nat.le_floor_iff hb0).mp (Nat.lt_succ_iff.mp hk)
        have hLk : 0 ≤ L - (k : ℝ) * w 0 := by
          have := (le_div_iff₀ (hw 0)).mp hk_le
          linarith
        rw [max_eq_right hLk]
      have hstep_int : ∀ k : ℕ,
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t = (max 0 (L - (k : ℝ) * w 0)) ^ K := by
        intro k
        have hae : ∀ t ∈ Set.Ico (k : ℝ) ((k + 1 : ℕ) : ℝ),
            g t = (max 0 (L - (k : ℝ) * w 0)) ^ K := by
          intro t ht
          dsimp only [g]
          rw [Nat.floor_eq_on_Ico k t (by simpa using ht)]
        have hcongr : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t =
            ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (max 0 (L - (k : ℝ) * w 0)) ^ K := by
          rw [intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ k),
            intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ k),
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          exact hae t ⟨ht.1.le, ht.2⟩
        rw [hcongr, intervalIntegral.integral_const]
        simp
      have hg_int_k : ∀ k : ℕ, IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro k
        have heq : Set.EqOn g (fun _ ↦ (max 0 (L - (k : ℝ) * w 0)) ^ K)
            (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
          intro t ht
          dsimp only [g]
          rw [Nat.floor_eq_on_Ico k t ⟨ht.1.le, by simpa using ht.2⟩]
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast Nat.le_succ k)]
        exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun heq.symm
          measurableSet_Ioo
      have hg_int_N : IntervalIntegrable g volume 0 ((⌊b⌋₊ + 1 : ℕ) : ℝ) := by
        have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) := by simp
        rw [h0]
        exact IntervalIntegrable.trans_iterate_Ico (Nat.zero_le (⌊b⌋₊ + 1)) fun k _ ↦ hg_int_k k
      have hb_le_succ : b ≤ ((⌊b⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Nat.lt_floor_add_one b).le
      have hb_mem : b ∈ Set.uIcc (0 : ℝ) ((⌊b⌋₊ + 1 : ℕ) : ℝ) :=
        Set.mem_uIcc.mpr (Or.inl ⟨hb0, hb_le_succ⟩)
      have hg_int_0b : IntervalIntegrable g volume 0 b :=
        hg_int_N.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hb_mem)
      have hg_int_bN : IntervalIntegrable g volume b ((⌊b⌋₊ + 1 : ℕ) : ℝ) :=
        hg_int_N.mono_set (Set.uIcc_subset_uIcc hb_mem Set.right_mem_uIcc)
      have h0b_le : ∫ t in (0 : ℝ)..b, (L - t * w 0) ^ K ≤ ∫ t in (0 : ℝ)..b, g t :=
        intervalIntegral.integral_mono_on hb0 hf_int hg_int_0b hg_mono
      have hbN_nn : 0 ≤ ∫ t in b..((⌊b⌋₊ + 1 : ℕ) : ℝ), g t :=
        intervalIntegral.integral_nonneg hb_le_succ fun t _ ↦ pow_nonneg (le_max_left _ _) K
      have hsum_eq :
          ∫ t in (0 : ℝ)..((⌊b⌋₊ + 1 : ℕ) : ℝ), g t =
            ∑ k ∈ Finset.range (⌊b⌋₊ + 1), (L - (k : ℝ) * w 0) ^ K := by
        have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) := by simp
        rw [h0, ← intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le (⌊b⌋₊ + 1))
          (fun k _ ↦ hg_int_k k)]
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [zero_add, hstep_int k, hterm_eq k hk]
      have hsplit : (∫ t in (0 : ℝ)..b, g t) + ∫ t in b..((⌊b⌋₊ + 1 : ℕ) : ℝ), g t =
          ∫ t in (0 : ℝ)..((⌊b⌋₊ + 1 : ℕ) : ℝ), g t :=
        intervalIntegral.integral_add_adjacent_intervals hg_int_0b hg_int_bN
      linarith
    have hint_val :
        ∫ t in (0 : ℝ)..(L / w 0), (L - t * w 0) ^ K =
          L ^ (K + 1) / (((K + 1 : ℕ) : ℝ) * w 0) := by
      let F : ℝ → ℝ := fun t ↦ -(L - t * w 0) ^ (K + 1) / (((K + 1 : ℕ) : ℝ) * w 0)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (L / w 0),
          HasDerivAt F ((L - t * w 0) ^ K) t := by
        intro t _
        have h0 : HasDerivAt (fun x : ℝ ↦ x * w 0) (1 * w 0) t :=
          (hasDerivAt_id t).mul_const (w 0)
        have h1 : HasDerivAt (fun x : ℝ ↦ L - x * w 0) (-(1 * w 0)) t := h0.const_sub L
        have h2 : HasDerivAt
            (fun x : ℝ ↦ -((L - x * w 0) ^ (K + 1)) * (((((K + 1 : ℕ) : ℝ) * w 0))⁻¹))
            (-(((K + 1 : ℕ) : ℝ) * (L - t * w 0) ^ K * (-(1 * w 0))) *
              (((((K + 1 : ℕ) : ℝ) * w 0))⁻¹)) t :=
          ((h1.pow (K + 1)).neg).mul_const (((((K + 1 : ℕ) : ℝ) * w 0))⁻¹)
        convert h2 using 1
        · ext x; simp [F, div_eq_mul_inv]
        · have hw0 : w 0 ≠ 0 := (hw 0).ne'
          have hK0 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
      have hint : IntervalIntegrable (fun t : ℝ ↦ (L - t * w 0) ^ K) volume 0 (L / w 0) :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      dsimp only [F]
      have hzero : L - (L / w 0) * w 0 = 0 := by
        have hw0 : w 0 ≠ 0 := (hw 0).ne'
        field_simp
        ring
      rw [hzero, zero_pow (Nat.succ_ne_zero K)]
      simp only [neg_zero, zero_div, zero_mul, sub_zero, zero_sub, neg_div, neg_neg]
    calc L ^ (K + 1) / (((K + 1)! : ℝ) * ∏ j, w j)
        = (L ^ (K + 1) / (((K + 1 : ℕ) : ℝ) * w 0)) / D := by
          have hprod : ∏ j : Fin (K + 1), w j = w 0 * ∏ j : Fin K, w' j :=
            Fin.prod_univ_succ w
          rw [hprod, Nat.factorial_succ, Nat.cast_mul]
          dsimp only [D]
          ring
      _ = (∫ t in (0 : ℝ)..(L / w 0), (L - t * w 0) ^ K) / D := by rw [hint_val]
      _ ≤ (∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), (L - (k : ℝ) * w 0) ^ K) / D :=
          div_le_div_of_nonneg_right hint_le_sum hD_pos.le
      _ = ∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), (L - (k : ℝ) * w 0) ^ K / D := by
          rw [Finset.sum_div]
      _ ≤ ∑ k ∈ Finset.range (⌊L / w 0⌋₊ + 1), ((S' k).card : ℝ) :=
          Finset.sum_le_sum hbound_k
      _ ≤ (S.card : ℝ) := hcard_sum

/-- Elementary symmetric-sum lower bound $(M - K Q)^K \le K! \sum_{|I| = K} \prod_{p \in I} f(p)$
when $0 \le f(p) \le Q$ on $P$ and $K Q \le \sum_{p \in P} f(p)$. -/
theorem Nat.factorial_mul_sum_powersetCard_ge (P : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ p ∈ P, 0 ≤ f p) {Q : ℝ} (hQ : ∀ p ∈ P, f p ≤ Q) (hQ0 : 0 ≤ Q) (K : ℕ)
    (hKQ : (K : ℝ) * Q ≤ ∑ p ∈ P, f p) :
    ((∑ p ∈ P, f p) - (K : ℝ) * Q) ^ K ≤
      (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, f p := by
  let M : ℝ := ∑ p ∈ P, f p
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hK_le : (K : ℝ) * Q ≤ M := by
      have hK1 : ((K : ℝ) + 1) * Q ≤ M := by
        simpa [Nat.cast_add, Nat.cast_one] using hKQ
      nlinarith
    have ih' := ih hK_le
    have hM_sub_nn : 0 ≤ M - (K : ℝ) * Q := sub_nonneg.mpr hK_le
    have hM_sub1_nn : 0 ≤ M - ((K + 1 : ℕ) : ℝ) * Q := sub_nonneg.mpr hKQ
    have hsum_step :
        ∑ I ∈ P.powersetCard K, (∏ p ∈ I, f p) * ∑ p ∈ P \ I, f p =
          ((K + 1 : ℕ) : ℝ) * ∑ J ∈ P.powersetCard (K + 1), ∏ p ∈ J, f p := by
      let S := (P.powersetCard K).sigma (fun I ↦ P \ I)
      have hL :
          ∑ I ∈ P.powersetCard K, (∏ p ∈ I, f p) * ∑ p ∈ P \ I, f p =
            ∑ x ∈ S, (∏ p ∈ x.1, f p) * f x.2 := by
        simp only [S, Finset.sum_sigma', Finset.mul_sum]
      have hR :
          ((K + 1 : ℕ) : ℝ) * ∑ J ∈ P.powersetCard (K + 1), ∏ p ∈ J, f p =
            ∑ J ∈ P.powersetCard (K + 1), ∑ _p ∈ J, ∏ q ∈ J, f q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [Finset.mem_powersetCard] at hJ
        simp [Finset.sum_const, nsmul_eq_mul, hJ.2]
      rw [hL, hR]
      symm
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun ⟨J, p⟩ _ ↦ ⟨J.erase p, p⟩) ?_ ?_ ?_ ?_
      · rintro ⟨J, p⟩ hJp
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hJp
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
        refine ⟨⟨(Finset.erase_subset p J).trans hJp.1.1, ?_⟩,
          hJp.1.1 hJp.2, Finset.notMem_erase p J⟩
        rw [Finset.card_erase_of_mem hJp.2, hJp.1.2, Nat.add_sub_cancel]
      · rintro ⟨J₁, p₁⟩ h1 ⟨J₂, p₂⟩ h2 heq
        rw [Finset.mem_sigma] at h1 h2
        have hp : p₁ = p₂ := by simpa using congrArg Sigma.snd heq
        subst hp
        have hJ : J₁.erase p₁ = J₂.erase p₁ := by
          simpa using congrArg Sigma.fst heq
        have hJ' : insert p₁ (J₁.erase p₁) = insert p₁ (J₂.erase p₁) := by rw [hJ]
        rw [Finset.insert_erase h1.2, Finset.insert_erase h2.2] at hJ'
        exact Sigma.ext hJ' HEq.rfl
      · rintro ⟨I, p⟩ hIp
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hIp
        refine ⟨⟨insert p I, p⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hIp.2.1, hIp.1.1⟩, ?_⟩,
            Finset.mem_insert_self p I⟩
          rw [Finset.card_insert_of_notMem hIp.2.2, hIp.1.2]
        · ext1
          · exact Finset.erase_insert hIp.2.2
          · rfl
      · rintro ⟨J, p⟩ hJp
        rw [Finset.mem_sigma] at hJp
        simp only []
        rw [mul_comm, ← Finset.mul_prod_erase J f hJp.2]
    have hsdiff_ge : ∀ I ∈ P.powersetCard K, M - (K : ℝ) * Q ≤ ∑ p ∈ P \ I, f p := by
      intro I hI
      rw [Finset.mem_powersetCard] at hI
      have hI_sum : ∑ p ∈ I, f p ≤ (K : ℝ) * Q := by
        calc ∑ p ∈ I, f p
            ≤ ∑ _p ∈ I, Q := Finset.sum_le_sum fun p hp ↦ hQ p (hI.1 hp)
          _ = (K : ℝ) * Q := by simp [Finset.sum_const, nsmul_eq_mul, hI.2]
      have hadd := Finset.sum_sdiff hI.1 (f := f)
      dsimp only [M]
      linarith
    have hprod_nn : ∀ I ∈ P.powersetCard K, 0 ≤ ∏ p ∈ I, f p := fun I hI ↦
      Finset.prod_nonneg fun p hp ↦ hf0 p ((Finset.mem_powersetCard.mp hI).1 hp)
    calc (M - ((K + 1 : ℕ) : ℝ) * Q) ^ (K + 1)
        ≤ (M - (K : ℝ) * Q) ^ (K + 1) := by
          refine pow_le_pow_left₀ hM_sub1_nn ?_ (K + 1)
          have hK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; rfl
          rw [hK1, add_mul, one_mul]
          linarith
      _ = (M - (K : ℝ) * Q) ^ K * (M - (K : ℝ) * Q) := pow_succ _ K
      _ ≤ ((K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, f p) * (M - (K : ℝ) * Q) :=
          mul_le_mul_of_nonneg_right ih' hM_sub_nn
      _ = (K ! : ℝ) * ∑ I ∈ P.powersetCard K, (∏ p ∈ I, f p) * (M - (K : ℝ) * Q) := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ (K ! : ℝ) * ∑ I ∈ P.powersetCard K, (∏ p ∈ I, f p) * ∑ p ∈ P \ I, f p := by
          gcongr with I hI
          · exact hprod_nn I hI
          · exact hsdiff_ge I hI
      _ = (K ! : ℝ) * (((K + 1 : ℕ) : ℝ) * ∑ J ∈ P.powersetCard (K + 1), ∏ p ∈ J, f p) := by
          rw [hsum_step]
      _ = ((K + 1)! : ℝ) * ∑ J ∈ P.powersetCard (K + 1), ∏ p ∈ J, f p := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring

/-- Specialization of `Nat.card_simplex_piFinset_ge` to prime-logarithm weights on `I`. -/
theorem Nat.prod_log_le_rpow_sum_of_simplex {I : Finset ℕ} (hI : ∀ p ∈ I, p.Prime)
    {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (hN : ∀ p ∈ I, L / Real.log (p : ℝ) ≤ (N : ℝ)) :
    L ^ I.card / ((I.card ! : ℝ) * ∏ p ∈ I, Real.log (p : ℝ)) ≤
      (((I.pi fun _ ↦ Finset.range (N + 1)).filter
        (fun a ↦ ∑ p ∈ I.attach, (a p.1 p.2 : ℝ) * Real.log (p.1 : ℝ) ≤ L)).card : ℝ) := by
  let eqv : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let w : Fin I.card → ℝ := fun j ↦ Real.log ((eqv j).1 : ℝ)
  have hw : ∀ j, 0 < w j := fun j ↦ by
    have hp : ((eqv j).1).Prime := hI (eqv j).1 (eqv j).2
    exact Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hN' : ∀ j, L / w j ≤ (N : ℝ) := fun j ↦ hN (eqv j).1 (eqv j).2
  have hsimplex := card_simplex_piFinset_ge I.card w hw hL N hN'
  have hprod_eq : ∏ j : Fin I.card, w j = ∏ p ∈ I, Real.log (p : ℝ) := by
    have h1 : ∏ j : Fin I.card, w j = ∏ p : I, Real.log (p.1 : ℝ) :=
      Equiv.prod_comp eqv (fun p : I ↦ Real.log (p.1 : ℝ))
    rw [h1, Finset.prod_coe_sort I (fun p ↦ Real.log (p : ℝ))]
  let S₁ := (Fintype.piFinset fun _ : Fin I.card ↦ Finset.range (N + 1)).filter
    (fun a ↦ ∑ j, (a j : ℝ) * w j ≤ L)
  let S₂ := (I.pi fun _ ↦ Finset.range (N + 1)).filter
    (fun a ↦ ∑ p ∈ I.attach, (a p.1 p.2 : ℝ) * Real.log (p.1 : ℝ) ≤ L)
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun a _ p hp ↦ a (eqv.symm ⟨p, hp⟩)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
      rw [Finset.mem_filter, Finset.mem_pi]
      refine ⟨fun p hp ↦ ha.1 (eqv.symm ⟨p, hp⟩), ?_⟩
      have hsum :
          ∑ p ∈ I.attach, (a (eqv.symm ⟨p.1, p.2⟩) : ℝ) * Real.log (p.1 : ℝ) =
            ∑ j : Fin I.card, (a j : ℝ) * w j := by
        have h1 :
            ∑ p ∈ I.attach, (a (eqv.symm ⟨p.1, p.2⟩) : ℝ) * Real.log (p.1 : ℝ) =
              ∑ p : I, (a (eqv.symm p) : ℝ) * Real.log (p.1 : ℝ) :=
          rfl
        rw [h1]
        simpa [w] using
          (Equiv.sum_comp eqv
            (fun p : I ↦ (a (eqv.symm p) : ℝ) * Real.log (p.1 : ℝ))).symm
      rw [hsum]
      exact ha.2
    · intro a₁ _ a₂ _ h
      funext j
      have h' := congrFun (congrFun h (eqv j).1) (eqv j).2
      simpa using h'
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_pi] at hb
      refine ⟨fun j ↦ b (eqv j).1 (eqv j).2, ?_, ?_⟩
      · rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun j ↦ hb.1 (eqv j).1 (eqv j).2, ?_⟩
        have hsum :
            ∑ j : Fin I.card, (b (eqv j).1 (eqv j).2 : ℝ) * w j =
              ∑ p ∈ I.attach, (b p.1 p.2 : ℝ) * Real.log (p.1 : ℝ) := by
          exact Equiv.sum_comp eqv (fun p : I ↦ (b p.1 p.2 : ℝ) * Real.log (p.1 : ℝ))
        rw [hsum]
        exact hb.2
      · funext p hp
        simp
  rw [hprod_eq] at hsimplex
  rw [← hcard_eq]
  exact hsimplex

/-- Telescoping bound $\sum_{z < n \le M} 1 / n^2 \le 2 / z$ for $1 \le z$. -/
theorem Nat.sum_Ioi_inv_sq_le_two_div {z : ℝ} (hz : 1 ≤ z) (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ ↦ z < (n : ℝ)), (1 / (n : ℝ) ^ 2) ≤ 2 / z := by
  let a : ℕ := ⌊z⌋₊
  have ha1 : 1 ≤ a := (Nat.one_le_floor_iff z).mpr hz
  have hz0 : 0 ≤ z := by linarith
  have hsub : (Finset.Icc 1 M).filter (fun n : ℕ ↦ z < (n : ℝ)) ⊆ Finset.Ioc a (max a M) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Ioc]
    have ha_lt : a < n := (Nat.floor_lt hz0).mpr (hn.2 : z < (n : ℝ))
    exact ⟨ha_lt, le_max_of_le_right hn.1.2⟩
  have h1 : ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ ↦ z < (n : ℝ)), (1 / (n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Ioc a (max a M), (1 / (n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have h2 : ∑ n ∈ Finset.Ioc a (max a M), (1 / (n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Ioc a (max a M), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact Nat.cast_pos.mpr this
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hdiff]
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    refine one_div_le_one_div_of_le hden_pos ?_
    rw [sq]
    nlinarith
  have htele :
      ∑ n ∈ Finset.Ioc a (max a M), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (a : ℝ) - 1 / ((max a M : ℕ) : ℝ) := by
    let D := max a M - a
    have hbij : Finset.Ioc a (max a M) = (Finset.range D).image (fun j ↦ a + j + 1) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range, D]
      constructor
      · rintro ⟨han, hnM⟩
        refine ⟨n - a - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hbij, Finset.sum_image]
    · have hcongr :
          ∑ j ∈ Finset.range D, (1 / ((a + j + 1 - 1 : ℕ) : ℝ) - 1 / ((a + j + 1 : ℕ) : ℝ)) =
            ∑ j ∈ Finset.range D,
              (1 / ((a + j : ℕ) : ℝ) - 1 / ((a + (j + 1) : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have he1 : a + j + 1 - 1 = a + j := by omega
        have he2 : a + j + 1 = a + (j + 1) := by omega
        rw [he1, he2]
      rw [hcongr, Finset.sum_range_sub' (fun j ↦ (1 / ((a + j : ℕ) : ℝ))) D]
      have hmax : a + D = max a M := by dsimp only [D]; omega
      rw [Nat.add_zero, hmax]
    · intro x _ y _ hxy
      dsimp only at hxy
      omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hz_le_succ : z ≤ (a : ℝ) + 1 := (Nat.lt_floor_add_one z).le
  have h12 : (1 / (a : ℝ) : ℝ) ≤ 2 / z := by
    have : z ≤ 2 * (a : ℝ) := by
      have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha1
      linarith
    rw [div_le_div_iff₀ ha_pos (by linarith)]
    linarith
  have hM_nn : (0 : ℝ) ≤ 1 / ((max a M : ℕ) : ℝ) := by positivity
  linarith [h1, h2, htele]




end Papers.arxiv_2401_10497

end

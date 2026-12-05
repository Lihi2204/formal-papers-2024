module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2409_19129.Asymptotics
public import Papers.arxiv_2409_19129.BSFModel
public import Papers.arxiv_2409_19129.GaussianChernoff
public import Papers.arxiv_2409_19129.PairwiseTails
public import Papers.arxiv_2409_19129.SingleRatio

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Known-`K` Misclassification Rate Bounds (`arXiv:2409.19129`)

This module formalizes the deterministic and expected permutation-invariant Hamming
misclassification rate bounds under known cluster count `K_{0,n}` for the Bayesian Spanning Forest
(BSF) model and its Gaussian-mixture specialization from Yu Zheng, Leo L. Duan, and Arkaprava Roy,
*"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning
Forest"* (`arXiv:2409.19129`, `CC0 1.0`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19129.bsfExpectedHamming_le_of_ratio_bounds`: finite-`n`, fixed-`K`
  deterministic expected Hamming bound `≤ (ε / γ) * (K₀ + 1) ^ n` valid uniformly across all
  `1 ≤ K₀ ≤ n` without requiring Assumption 2.
* `Papers.arxiv_2409_19129.bsfExpectedHamming_le_of_pairwiseDistanceEvent`: Gaussian-BSF
  finite-`n` deterministic bound on `pairwiseDistanceEvent`.
* `Papers.arxiv_2409_19129.expectedHamming_asympLe_general` and
  `Papers.arxiv_2409_19129.expectedHamming_asympLe_gaussianBSF`: Lemma 3.6 (`lem:mis_rate`)
  asymptotic posterior expected Hamming bounds for general and Gaussian-BSF kernels.
* `Papers.arxiv_2409_19129.expectedHamming_rate_bound_gaussianBSF`: Theorem 3.7
  (`thm:expected_misclass_rate_bound`) oracle-expected misclassification rate bound.
* `Papers.arxiv_2409_19129.expectedHamming_rate_gaussian_mixture_explicit` and
  `Papers.arxiv_2409_19129.expectedHamming_rate_gaussian_mixture`: Theorem 4.5
  (`thm:mis_class_for_Gaussian`) exponential `SNR^2` misclassification rate for Gaussian mixtures
  on `EuclideanSpace ℝ (Fin (p n))`.
* `Papers.arxiv_2409_19129.misclassificationRate_gaussian_witness`: concrete two-cluster
  Gaussian mixture witness on `EuclideanSpace ℝ (Fin 1)` verifying joint non-vacuity of Theorems
  3.7 and 4.5.

## Source correspondence

`main_bj.tex` (`arXiv:2409.19129`, `CC0 1.0`):
* Section 3.3 (`L600–611`) and Section S2 (`L1705–1723`, Lemma 3.6, `lem:mis_rate`):
  `bsfExpectedHamming_le_of_ratio_bounds`, `bsfExpectedHamming_le_of_pairwiseDistanceEvent`,
  `expectedHamming_asympLe_general`, `expectedHamming_asympLe_gaussianBSF`.
* Section 3.3 (`L615–622`) and Section S2 (`L1726–1736`, Theorem 3.7,
  `thm:expected_misclass_rate_bound`): `expectedHamming_rate_bound_gaussianBSF`.
* Section 4.2 (`L744–757`) and Section S2 (`L1887–1903`, Theorem 4.5,
  `thm:mis_class_for_Gaussian`): `expectedHamming_rate_gaussian_mixture_explicit`,
  `expectedHamming_rate_gaussian_mixture`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2409_19129

/-! ### 1. Deterministic Finite-`n` Fixed-`K` Expected Hamming Bounds -/

section DeterministicFixedK

private theorem nat_cube_le_three_pow {n : ℕ} (hn : 3 ≤ n) : n ^ 3 ≤ 3 ^ n := by
  refine Nat.le_induction (by decide) (fun k hk ih ↦ ?_) n hn
  have hsq : k ^ 2 = k * k := by ring
  have hcube : k ^ 3 = k * k ^ 2 := by ring
  have hexp : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
  have hstep : (k + 1) ^ 3 ≤ 3 * k ^ 3 := by nlinarith
  calc (k + 1) ^ 3 ≤ 3 * k ^ 3 := hstep
    _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
    _ = 3 ^ (k + 1) := by rw [pow_succ']

private theorem finpartition_parts_eq_singleton_univ {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P.parts.card = 1) :
    P.parts = {Finset.univ} := by
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hP
  have hsup := P.sup_parts
  rw [hB, Finset.sup_singleton, id_eq] at hsup
  rw [hB, hsup]

private theorem finpartition_parts_eq_singletons {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P.parts.card = n) :
    P.parts = Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
  have hsum : ∑ A ∈ P.parts, A.card = ∑ _A ∈ P.parts, 1 := by
    rw [P.sum_card_parts, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul,
      mul_one, hP]
  have hcard1 : ∀ A ∈ P.parts, A.card = 1 := fun A hA ↦
    ((Finset.sum_eq_sum_iff_of_le fun B hB ↦ (P.nonempty_of_mem_parts hB).card_pos).mp
      hsum.symm A hA).symm
  ext A
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hA
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hcard1 A hA)
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    have hmem : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hcard1 (P.part i) hmem)
    have hij : i = j := Finset.mem_singleton.mp (hj ▸ P.mem_part (Finset.mem_univ i))
    rw [hij, ← hj]
    exact hmem

private theorem erase_fixedK_eq_empty_of_extreme {n : ℕ} (hn : 1 ≤ n)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    (hExt : P₀.parts.card = 1 ∨ P₀.parts.card = n) :
    ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
      (fun P ↦ P.parts.card = P₀.parts.card)).erase P₀ = ∅ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
  have hcard : P.parts.card = P₀.parts.card := (Finset.mem_filter.mp hmem).2
  apply hne
  rcases hExt with h1 | hn'
  · exact Finpartition.ext
      ((finpartition_parts_eq_singleton_univ (hcard.trans h1)).trans
        (finpartition_parts_eq_singleton_univ h1).symm)
  · exact Finpartition.ext
      ((finpartition_parts_eq_singletons (hcard.trans hn')).trans
        (finpartition_parts_eq_singletons hn').symm)

private theorem half_le_exp_neg_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 4 := by
    rw [sq, ← Real.exp_add]
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h1]
    linarith [Real.exp_one_lt_d9]
  have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hinv : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hlt2.le
  rw [← one_div, ← Real.exp_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hinv
  exact hinv

private theorem uniform_bracket_le_one {C : ℝ} (hC : 0 < C) {n K₀ : ℕ} (hn3 : 3 ≤ n)
    (hK₀_pos : 1 ≤ K₀)
    (hB1 : 2 * Real.exp 1 * C ≤ Real.sqrt n)
    (hB2 : 3840 * Real.exp (1 + C) ≤ Real.sqrt n) :
    (n : ℝ) ^ 2 * Real.exp 1 * (C ^ K₀ / (K₀.factorial : ℝ)) *
      ((K₀ : ℝ) / ((K₀ : ℝ) + 1)) ^ n ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
  have hK₀_real : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
  have hbracket :
      (n : ℝ) ^ 2 * Real.exp 1 * (C ^ K₀ / (K₀.factorial : ℝ)) *
        ((K₀ : ℝ) / ((K₀ : ℝ) + 1)) ^ n ≤
        (n : ℝ) ^ 2 * Real.exp (1 + C) * Real.exp (-Real.sqrt n / 2) := by
    rcases le_or_gt (K₀ : ℝ) (Real.sqrt n) with hsmallK | hbigK
    · have hfac : C ^ K₀ / (K₀.factorial : ℝ) ≤ Real.exp C :=
        Real.pow_div_factorial_le_exp C hC.le K₀
      have hbase : (K₀ : ℝ) / ((K₀ : ℝ) + 1) ≤ Real.exp (-1 / ((K₀ : ℝ) + 1)) := by
        have h1 := Real.add_one_le_exp (-1 / ((K₀ : ℝ) + 1))
        have heq : -1 / ((K₀ : ℝ) + 1) + 1 = (K₀ : ℝ) / ((K₀ : ℝ) + 1) := by
          field_simp
          ring
        rwa [heq] at h1
      have hpow : ((K₀ : ℝ) / ((K₀ : ℝ) + 1)) ^ n ≤ Real.exp (-Real.sqrt n / 2) := by
        calc ((K₀ : ℝ) / ((K₀ : ℝ) + 1)) ^ n
            ≤ (Real.exp (-1 / ((K₀ : ℝ) + 1))) ^ n :=
              pow_le_pow_left₀ (by positivity) hbase n
          _ = Real.exp ((n : ℝ) * (-1 / ((K₀ : ℝ) + 1))) := (Real.exp_nat_mul _ n).symm
          _ ≤ Real.exp (-Real.sqrt n / 2) := by
              refine Real.exp_le_exp.mpr ?_
              have hden : (K₀ : ℝ) + 1 ≤ 2 * Real.sqrt n := by linarith
              have hdiv : Real.sqrt n / 2 ≤ (n : ℝ) / ((K₀ : ℝ) + 1) := by
                rw [div_le_div_iff₀ (by norm_num) (by positivity)]
                have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
                nlinarith
              have hsimp : (n : ℝ) * (-1 / ((K₀ : ℝ) + 1)) = -((n : ℝ) / ((K₀ : ℝ) + 1)) := by
                ring
              linarith
      have h1 : (n : ℝ) ^ 2 * Real.exp 1 * (C ^ K₀ / (K₀.factorial : ℝ)) ≤
          (n : ℝ) ^ 2 * Real.exp (1 + C) := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
      exact mul_le_mul h1 hpow (by positivity) (by positivity)
    · have hpow1 : ((K₀ : ℝ) / ((K₀ : ℝ) + 1)) ^ n ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        rw [div_le_one (by positivity)]
        linarith
      have hfacK : (K₀ : ℝ) ^ K₀ / (K₀.factorial : ℝ) ≤ (Real.exp 1) ^ K₀ := by
        calc (K₀ : ℝ) ^ K₀ / (K₀.factorial : ℝ)
            ≤ Real.exp (K₀ : ℝ) := Real.pow_div_factorial_le_exp (K₀ : ℝ) hK₀_real.le K₀
          _ = (Real.exp 1) ^ K₀ := by rw [← Real.exp_nat_mul, mul_one]
      have hratio : Real.exp 1 * C / (K₀ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hK₀_real (by norm_num)]
        linarith
      have hfac : C ^ K₀ / (K₀.factorial : ℝ) ≤ Real.exp (-Real.sqrt n / 2) := by
        calc C ^ K₀ / (K₀.factorial : ℝ)
            = (C / (K₀ : ℝ)) ^ K₀ * ((K₀ : ℝ) ^ K₀ / (K₀.factorial : ℝ)) := by
              rw [div_pow, div_mul_div_comm, mul_comm (C ^ K₀), mul_div_mul_left _ _
                (pow_pos hK₀_real K₀).ne']
          _ ≤ (C / (K₀ : ℝ)) ^ K₀ * (Real.exp 1) ^ K₀ :=
              mul_le_mul_of_nonneg_left hfacK (by positivity)
          _ = (Real.exp 1 * C / (K₀ : ℝ)) ^ K₀ := by
              rw [← mul_pow]
              congr 1
              ring
          _ ≤ (1 / 2 : ℝ) ^ K₀ := pow_le_pow_left₀ (by positivity) hratio K₀
          _ ≤ (Real.exp (-1 / 2 : ℝ)) ^ K₀ :=
              pow_le_pow_left₀ (by norm_num) half_le_exp_neg_half K₀
          _ = Real.exp ((K₀ : ℝ) * (-1 / 2)) := (Real.exp_nat_mul _ K₀).symm
          _ ≤ Real.exp (-Real.sqrt n / 2) := Real.exp_le_exp.mpr (by linarith)
      have hexpC : Real.exp 1 ≤ Real.exp (1 + C) := Real.exp_le_exp.mpr (by linarith)
      calc (n : ℝ) ^ 2 * Real.exp 1 * (C ^ K₀ / (K₀.factorial : ℝ)) *
              ((K₀ : ℝ) / ((K₀ : ℝ) + 1)) ^ n
          ≤ (n : ℝ) ^ 2 * Real.exp 1 * (C ^ K₀ / (K₀.factorial : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = (n : ℝ) ^ 2 * Real.exp 1 * (C ^ K₀ / (K₀.factorial : ℝ)) := mul_one _
        _ ≤ (n : ℝ) ^ 2 * Real.exp (1 + C) * Real.exp (-Real.sqrt n / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexpC (by positivity)) hfac
              (by positivity) (by positivity)
  refine hbracket.trans ?_
  have h5 : (Real.sqrt n / 2) ^ 5 / ((5 : ℕ).factorial : ℝ) ≤ Real.exp (Real.sqrt n / 2) :=
    Real.pow_div_factorial_le_exp (Real.sqrt n / 2) (by positivity) 5
  have h5_eq : (Real.sqrt n / 2) ^ 5 / ((5 : ℕ).factorial : ℝ) =
      (n : ℝ) ^ 2 * Real.sqrt n / 3840 := by
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hpow5 : Real.sqrt n ^ 5 = (n : ℝ) ^ 2 * Real.sqrt n := by
      calc Real.sqrt n ^ 5 = (Real.sqrt n ^ 2) ^ 2 * Real.sqrt n := by ring
        _ = (n : ℝ) ^ 2 * Real.sqrt n := by rw [hsq]
    rw [div_pow, hpow5]
    norm_num [Nat.factorial]
    ring
  rw [h5_eq] at h5
  have hle_exp : (n : ℝ) ^ 2 * Real.exp (1 + C) ≤ Real.exp (Real.sqrt n / 2) := by
    have h1 : (n : ℝ) ^ 2 * Real.exp (1 + C) ≤ (n : ℝ) ^ 2 * Real.sqrt n / 3840 := by
      have : Real.exp (1 + C) ≤ Real.sqrt n / 3840 := by linarith
      calc (n : ℝ) ^ 2 * Real.exp (1 + C)
          ≤ (n : ℝ) ^ 2 * (Real.sqrt n / 3840) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (n : ℝ) ^ 2 * Real.sqrt n / 3840 := by ring
    exact h1.trans h5
  calc (n : ℝ) ^ 2 * Real.exp (1 + C) * Real.exp (-Real.sqrt n / 2)
      ≤ Real.exp (Real.sqrt n / 2) * Real.exp (-Real.sqrt n / 2) :=
        mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
    _ = 1 := by
        rw [← Real.exp_add]
        have : Real.sqrt n / 2 + -Real.sqrt n / 2 = 0 := by ring
        rw [this, Real.exp_zero]

private theorem bsfExpectedHamming_le_of_ratio_bounds_of_small {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
      (r : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (δ lam ε γ : ℝ),
      0 < δ → 0 < lam → 0 < ε → 0 < γ →
      (n : ℝ) * ε / γ ≤ 1 →
      (∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ) →
      (∀ s t, f s t = f t s) →
      (∀ s t, s ≠ t → 0 ≤ f s t) →
      (∀ s t, ¬ sameClusterPartition P₀ s t → f s t ≤ ε) →
      (∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) →
      bsfExpectedHamming r f lam P₀ ≤ (ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n := by
  let C : ℝ := C₂ / C₁
  have hC : 0 < C := div_pos hC₂ hC₁
  let B : ℝ := max (2 * Real.exp 1 * C) (3840 * Real.exp (1 + C))
  have hB_nonneg : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  refine ⟨max 3 (Nat.ceil (B ^ 2)), fun n hn P₀ r f δ lam ε γ hδ hlam hε hγ hsmall hr hf_symm
      hf_nonneg h_between h_within ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hBsq : B ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil (B ^ 2)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  have hB_le : B ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq hB_nonneg]
    exact Real.sqrt_le_sqrt hBsq
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1
  rcases le_or_gt (n : ℝ) ((ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n) with htriv | hlt
  · have hle := bsfExpectedHamming_le_card hlam.le hr_nonneg hf_symm hf_nonneg P₀
    rw [Fintype.card_fin] at hle
    exact hle.trans htriv
  · have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hw₀ : 0 < bsfUnnormWeight r f lam P₀ :=
      bsfUnnormWeight_pos_of_within_pos hC₁ hδ hlam hγ (fun i ↦ (hr i).1) hf_symm h_within
    have hsum_bound :=
      bsfExpectedHamming_le_card_mul_sum_ratio hlam.le hr_nonneg hf_symm hf_nonneg hw₀
    rw [Fintype.card_fin] at hsum_bound
    have hK₀_pos : 1 ≤ P₀.parts.card :=
      Finset.card_pos.mpr ⟨P₀.part ⟨0, by omega⟩, P₀.part_mem.mpr (Finset.mem_univ _)⟩
    have hK₀_le_n : P₀.parts.card ≤ n := by
      simpa [Finset.card_univ] using P₀.card_parts_le_card
    by_cases hExt : P₀.parts.card = 1 ∨ P₀.parts.card = n
    · have hempty := erase_fixedK_eq_empty_of_extreme (by omega) hExt
      rw [hempty, Finset.sum_empty, mul_zero] at hsum_bound
      exact hsum_bound.trans (by positivity)
    · push Not at hExt
      have hK₀_ge2 : 2 ≤ P₀.parts.card := by omega
      have h3pow : (3 : ℝ) ^ n ≤ ((P₀.parts.card : ℝ) + 1) ^ n := by
        refine pow_le_pow_left₀ (by norm_num) ?_ n
        have : (2 : ℝ) ≤ (P₀.parts.card : ℝ) := Nat.cast_le.mpr hK₀_ge2
        linarith
      have hlt3 : (ε / γ) * (3 : ℝ) ^ n < (n : ℝ) :=
        (mul_le_mul_of_nonneg_left h3pow (div_nonneg hε.le hγ.le)).trans_lt hlt
      have hcube : (n : ℝ) ^ 3 ≤ (3 : ℝ) ^ n := by
        exact_mod_cast nat_cube_le_three_pow hn3
      have hexp_arg : ((P₀.parts.card - 1 : ℕ) : ℝ) * ((n : ℝ) * ε / γ) ≤ 1 := by
        have hK1 : ((P₀.parts.card - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.sub_le P₀.parts.card 1).trans hK₀_le_n
        have h1 : ((P₀.parts.card - 1 : ℕ) : ℝ) * ((n : ℝ) * ε / γ) ≤ (n : ℝ) ^ 2 * (ε / γ) := by
          calc ((P₀.parts.card - 1 : ℕ) : ℝ) * ((n : ℝ) * ε / γ)
              ≤ (n : ℝ) * ((n : ℝ) * ε / γ) :=
                mul_le_mul_of_nonneg_right hK1 (by positivity)
            _ = (n : ℝ) ^ 2 * (ε / γ) := by ring
        have h2 : (n : ℝ) ^ 2 * (ε / γ) ≤ 1 := by
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
          have hmul : (n : ℝ) ^ 2 * (ε / γ) * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ n := by
            calc (n : ℝ) ^ 2 * (ε / γ) * (3 : ℝ) ^ n
                = (n : ℝ) ^ 2 * ((ε / γ) * (3 : ℝ) ^ n) := by ring
              _ ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
                mul_le_mul_of_nonneg_left hlt3.le (by positivity)
              _ = (n : ℝ) ^ 3 := by ring
              _ ≤ (3 : ℝ) ^ n := hcube
          nlinarith
        exact h1.trans h2
      let S := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
        (fun P ↦ P.parts.card = P₀.parts.card)
      have hterm : ∀ P ∈ S.erase P₀,
          bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
            C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1 := fun P hP ↦ by
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
        have hcard : P.parts.card = P₀.parts.card := (Finset.mem_filter.mp hmem).2
        have hfix := bsfUnnormWeight_div_le_fixedK hcard hne hC₁ hδ hlam hε hγ
          (by simpa [Fintype.card_fin] using hsmall) hr hf_symm hf_nonneg h_between h_within
        rw [Fintype.card_fin] at hfix
        exact hfix.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity))
      have hcard_S : ((S.erase P₀).card : ℝ) ≤
          (P₀.parts.card : ℝ) ^ n / (P₀.parts.card.factorial : ℝ) := by
        have hle_er : (S.erase P₀).card ≤ S.card := Finset.card_erase_le
        have hfac_le : P₀.parts.card.factorial * S.card ≤ P₀.parts.card ^ n := by
          simpa [S, Fintype.card_fin] using
            LabeledPartition.factorial_mul_card_finpartition_le_pow (Fin n) P₀.parts.card
        have hfac_real : (P₀.parts.card.factorial : ℝ) * (S.card : ℝ) ≤
            (P₀.parts.card : ℝ) ^ n := by exact_mod_cast hfac_le
        have hfac_pos : (0 : ℝ) < (P₀.parts.card.factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        calc ((S.erase P₀).card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hle_er
          _ ≤ (P₀.parts.card : ℝ) ^ n / (P₀.parts.card.factorial : ℝ) :=
              (le_div_iff₀ hfac_pos).mpr (by linarith)
      have hbr := uniform_bracket_le_one hC hn3 hK₀_pos
        ((le_max_left _ _).trans hB_le) ((le_max_right _ _).trans hB_le)
      have hsum_le :
          ∑ P ∈ S.erase P₀, bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
            ((P₀.parts.card : ℝ) ^ n / (P₀.parts.card.factorial : ℝ)) *
              (C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1) := by
        calc ∑ P ∈ S.erase P₀, bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀
            ≤ ∑ _P ∈ S.erase P₀, (C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1) :=
              Finset.sum_le_sum hterm
          _ = ((S.erase P₀).card : ℝ) *
                (C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((P₀.parts.card : ℝ) ^ n / (P₀.parts.card.factorial : ℝ)) *
                (C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1) :=
              mul_le_mul_of_nonneg_right hcard_S (by positivity)
      have halg :
          (n : ℝ) * (((P₀.parts.card : ℝ) ^ n / (P₀.parts.card.factorial : ℝ)) *
              (C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1)) =
            (ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n *
              ((n : ℝ) ^ 2 * Real.exp 1 * (C ^ P₀.parts.card / (P₀.parts.card.factorial : ℝ)) *
                ((P₀.parts.card : ℝ) / ((P₀.parts.card : ℝ) + 1)) ^ n) := by
        have hpos1 : ((P₀.parts.card : ℝ) + 1) ^ n ≠ 0 := by positivity
        have hdiv : ((P₀.parts.card : ℝ) + 1) ^ n *
            ((P₀.parts.card : ℝ) / ((P₀.parts.card : ℝ) + 1)) ^ n = (P₀.parts.card : ℝ) ^ n := by
          rw [div_pow, mul_div_cancel₀ _ hpos1]
        have hfac_ne : (P₀.parts.card.factorial : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        calc (n : ℝ) * (((P₀.parts.card : ℝ) ^ n / (P₀.parts.card.factorial : ℝ)) *
                (C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1))
            = (ε / γ) * (P₀.parts.card : ℝ) ^ n *
                ((n : ℝ) ^ 2 * Real.exp 1 *
                  (C ^ P₀.parts.card / (P₀.parts.card.factorial : ℝ))) := by
              field_simp [hfac_ne, hγ.ne']
          _ = (ε / γ) * (((P₀.parts.card : ℝ) + 1) ^ n *
                ((P₀.parts.card : ℝ) / ((P₀.parts.card : ℝ) + 1)) ^ n) *
                ((n : ℝ) ^ 2 * Real.exp 1 *
                  (C ^ P₀.parts.card / (P₀.parts.card.factorial : ℝ))) := by rw [← hdiv]
          _ = (ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n *
                ((n : ℝ) ^ 2 * Real.exp 1 * (C ^ P₀.parts.card / (P₀.parts.card.factorial : ℝ)) *
                  ((P₀.parts.card : ℝ) / ((P₀.parts.card : ℝ) + 1)) ^ n) := by ring
      calc bsfExpectedHamming r f lam P₀
          ≤ (n : ℝ) * ∑ P ∈ S.erase P₀,
              bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ := hsum_bound
        _ ≤ (n : ℝ) * (((P₀.parts.card : ℝ) ^ n / (P₀.parts.card.factorial : ℝ)) *
              (C ^ P₀.parts.card * ((n : ℝ) * ε / γ) * Real.exp 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
        _ = (ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n *
              ((n : ℝ) ^ 2 * Real.exp 1 * (C ^ P₀.parts.card / (P₀.parts.card.factorial : ℝ)) *
                ((P₀.parts.card : ℝ) / ((P₀.parts.card : ℝ) + 1)) ^ n) := halg
        _ ≤ (ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n * 1 :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = (ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n := mul_one _

/-- Deterministic finite-`n`, fixed-`K` posterior expected Hamming bound: for `n ≥ N₀(C₁, C₂)`
and any partition `P₀` of `Fin n` (uniformly in `1 ≤ P₀.parts.card ≤ n` without Assumption 2),
`bsfExpectedHamming r f lam P₀ ≤ (ε / γ) * (P₀.parts.card + 1) ^ n`. -/
theorem bsfExpectedHamming_le_of_ratio_bounds {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
      (r : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (δ lam ε γ : ℝ),
      0 < δ → 0 < lam → 0 < ε → 0 < γ →
      (∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ) →
      (∀ s t, f s t = f t s) →
      (∀ s t, s ≠ t → 0 ≤ f s t) →
      (∀ s t, ¬ sameClusterPartition P₀ s t → f s t ≤ ε) →
      (∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) →
      bsfExpectedHamming r f lam P₀ ≤ (ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n := by
  obtain ⟨N₁, hN₁⟩ := bsfExpectedHamming_le_of_ratio_bounds_of_small hC₁ hC₂
  refine ⟨max 3 N₁, fun n hn P₀ r f δ lam ε γ hδ hlam hε hγ hr hf_symm hf_nonneg h_between
      h_within ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1
  rcases le_or_gt (n : ℝ) ((ε / γ) * ((P₀.parts.card : ℝ) + 1) ^ n) with htriv | hlt
  · have hle := bsfExpectedHamming_le_card hlam.le hr_nonneg hf_symm hf_nonneg P₀
    rw [Fintype.card_fin] at hle
    exact hle.trans htriv
  · have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hK₀_pos : 1 ≤ P₀.parts.card :=
      Finset.card_pos.mpr ⟨P₀.part ⟨0, by omega⟩, P₀.part_mem.mpr (Finset.mem_univ _)⟩
    have hK₀_le_n : P₀.parts.card ≤ n := by
      simpa [Finset.card_univ] using P₀.card_parts_le_card
    by_cases hExt : P₀.parts.card = 1 ∨ P₀.parts.card = n
    · have hw₀ : 0 < bsfUnnormWeight r f lam P₀ :=
        bsfUnnormWeight_pos_of_within_pos hC₁ hδ hlam hγ (fun i ↦ (hr i).1) hf_symm h_within
      have hsum :=
        bsfExpectedHamming_le_card_mul_sum_ratio hlam.le hr_nonneg hf_symm hf_nonneg hw₀
      rw [erase_fixedK_eq_empty_of_extreme (by omega) hExt, Finset.sum_empty, mul_zero] at hsum
      exact hsum.trans (by positivity)
    · push Not at hExt
      have hK₀_ge2 : 2 ≤ P₀.parts.card := by omega
      have h3pow : (3 : ℝ) ^ n ≤ ((P₀.parts.card : ℝ) + 1) ^ n := by
        refine pow_le_pow_left₀ (by norm_num) ?_ n
        have : (2 : ℝ) ≤ (P₀.parts.card : ℝ) := Nat.cast_le.mpr hK₀_ge2
        linarith
      have hlt3 : (ε / γ) * (3 : ℝ) ^ n < (n : ℝ) :=
        (mul_le_mul_of_nonneg_left h3pow (div_nonneg hε.le hγ.le)).trans_lt hlt
      have hcube : (n : ℝ) ^ 3 ≤ (3 : ℝ) ^ n := by
        exact_mod_cast nat_cube_le_three_pow hn3
      have hsmall : (n : ℝ) * ε / γ ≤ 1 := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hmul : ((n : ℝ) * ε / γ) * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ n := by
          calc ((n : ℝ) * ε / γ) * (3 : ℝ) ^ n
              = (n : ℝ) * ((ε / γ) * (3 : ℝ) ^ n) := by ring
            _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hlt3.le (by positivity)
            _ ≤ (n : ℝ) ^ 3 := by nlinarith
            _ ≤ (3 : ℝ) ^ n := hcube
        nlinarith
      exact hN₁ n (le_trans (le_max_right _ _) hn) P₀ r f δ lam ε γ hδ hlam hε hγ hsmall hr
        hf_symm hf_nonneg h_between h_within

private theorem gaussianBSFKernel_between_le {n : ℕ} {𝒴 : Type*}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {d : 𝒴 → 𝒴 → ℝ} {y : Fin n → 𝒴}
    {ζ σ a b : ℝ} (hζ : 0 < ζ) (hσ : 0 < σ) (hy : y ∈ pairwiseDistanceEvent P₀ d a b)
    {s t : Fin n} (hnot : ¬ sameClusterPartition P₀ s t) :
    gaussianBSFKernel ζ σ d (y s) (y t) ≤ ζ * Real.exp (-a / (2 * σ ^ 2)) := by
  rw [gaussianBSFKernel_apply]
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hζ.le
  have hdist := (mem_pairwiseDistanceEvent_iff.mp hy).1 s t hnot
  exact div_le_div_of_nonneg_right (neg_le_neg hdist) h2σ.le

private theorem gaussianBSFKernel_within_ge {n : ℕ} {𝒴 : Type*}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {d : 𝒴 → 𝒴 → ℝ} {y : Fin n → 𝒴}
    {ζ σ a b : ℝ} (hζ : 0 < ζ) (hσ : 0 < σ) (hy : y ∈ pairwiseDistanceEvent P₀ d a b)
    {s t : Fin n} (hsc : sameClusterPartition P₀ s t) (hne : s ≠ t) :
    ζ * Real.exp (-b / (2 * σ ^ 2)) ≤ gaussianBSFKernel ζ σ d (y s) (y t) := by
  rw [gaussianBSFKernel_apply]
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hζ.le
  have hdist := (mem_pairwiseDistanceEvent_iff.mp hy).2 s t hsc hne
  exact div_le_div_of_nonneg_right (neg_le_neg hdist) h2σ.le

private theorem gaussianBSF_ratio_and_pow_eq (n K₀ : ℕ) {ζ σ a b : ℝ} (hζ : 0 < ζ) :
    (ζ * Real.exp (-a / (2 * σ ^ 2)) / (ζ * Real.exp (-b / (2 * σ ^ 2)))) *
        ((K₀ : ℝ) + 1) ^ n =
      Real.exp (-(a - b) / (2 * σ ^ 2) + (n : ℝ) * Real.log ((K₀ : ℝ) + 1)) := by
  have hratio :
      ζ * Real.exp (-a / (2 * σ ^ 2)) / (ζ * Real.exp (-b / (2 * σ ^ 2))) =
        Real.exp (-(a - b) / (2 * σ ^ 2)) := by
    rw [mul_div_mul_left _ _ hζ.ne', ← Real.exp_sub]
    congr 1
    ring
  have hpow : ((K₀ : ℝ) + 1) ^ n = Real.exp ((n : ℝ) * Real.log ((K₀ : ℝ) + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [hratio, hpow, ← Real.exp_add]

private theorem bsfExpectedHamming_le_of_pairwiseDistanceEvent_of_small {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {𝒴 : Type*}
      (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
      (r : 𝒴 → ℝ) (d : 𝒴 → 𝒴 → ℝ) (y : Fin n → 𝒴) (δ lam ζ σ a b : ℝ),
      0 < δ → 0 < lam → 0 < ζ → 0 < σ →
      (n : ℝ) * Real.exp (-(a - b) / (2 * σ ^ 2)) ≤ 1 →
      (∀ i, C₁ * δ ≤ r (y i) ∧ r (y i) ≤ C₂ * δ) →
      (∀ x₁ x₂, d x₁ x₂ = d x₂ x₁) →
      y ∈ pairwiseDistanceEvent P₀ d a b →
      bsfExpectedHamming (fun i ↦ r (y i))
        (fun s t ↦ gaussianBSFKernel ζ σ d (y s) (y t)) lam P₀ ≤
        Real.exp (-(a - b) / (2 * σ ^ 2) + (n : ℝ) * Real.log ((P₀.parts.card : ℝ) + 1)) := by
  obtain ⟨N₀, hN₀⟩ := bsfExpectedHamming_le_of_ratio_bounds_of_small hC₁ hC₂
  refine ⟨N₀, fun n hn 𝒴 P₀ r d y δ lam ζ σ a b hδ hlam hζ hσ hsmall hr hd hy ↦ ?_⟩
  let ε : ℝ := ζ * Real.exp (-a / (2 * σ ^ 2))
  let γ : ℝ := ζ * Real.exp (-b / (2 * σ ^ 2))
  have hsmall' : (n : ℝ) * ε / γ ≤ 1 := by
    have hrat : ε / γ = Real.exp (-(a - b) / (2 * σ ^ 2)) := by
      dsimp only [ε, γ]
      rw [mul_div_mul_left _ _ hζ.ne', ← Real.exp_sub]
      congr 1
      ring
    rwa [mul_div_assoc, hrat]
  have hle := hN₀ n hn P₀ (fun i ↦ r (y i)) (fun s t ↦ gaussianBSFKernel ζ σ d (y s) (y t))
    δ lam ε γ hδ hlam (mul_pos hζ (Real.exp_pos _)) (mul_pos hζ (Real.exp_pos _)) hsmall' hr
    (fun s t ↦ gaussianBSFKernel_symm ζ σ hd (y s) (y t))
    (fun s t _ ↦ (gaussianBSFKernel_pos hζ σ d (y s) (y t)).le)
    (fun _ _ hnot ↦ gaussianBSFKernel_between_le hζ hσ hy hnot)
    (fun _ _ hsc hne ↦ gaussianBSFKernel_within_ge hζ hσ hy hsc hne)
  exact hle.trans_eq (gaussianBSF_ratio_and_pow_eq n P₀.parts.card hζ)

/-- Deterministic finite-`n` Gaussian-BSF expected Hamming bound on `pairwiseDistanceEvent`:
for `n ≥ N₀(C₁, C₂)` and `y ∈ pairwiseDistanceEvent P₀ d a b`,
`bsfExpectedHamming ≤ exp (-(a - b) / (2 * σ^2) + n * log (P₀.parts.card + 1))`. -/
theorem bsfExpectedHamming_le_of_pairwiseDistanceEvent {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {𝒴 : Type*}
      (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
      (r : 𝒴 → ℝ) (d : 𝒴 → 𝒴 → ℝ) (y : Fin n → 𝒴) (δ lam ζ σ a b : ℝ),
      0 < δ → 0 < lam → 0 < ζ → 0 < σ →
      (∀ i, C₁ * δ ≤ r (y i) ∧ r (y i) ≤ C₂ * δ) →
      (∀ x₁ x₂, d x₁ x₂ = d x₂ x₁) →
      y ∈ pairwiseDistanceEvent P₀ d a b →
      bsfExpectedHamming (fun i ↦ r (y i))
        (fun s t ↦ gaussianBSFKernel ζ σ d (y s) (y t)) lam P₀ ≤
        Real.exp (-(a - b) / (2 * σ ^ 2) + (n : ℝ) * Real.log ((P₀.parts.card : ℝ) + 1)) := by
  obtain ⟨N₀, hN₀⟩ := bsfExpectedHamming_le_of_ratio_bounds hC₁ hC₂
  refine ⟨N₀, fun n hn 𝒴 P₀ r d y δ lam ζ σ a b hδ hlam hζ hσ hr hd hy ↦ ?_⟩
  have hle := hN₀ n hn P₀ (fun i ↦ r (y i)) (fun s t ↦ gaussianBSFKernel ζ σ d (y s) (y t))
    δ lam (ζ * Real.exp (-a / (2 * σ ^ 2))) (ζ * Real.exp (-b / (2 * σ ^ 2)))
    hδ hlam (mul_pos hζ (Real.exp_pos _)) (mul_pos hζ (Real.exp_pos _)) hr
    (fun s t ↦ gaussianBSFKernel_symm ζ σ hd (y s) (y t))
    (fun s t _ ↦ (gaussianBSFKernel_pos hζ σ d (y s) (y t)).le)
    (fun _ _ hnot ↦ gaussianBSFKernel_between_le hζ hσ hy hnot)
    (fun _ _ hsc hne ↦ gaussianBSFKernel_within_ge hζ hσ hy hsc hne)
  exact hle.trans_eq (gaussianBSF_ratio_and_pow_eq n P₀.parts.card hζ)

end DeterministicFixedK

/-! ### 2. Lemma 3.6 (`lem:mis_rate`): Asymptotic Posterior Expected Hamming Bounds -/

section Lemma36

/-- Lemma 3.6 (general kernel form): under Assumption 1 and `ε_n / γ_n = o(1 / n)`, the known-`K`
posterior expected Hamming distance satisfies
`bsfExpectedHamming ≾ exp (log (ε_n / γ_n) + n * log (K_{0,n} + 1))`. -/
theorem expectedHamming_asympLe_general {𝒴 : ℕ → Type*}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {r : ∀ n, 𝒴 n → ℝ} {y : ∀ n, Fin n → 𝒴 n} {f : ∀ n, Fin n → Fin n → ℝ}
    {δ lam ε γ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1On r δ y)
    (hδlam : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n)
    (hεγ : ∀ᶠ n in Filter.atTop, 0 < ε n ∧ 0 < γ n)
    (hSmall : LittleO (fun n ↦ ε n / γ n) (fun n ↦ 1 / (n : ℝ)))
    (hf_symm : ∀ᶠ n in Filter.atTop, ∀ s t, f n s t = f n t s)
    (hf_nonneg : ∀ᶠ n in Filter.atTop, ∀ s t, s ≠ t → 0 ≤ f n s t)
    (h_between : ∀ᶠ n in Filter.atTop,
      ∀ s t, ¬ sameClusterPartition (P₀ n) s t → f n s t ≤ ε n)
    (h_within : ∀ᶠ n in Filter.atTop,
      ∀ s t, sameClusterPartition (P₀ n) s t → s ≠ t → γ n ≤ f n s t) :
    AsympLe
      (fun n ↦ bsfExpectedHamming (fun i ↦ r n (y n i)) (f n) (lam n) (P₀ n))
      (fun n ↦ Real.exp (Real.log (ε n / γ n) +
        (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hr⟩ := (satisfiesAssump1On_iff r δ y).mp hAssump1
  obtain ⟨N₀, hN₀⟩ := bsfExpectedHamming_le_of_ratio_bounds_of_small hC₁ hC₂
  have h1n_pos : ∀ᶠ (n : ℕ) in Filter.atTop, (0 : ℝ) < 1 / (n : ℝ) :=
    (Filter.eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  have hsmall_ev : ∀ᶠ n in Filter.atTop, ε n / γ n ≤ 1 * (1 / (n : ℝ)) :=
    hSmall.eventually_le h1n_pos zero_lt_one
  refine AsympLe.of_eventually_le ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1), hr, hδlam, hεγ, hsmall_ev, hf_symm,
    hf_nonneg, h_between, h_within] with n hn hrn hdl hεγn hsm hsym hnn hbet hwin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmall_n : (n : ℝ) * ε n / γ n ≤ 1 := by
    rw [one_mul, le_div_iff₀ hn_pos] at hsm
    rw [mul_div_assoc, mul_comm]
    exact hsm
  have hle := hN₀ n (le_trans (le_max_left _ _) hn) (P₀ n) (fun i ↦ r n (y n i)) (f n)
    (δ n) (lam n) (ε n) (γ n) hdl.1 hdl.2 hεγn.1 hεγn.2 hsmall_n hrn hsym hnn hbet hwin
  refine hle.trans_eq ?_
  rw [Real.exp_add, Real.exp_log (div_pos hεγn.1 hεγn.2), Real.exp_nat_mul,
    Real.exp_log (by positivity)]

/-- Lemma 3.6 (Gaussian-BSF form): under Assumption 1, eventual membership in
`pairwiseDistanceEvent (P₀ n) (d n) (a n) (b n)`, and
`exp (-(a_n - b_n) / (2 * σ_n^2)) = o(1 / n)`, the known-`K` Gaussian-BSF posterior expected
Hamming distance satisfies `≾ exp (-(a_n - b_n) / (2 * σ_n^2) + n * log (K_{0,n} + 1))`. -/
theorem expectedHamming_asympLe_gaussianBSF {𝒴 : ℕ → Type*}
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {r : ∀ n, 𝒴 n → ℝ} {d : ∀ n, 𝒴 n → 𝒴 n → ℝ} {y : ∀ n, Fin n → 𝒴 n}
    {δ lam ζ σ a b : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1On r δ y)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
    (hd_symm : ∀ᶠ n in Filter.atTop, ∀ x₁ x₂, d n x₁ x₂ = d n x₂ x₁)
    (hy : ∀ᶠ n in Filter.atTop, y n ∈ pairwiseDistanceEvent (P₀ n) (d n) (a n) (b n))
    (hSmall : LittleO (fun n ↦ Real.exp (-(a n - b n) / (2 * (σ n) ^ 2)))
      (fun n ↦ 1 / (n : ℝ))) :
    AsympLe
      (fun n ↦ bsfExpectedHamming (fun i ↦ r n (y n i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y n s) (y n t)) (lam n) (P₀ n))
      (fun n ↦ Real.exp (-(a n - b n) / (2 * (σ n) ^ 2) +
        (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1))) := by
  let ε : ℕ → ℝ := fun n ↦ ζ n * Real.exp (-a n / (2 * (σ n) ^ 2))
  let γ : ℕ → ℝ := fun n ↦ ζ n * Real.exp (-b n / (2 * (σ n) ^ 2))
  have hrat_eq : ∀ᶠ n in Filter.atTop,
      ε n / γ n = Real.exp (-(a n - b n) / (2 * (σ n) ^ 2)) :=
    hpos.mono fun n hn ↦ by
      dsimp only [ε, γ]
      rw [mul_div_mul_left _ _ hn.2.2.1.ne', ← Real.exp_sub]
      congr 1
      ring
  have hSmall' : LittleO (fun n ↦ ε n / γ n) (fun n ↦ 1 / (n : ℝ)) := by
    rw [littleO_iff]
    refine (littleO_iff.mp hSmall).congr' ?_
    exact hrat_eq.mono fun n hn ↦ by dsimp only; rw [hn]
  have hgen := expectedHamming_asympLe_general (P₀ := P₀) (r := r) (y := y)
    (f := fun n s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y n s) (y n t))
    (δ := δ) (lam := lam) (ε := ε) (γ := γ) hAssump1
    (hpos.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩)
    (hpos.mono fun _ hn ↦ ⟨mul_pos hn.2.2.1 (Real.exp_pos _), mul_pos hn.2.2.1 (Real.exp_pos _)⟩)
    hSmall'
    (hd_symm.mono fun n hd s t ↦ gaussianBSFKernel_symm (ζ n) (σ n) hd (y n s) (y n t))
    (hpos.mono fun n hn s t _ ↦ (gaussianBSFKernel_pos hn.2.2.1 (σ n) (d n) (y n s) (y n t)).le)
    (by
      filter_upwards [hpos, hy] with n hn hyn s t hnot
      exact gaussianBSFKernel_between_le hn.2.2.1 hn.2.2.2 hyn hnot)
    (by
      filter_upwards [hpos, hy] with n hn hyn s t hsc hne
      exact gaussianBSFKernel_within_ge hn.2.2.1 hn.2.2.2 hyn hsc hne)
  refine hgen.congr Filter.EventuallyEq.rfl ?_
  exact hrat_eq.mono fun n hn ↦ by dsimp only; rw [hn, Real.log_exp]

end Lemma36

/-! ### 3. Theorem 3.7 (`thm:expected_misclass_rate_bound`): Expected Misclassification Rate -/

section Theorem37

/-- Theorem 3.7 (`thm:expected_misclass_rate_bound`): under Assumption 1 and the Gaussian-BSF
kernel, for any real threshold sequences `a'`, `b'` (in particular positive sequences) satisfying
`σ_n^2 * log n = o(a'_n - b'_n)` and pairwise tail bounds `pBetween`, `pWithin`, the oracle
expectation of the known-`K` posterior expected Hamming distance satisfies
`≾ exp (-(a'_n - b'_n) / (2 * σ_n^2) + n * log (K_{0,n} + 1)) + n^3 * (pBetween + pWithin)`. -/
theorem expectedHamming_rate_bound_gaussianBSF {𝒴 : ℕ → Type*} [∀ n, MeasurableSpace (𝒴 n)]
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {μ : ∀ n, Measure (Fin n → 𝒴 n)} [∀ n, IsProbabilityMeasure (μ n)]
    {r : ∀ n, 𝒴 n → ℝ} {d : ∀ n, 𝒴 n → 𝒴 n → ℝ}
    {δ lam ζ σ a' b' pBetween pWithin : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ)
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
    (hd_symm : ∀ n x₁ x₂, d n x₁ x₂ = d n x₂ x₁)
    (hr_meas : ∀ n, Measurable (r n))
    (hd_meas : ∀ n, Measurable (Function.uncurry (d n)))
    (hσ_log : LittleO (fun n ↦ (σ n) ^ 2 * Real.log n) (fun n ↦ a' n - b' n))
    (hpB : ∀ n, 0 ≤ pBetween n)
    (hpW : ∀ n, 0 ≤ pWithin n)
    (hBetween : ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, ¬ sameClusterPartition (P₀ n) s t →
      (μ n).real {y | d n (y s) (y t) ^ 2 < a' n} ≤ pBetween n)
    (hWithin : ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, sameClusterPartition (P₀ n) s t → s ≠ t →
      (μ n).real {y | b' n < d n (y s) (y t) ^ 2} ≤ pWithin n) :
    AsympLe
      (fun n ↦ ∫ y, bsfExpectedHamming (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      (fun n ↦ Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2) +
          (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)) +
        (n : ℝ) ^ 3 * (pBetween n + pWithin n)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hr⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  obtain ⟨N₀, hN₀⟩ := bsfExpectedHamming_le_of_pairwiseDistanceEvent_of_small hC₁ hC₂
  have hσ_half : ∀ᶠ n in Filter.atTop,
      (σ n) ^ 2 * Real.log n / (a' n - b' n) < 1 / 2 :=
    (littleO_iff.mp hσ_log).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine AsympLe.of_eventually_le ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1), hr, hpos, hσ_half, hBetween,
    hWithin] with n hn hrn hposn hσn hBn hWn
  obtain ⟨hδ, hlam, hζ, hσ⟩ := hposn
  let D : Set (Fin n → 𝒴 n) := pairwiseDistanceEvent (P₀ n) (d n) (a' n) (b' n)
  let F : (Fin n → 𝒴 n) → ℝ := fun y ↦
    bsfExpectedHamming (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n)
  let bound : ℝ := Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2) +
    (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1))
  have hD_meas : MeasurableSet D :=
    measurableSet_pairwiseDistanceEvent (P₀ n) (hd_meas n) (a' n) (b' n)
  have hF_meas : Measurable F := by
    refine measurable_bsfExpectedHamming (fun i ↦ (hr_meas n).comp (measurable_pi_apply i))
      (fun s t ↦ ?_) (lam n) (P₀ n)
    have hcomp : Measurable fun y : Fin n → 𝒴 n ↦ d n (y s) (y t) := by
      have h1 : Measurable (Function.uncurry (d n) ∘ fun y : Fin n → 𝒴 n ↦ (y s, y t)) :=
        (hd_meas n).comp ((measurable_pi_apply s).prodMk (measurable_pi_apply t))
      exact h1
    have hker : (fun y : Fin n → 𝒴 n ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) =
        fun y ↦ ζ n * Real.exp (-(d n (y s) (y t) ^ 2) / (2 * (σ n) ^ 2)) :=
      funext fun y ↦ gaussianBSFKernel_apply (ζ n) (σ n) (d n) (y s) (y t)
    rw [hker]
    exact (Real.measurable_exp.comp (((hcomp.pow_const 2).neg).div_const _)).const_mul _
  have hF_nonneg : ∀ y, 0 ≤ F y := fun y ↦
    bsfExpectedHamming_nonneg hlam.le (fun i ↦ (mul_pos hC₁ hδ).le.trans (hrn (y i)).1)
      (fun s t ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) (y s) (y t))
      (fun s t _ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) (y s) (y t)).le) (P₀ n)
  have hF_le : ∀ y, F y ≤ (n : ℝ) := fun y ↦ by
    have h := bsfExpectedHamming_le_card hlam.le (fun i ↦ (mul_pos hC₁ hδ).le.trans (hrn (y i)).1)
      (fun s t ↦ gaussianBSFKernel_symm (ζ n) (σ n) (hd_symm n) (y s) (y t))
      (fun s t _ ↦ (gaussianBSFKernel_pos hζ (σ n) (d n) (y s) (y t)).le) (P₀ n)
    simpa only [Fintype.card_fin] using h
  have hF_good : ∀ y ∈ D, F y ≤ bound := fun y hy ↦ by
    by_cases hdiff : 0 < a' n - b' n
    · have hlog_le : Real.log (n : ℝ) ≤ (a' n - b' n) / (2 * (σ n) ^ 2) := by
        have h1 : (σ n) ^ 2 * Real.log (n : ℝ) ≤ (1 / 2) * (a' n - b' n) :=
          (div_lt_iff₀ hdiff).mp hσn |>.le
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (σ n) ^ 2)]
        linarith
      have hsmall_n : (n : ℝ) * Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2)) ≤ 1 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        calc (n : ℝ) * Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2))
            = Real.exp (Real.log (n : ℝ)) * Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2)) := by
              rw [Real.exp_log hn_pos]
          _ = Real.exp (Real.log (n : ℝ) + -(a' n - b' n) / (2 * (σ n) ^ 2)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
          _ = 1 := Real.exp_zero
      exact hN₀ n (le_trans (le_max_left _ _) hn) (P₀ n) (r n) (d n) y (δ n) (lam n) (ζ n)
        (σ n) (a' n) (b' n) hδ hlam hζ hσ hsmall_n (fun i ↦ hrn (y i)) (hd_symm n) hy
    · have hdiff_le : a' n - b' n ≤ 0 := le_of_not_gt hdiff
      have hterm1 : 0 ≤ -(a' n - b' n) / (2 * (σ n) ^ 2) :=
        div_nonneg (neg_nonneg.mpr hdiff_le) (by positivity)
      have hK₀_ge1 : 1 ≤ (P₀ n).parts.card :=
        Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
      have h2_le : (2 : ℝ) ≤ ((P₀ n).parts.card : ℝ) + 1 := by
        have : (1 : ℝ) ≤ ((P₀ n).parts.card : ℝ) := Nat.one_le_cast.mpr hK₀_ge1
        linarith
      have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have hpow_le : (2 : ℝ) ^ n ≤ bound := by
        dsimp only [bound]
        calc (2 : ℝ) ^ n ≤ (((P₀ n).parts.card : ℝ) + 1) ^ n :=
              pow_le_pow_left₀ (by norm_num) h2_le n
          _ = Real.exp ((n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)) := by
              rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
          _ ≤ Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2) +
                (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)) :=
              Real.exp_le_exp.mpr (by linarith)
      exact (hF_le y).trans (hn_le_pow.trans hpow_le)
  have hint := integral_le_mul_measureReal_compl_add (P := μ n) hD_meas
    hF_meas.aestronglyMeasurable (Real.exp_nonneg _) hF_nonneg hF_le hF_good
  have hcompl := measureReal_compl_pairwiseDistanceEvent_le (P := μ n) (P₀ n) (d n) (hpB n)
    (hpW n) hBn hWn
  rw [Fintype.card_fin] at hcompl
  have hmul : (n : ℝ) * (μ n).real Dᶜ ≤ (n : ℝ) ^ 3 * (pBetween n + pWithin n) := by
    calc (n : ℝ) * (μ n).real Dᶜ
        ≤ (n : ℝ) * ((n : ℝ) ^ 2 * pBetween n + (n : ℝ) ^ 2 * pWithin n) :=
          mul_le_mul_of_nonneg_left hcompl (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 3 * (pBetween n + pWithin n) := by ring
  dsimp only [F, bound] at hint
  linarith

end Theorem37

/-! ### 4. Theorem 4.5 (`thm:mis_class_for_Gaussian`): Gaussian-Mixture Exponential Rate -/

section Theorem45

/-- Theorem 4.5 (explicit rate constant `1 / 512`): for independent multivariate Gaussian clusters
on `EuclideanSpace ℝ (Fin (p n))` with positive semidefinite covariances bounded spectrally by
`Λ_max`, cluster-mean separation at least `D_min`, `SNR / √(p_n ∨ log n) → ∞`, and
`σ_n^2 = o((D_min^2 / (n * log (K_{0,n} + 1))) ∧ Λ_max)`, the expected misclassification rate
satisfies `≾ exp (-(1 / 512) * (D_min / √Λ_max)^2)`. -/
theorem expectedHamming_rate_gaussian_mixture_explicit {p K : ℕ → ℕ}
    [∀ n, Nonempty (Fin (p n))]
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {z : ∀ n, Fin n → Fin (K n)}
    (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
    {μ_cl : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (p n))}
    {S_cl : ∀ n, Fin (K n) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hS : ∀ n k, (S_cl n k).PosSemidef)
    {Λ_max D_min : ℕ → ℝ}
    (hΛ_pos : ∀ᶠ n in Filter.atTop, 0 < Λ_max n)
    (hΛ_bound : ∀ n k, Matrix.largestEigenvalue (hS n k).isHermitian ≤ Λ_max n)
    (hD_pos : ∀ᶠ n in Filter.atTop, 0 < D_min n)
    (hD_bound : ∀ n k ℓ, k ≠ ℓ → D_min n ≤ ‖μ_cl n k - μ_cl n ℓ‖)
    {r : ∀ n, EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {δ lam ζ σ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ)
    (hr_meas : ∀ n, Measurable (r n))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
    (hSNR : Filter.Tendsto
      (fun n ↦ (D_min n / Real.sqrt (Λ_max n)) / Real.sqrt (max (p n : ℝ) (Real.log n)))
      Filter.atTop Filter.atTop)
    (hσ : LittleO (fun n ↦ (σ n) ^ 2)
      (fun n ↦ min ((D_min n) ^ 2 / ((n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)))
        (Λ_max n))) :
    AsympLe
      (fun n ↦ ∫ y, bsfExpectedHamming (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) dist (y s) (y t)) (lam n) (P₀ n)
        ∂(Measure.pi fun i : Fin n ↦
          multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i))))
      (fun n ↦ Real.exp (-(1 / 512 : ℝ) * (D_min n / Real.sqrt (Λ_max n)) ^ 2)) := by
  let a' : ℕ → ℝ := fun n ↦ (D_min n) ^ 2 / 16
  let b' : ℕ → ℝ := fun n ↦ (D_min n) ^ 2 / 32
  let SNR : ℕ → ℝ := fun n ↦ D_min n / Real.sqrt (Λ_max n)
  let M : ℕ → ℝ := fun n ↦
    min ((D_min n) ^ 2 / ((n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1))) (Λ_max n)
  let pBetween : ℕ → ℝ := fun n ↦ Real.exp (-(D_min n) ^ 2 / (16 * Λ_max n))
  let pWithin : ℕ → ℝ := fun n ↦ Real.exp (-b' n / (8 * Λ_max n))
  have hp_ge1 : ∀ n, (1 : ℝ) ≤ (p n : ℝ) := fun n ↦
    Nat.one_le_cast.mpr (Fin.pos_iff_nonempty.mpr inferInstance)
  have hmax_pos : ∀ n, (0 : ℝ) < max (p n : ℝ) (Real.log n) := fun n ↦
    lt_of_lt_of_le zero_lt_one ((hp_ge1 n).trans (le_max_left _ _))
  have hM_pos : ∀ᶠ n in Filter.atTop, 0 < M n := by
    filter_upwards [Filter.eventually_ge_atTop 1, hD_pos, hΛ_pos] with n hn hDn hΛn
    have hK₀_ge1 : 1 ≤ (P₀ n).parts.card :=
      Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
    have hlog_pos : 0 < Real.log (((P₀ n).parts.card : ℝ) + 1) := by
      refine Real.log_pos ?_
      have : (1 : ℝ) ≤ ((P₀ n).parts.card : ℝ) := Nat.one_le_cast.mpr hK₀_ge1
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_min (div_pos (sq_pos_of_pos hDn) (mul_pos hn_pos hlog_pos)) hΛn
  have hSNR_sq_ge : ∀ᶠ n in Filter.atTop,
      1600 * max (p n : ℝ) (Real.log n) ≤ (SNR n) ^ 2 := by
    filter_upwards [hSNR.eventually_ge_atTop 40] with n h40
    have hsq : (40 : ℝ) ^ 2 ≤ (SNR n / Real.sqrt (max (p n : ℝ) (Real.log n))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h40 2
    rw [div_pow, Real.sq_sqrt (hmax_pos n).le, le_div_iff₀ (hmax_pos n)] at hsq
    linarith
  have hσ_log : LittleO (fun n ↦ (σ n) ^ 2 * Real.log n) (fun n ↦ a' n - b' n) := by
    have hσΛ : LittleO (fun n ↦ (σ n) ^ 2) Λ_max :=
      hσ.trans_asympLe
        (AsympLe.of_eventually_le (Filter.Eventually.of_forall fun n ↦ min_le_right _ _))
        hM_pos hΛ_pos
    have hinv_tend : Filter.Tendsto
        (fun n : ℕ ↦ ((SNR n / Real.sqrt (max (p n : ℝ) (Real.log n)))⁻¹) ^ 2)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun n : ℕ ↦ (SNR n / Real.sqrt (max (p n : ℝ) (Real.log n)))⁻¹)
          Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hSNR
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
    have hlog_div : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (SNR n) ^ 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hinv_tend
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
        exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (sq_nonneg _)
      · refine Filter.Eventually.of_forall fun n ↦ ?_
        have heq : ((SNR n / Real.sqrt (max (p n : ℝ) (Real.log n)))⁻¹) ^ 2 =
            max (p n : ℝ) (Real.log n) / (SNR n) ^ 2 := by
          rw [inv_div, div_pow, Real.sq_sqrt (hmax_pos n).le]
        rw [heq]
        exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hprod : Filter.Tendsto
        (fun n ↦ 32 * ((σ n) ^ 2 / Λ_max n) * (Real.log n / (SNR n) ^ 2))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        ((littleO_iff.mp hσΛ).const_mul 32).mul hlog_div
    rw [littleO_iff]
    refine hprod.congr' ?_
    filter_upwards [hΛ_pos, hD_pos] with n hΛn hDn
    have hSNR_sq : (SNR n) ^ 2 = (D_min n) ^ 2 / Λ_max n := by
      dsimp only [SNR]
      rw [div_pow, Real.sq_sqrt hΛn.le]
    dsimp only [a', b']
    rw [hSNR_sq]
    field_simp [hΛn.ne', hDn.ne']
    ring
  let G : ∀ n : ℕ, Fin n → Measure (EuclideanSpace ℝ (Fin (p n))) :=
    fun n i ↦ multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i))
  have hBetween : ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, ¬ sameClusterPartition (P₀ n) s t →
      (Measure.pi (G n)).real {y | dist (y s) (y t) ^ 2 < a' n} ≤ pBetween n := by
    filter_upwards [hΛ_pos, hD_pos, hSNR_sq_ge] with n hΛn hDn h1600 s t hnot
    have hst : s ≠ t := fun h ↦ hnot (h ▸ sameClusterPartition_refl (P₀ n) s)
    have hzne : z n s ≠ z n t := fun h ↦ hnot ((hz n s t).mpr h)
    have h24 : 24 * (p n : ℝ) * Λ_max n ≤ (D_min n) ^ 2 := by
      have hSNR_sq : (SNR n) ^ 2 = (D_min n) ^ 2 / Λ_max n := by
        dsimp only [SNR]; rw [div_pow, Real.sq_sqrt hΛn.le]
      rw [hSNR_sq, le_div_iff₀ hΛn] at h1600
      have hpmax : (p n : ℝ) ≤ max (p n : ℝ) (Real.log n) := le_max_left _ _
      nlinarith
    have ha16 : 16 * a' n ≤ (D_min n) ^ 2 := by dsimp only [a']; linarith
    have htail := betweenCluster_gaussian_dist_sq_tail_exp
      (P := Measure.pi (G n))
      hΛn (hS n (z n s)) (hS n (z n t)) (hΛ_bound n (z n s)) (hΛ_bound n (z n t))
      (indepFun_eval_measurePi (G n) hst)
      (hasLaw_eval_measurePi (G n) s) (hasLaw_eval_measurePi (G n) t)
      hDn.le (hD_bound n (z n s) (z n t) hzne) ha16 h24
    simpa only [dist_eq_norm] using htail
  have hWithin : ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, sameClusterPartition (P₀ n) s t → s ≠ t →
      (Measure.pi (G n)).real {y | b' n < dist (y s) (y t) ^ 2} ≤ pWithin n := by
    filter_upwards [hΛ_pos, hSNR_sq_ge] with n hΛn h1600 s t hsc hst
    have hzeq : z n s = z n t := (hz n s t).mp hsc
    have h12 : 12 * (p n : ℝ) * Λ_max n ≤ b' n := by
      have hSNR_sq : (SNR n) ^ 2 = (D_min n) ^ 2 / Λ_max n := by
        dsimp only [SNR]; rw [div_pow, Real.sq_sqrt hΛn.le]
      rw [hSNR_sq, le_div_iff₀ hΛn] at h1600
      have hpmax : (p n : ℝ) ≤ max (p n : ℝ) (Real.log n) := le_max_left _ _
      dsimp only [b']
      nlinarith
    have hY₂ : HasLaw (fun y : Fin n → EuclideanSpace ℝ (Fin (p n)) ↦ y t)
        (multivariateGaussian (μ_cl n (z n s)) (S_cl n (z n s))) (Measure.pi (G n)) := by
      rw [hzeq]
      exact hasLaw_eval_measurePi (G n) t
    have htail := withinCluster_gaussian_dist_sq_tail_exp
      (P := Measure.pi (G n)) hΛn (hS n (z n s)) (hΛ_bound n (z n s))
      (indepFun_eval_measurePi (G n) hst) (hasLaw_eval_measurePi (G n) s) hY₂ h12
    simpa only [dist_eq_norm] using htail
  have hrate := expectedHamming_rate_bound_gaussianBSF
    (𝒴 := fun n ↦ EuclideanSpace ℝ (Fin (p n))) (P₀ := P₀) (μ := fun n ↦ Measure.pi (G n))
    (r := r) (d := fun n ↦ (dist : EuclideanSpace ℝ (Fin (p n)) →
      EuclideanSpace ℝ (Fin (p n)) → ℝ))
    (δ := δ) (lam := lam) (ζ := ζ) (σ := σ) (a' := a') (b' := b')
    (pBetween := pBetween) (pWithin := pWithin)
    hAssump1 hpos (fun _ x₁ x₂ ↦ dist_comm x₁ x₂) hr_meas (fun _ ↦ continuous_dist.measurable)
    hσ_log (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) hBetween hWithin
  have hσ_128 : ∀ᶠ n in Filter.atTop, (σ n) ^ 2 ≤ (1 / 128 : ℝ) * M n :=
    hσ.eventually_le hM_pos (by norm_num)
  have hdom : AsympLe
      (fun n ↦ Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2) +
          (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)) +
        (n : ℝ) ^ 3 * (pBetween n + pWithin n))
      (fun n ↦ Real.exp (-(1 / 512 : ℝ) * (SNR n) ^ 2)) := by
    refine ⟨3, by norm_num, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1, hpos, hΛ_pos, hD_pos, hSNR_sq_ge, hσ_128] with
      n hn hposn hΛn hDn h1600 hσn
    have hσ_pos : 0 < (σ n) ^ 2 := sq_pos_of_pos hposn.2.2.2
    have hSNR_sq : (SNR n) ^ 2 = (D_min n) ^ 2 / Λ_max n := by
      dsimp only [SNR]; rw [div_pow, Real.sq_sqrt hΛn.le]
    have hK₀_ge1 : 1 ≤ (P₀ n).parts.card :=
      Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩, (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
    have hnlog_pos : 0 < (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (((P₀ n).parts.card : ℝ) + 1) := by
        refine Real.log_pos ?_
        have : (1 : ℝ) ≤ ((P₀ n).parts.card : ℝ) := Nat.one_le_cast.mpr hK₀_ge1
        linarith
      exact mul_pos hn_pos hlog_pos
    have hterm1 :
        Real.exp (-(a' n - b' n) / (2 * (σ n) ^ 2) +
            (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)) ≤
          Real.exp (-(1 / 512 : ℝ) * (SNR n) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hσ_bound1 : (σ n) ^ 2 ≤
          (1 / 128 : ℝ) * ((D_min n) ^ 2 / ((n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1))) :=
        hσn.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      have hnlog_le : (n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1) ≤
          (D_min n) ^ 2 / (128 * (σ n) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (σ n) ^ 2 * ((n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)) ≤
            (1 / 128 : ℝ) * (D_min n) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hσ_bound1 hnlog_pos.le
          rwa [mul_div_assoc', div_mul_cancel₀ _ hnlog_pos.ne'] at this
        linarith
      have hσ_bound2 : (σ n) ^ 2 ≤ Λ_max n := by
        have h1 : (σ n) ^ 2 ≤ (1 / 128 : ℝ) * Λ_max n :=
          hσn.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
        linarith
      have hdiv_le : (D_min n) ^ 2 / (128 * Λ_max n) ≤ (D_min n) ^ 2 / (128 * (σ n) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have hab_eq : -(a' n - b' n) / (2 * (σ n) ^ 2) = -(D_min n) ^ 2 / (64 * (σ n) ^ 2) := by
        dsimp only [a', b']; ring
      have h512 : (1 / 512 : ℝ) * (SNR n) ^ 2 ≤ (D_min n) ^ 2 / (128 * Λ_max n) := by
        rw [hSNR_sq]
        have : 0 ≤ (D_min n) ^ 2 / Λ_max n := div_nonneg (sq_nonneg _) hΛn.le
        linarith [show (D_min n) ^ 2 / (128 * Λ_max n) = (1 / 128 : ℝ) * ((D_min n) ^ 2 / Λ_max n)
          by ring]
      have hhalf : -(D_min n) ^ 2 / (64 * (σ n) ^ 2) + (D_min n) ^ 2 / (128 * (σ n) ^ 2) =
          -((D_min n) ^ 2 / (128 * (σ n) ^ 2)) := by ring
      rw [hab_eq]
      linarith
    have hterm2 :
        (n : ℝ) ^ 3 * (pBetween n + pWithin n) ≤
          2 * Real.exp (-(1 / 512 : ℝ) * (SNR n) ^ 2) := by
      have hpB_le : pBetween n ≤ Real.exp (-(1 / 256 : ℝ) * (SNR n) ^ 2) := by
        dsimp only [pBetween]
        refine Real.exp_le_exp.mpr ?_
        rw [hSNR_sq]
        have : 0 ≤ (D_min n) ^ 2 / Λ_max n := div_nonneg (sq_nonneg _) hΛn.le
        linarith [show -(D_min n) ^ 2 / (16 * Λ_max n) = -(1 / 16 : ℝ) * ((D_min n) ^ 2 / Λ_max n)
          by ring]
      have hpW_eq : pWithin n = Real.exp (-(1 / 256 : ℝ) * (SNR n) ^ 2) := by
        dsimp only [pWithin, b']
        rw [hSNR_sq]
        congr 1
        ring
      have hn3_le : (n : ℝ) ^ 3 ≤ Real.exp ((1 / 512 : ℝ) * (SNR n) ^ 2) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
        have hlog_le : Real.log n ≤ max (p n : ℝ) (Real.log n) := le_max_right _ _
        have h3log : 3 * Real.log (n : ℝ) ≤ (1 / 512 : ℝ) * (SNR n) ^ 2 := by linarith
        calc (n : ℝ) ^ 3 = (Real.exp (Real.log (n : ℝ))) ^ 3 := by rw [Real.exp_log hn_pos]
          _ = Real.exp ((3 : ℕ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ 3).symm
          _ ≤ Real.exp ((1 / 512 : ℝ) * (SNR n) ^ 2) := by
              push_cast; exact Real.exp_le_exp.mpr h3log
      calc (n : ℝ) ^ 3 * (pBetween n + pWithin n)
          ≤ Real.exp ((1 / 512 : ℝ) * (SNR n) ^ 2) *
              (2 * Real.exp (-(1 / 256 : ℝ) * (SNR n) ^ 2)) :=
            mul_le_mul hn3_le (by linarith) (by positivity) (Real.exp_pos _).le
        _ = 2 * (Real.exp ((1 / 512 : ℝ) * (SNR n) ^ 2) *
              Real.exp (-(1 / 256 : ℝ) * (SNR n) ^ 2)) := by ring
        _ = 2 * Real.exp (-(1 / 512 : ℝ) * (SNR n) ^ 2) := by
            rw [← Real.exp_add]
            congr 2
            ring
    linarith
  exact hrate.trans hdom

/-- Theorem 4.5 (`thm:mis_class_for_Gaussian`, existential `exp (-c * SNR^2)` form): under the
hypotheses of `expectedHamming_rate_gaussian_mixture_explicit`, there exists a universal positive
constant `c > 0` such that the expected misclassification rate is `≾ exp (-c * SNR^2)`. -/
theorem expectedHamming_rate_gaussian_mixture {p K : ℕ → ℕ}
    [∀ n, Nonempty (Fin (p n))]
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {z : ∀ n, Fin n → Fin (K n)}
    (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
    {μ_cl : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (p n))}
    {S_cl : ∀ n, Fin (K n) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hS : ∀ n k, (S_cl n k).PosSemidef)
    {Λ_max D_min : ℕ → ℝ}
    (hΛ_pos : ∀ᶠ n in Filter.atTop, 0 < Λ_max n)
    (hΛ_bound : ∀ n k, Matrix.largestEigenvalue (hS n k).isHermitian ≤ Λ_max n)
    (hD_pos : ∀ᶠ n in Filter.atTop, 0 < D_min n)
    (hD_bound : ∀ n k ℓ, k ≠ ℓ → D_min n ≤ ‖μ_cl n k - μ_cl n ℓ‖)
    {r : ∀ n, EuclideanSpace ℝ (Fin (p n)) → ℝ}
    {δ lam ζ σ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ)
    (hr_meas : ∀ n, Measurable (r n))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
    (hSNR : Filter.Tendsto
      (fun n ↦ (D_min n / Real.sqrt (Λ_max n)) / Real.sqrt (max (p n : ℝ) (Real.log n)))
      Filter.atTop Filter.atTop)
    (hσ : LittleO (fun n ↦ (σ n) ^ 2)
      (fun n ↦ min ((D_min n) ^ 2 / ((n : ℝ) * Real.log (((P₀ n).parts.card : ℝ) + 1)))
        (Λ_max n))) :
    ∃ c > 0, AsympLe
      (fun n ↦ ∫ y, bsfExpectedHamming (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) dist (y s) (y t)) (lam n) (P₀ n)
        ∂(Measure.pi fun i : Fin n ↦
          multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i))))
      (fun n ↦ Real.exp (-c * (D_min n / Real.sqrt (Λ_max n)) ^ 2)) :=
  ⟨1 / 512, by norm_num, expectedHamming_rate_gaussian_mixture_explicit hz hS hΛ_pos hΛ_bound
    hD_pos hD_bound hAssump1 hr_meas hpos hSNR hσ⟩

end Theorem45

/-! ### 5. Concrete Intended-Domain Joint Non-Vacuity Witness -/

section ConcreteWitness

/-- Concrete two-cluster Gaussian mixture witness on `EuclideanSpace ℝ (Fin 1)`: alternating
labels `z_i = i mod 2`, cluster means `0` and `(n)`, unit covariance `I₁`, `r ≡ 1`,
`δ = lam = ζ = 1`, and `σ_n = 1 / (n + 1)`. Simultaneously verifies all hypotheses of Theorems
3.7 and 4.5 and deduces the exponential misclassification rate `≾ exp (-(1 / 512) * n^2)`. -/
theorem misclassificationRate_gaussian_witness :
    AsympLe
      (fun n ↦ ∫ y, bsfExpectedHamming (fun _ ↦ (1 : ℝ))
        (fun s t ↦ gaussianBSFKernel 1 (1 / ((n : ℝ) + 1)) dist (y s) (y t)) 1
        (oraclePartition (fun i ↦ i % 2) n)
        ∂(Measure.pi fun i : Fin n ↦
          multivariateGaussian
            (if i.1 % 2 = 0 then (0 : EuclideanSpace ℝ (Fin 1))
              else WithLp.toLp 2 (fun _ : Fin 1 ↦ (n : ℝ)))
            (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (fun n ↦ Real.exp (-(1 / 512 : ℝ) * (n : ℝ) ^ 2)) := by
  let z : ∀ n : ℕ, Fin n → Fin 2 := fun _ i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  let μ_cl : ∀ _n : ℕ, Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun n k ↦ if k = 0 then 0 else WithLp.toLp 2 (fun _ : Fin 1 ↦ (n : ℝ))
  let S_cl : ∀ _n : ℕ, Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  have hz : ∀ (n : ℕ) (s t : Fin n),
      sameClusterPartition (oraclePartition (fun i ↦ i % 2) n) s t ↔ z n s = z n t :=
    fun n s t ↦ by
      rw [sameClusterPartition_oraclePartition_iff]
      simp [z, Fin.ext_iff]
  have hS : ∀ (n : ℕ) (k : Fin 2), (S_cl n k).PosSemidef := fun _ _ ↦ Matrix.PosSemidef.one
  have hΛ_bound : ∀ (n : ℕ) (k : Fin 2),
      Matrix.largestEigenvalue (hS n k).isHermitian ≤ (1 : ℝ) := fun n k ↦ by
    refine largestEigenvalue_le_of_dotProduct_le (hS n k).isHermitian fun x ↦ ?_
    rw [Matrix.one_mulVec, one_mul, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hD_bound : ∀ (n : ℕ) (k ℓ : Fin 2), k ≠ ℓ → (n : ℝ) ≤ ‖μ_cl n k - μ_cl n ℓ‖ :=
    fun n k ℓ hne ↦ by
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (n : ℝ))‖ = (n : ℝ) := by
        have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (n : ℝ))‖ ^ 2 = (n : ℝ) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp
        have hnn := norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ (n : ℝ)))
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      fin_cases k <;> fin_cases ℓ
      · exact absurd rfl hne
      · simp [μ_cl, hnorm]
      · simp [μ_cl, hnorm]
      · exact absurd rfl hne
  have hAssump1 : SatisfiesAssump1 (fun (_ : ℕ) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (1 : ℝ))
      (fun _ ↦ (1 : ℝ)) :=
    (satisfiesAssump1_iff _ _).mpr
      ⟨1, zero_lt_one, 1, zero_lt_one, Filter.Eventually.of_forall fun _ _ ↦ by norm_num⟩
  have hpos : ∀ᶠ (n : ℕ) in Filter.atTop,
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
    Filter.Eventually.of_forall fun n ↦
      ⟨zero_lt_one, zero_lt_one, zero_lt_one, by positivity⟩
  have hSNR : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / Real.sqrt 1) / Real.sqrt (max ((1 : ℕ) : ℝ) (Real.log n)))
      Filter.atTop Filter.atTop := by
    have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' Filter.atTop ?_ hsqrt_atTop
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hmax_le : max ((1 : ℕ) : ℝ) (Real.log n) ≤ (n : ℝ) := by
      rw [Nat.cast_one]
      exact max_le hn_ge1 hlog_le
    have hmax_pos : 0 < max ((1 : ℕ) : ℝ) (Real.log n) := by
      rw [Nat.cast_one]
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsq_le : Real.sqrt (max ((1 : ℕ) : ℝ) (Real.log n)) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hmax_le
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    rw [Real.sqrt_one, div_one]
    calc Real.sqrt (n : ℝ) = (n : ℝ) / Real.sqrt (n : ℝ) := by
            rw [eq_div_iff hsq_pos.ne', Real.mul_self_sqrt (by linarith)]
      _ ≤ (n : ℝ) / Real.sqrt (max ((1 : ℕ) : ℝ) (Real.log n)) :=
            div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hmax_pos) hsq_le
  have hσ : LittleO (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2)
      (fun n : ℕ ↦ min
        ((n : ℝ) ^ 2 / ((n : ℝ) *
          Real.log (((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) + 1)))
        1) := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1)) ^ 2) / 1)
        Filter.atTop (nhds 0) := by
      simp only [div_one, one_div]
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
    rw [littleO_iff]
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hK_le2 : (oraclePartition (fun i ↦ i % 2) n).parts.card ≤ 2 := by
      rw [← oracleClusterCount_def, oracleClusterCount_eq_card_image]
      have hsub : Finset.univ.image (fun i : Fin n ↦ i.1 % 2) ⊆ ({0, 1} : Finset ℕ) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        have hlt : i.1 % 2 < 2 := Nat.mod_lt _ (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (by decide)
    have hK_ge1 : 1 ≤ (oraclePartition (fun i ↦ i % 2) n).parts.card := by
      rw [← oracleClusterCount_def]
      exact oracleClusterCount_pos _ (by omega)
    have hlog_pos : 0 < Real.log (((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) + 1) := by
      refine Real.log_pos ?_
      have : (1 : ℝ) ≤ ((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) :=
        Nat.one_le_cast.mpr hK_ge1
      linarith
    have hlog_le2 : Real.log (((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) + 1) ≤ 2 := by
      have hle3 : ((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) + 1 ≤ 3 := by
        have : ((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) ≤ 2 :=
          Nat.cast_le.mpr hK_le2
        linarith
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hge1 : 1 ≤ (n : ℝ) ^ 2 /
        ((n : ℝ) * Real.log (((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) + 1)) := by
      rw [le_div_iff₀ (mul_pos (by linarith) hlog_pos)]
      nlinarith
    rw [min_eq_right hge1]
  have hmain := expectedHamming_rate_gaussian_mixture_explicit
    (p := fun _ ↦ 1) (K := fun _ ↦ 2)
    (P₀ := fun n ↦ oraclePartition (fun i ↦ i % 2) n)
    (z := z) hz (μ_cl := μ_cl) (S_cl := S_cl) hS
    (Λ_max := fun _ ↦ 1) (D_min := fun n ↦ (n : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) hΛ_bound
    ((Filter.eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ Nat.cast_pos.mpr hn) hD_bound
    (r := fun _ _ ↦ 1) (δ := fun _ ↦ 1) (lam := fun _ ↦ 1) (ζ := fun _ ↦ 1)
    (σ := fun n ↦ 1 / ((n : ℝ) + 1))
    hAssump1 (fun _ ↦ measurable_const) hpos hSNR hσ
  have hμ_eq : ∀ (n : ℕ) (i : Fin n),
      μ_cl n (z n i) = if i.1 % 2 = 0 then (0 : EuclideanSpace ℝ (Fin 1))
        else WithLp.toLp 2 (fun _ : Fin 1 ↦ (n : ℝ)) := fun n i ↦ by
    dsimp only [μ_cl, z]
    by_cases h0 : i.1 % 2 = 0
    · simp [h0]
    · simp [Fin.ext_iff, h0]
  refine hmain.congr ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    dsimp only
    simp_rw [hμ_eq]
    rfl
  · exact Filter.Eventually.of_forall fun n ↦ by dsimp only; rw [Real.sqrt_one, div_one]

end ConcreteWitness

end Papers.arxiv_2409_19129

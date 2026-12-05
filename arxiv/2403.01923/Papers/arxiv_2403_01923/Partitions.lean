module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2403_01923.Preliminaries

import PaperLib.Combinatorics.Partition.Boltzmann
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Euler Partition Product and Restricted Partition Generating Functions (Section 3.3)

This module develops Section 3.3 of `arXiv:2403.01923v1` under standard Lean axioms:

1. Euler's analytic generating product for unrestricted integer partitions on the complex open unit
   disk $\lvert q \rvert < 1$: `hasSum_card_partition_mul_pow`.
2. Univariate generating series $f_A(q) = \prod_{a \in A} (1 - q^a)^{-1}$ for an arbitrary set
   $A \subseteq \mathbb{Z}_{>0}$ of positive integers: `coeff_univarRestrictedPartGenSeries`.
3. Lemma 3 (`\label{gen fn lem}`) for an arbitrary set $A \subseteq \mathbb{Z}_{>0}$ of positive
   integers in `MvPowerSeries (Fin 2) ℤ`: `restrictedPartCount`, `distinctRestrictedPartCount`,
   `restrictedPartGenSeries`, `distinctRestrictedPartGenSeries`, `coeff_restrictedPartGenSeries`,
   `neg_one_pow_mul_coeff_distinctRestrictedPartGenSeries`, together with finite-set (`Finset ℕ`)
   and `{1, ..., a}` (`Finset.Icc 1 a`) specializations.

## Main declarations

* `Papers.«arxiv-2403.01923».hasSum_card_partition_mul_pow`: Euler's analytic partition product on
  the complex open unit disk $\lVert q \rVert < 1$.
* `Papers.«arxiv-2403.01923».restrictedPartCount`,
  `Papers.«arxiv-2403.01923».distinctRestrictedPartCount`: counts of partitions (respectively,
  distinct-part partitions) of $b$ into $k$ parts all belonging to an arbitrary set $A \subseteq
  \mathbb{N}$.
* `Papers.«arxiv-2403.01923».restrictedPartGenSeries`,
  `Papers.«arxiv-2403.01923».distinctRestrictedPartGenSeries`,
  `Papers.«arxiv-2403.01923».coeff_restrictedPartGenSeries`,
  `Papers.«arxiv-2403.01923».neg_one_pow_mul_coeff_distinctRestrictedPartGenSeries`: formal infinite
  products $\prod_{a \in A} (1 - z q^a)^{-1}$ and $\prod_{a \in A} (1 - z q^a)$ for arbitrary
  sets $A$ of positive integers and exact $z^k q^b$ coefficient extractions (Lemma 3).
* `Papers.«arxiv-2403.01923».coeff_finset_prod_inv_one_sub`,
  `Papers.«arxiv-2403.01923».neg_one_pow_mul_coeff_finset_prod_one_sub`,
  `Papers.«arxiv-2403.01923».coeff_Icc_one_prod_inv_one_sub`,
  `Papers.«arxiv-2403.01923».neg_one_pow_mul_coeff_Icc_one_prod_one_sub`: finite-set and
  $\{1, \dots, a\}$ specializations.
* `Papers.«arxiv-2403.01923».coeff_univarRestrictedPartGenSeries`: univariate $f_A(q)$ generating
  function identity.
-/

@[expose] public section

namespace Papers.arxiv_2403_01923

open Finset
open scoped MvPowerSeries.WithPiTopology Topology

/-! ### Section 3.3: Analytic Euler Partition Product on the Open Unit Disk -/

private lemma partition_sigma_ext {p q : Σ n : ℕ, Nat.Partition n} (h : p.2.parts = q.2.parts) :
    p = q := by
  rcases p with ⟨_, ⟨_, _, rfl⟩⟩
  rcases q with ⟨_, ⟨_, _, rfl⟩⟩
  dsimp only at h
  subst h
  rfl

private noncomputable def sigmaPartitionEquivFinsupp :
    (Σ n : ℕ, Nat.Partition n) ≃ (ℕ →₀ ℕ) where
  toFun p :=
    { support := p.2.parts.toFinset.image (· - 1)
      toFun k := p.2.parts.count (k + 1)
      mem_support_toFun k := by
        simp only [Finset.mem_image, Multiset.mem_toFinset, ne_eq, Multiset.count_eq_zero,
          not_not]
        exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ by rwa [Nat.sub_add_cancel (p.2.parts_pos hm)],
          fun hk ↦ ⟨k + 1, hk, Nat.add_sub_cancel k 1⟩⟩ }
  invFun m :=
    let parts : Multiset ℕ := ∑ k ∈ m.support, Multiset.replicate (m k) (k + 1)
    ⟨parts.sum, ⟨parts, fun hi ↦ by
      rcases Multiset.mem_sum.mp hi with ⟨_, _, hk⟩
      rw [Multiset.mem_replicate] at hk; omega, rfl⟩⟩
  left_inv p := partition_sigma_ext <| by
    ext m
    dsimp only
    rw [Multiset.count_sum']
    by_cases hmem : m ∈ p.2.parts
    · rw [Finset.sum_eq_single (m - 1)
        (fun _ _ hk ↦ by rw [Multiset.count_replicate]; split_ifs <;> [omega; rfl])
        (fun h ↦ (h (Finset.mem_image.mpr ⟨m, Multiset.mem_toFinset.mpr hmem, rfl⟩)).elim)]
      simp [Nat.sub_add_cancel (p.2.parts_pos hmem)]
    · rw [Multiset.count_eq_zero.mpr hmem]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Multiset.count_replicate]; split_ifs with h <;> [subst h; rfl]
        exact Multiset.count_eq_zero.mpr hmem
  right_inv m := by
    ext k
    simp only [Finsupp.coe_mk]
    rw [Multiset.count_sum']
    by_cases hk : k ∈ m.support
    · rw [Finset.sum_eq_single k
        (fun _ _ _ ↦ by rw [Multiset.count_replicate]; split_ifs <;> [omega; rfl])
        (fun h ↦ (h hk).elim)]
      simp
    · rw [Finsupp.notMem_support_iff.mp hk]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Multiset.count_replicate]; split_ifs with h <;> [skip; rfl]
        exact (hk ((show j = k by omega) ▸ hj)).elim

private lemma sigmaPartitionEquivFinsupp_sum_size (p : Σ n : ℕ, Nat.Partition n) :
    ∑ k ∈ (sigmaPartitionEquivFinsupp p).support, (sigmaPartitionEquivFinsupp p k) * (k + 1) =
      p.1 := by
  simpa [sigmaPartitionEquivFinsupp, Multiset.sum_sum, Multiset.sum_replicate] using
    congrArg Sigma.fst (sigmaPartitionEquivFinsupp.left_inv p)

private lemma summable_finsupp_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ →₀ ℕ ↦ ∏ k ∈ m.support, r ^ (m k * (k + 1)))
      (∏' k : ℕ, (1 - r ^ (k + 1))⁻¹) := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    have heq : (fun m : ℕ →₀ ℕ ↦ ∏ k ∈ m.support, (0 : ℝ) ^ (m k * (k + 1))) =
        fun m ↦ if m = 0 then (1 : ℝ) else 0 := funext fun m ↦ by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [ite_eq_right hm0]
        obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hm0
        refine Finset.prod_eq_zero hk ?_
        have hmk : m k ≠ 0 := Finsupp.mem_support_iff.mp hk
        exact zero_pow (Nat.mul_ne_zero hmk (Nat.succ_ne_zero k))
    rw [heq]
    have htprod : (∏' k : ℕ, (1 - (0 : ℝ) ^ (k + 1))⁻¹) = 1 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [htprod]
    exact hasSum_ite_eq 0 1
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    let t : ℝ := -Real.log r
    have ht : 0 < t := by dsimp [t]; rw [neg_pos]; exact Real.log_neg hr_pos hr1
    have hr_exp : ∀ n : ℕ, r ^ n = Real.exp (-t * n) := fun n ↦ by
      rw [show -t * (n : ℝ) = (n : ℝ) * Real.log r by dsimp [t]; ring,
        mul_comm (n : ℝ), ← Real.rpow_def_of_pos hr_pos, Real.rpow_natCast]
    have hb := Nat.Partition.hasSum_boltzmannWeight_exp ht
    have hcomp := sigmaPartitionEquivFinsupp.symm.hasSum_iff.mpr hb
    have hcongr : HasSum (fun m : ℕ →₀ ℕ ↦ ∏ k ∈ m.support, r ^ (m k * (k + 1)))
        (Nat.Partition.boltzmannZ t) := by
      refine hcomp.congr_fun fun m ↦ ?_
      change ∏ k ∈ m.support, r ^ (m k * (k + 1)) =
        Real.exp (-t * ((sigmaPartitionEquivFinsupp.symm m).1 : ℝ))
      have hsz : (sigmaPartitionEquivFinsupp.symm m).1 = ∑ k ∈ m.support, m k * (k + 1) := by
        have h := sigmaPartitionEquivFinsupp_sum_size (sigmaPartitionEquivFinsupp.symm m)
        simpa [sigmaPartitionEquivFinsupp.apply_symm_apply] using h.symm
      rw [hsz, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hr_exp (m k * (k + 1)), Nat.cast_mul]
    have htprod : Nat.Partition.boltzmannZ t = ∏' k : ℕ, (1 - r ^ (k + 1))⁻¹ := by
      rw [Nat.Partition.boltzmannZ_def]
      refine tprod_congr fun k ↦ ?_
      rw [hr_exp (k + 1), Nat.cast_add, Nat.cast_one]
    exact htprod ▸ hcongr

/-- **Euler's analytic partition product**: for every complex $q \in \mathbb{C}$ on the open unit
disk $\lVert q \rVert < 1$,
$$\sum_{n=0}^\infty p(n) q^n = \prod_{k=0}^\infty (1 - q^{k+1})^{-1}.$$ -/
theorem hasSum_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℂ) * q ^ n)
      (∏' k : ℕ, (1 - q ^ (k + 1))⁻¹) := by
  classical
  have hnorm_sum : HasSum (fun m : ℕ →₀ ℕ ↦ ‖∏ k ∈ m.support, q ^ (m k * (k + 1))‖)
      (∏' k : ℕ, (1 - ‖q‖ ^ (k + 1))⁻¹) := by
    refine (summable_finsupp_pow_of_lt_one (norm_nonneg q) hq).congr_fun fun m ↦ ?_
    rw [norm_prod]
    exact Finset.prod_congr rfl fun k _ ↦ norm_pow q _
  have hsummable_m : Summable (fun m : ℕ →₀ ℕ ↦ ∏ k ∈ m.support, q ^ (m k * (k + 1))) :=
    hnorm_sum.summable.of_norm
  have hpow_eq : ∀ p : Σ n : ℕ, Nat.Partition n,
      (∏ k ∈ (sigmaPartitionEquivFinsupp p).support, q ^ (sigmaPartitionEquivFinsupp p k * (k + 1)))
        = q ^ p.1 := fun p ↦ by
    have hsum := sigmaPartitionEquivFinsupp_sum_size p
    rw [Finset.prod_pow_eq_pow_sum _ (fun k ↦ sigmaPartitionEquivFinsupp p k * (k + 1)) q, hsum]
  have hhas_sigma : HasSum (fun p : Σ n : ℕ, Nat.Partition n ↦ q ^ p.1)
      (∑' m : ℕ →₀ ℕ, ∏ k ∈ m.support, q ^ (m k * (k + 1))) :=
    (sigmaPartitionEquivFinsupp.hasSum_iff.mpr hsummable_m.hasSum).congr_fun fun p ↦
      (hpow_eq p).symm
  have hhas_nat : HasSum (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℂ) * q ^ n)
      (∑' m : ℕ →₀ ℕ, ∏ k ∈ m.support, q ^ (m k * (k + 1))) := by
    have hsumm_sigma : Summable (fun p : Σ n : ℕ, Nat.Partition n ↦ q ^ p.1) :=
      hhas_sigma.summable
    have htsum_eq :
        ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n =
          ∑' m : ℕ →₀ ℕ, ∏ k ∈ m.support, q ^ (m k * (k + 1)) := by
      rw [← hhas_sigma.tsum_eq,
        hsumm_sigma.tsum_sigma' (fun n ↦ (hasSum_fintype fun _ : Nat.Partition n ↦ q ^ n).summable)]
      exact tsum_congr fun n ↦ by simp [tsum_fintype]
    have hsumm_nat : Summable (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) :=
      (hsumm_sigma.sigma' (fun n ↦ (hasSum_fintype _).summable)).congr fun n ↦ by
        simp [tsum_fintype]
    rw [← htsum_eq]
    exact hsumm_nat.hasSum
  have htprod_eq :
      ∑' m : ℕ →₀ ℕ, ∏ k ∈ m.support, q ^ (m k * (k + 1)) =
        ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
    have summable_fin_prod : ∀ N : ℕ,
        Summable (fun m : Fin N → ℕ ↦ ∏ k : Fin N, (‖q‖ ^ (k.1 + 1)) ^ (m k)) := by
      intro N
      induction N with
      | zero => exact (hasSum_fintype _).summable
      | succ N ih =>
        have hj : Summable (fun j : ℕ ↦ (‖q‖ ^ (N + 1)) ^ j) :=
          summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _)
            (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero N))
        have hmul := summable_mul_of_summable_norm (ih.congr fun m ↦ (Real.norm_of_nonneg
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg (norm_nonneg q) _) _)).symm)
          (hj.congr fun j ↦
            (Real.norm_of_nonneg (pow_nonneg (pow_nonneg (norm_nonneg q) _) _)).symm)
        let eSnoc : ((Fin N → ℕ) × ℕ) ≃ (Fin (N + 1) → ℕ) :=
          ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last N)),
            fun _ ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last], Fin.snoc_init_self⟩
        have hmul' : Summable ((fun f : Fin (N + 1) → ℕ ↦
            ∏ k : Fin (N + 1), (‖q‖ ^ (k.1 + 1)) ^ (f k)) ∘ eSnoc) :=
          hmul.congr fun p ↦ by simp [eSnoc, Fin.prod_univ_castSucc]
        exact eSnoc.summable_iff.mp hmul'
    have hprod_fin : ∀ N : ℕ,
        (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))⁻¹) =
          ∑' (m : Fin N → ℕ), ∏ k : Fin N, (q ^ (k.1 + 1)) ^ (m k) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ, ih]
        have hq_lt1 : ‖q ^ (N + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero N)
        have hgeomN : HasSum (fun j : ℕ ↦ (q ^ (N + 1)) ^ j) (1 - q ^ (N + 1))⁻¹ :=
          hasSum_geometric_of_norm_lt_one hq_lt1
        have hm_abs : Summable (fun m : Fin N → ℕ ↦ ‖∏ k : Fin N, (q ^ (k.1 + 1)) ^ (m k)‖) := by
          refine (summable_fin_prod N).congr fun m ↦ ?_
          rw [norm_prod]
          exact Finset.prod_congr rfl fun k _ ↦ ((norm_pow (q ^ (k.1 + 1)) (m k)).trans
            (by rw [norm_pow])).symm
        have hj_abs : Summable (fun j : ℕ ↦ ‖(q ^ (N + 1)) ^ j‖) :=
          (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _)
            (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero N))).congr fun j ↦ by
            rw [norm_pow, norm_pow]
        have hmul := tsum_mul_tsum_of_summable_norm hm_abs hj_abs
        rw [hgeomN.tsum_eq] at hmul
        rw [hmul]
        let eSnoc : ((Fin N → ℕ) × ℕ) ≃ (Fin (N + 1) → ℕ) :=
          ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last N)),
            fun _ ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last], Fin.snoc_init_self⟩
        rw [← eSnoc.tsum_eq]
        exact tsum_congr fun p ↦ by simp [eSnoc, Fin.prod_univ_castSucc]
    have hhas_finsupp_N : ∀ N : ℕ,
        (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))⁻¹) =
          ∑' m : ℕ →₀ ℕ,
            if m.support ⊆ Finset.range N then ∏ k ∈ m.support, q ^ (m k * (k + 1)) else 0 := by
      intro N
      let eFin : (Fin N → ℕ) ≃ {m : ℕ →₀ ℕ // m.support ⊆ Finset.range N} :=
        { toFun := fun g ↦
            ⟨(Finsupp.equivFunOnFinite.symm g).mapDomain Fin.val, fun k hk ↦
              Finset.mem_range.mpr <| by
                by_contra h
                have h0 : ((Finsupp.equivFunOnFinite.symm g).mapDomain Fin.val) k = 0 :=
                  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨_, _⟩, _⟩ ↦ by omega
                exact Finsupp.mem_support_iff.mp hk h0⟩
          invFun := fun m k ↦ m.1 k.1
          left_inv := fun g ↦ funext fun k ↦ by
            simpa using Finsupp.mapDomain_apply_of_injective Fin.val_injective
              (Finsupp.equivFunOnFinite.symm g) k
          right_inv := fun m ↦ Subtype.ext <| Finsupp.ext fun k ↦ by
            by_cases hk : k < N
            · simpa using Finsupp.mapDomain_apply_of_injective Fin.val_injective
                (Finsupp.equivFunOnFinite.symm fun k : Fin N ↦ m.1 k.1) ⟨k, hk⟩
            · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨_, _⟩, _⟩ ↦ by omega]
              exact (Finsupp.notMem_support_iff.mp fun hm ↦
                hk (Finset.mem_range.mp (m.2 hm))).symm }
      have hsub_tsum :
          (∑' m : {m : ℕ →₀ ℕ // m.support ⊆ Finset.range N},
            ∏ k ∈ m.1.support, q ^ (m.1 k * (k + 1))) =
          ∑' m : ℕ →₀ ℕ,
            if m.support ⊆ Finset.range N then ∏ k ∈ m.support, q ^ (m k * (k + 1)) else 0 := by
        have hts := tsum_subtype {m : ℕ →₀ ℕ | m.support ⊆ Finset.range N}
          (fun m : ℕ →₀ ℕ ↦ ∏ k ∈ m.support, q ^ (m k * (k + 1)))
        refine (tsum_congr fun m ↦ rfl).trans ?_
        change ∑' m : {m : ℕ →₀ ℕ // m ∈ {m : ℕ →₀ ℕ | m.support ⊆ Finset.range N}},
            ∏ k ∈ m.1.support, q ^ (m.1 k * (k + 1)) = _
        rw [hts]
        refine tsum_congr fun m ↦ ?_
        rw [Set.indicator_apply]
        simp [Set.mem_ofPred_eq]
      rw [← hsub_tsum, hprod_fin N, ← eFin.tsum_eq]
      refine tsum_congr fun g ↦ ?_
      have hprod_sub : ∏ k ∈ Finset.range N, q ^ ((eFin g).1 k * (k + 1)) =
          ∏ k ∈ (eFin g).1.support, q ^ ((eFin g).1 k * (k + 1)) := by
        symm
        refine Finset.prod_subset (eFin g).2 fun k _ hnk ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hnk, zero_mul, pow_zero]
      rw [← hprod_sub, ← Fin.prod_univ_eq_prod_range (fun k ↦ q ^ ((eFin g).1 k * (k + 1))) N]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have heq : (eFin g).1 k.1 = g k := by
        simpa [eFin] using Finsupp.mapDomain_apply_of_injective Fin.val_injective
          (Finsupp.equivFunOnFinite.symm g) k
      rw [heq, ← pow_mul, mul_comm]
    have htprod_conv : Multipliable (fun k : ℕ ↦ (1 - q ^ (k + 1))⁻¹) := by
      have h1sub : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) :=
        multipliable_one_sub_of_summable (f := fun k : ℕ ↦ q ^ (k + 1)) <|
          ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).congr fun k ↦ by
            rw [norm_pow, pow_succ']
      have hne : ∏' k : ℕ, (1 - q ^ (k + 1)) ≠ 0 := by
        refine tprod_one_add_ne_zero_of_summable (f := fun k : ℕ ↦ -(q ^ (k + 1))) ?_ ?_
        · intro k h0
          have hqk : q ^ (k + 1) = 1 := by
            have hsub0 : 1 - q ^ (k + 1) = 0 := by simpa [sub_eq_add_neg] using h0
            exact (sub_eq_zero.mp hsub0).symm
          have hnorm1 : ‖q ^ (k + 1)‖ = 1 := by rw [hqk, norm_one]
          have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
          rw [norm_pow] at hnorm1
          linarith
        · simpa only [norm_neg] using
            ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).congr fun k ↦ by
              rw [norm_pow, pow_succ']
      exact (h1sub.hasProd.inv₀ hne).multipliable
    have htend_prod : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - q ^ (k + 1))⁻¹)
        Filter.atTop (𝓝 (∏' k : ℕ, (1 - q ^ (k + 1))⁻¹)) :=
      htprod_conv.hasProd.tendsto_prod_nat
    have htend_sum : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - q ^ (k + 1))⁻¹)
        Filter.atTop (𝓝 (∑' m : ℕ →₀ ℕ, ∏ k ∈ m.support, q ^ (m k * (k + 1)))) := by
      simp_rw [hhas_finsupp_N]
      refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ →₀ ℕ ↦
          ‖∏ k ∈ m.support, q ^ (m k * (k + 1))‖) hnorm_sum.summable ?_ ?_
      · intro m
        have hm_ev : ∀ᶠ N in Filter.atTop, m.support ⊆ Finset.range N :=
          Filter.eventually_atTop.mpr ⟨m.support.sup id + 1, fun N hN k hk ↦
            Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hk) (by omega))⟩
        exact tendsto_const_nhds.congr' (hm_ev.mono fun N hN ↦ (ite_eq_left hN).symm)
      · refine Filter.Eventually.of_forall fun N m ↦ ?_
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
    exact tendsto_nhds_unique htend_sum htend_prod
  exact htprod_eq ▸ hhas_nat

/-! ### Section 3.3: Bivariate Monomials and Restricted Partitions in `A ⊆ ℤ_{>0}` -/

/-- Number of partitions of $b \in \mathbb{N}$ into $k \in \mathbb{N}$ parts each belonging to
$A \subseteq \mathbb{N}$. -/
noncomputable def restrictedPartCount (A : Set ℕ) (k b : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition b // p.parts.card = k ∧ ∀ x ∈ p.parts, x ∈ A}

/-- Definitional unfolding of `restrictedPartCount`. -/
theorem restrictedPartCount_def (A : Set ℕ) (k b : ℕ) :
    restrictedPartCount A k b =
      Nat.card {p : Nat.Partition b // p.parts.card = k ∧ ∀ x ∈ p.parts, x ∈ A} :=
  rfl

/-- Finset cardinality characterization of `restrictedPartCount`. -/
theorem restrictedPartCount_eq_card (A : Set ℕ) (k b : ℕ)
    [DecidablePred (fun p : Nat.Partition b ↦ p.parts.card = k ∧ ∀ x ∈ p.parts, x ∈ A)] :
    restrictedPartCount A k b =
      #{p : Nat.Partition b | p.parts.card = k ∧ ∀ x ∈ p.parts, x ∈ A} := by
  rw [restrictedPartCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number of partitions of $b \in \mathbb{N}$ into $k \in \mathbb{N}$ pairwise distinct
(`Multiset.Nodup`) parts each belonging to $A \subseteq \mathbb{N}$. -/
noncomputable def distinctRestrictedPartCount (A : Set ℕ) (k b : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition b // p.parts.card = k ∧ p.parts.Nodup ∧ ∀ x ∈ p.parts, x ∈ A}

/-- Definitional unfolding of `distinctRestrictedPartCount`. -/
theorem distinctRestrictedPartCount_def (A : Set ℕ) (k b : ℕ) :
    distinctRestrictedPartCount A k b =
      Nat.card {p : Nat.Partition b // p.parts.card = k ∧ p.parts.Nodup ∧ ∀ x ∈ p.parts, x ∈ A} :=
  rfl

/-- Finset cardinality characterization of `distinctRestrictedPartCount`. -/
theorem distinctRestrictedPartCount_eq_card (A : Set ℕ) (k b : ℕ)
    [DecidablePred (fun p : Nat.Partition b ↦
      p.parts.card = k ∧ p.parts.Nodup ∧ ∀ x ∈ p.parts, x ∈ A)] :
    distinctRestrictedPartCount A k b =
      #{p : Nat.Partition b | p.parts.card = k ∧ p.parts.Nodup ∧ ∀ x ∈ p.parts, x ∈ A} := by
  rw [distinctRestrictedPartCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number of partitions of $b \in \mathbb{N}$ into any number of parts all belonging to
$A \subseteq \mathbb{N}$. -/
noncomputable def unrestrictedPartCountIn (A : Set ℕ) (b : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition b // ∀ x ∈ p.parts, x ∈ A}

/-- Definitional unfolding of `unrestrictedPartCountIn`. -/
theorem unrestrictedPartCountIn_def (A : Set ℕ) (b : ℕ) :
    unrestrictedPartCountIn A b = Nat.card {p : Nat.Partition b // ∀ x ∈ p.parts, x ∈ A} :=
  rfl

/-- Exponent tuple `(k, b) : Fin 2 →₀ ℕ` representing $z^k q^b$ (`0` tracks $z$, `1` tracks $q$).
-/
noncomputable def bivarMonom (k b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 b

/-- Definitional unfolding of `bivarMonom`. -/
theorem bivarMonom_def (k b : ℕ) :
    bivarMonom k b = Finsupp.single 0 k + Finsupp.single 1 b :=
  rfl

/-- Evaluation of `bivarMonom k b` at coordinate `0` (the $z$-exponent). -/
@[simp, grind =]
theorem bivarMonom_apply_zero (k b : ℕ) : bivarMonom k b 0 = k := by
  simp [bivarMonom]

/-- Evaluation of `bivarMonom k b` at coordinate `1` (the $q$-exponent). -/
@[simp, grind =]
theorem bivarMonom_apply_one (k b : ℕ) : bivarMonom k b 1 = b := by
  simp [bivarMonom]

/-- Zero exponent tuple `bivarMonom 0 0 = 0`. -/
@[simp, grind =]
theorem bivarMonom_zero_zero : bivarMonom 0 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Componentwise addition law for `bivarMonom`. -/
@[simp, grind =]
theorem bivarMonom_add (k₁ b₁ k₂ b₂ : ℕ) :
    bivarMonom k₁ b₁ + bivarMonom k₂ b₂ = bivarMonom (k₁ + k₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp

/-- Scalar multiplication law for `bivarMonom`. -/
@[simp, grind =]
theorem bivarMonom_smul (m k b : ℕ) :
    m • bivarMonom k b = bivarMonom (m * k) (m * b) := by
  ext i; fin_cases i <;> simp

/-- Finite-sum linearity of `bivarMonom`. -/
theorem bivarMonom_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    ∑ i ∈ s, bivarMonom (f i) (g i) = bivarMonom (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, bivarMonom_add, Finset.sum_insert hi, Finset.sum_insert hi]

/-- Every exponent tuple `d : Fin 2 →₀ ℕ` equals `bivarMonom (d 0) (d 1)`. -/
@[simp, grind =]
theorem bivarMonom_self (d : Fin 2 →₀ ℕ) : bivarMonom (d 0) (d 1) = d := by
  ext i; fin_cases i <;> simp

/-- Bivariate formal infinite product generating function
$\prod_{a \in A} (1 - z q^a)^{-1} \in \mathbb{Z}\llbracket z, q \rrbracket$ for partitions into
parts from $A \subseteq \mathbb{N}$ (under `MvPowerSeries.WithPiTopology`). -/
noncomputable def restrictedPartGenSeries (A : Set ℕ) : MvPowerSeries (Fin 2) ℤ :=
  ∏' x : A, MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)) 1

/-- Definitional unfolding of `restrictedPartGenSeries`. -/
theorem restrictedPartGenSeries_def (A : Set ℕ) :
    restrictedPartGenSeries A =
      ∏' x : A, MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)) 1 :=
  rfl

/-- Bivariate formal infinite product generating function
$\prod_{a \in A} (1 - z q^a) \in \mathbb{Z}\llbracket z, q \rrbracket$ for distinct-part
partitions from $A \subseteq \mathbb{N}$ (under `MvPowerSeries.WithPiTopology`). -/
noncomputable def distinctRestrictedPartGenSeries (A : Set ℕ) : MvPowerSeries (Fin 2) ℤ :=
  ∏' x : A, (1 - MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ))

/-- Definitional unfolding of `distinctRestrictedPartGenSeries`. -/
theorem distinctRestrictedPartGenSeries_def (A : Set ℕ) :
    distinctRestrictedPartGenSeries A =
      ∏' x : A, (1 - MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)) :=
  rfl

/-- Univariate formal infinite product generating function
$f_A(q) = \prod_{a \in A} (1 - q^a)^{-1} \in \mathbb{Z}\llbracket q \rrbracket$ for partitions
into parts from $A \subseteq \mathbb{N}$. -/
noncomputable def univarRestrictedPartGenSeries (A : Set ℕ) : PowerSeries ℤ :=
  ∏' x : A,
    MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (Finsupp.single () x.1) (1 : ℤ)) 1

/-- Definitional unfolding of `univarRestrictedPartGenSeries`. -/
theorem univarRestrictedPartGenSeries_def (A : Set ℕ) :
    univarRestrictedPartGenSeries A =
      ∏' x : A,
        MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (Finsupp.single () x.1) (1 : ℤ)) 1 :=
  rfl

/-! ### Section 3.3: Truncation Convergence and Coefficient Extraction for Arbitrary `A ⊆ ℤ_{>0}`
-/

private lemma coeff_invOfUnit_one_sub_monomial_aux {σ : Type*} (m : σ →₀ ℕ)
    (hm : m ≠ 0) (d : σ →₀ ℕ) :
    ((∃ r : ℕ, d = r • m) →
      MvPowerSeries.coeff d
        (MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial m (1 : ℤ)) 1) = 1) ∧
    ((¬ ∃ r : ℕ, d = r • m) →
      MvPowerSeries.coeff d
        (MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial m (1 : ℤ)) 1) = 0) := by
  classical
  let f : MvPowerSeries σ ℤ := 1 - MvPowerSeries.monomial m (1 : ℤ)
  let g : MvPowerSeries σ ℤ := fun e : σ →₀ ℕ ↦ if ∃ r : ℕ, e = r • m then (1 : ℤ) else 0
  have hf_const : MvPowerSeries.constantCoeff f = (1 : ℤˣ) := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.coeff 0 (1 - MvPowerSeries.monomial m (1 : ℤ)) = 1
    rw [map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial, ite_eq_left rfl,
      ite_eq_right hm.symm, sub_zero]
  have hmul : f * g = 1 := by
    ext e
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one]
    have hcoeff_f : ∀ u : σ →₀ ℕ, MvPowerSeries.coeff u f =
        (if u = 0 then (1 : ℤ) else 0) - (if u = m then 1 else 0) := fun u ↦ by
      simp [f, map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial]
    simp_rw [hcoeff_f, sub_mul]
    rw [Finset.sum_sub_distrib]
    have hs1 : ∑ x ∈ Finset.antidiagonal e,
        (if x.1 = 0 then (1 : ℤ) else 0) * MvPowerSeries.coeff x.2 g =
        MvPowerSeries.coeff e g := by
      rw [Finset.sum_eq_single (0, e)]
      · simp
      · rintro ⟨u, v⟩ huv hne
        have hu0 : u ≠ 0 := by
          intro hu; subst hu
          rw [Finset.mem_antidiagonal, zero_add] at huv
          exact hne (Prod.ext rfl huv)
        simp [hu0]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add e)) h
    have hs2 : ∑ x ∈ Finset.antidiagonal e,
        (if x.1 = m then (1 : ℤ) else 0) * MvPowerSeries.coeff x.2 g =
        if m ≤ e then MvPowerSeries.coeff (e - m) g else 0 := by
      by_cases hle : m ≤ e
      · rw [ite_eq_left hle, Finset.sum_eq_single (m, e - m)]
        · simp
        · rintro ⟨u, v⟩ huv hne
          rw [Finset.mem_antidiagonal] at huv
          have hu : u ≠ m := by
            intro h; subst h
            exact hne (Prod.ext rfl (tsub_eq_of_eq_add_rev huv.symm).symm)
          simp [hu]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)) h
      · rw [ite_eq_right hle]
        refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
        rw [Finset.mem_antidiagonal] at huv
        have hu : u ≠ m := fun h ↦ hle (h ▸ huv ▸ le_self_add)
        simp [hu]
    rw [hs1, hs2, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
    dsimp only [g]
    by_cases he0 : e = 0
    · subst he0
      have hnle : ¬ m ≤ (0 : σ →₀ ℕ) := fun h ↦ hm (le_zero_iff.mp h)
      rw [ite_eq_left rfl, ite_eq_right hnle, sub_zero, ite_eq_left ⟨0, by simp⟩]
    · rw [ite_eq_right he0]
      by_cases he_form : ∃ r : ℕ, e = r • m
      · obtain ⟨r, hr⟩ := he_form
        have hr_pos : 1 ≤ r := by
          rcases Nat.eq_zero_or_pos r with rfl | hpos
          · rw [zero_smul] at hr; exact absurd hr he0
          · exact hpos
        have hle : m ≤ e := by
          rw [hr, ← Nat.sub_add_cancel hr_pos, add_smul, one_smul]
          exact le_add_self
        have hsub : ∃ s : ℕ, e - m = s • m := ⟨r - 1, by
          rw [hr, ← Nat.sub_add_cancel hr_pos, add_smul, one_smul, add_tsub_cancel_right,
            Nat.add_sub_cancel]⟩
        rw [ite_eq_left ⟨r, hr⟩, ite_eq_left hle, ite_eq_left hsub, sub_self]
      · rw [ite_eq_right he_form]
        by_cases hle : m ≤ e
        · rw [ite_eq_left hle]
          have hnsub : ¬ ∃ s : ℕ, e - m = s • m := by
            rintro ⟨s, hs⟩
            apply he_form
            refine ⟨s + 1, ?_⟩
            rw [← add_tsub_cancel_of_le hle, hs, add_smul, one_smul, add_comm]
          rw [ite_eq_right hnsub, sub_zero]
        · rw [ite_eq_right hle, sub_zero]
  have hinv : MvPowerSeries.invOfUnit f 1 = g := by
    have heq := congrArg (· * g) (MvPowerSeries.invOfUnit_mul f 1 hf_const)
    rw [mul_assoc, hmul, mul_one, one_mul] at heq
    exact heq
  rw [hinv, MvPowerSeries.coeff_apply]
  dsimp only [g]
  exact ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩

/-- Coefficient formula for $(1 - X^m)^{-1}$ in `MvPowerSeries σ ℤ` when $m \neq 0$. -/
theorem coeff_invOfUnit_one_sub_monomial {σ : Type*} (m : σ →₀ ℕ)
    (hm : m ≠ 0) (d : σ →₀ ℕ) [Decidable (∃ r : ℕ, d = r • m)] :
    MvPowerSeries.coeff d (MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial m (1 : ℤ)) 1) =
      if ∃ r : ℕ, d = r • m then (1 : ℤ) else 0 := by
  have haux := coeff_invOfUnit_one_sub_monomial_aux m hm d
  by_cases h : ∃ r : ℕ, d = r • m
  · rw [ite_eq_left h]; exact haux.1 h
  · rw [ite_eq_right h]; exact haux.2 h

private lemma coeff_invOfUnit_one_sub_bivarMonom (j : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ)) 1) =
    if d = bivarMonom (d 0) ((d 0) * j) then (1 : ℤ) else 0 := by
  classical
  have hm : bivarMonom 1 j ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h
    simp at h0
  rw [coeff_invOfUnit_one_sub_monomial (bivarMonom 1 j) hm d]
  have hiff : (∃ r : ℕ, d = r • bivarMonom 1 j) ↔ d = bivarMonom (d 0) ((d 0) * j) := by
    constructor
    · rintro ⟨r, rfl⟩; simp
    · intro h; exact ⟨d 0, by simpa using h⟩
  rw [if_congr hiff rfl rfl]

private lemma coeff_mul_prod_eq_of_coeff_zero {σ ι : Type*} (d : σ →₀ ℕ)
    (P : MvPowerSeries σ ℤ) (t : Finset ι) (g : ι → MvPowerSeries σ ℤ)
    (hg : ∀ x ∈ t, MvPowerSeries.coeff 0 (g x) = 1 ∧
      ∀ e ≤ d, e ≠ 0 → MvPowerSeries.coeff e (g x) = 0) :
    ∀ e ≤ d, MvPowerSeries.coeff e (P * ∏ x ∈ t, g x) = MvPowerSeries.coeff e P := by
  classical
  induction t using Finset.induction_on generalizing P with
  | empty => intro e _; simp
  | insert x t hx ih =>
    intro e hed
    have hx_prop := hg x (Finset.mem_insert_self x t)
    have ht_prop : ∀ y ∈ t, MvPowerSeries.coeff 0 (g y) = 1 ∧
        ∀ e' ≤ d, e' ≠ 0 → MvPowerSeries.coeff e' (g y) = 0 :=
      fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert hx, ← mul_assoc, ih (P * g x) ht_prop e hed, MvPowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (e, 0)]
    · rw [hx_prop.1, mul_one]
    · rintro ⟨u, v⟩ huv hne
      rw [Finset.mem_antidiagonal] at huv
      have hv0 : v ≠ 0 := by
        intro hv; subst hv; rw [add_zero] at huv
        exact hne (Prod.ext huv rfl)
      have hvle : v ≤ d := (huv ▸ le_add_self).trans hed
      rw [hx_prop.2 v hvle hv0, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero e)) h

private lemma hasProd_mvPowerSeries_of_trunc {σ ι : Type*} (f : ι → MvPowerSeries σ ℤ)
    (s_of : (σ →₀ ℕ) → Finset ι)
    (hf : ∀ d x, x ∉ s_of d →
      MvPowerSeries.coeff 0 (f x) = 1 ∧ ∀ e ≤ d, e ≠ 0 → MvPowerSeries.coeff e (f x) = 0) :
    ∃ L : MvPowerSeries σ ℤ,
      HasProd f L ∧ ∀ d : σ →₀ ℕ, MvPowerSeries.coeff d L =
        MvPowerSeries.coeff d (∏ x ∈ s_of d, f x) := by
  classical
  let L : MvPowerSeries σ ℤ := fun d ↦ MvPowerSeries.coeff d (∏ x ∈ s_of d, f x)
  refine ⟨L, ?_, fun d ↦ rfl⟩
  rw [HasProd, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  have hev : ∀ᶠ s : Finset ι in Filter.atTop,
      MvPowerSeries.coeff d (∏ x ∈ s, f x) = MvPowerSeries.coeff d L := by
    refine Filter.eventually_atTop.mpr ⟨s_of d, fun s hs ↦ ?_⟩
    rw [← Finset.prod_sdiff hs, mul_comm]
    refine (coeff_mul_prod_eq_of_coeff_zero d (∏ x ∈ s_of d, f x) (s \ s_of d) f
      (fun x hx ↦ hf d x (Finset.mem_sdiff.mp hx).2) d le_rfl).trans ?_
    rfl
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Coefficient stabilization for infinite products in `MvPowerSeries σ ℤ` via finite cutoffs. -/
theorem tprod_mvPowerSeries_coeff_eq {σ ι : Type*} (f : ι → MvPowerSeries σ ℤ)
    (s_of : (σ →₀ ℕ) → Finset ι)
    (hf : ∀ d x, x ∉ s_of d →
      MvPowerSeries.coeff 0 (f x) = 1 ∧ ∀ e ≤ d, e ≠ 0 → MvPowerSeries.coeff e (f x) = 0)
    (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (∏' x : ι, f x) = MvPowerSeries.coeff d (∏ x ∈ s_of d, f x) := by
  obtain ⟨L, hprod, hcoeff⟩ := hasProd_mvPowerSeries_of_trunc f s_of hf
  rw [hprod.tprod_eq, hcoeff]

private lemma coeff_finset_prod_inv_one_sub_aux (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) (k b : ℕ) :
    MvPowerSeries.coeff (bivarMonom k b)
        (∏ x ∈ S, MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ)) 1)
      = (restrictedPartCount (S : Set ℕ) k b : ℤ) := by
  classical
  let f : ℕ → MvPowerSeries (Fin 2) ℤ := fun x ↦
    MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ)) 1
  change MvPowerSeries.coeff (bivarMonom k b) (∏ x ∈ S, f x) = _
  rw [← Finset.prod_coe_sort S f, MvPowerSeries.coeff_prod]
  let U := (Finset.univ : Finset S).finsuppAntidiag (bivarMonom k b)
  have hterm : ∀ d ∈ U, (∏ x : S, MvPowerSeries.coeff (d x) (f x.1)) =
      if ∀ x : S, d x = bivarMonom ((d x) 0) ((d x) 0 * x.1) then 1 else 0 := fun d _ ↦ by
    simp_rw [f, coeff_invOfUnit_one_sub_bivarMonom]
    split_ifs with h
    · exact Finset.prod_eq_one fun x _ ↦ ite_eq_left (h x)
    · push Not at h
      obtain ⟨x₀, hx₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx₀)
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  let T := U.filter (fun d ↦ ∀ x : S, d x = bivarMonom ((d x) 0) ((d x) 0 * x.1))
  change T.card = restrictedPartCount (S : Set ℕ) k b
  rw [restrictedPartCount_def, ← Fintype.card_coe T, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  let e1 : ↥T ≃ {m : S → ℕ // ∑ x : S, m x = k ∧ ∑ x : S, x.1 * m x = b} :=
    { toFun := fun d ↦ ⟨fun x ↦ (d.1 x) 0,
        by
          have hd := (Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp d.2).1).1
          have hsum : (∑ x : S, d.1 x) 0 = k := by rw [hd, bivarMonom_apply_zero]
          rw [← hsum]
          have hsum_fn : ∀ (s : Finset S) (g : S → Fin 2 →₀ ℕ) (i : Fin 2),
              (∑ x ∈ s, g x) i = ∑ x ∈ s, g x i := fun s g i ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
          exact (hsum_fn Finset.univ d.1 0).symm,
        by
          have hd := (Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp d.2).1).1
          have hd_all := (Finset.mem_filter.mp d.2).2
          have hsum : (∑ x : S, d.1 x) 1 = b := by rw [hd, bivarMonom_apply_one]
          have hsum_fn : ∀ (s : Finset S) (g : S → Fin 2 →₀ ℕ) (i : Fin 2),
              (∑ x ∈ s, g x) i = ∑ x ∈ s, g x i := fun s g i ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
          rw [hsum_fn] at hsum
          rw [← hsum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) (hd_all x)
          rw [bivarMonom_apply_one] at hx
          rw [hx, mul_comm]⟩
      invFun := fun m ↦ ⟨Finsupp.equivFunOnFinite.symm
        (fun x : S ↦ bivarMonom (m.1 x) (m.1 x * x.1)),
        by
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
          refine ⟨⟨?_, Finset.subset_univ _⟩, fun x ↦ ?_⟩
          · simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
            simp_rw [bivarMonom_sum, m.2.1]
            congr 1
            simpa only [mul_comm] using m.2.2
          · simp⟩
      left_inv := fun d ↦ by
        apply Subtype.ext; ext x : 1
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        exact ((Finset.mem_filter.mp d.2).2 x).symm
      right_inv := fun m ↦ by
        apply Subtype.ext; funext x; simp }
  let e2 : {m : S → ℕ // ∑ x : S, m x = k ∧ ∑ x : S, x.1 * m x = b} ≃
      {p : Nat.Partition b // p.parts.card = k ∧ ∀ y ∈ p.parts, y ∈ (S : Set ℕ)} :=
    { toFun := fun m ↦
        ⟨⟨∑ x : S, Multiset.replicate (m.1 x) x.1,
          by
            intro y hy
            rcases Multiset.mem_sum.mp hy with ⟨x, _, hxy⟩
            rw [Multiset.mem_replicate] at hxy
            exact hxy.2 ▸ hS x.1 x.2,
          by
            simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
            simpa only [mul_comm] using m.2.2⟩,
          by simp only [Multiset.card_sum, Multiset.card_replicate]; exact m.2.1,
          by
            intro y hy
            rcases Multiset.mem_sum.mp hy with ⟨x, _, hxy⟩
            rw [Multiset.mem_replicate] at hxy
            exact hxy.2 ▸ x.2⟩
      invFun := fun p ↦ ⟨fun x ↦ p.1.parts.count x.1,
        by
          have hsub : p.1.parts.toFinset ⊆ S := fun y hy ↦ p.2.2 y (Multiset.mem_toFinset.mp hy)
          calc ∑ x : S, p.1.parts.count x.1
              = ∑ y ∈ S, p.1.parts.count y := Finset.sum_coe_sort S (fun y ↦ p.1.parts.count y)
            _ = ∑ y ∈ p.1.parts.toFinset, p.1.parts.count y := by
                symm
                exact Finset.sum_subset hsub fun y _ hny ↦
                  Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hny)
            _ = p.1.parts.card := Multiset.toFinset_sum_count_eq p.1.parts
            _ = k := p.2.1,
        by
          have hsub : p.1.parts.toFinset ⊆ S := fun y hy ↦ p.2.2 y (Multiset.mem_toFinset.mp hy)
          calc ∑ x : S, x.1 * p.1.parts.count x.1
              = ∑ y ∈ S, p.1.parts.count y * y := by
                rw [Finset.sum_coe_sort S (fun y ↦ y * p.1.parts.count y)]
                exact Finset.sum_congr rfl fun y _ ↦ mul_comm y _
            _ = ∑ y ∈ p.1.parts.toFinset, p.1.parts.count y * y := by
                symm
                exact Finset.sum_subset hsub fun y _ hny ↦ by
                  rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hny), zero_mul]
            _ = p.1.parts.sum := by
                simpa only [smul_eq_mul] using (Finset.sum_multiset_count p.1.parts).symm
            _ = b := p.1.parts_sum⟩
      left_inv := fun m ↦ by
        apply Subtype.ext; funext x
        dsimp only
        rw [Multiset.count_sum', Finset.sum_eq_single x]
        · simp
        · intro y _ hy
          rw [Multiset.count_replicate]
          exact ite_eq_right fun h ↦ hy (Subtype.ext h)
        · intro h; exact absurd (Finset.mem_univ x) h
      right_inv := fun p ↦ by
        apply Subtype.ext; apply Nat.Partition.ext
        ext y
        dsimp only
        rw [Multiset.count_sum']
        by_cases hmem : y ∈ p.1.parts
        · have hyS : y ∈ S := p.2.2 y hmem
          let x₀ : S := ⟨y, hyS⟩
          rw [Finset.sum_eq_single x₀]
          · simp [x₀]
          · intro z _ hz
            rw [Multiset.count_replicate]
            exact ite_eq_right fun h ↦ hz (Subtype.ext h)
          · intro h; exact absurd (Finset.mem_univ x₀) h
        · rw [Multiset.count_eq_zero.mpr hmem]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [Multiset.count_replicate]
          split_ifs with h
          · subst h; exact Multiset.count_eq_zero.mpr hmem
          · rfl }
  exact e1.trans e2

private lemma neg_one_pow_mul_coeff_finset_prod_one_sub_aux (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x)
    (k b : ℕ) :
    (-1 : ℤ) ^ k *
        MvPowerSeries.coeff (bivarMonom k b)
          (∏ x ∈ S, (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ))) =
      (distinctRestrictedPartCount (S : Set ℕ) k b : ℤ) := by
  classical
  let f : S → MvPowerSeries (Fin 2) ℤ := fun x ↦
    1 - MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)
  have hprod : (∏ x ∈ S, (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ))) =
      ∏ x : S, f x :=
    (Finset.prod_coe_sort S _).symm
  have hexp : ∏ x : S, f x =
      ∑ T : Finset S, (-1 : ℤ) ^ T.card •
        MvPowerSeries.monomial (bivarMonom T.card (∑ x ∈ T, x.1)) (1 : ℤ) := by
    have hprod_sub :
        ∏ x ∈ (Finset.univ : Finset S),
            (1 + (-MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ))) =
          ∑ T ∈ (Finset.univ : Finset S).powerset,
            ∏ x ∈ T, (-MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)) :=
      Finset.prod_one_add (Finset.univ : Finset S)
    have hf_eq : (∏ x : S, f x) =
        ∏ x : S, (1 + (-MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ))) :=
      Finset.prod_congr rfl fun x _ ↦ by simp [f, sub_eq_add_neg]
    rw [hf_eq, hprod_sub]
    change ∑ T ∈ (Finset.univ : Finset S).powerset,
        ∏ x ∈ T, (-MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)) =
      ∑ T ∈ (Finset.univ : Finset (Finset S)),
        (-1 : ℤ) ^ T.card •
          MvPowerSeries.monomial (bivarMonom T.card (∑ x ∈ T, x.1)) (1 : ℤ)
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_neg, MvPowerSeries.prod_monomial, Finset.prod_const_one,
      bivarMonom_sum, Finset.sum_const, smul_eq_mul, mul_one, zsmul_eq_mul]
    simp
  rw [hprod, hexp, map_sum]
  have hterm : ∀ T : Finset S,
      MvPowerSeries.coeff (bivarMonom k b)
        ((-1 : ℤ) ^ T.card • MvPowerSeries.monomial (bivarMonom T.card (∑ x ∈ T, x.1)) (1 : ℤ)) =
      if T.card = k ∧ ∑ x ∈ T, x.1 = b then (-1 : ℤ) ^ k else 0 := fun T ↦ by
    rw [map_smul, MvPowerSeries.coeff_monomial]
    have hEq : bivarMonom k b = bivarMonom T.card (∑ x ∈ T, x.1) ↔
        T.card = k ∧ ∑ x ∈ T, x.1 = b := by
      constructor
      · intro h
        have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
        have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
        simp only [bivarMonom_apply_zero, bivarMonom_apply_one] at h0 h1
        exact ⟨h0.symm, h1.symm⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    by_cases h : T.card = k ∧ ∑ x ∈ T, x.1 = b
    · rw [ite_eq_left (hEq.mpr h), ite_eq_left h, h.1, smul_eq_mul, mul_one]
    · rw [ite_eq_right (mt hEq.mp h), ite_eq_right h, smul_eq_mul, mul_zero]
  simp_rw [hterm]
  rw [Finset.mul_sum]
  have hterm2 : ∀ T : Finset S,
      (-1 : ℤ) ^ k * (if T.card = k ∧ ∑ x ∈ T, x.1 = b then (-1 : ℤ) ^ k else 0) =
      if T.card = k ∧ ∑ x ∈ T, x.1 = b then (1 : ℤ) else 0 := fun T ↦ by
    split_ifs
    · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · rw [mul_zero]
  simp_rw [hterm2, Finset.sum_boole]
  congr 1
  rw [distinctRestrictedPartCount_def, ← Fintype.card_coe ({T : Finset S |
    T.card = k ∧ ∑ x ∈ T, x.1 = b}), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  exact
    { toFun := fun T ↦
        ⟨⟨(T.1.image Subtype.val).val,
          by
            intro y hy
            rw [Finset.mem_val, Finset.mem_image] at hy
            rcases hy with ⟨x, _, rfl⟩
            exact hS x.1 x.2,
          by
            have hT := (Finset.mem_filter.mp T.2).2
            rw [Finset.sum_val, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
            exact hT.2⟩,
          by
            have hT := (Finset.mem_filter.mp T.2).2
            change (T.1.image Subtype.val).val.card = k
            rw [← Finset.card_def, Finset.card_image_of_injective _ Subtype.val_injective, hT.1],
          Finset.nodup _,
          by
            intro y hy
            rw [Finset.mem_val, Finset.mem_image] at hy
            rcases hy with ⟨x, _, rfl⟩
            exact x.2⟩
      invFun := fun p ↦ ⟨Finset.univ.filter (fun x : S ↦ x.1 ∈ p.1.parts),
        by
          have hp := p.2
          let Fp : Finset S := Finset.univ.filter (fun x : S ↦ x.1 ∈ p.1.parts)
          have himg : Fp.image Subtype.val = p.1.parts.toFinset := by
            ext y
            simp only [Fp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Multiset.mem_toFinset]
            exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hp.2.2 y hy⟩, hy, rfl⟩⟩
          have hinj : Set.InjOn Subtype.val (Fp : Set S) := fun _ _ _ _ h ↦ Subtype.ext h
          have hcard : Fp.card = k := by
            rw [← Finset.card_image_of_injOn hinj, himg, Multiset.toFinset_card_of_nodup hp.2.1,
              hp.1]
          have hsum : ∑ x ∈ Fp, x.1 = b := by
            have himg_sum : ∑ x ∈ Fp, x.1 = ∑ y ∈ p.1.parts.toFinset, y := by
              rw [← himg]
              exact (Finset.sum_image (f := id) (g := Subtype.val) hinj).symm
            rw [himg_sum]
            have h1 : p.1.parts.toFinset.val = p.1.parts := Multiset.dedup_eq_self.mpr hp.2.1
            calc ∑ y ∈ p.1.parts.toFinset, y = (p.1.parts.toFinset.val.map id).sum := rfl
              _ = b := by rw [h1, Multiset.map_id, p.1.parts_sum]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hsum⟩⟩
      left_inv := fun T ↦ by
        apply Subtype.ext; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_val, Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      right_inv := fun p ↦ by
        apply Subtype.ext; apply Nat.Partition.ext
        have hp := p.2
        refine (Multiset.Nodup.ext (Finset.nodup _) hp.2.1).mpr fun y ↦ ?_
        simp only [Finset.mem_val, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, hp.2.2 y hy⟩, hy, rfl⟩⟩ }

/-- Truncation of `restrictedPartCount A k b` to parts in `A ∩ {1, ..., b}`. -/
theorem restrictedPartCount_eq_cut {A : Set ℕ} [DecidablePred (· ∈ A)] (k b : ℕ) :
    restrictedPartCount A k b =
      restrictedPartCount (((Finset.Icc 1 b).filter (· ∈ A) : Finset ℕ) : Set ℕ) k b := by
  rw [restrictedPartCount_def, restrictedPartCount_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun p ↦ ⟨p.1, p.2.1, fun x hx ↦ ?_⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, fun x hx ↦ ?_⟩
      left_inv := fun p ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext rfl }
  · have hle : x ≤ b := p.1.parts_sum ▸ Multiset.le_sum_of_mem hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨p.1.parts_pos hx, hle⟩, p.2.2 x hx⟩)
  · have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp (p.2.2 x hx))
    exact hx'.2

private lemma distinctRestrictedPartCount_eq_cut {A : Set ℕ} [DecidablePred (· ∈ A)] (k b : ℕ) :
    distinctRestrictedPartCount A k b =
      distinctRestrictedPartCount (((Finset.Icc 1 b).filter (· ∈ A) : Finset ℕ) : Set ℕ) k b := by
  rw [distinctRestrictedPartCount_def, distinctRestrictedPartCount_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, fun x hx ↦ ?_⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, fun x hx ↦ ?_⟩
      left_inv := fun p ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext rfl }
  · have hle : x ≤ b := p.1.parts_sum ▸ Multiset.le_sum_of_mem hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨p.1.parts_pos hx, hle⟩, p.2.2.2 x hx⟩)
  · have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp (p.2.2.2 x hx))
    exact hx'.2

private lemma bivar_cut_tprod_inv_one_sub {A : Set ℕ} (hA : ∀ x ∈ A, 0 < x)
    [DecidablePred (· ∈ A)] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (restrictedPartGenSeries A) =
      MvPowerSeries.coeff d
        (∏ x ∈ (Finset.Icc 1 (d 1)).filter (· ∈ A),
          MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ)) 1) := by
  classical
  let f : A → MvPowerSeries (Fin 2) ℤ := fun x ↦
    MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)) 1
  let s_of : (Fin 2 →₀ ℕ) → Finset A := fun e ↦ (Finset.Icc 1 (e 1)).subtype (· ∈ A)
  have htrunc := tprod_mvPowerSeries_coeff_eq f s_of (fun e x hx ↦ by
    have hx0 : 0 < x.1 := hA x.1 x.2
    have hgt : e 1 < x.1 := by
      rw [Finset.mem_subtype, Finset.mem_Icc] at hx
      have hxA := x.2
      omega
    refine ⟨?_, fun u hu hu0 ↦ ?_⟩
    · dsimp only [f]
      rw [coeff_invOfUnit_one_sub_bivarMonom, ite_eq_left]
      simp
    · dsimp only [f]
      rw [coeff_invOfUnit_one_sub_bivarMonom]
      refine ite_eq_right fun heq ↦ ?_
      have hu0_pos : 0 < u 0 := by
        by_contra h0
        have hz : u 0 = 0 := by omega
        have hu1 : u 1 = 0 := by
          have := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) heq
          simpa [hz] using this
        exact hu0 (by rw [← bivarMonom_self u, hz, hu1, bivarMonom_zero_zero])
      have hu1_eq : u 1 = u 0 * x.1 := by
        have := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) heq
        simpa using this
      have hle1 : u 1 ≤ e 1 := hu 1
      nlinarith) d
  change MvPowerSeries.coeff d (∏' x : A, f x) = _
  rw [htrunc]
  congr 1
  exact Finset.prod_subtype_eq_prod_filter (fun y ↦
    MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 y) (1 : ℤ)) 1)

private lemma bivar_cut_tprod_one_sub {A : Set ℕ} (hA : ∀ x ∈ A, 0 < x)
    [DecidablePred (· ∈ A)] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (distinctRestrictedPartGenSeries A) =
      MvPowerSeries.coeff d
        (∏ x ∈ (Finset.Icc 1 (d 1)).filter (· ∈ A),
          (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ))) := by
  classical
  let f : A → MvPowerSeries (Fin 2) ℤ := fun x ↦
    1 - MvPowerSeries.monomial (bivarMonom 1 x.1) (1 : ℤ)
  let s_of : (Fin 2 →₀ ℕ) → Finset A := fun e ↦ (Finset.Icc 1 (e 1)).subtype (· ∈ A)
  have htrunc := tprod_mvPowerSeries_coeff_eq f s_of (fun e x hx ↦ by
    have hx0 : 0 < x.1 := hA x.1 x.2
    have hgt : e 1 < x.1 := by
      rw [Finset.mem_subtype, Finset.mem_Icc] at hx
      have hxA := x.2
      omega
    have hne0 : bivarMonom 1 x.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h; simp at this
    refine ⟨?_, fun u hu hu0 ↦ ?_⟩
    · dsimp only [f]
      rw [map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial, ite_eq_left rfl,
        ite_eq_right hne0.symm, sub_zero]
    · dsimp only [f]
      rw [map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial, ite_eq_right hu0,
        zero_sub, neg_eq_zero, ite_eq_right]
      intro hux
      have hle1 : u 1 ≤ e 1 := hu 1
      have hu1 : u 1 = x.1 := by
        have := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) hux
        simpa using this
      omega) d
  change MvPowerSeries.coeff d (∏' x : A, f x) = _
  rw [htrunc]
  congr 1
  exact Finset.prod_subtype_eq_prod_filter (fun y ↦
    1 - MvPowerSeries.monomial (bivarMonom 1 y) (1 : ℤ))

/-- **Lemma 3 (`\label{gen fn lem}`, Part 1 — general positive-integer set `A`)**:
for any set $A \subseteq \mathbb{Z}_{>0}$ of positive integers, $k \in \mathbb{N}$, and
$b \in \mathbb{N}$, the coefficient of $z^k q^b$ in $\prod_{a \in A} (1 - z q^a)^{-1}$ equals
the number of partitions of $b$ into $k$ parts each taken from $A$. -/
theorem coeff_restrictedPartGenSeries {A : Set ℕ} (hA : ∀ x ∈ A, 0 < x) (k b : ℕ) :
    MvPowerSeries.coeff (bivarMonom k b) (restrictedPartGenSeries A) =
      (restrictedPartCount A k b : ℤ) := by
  classical
  have hcut := bivar_cut_tprod_inv_one_sub hA (bivarMonom k b)
  rw [bivarMonom_apply_one] at hcut
  rw [hcut, coeff_finset_prod_inv_one_sub_aux _ (fun x hx ↦
      hA x (Finset.mem_filter.mp hx).2) k b,
    ← restrictedPartCount_eq_cut]

/-- **Lemma 3 (`\label{gen fn lem}`, Part 2 — general positive-integer set `A`)**:
for any set $A \subseteq \mathbb{Z}_{>0}$ of positive integers, $k \in \mathbb{N}$, and
$b \in \mathbb{N}$, $(-1)^k$ times the coefficient of $z^k q^b$ in $\prod_{a \in A} (1 - z q^a)$
equals the number of distinct partitions of $b$ into exactly $k$ parts each taken from $A$. -/
theorem neg_one_pow_mul_coeff_distinctRestrictedPartGenSeries {A : Set ℕ}
    (hA : ∀ x ∈ A, 0 < x) (k b : ℕ) :
    (-1 : ℤ) ^ k *
        MvPowerSeries.coeff (bivarMonom k b) (distinctRestrictedPartGenSeries A) =
      (distinctRestrictedPartCount A k b : ℤ) := by
  classical
  have hcut := bivar_cut_tprod_one_sub hA (bivarMonom k b)
  rw [bivarMonom_apply_one] at hcut
  rw [hcut, neg_one_pow_mul_coeff_finset_prod_one_sub_aux _ (fun x hx ↦
      hA x (Finset.mem_filter.mp hx).2) k b,
    ← distinctRestrictedPartCount_eq_cut]

/-- Finite-set specialization of Lemma 3 (Part 1): for any `S : Finset ℕ` of positive integers,
$k, b \in \mathbb{N}$, the coefficient of $z^k q^b$ in $\prod_{x \in S} (1 - z q^x)^{-1}$ equals
`restrictedPartCount S k b`. -/
theorem coeff_finset_prod_inv_one_sub {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) (k b : ℕ) :
    MvPowerSeries.coeff (bivarMonom k b)
        (∏ x ∈ S, MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ)) 1)
      = (restrictedPartCount (S : Set ℕ) k b : ℤ) :=
  coeff_finset_prod_inv_one_sub_aux S hS k b

/-- Finite-set specialization of Lemma 3 (Part 2): for any `S : Finset ℕ` of positive integers,
$k, b \in \mathbb{N}$, $(-1)^k$ times the coefficient of $z^k q^b$ in
$\prod_{x \in S} (1 - z q^x)$ equals `distinctRestrictedPartCount S k b`. -/
theorem neg_one_pow_mul_coeff_finset_prod_one_sub {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x)
    (k b : ℕ) :
    (-1 : ℤ) ^ k *
        MvPowerSeries.coeff (bivarMonom k b)
          (∏ x ∈ S, (1 - MvPowerSeries.monomial (bivarMonom 1 x) (1 : ℤ))) =
      (distinctRestrictedPartCount (S : Set ℕ) k b : ℤ) :=
  neg_one_pow_mul_coeff_finset_prod_one_sub_aux S hS k b

/-- Interval `{1, ..., a}` specialization of Lemma 3 (Part 1): the coefficient of $z^k q^b$ in
$\prod_{j=1}^a (1 - z q^j)^{-1}$ equals the number of partitions of $b$ into $k$ parts from
$\{1, \dots, a\}$. -/
theorem coeff_Icc_one_prod_inv_one_sub (a k b : ℕ) :
    MvPowerSeries.coeff (bivarMonom k b)
        (∏ j ∈ Finset.Icc 1 a,
          MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ)) 1) =
      (restrictedPartCount ((Finset.Icc 1 a : Finset ℕ) : Set ℕ) k b : ℤ) :=
  coeff_finset_prod_inv_one_sub (fun _ hx ↦ (Finset.mem_Icc.mp hx).1) k b

/-- Interval `{1, ..., a}` specialization of Lemma 3 (Part 2): $(-1)^k$ times the coefficient of
$z^k q^b$ in $\prod_{j=1}^a (1 - z q^j)$ equals the number of distinct-part partitions of $b$ into
$k$ parts from $\{1, \dots, a\}$. -/
theorem neg_one_pow_mul_coeff_Icc_one_prod_one_sub (a k b : ℕ) :
    (-1 : ℤ) ^ k *
        MvPowerSeries.coeff (bivarMonom k b)
          (∏ j ∈ Finset.Icc 1 a, (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ))) =
      (distinctRestrictedPartCount ((Finset.Icc 1 a : Finset ℕ) : Set ℕ) k b : ℤ) :=
  neg_one_pow_mul_coeff_finset_prod_one_sub (fun _ hx ↦ (Finset.mem_Icc.mp hx).1) k b

/-- **Univariate restricted partition generating function ($f_A(q)$)**: for any set
$A \subseteq \mathbb{Z}_{>0}$ of positive integers and $b \in \mathbb{N}$, the coefficient of $q^b$
in $\prod_{a \in A} (1 - q^a)^{-1}$ equals the number of partitions of $b$ into parts from $A$. -/
theorem coeff_univarRestrictedPartGenSeries {A : Set ℕ} (hA : ∀ x ∈ A, 0 < x) (b : ℕ) :
    PowerSeries.coeff b (univarRestrictedPartGenSeries A) =
      (unrestrictedPartCountIn A b : ℤ) := by
  classical
  let f : A → MvPowerSeries Unit ℤ := fun x ↦
    MvPowerSeries.invOfUnit (1 - MvPowerSeries.monomial (Finsupp.single () x.1) (1 : ℤ)) 1
  let s_of : (Unit →₀ ℕ) → Finset A := fun e ↦ (Finset.Icc 1 (e ())).subtype (· ∈ A)
  have htrunc := tprod_mvPowerSeries_coeff_eq f s_of (fun e x hx ↦ by
    have hx_pos : 0 < x.1 := hA x.1 x.2
    have hgt : e () < x.1 := by
      rw [Finset.mem_subtype, Finset.mem_Icc] at hx
      have hxA := x.2
      omega
    have hm : Finsupp.single () x.1 ≠ 0 := Finsupp.single_ne_zero.mpr hx_pos.ne'
    refine ⟨?_, fun u hu hu0 ↦ ?_⟩
    · dsimp only [f]
      rw [coeff_invOfUnit_one_sub_monomial _ hm, ite_eq_left ⟨0, by simp⟩]
    · dsimp only [f]
      rw [coeff_invOfUnit_one_sub_monomial _ hm]
      refine ite_eq_right ?_
      rintro ⟨r, hr⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [zero_smul] at hr; exact hu0 hr
      · have hu_ev := congrArg (fun v : Unit →₀ ℕ ↦ v ()) hr
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hu_ev
        have hle : u () ≤ e () := hu ()
        nlinarith) (Finsupp.single () b)
  change MvPowerSeries.coeff (Finsupp.single () b) (∏' x : A, f x) = _
  rw [htrunc]
  set S : Finset A := s_of (Finsupp.single () b)
  rw [← Finset.prod_coe_sort S f, MvPowerSeries.coeff_prod]
  let U := (Finset.univ : Finset S).finsuppAntidiag (Finsupp.single () b)
  have hterm : ∀ d ∈ U, (∏ x : S, MvPowerSeries.coeff (d x) (f x.1)) =
      if ∀ x : S, ∃ r : ℕ, d x = r • Finsupp.single () x.1.1 then 1 else 0 := fun d _ ↦ by
    have hm : ∀ x : S, Finsupp.single () x.1.1 ≠ 0 := fun x ↦
      Finsupp.single_ne_zero.mpr (hA x.1.1 x.1.2).ne'
    simp_rw [f, fun x : S ↦ coeff_invOfUnit_one_sub_monomial _ (hm x) (d x)]
    split_ifs with h
    · exact Finset.prod_eq_one fun x _ ↦ ite_eq_left (h x)
    · push Not at h
      obtain ⟨x₀, hx₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right (not_exists.mpr hx₀))
  change ∑ d ∈ U, ∏ x : S, MvPowerSeries.coeff (d x) (f x.1) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  let T := U.filter (fun d ↦ ∀ x : S, ∃ r : ℕ, d x = r • Finsupp.single () x.1.1)
  change T.card = unrestrictedPartCountIn A b
  rw [unrestrictedPartCountIn_def, ← Fintype.card_coe T, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  let e1 : ↥T ≃ {m : S → ℕ // ∑ x : S, x.1.1 * m x = b} :=
    { toFun := fun d ↦ ⟨fun x ↦ (d.1 x) () / x.1.1,
        by
          have hd := (Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp d.2).1).1
          have hd_all := (Finset.mem_filter.mp d.2).2
          have hsum : (∑ x : S, d.1 x) () = b := by rw [hd, Finsupp.single_eq_same]
          have hsum_fn : ∀ (s : Finset S) (g : S → Unit →₀ ℕ),
              (∑ x ∈ s, g x) () = ∑ x ∈ s, g x () := fun s g ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
          rw [hsum_fn] at hsum
          rw [← hsum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          obtain ⟨r, hr⟩ := hd_all x
          have hx_pos : 0 < x.1.1 := hA x.1.1 x.1.2
          have hdx : (d.1 x) () = r * x.1.1 := by
            have := congrArg (fun v : Unit →₀ ℕ ↦ v ()) hr
            simpa using this
          dsimp only
          rw [hdx, Nat.mul_div_cancel _ hx_pos, mul_comm]⟩
      invFun := fun m ↦ ⟨Finsupp.equivFunOnFinite.symm
        (fun x : S ↦ m.1 x • Finsupp.single () x.1.1),
        by
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
          refine ⟨⟨?_, Finset.subset_univ _⟩, fun x ↦ ⟨m.1 x, by simp⟩⟩
          refine Finsupp.ext fun u ↦ ?_
          cases u
          have hsum_fn : ∀ (s : Finset S) (g : S → Unit →₀ ℕ),
              (∑ x ∈ s, g x) () = ∑ x ∈ s, g x () := fun s g ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
          rw [hsum_fn]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, Finsupp.single_eq_same]
          simpa only [mul_comm] using m.2⟩
      left_inv := fun d ↦ by
        apply Subtype.ext; ext x : 1
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        refine Finsupp.ext fun u ↦ ?_
        cases u
        obtain ⟨r, hr⟩ := (Finset.mem_filter.mp d.2).2 x
        have hx_pos : 0 < x.1.1 := hA x.1.1 x.1.2
        have hdx : (d.1 x) () = r * x.1.1 := by
          have := congrArg (fun v : Unit →₀ ℕ ↦ v ()) hr
          simpa using this
        rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hdx,
          Nat.mul_div_cancel _ hx_pos, mul_comm]
      right_inv := fun m ↦ by
        apply Subtype.ext; funext x
        have hx_pos : 0 < x.1.1 := hA x.1.1 x.1.2
        simp [Nat.mul_div_cancel _ hx_pos] }
  let e2 : {m : S → ℕ // ∑ x : S, x.1.1 * m x = b} ≃
      {p : Nat.Partition b // ∀ y ∈ p.parts, y ∈ A} :=
    { toFun := fun m ↦ ⟨⟨∑ x : S, Multiset.replicate (m.1 x) x.1.1,
        by
          intro y hy
          rcases Multiset.mem_sum.mp hy with ⟨x, _, hxy⟩
          rw [Multiset.mem_replicate] at hxy
          exact hxy.2 ▸ hA x.1.1 x.1.2,
        by
          simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
          simpa only [mul_comm] using m.2⟩,
        by
          intro y hy
          dsimp only at hy
          rcases Multiset.mem_sum.mp hy with ⟨x, _, hxy⟩
          rw [Multiset.mem_replicate] at hxy
          exact hxy.2 ▸ x.1.2⟩
      invFun := fun p ↦ ⟨fun x ↦ p.1.parts.count x.1.1,
        by
          have hsub : p.1.parts.toFinset ⊆ S.image Subtype.val := fun y hy ↦ by
            have hmem := Multiset.mem_toFinset.mp hy
            have hyA : y ∈ A := p.2 y hmem
            have hpos := p.1.parts_pos hmem
            have hle : y ≤ b := p.1.parts_sum ▸ Multiset.le_sum_of_mem hmem
            refine Finset.mem_image.mpr ⟨⟨y, hyA⟩, ?_, rfl⟩
            simpa [S, s_of] using ⟨hpos, hle⟩
          have hsum_img : ∑ x : S, x.1.1 * p.1.parts.count x.1.1 =
              ∑ y ∈ S.image Subtype.val, p.1.parts.count y * y := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
              Finset.sum_coe_sort S (fun x ↦ x.1 * p.1.parts.count x.1)]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [hsum_img]
          calc ∑ y ∈ S.image Subtype.val, p.1.parts.count y * y
              = ∑ y ∈ p.1.parts.toFinset, p.1.parts.count y * y := by
                symm
                exact Finset.sum_subset hsub fun y _ hny ↦ by
                  rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hny), zero_mul]
            _ = p.1.parts.sum := by
                simpa only [smul_eq_mul] using (Finset.sum_multiset_count p.1.parts).symm
            _ = b := p.1.parts_sum⟩
      left_inv := fun m ↦ by
        apply Subtype.ext; funext x
        dsimp only
        rw [Multiset.count_sum', Finset.sum_eq_single x]
        · simp
        · intro y _ hy
          rw [Multiset.count_replicate]
          exact ite_eq_right fun h ↦ hy (Subtype.ext (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ x) h
      right_inv := fun p ↦ by
        apply Subtype.ext; apply Nat.Partition.ext
        ext y
        dsimp only
        rw [Multiset.count_sum']
        by_cases hmem : y ∈ p.1.parts
        · have hyA : y ∈ A := p.2 y hmem
          have hpos := p.1.parts_pos hmem
          have hle : y ≤ b := p.1.parts_sum ▸ Multiset.le_sum_of_mem hmem
          let x₀ : S := ⟨⟨y, hyA⟩, by simpa [S, s_of] using ⟨hpos, hle⟩⟩
          rw [Finset.sum_eq_single x₀]
          · simp [x₀]
          · intro z _ hz
            rw [Multiset.count_replicate]
            exact ite_eq_right fun h ↦ hz (Subtype.ext (Subtype.ext h))
          · intro h; exact absurd (Finset.mem_univ x₀) h
        · rw [Multiset.count_eq_zero.mpr hmem]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [Multiset.count_replicate]
          split_ifs with h
          · subst h; exact Multiset.count_eq_zero.mpr hmem
          · rfl }
  exact e1.trans e2

end Papers.arxiv_2403_01923

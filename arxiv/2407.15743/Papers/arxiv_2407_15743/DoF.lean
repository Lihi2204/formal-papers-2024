module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Cache-Aided MIMO Communications: DoF Analysis and Transmitter
   Optimization", arXiv:2407.15743 (v3), https://arxiv.org/abs/2407.15743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2407_15743.GenericChannelZf
public import Papers.arxiv_2407_15743.SystemModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Achievable Degrees of Freedom Analysis for Cache-Aided MIMO

This module formalizes Theorem 2 (`\label{Th:linear_achievablity}`, `DoF.tex:311-314`) and
Corollary 1 of Section III of *Cache-Aided MIMO Communications: DoF Analysis and Transmitter
Optimization* (`arXiv:2407.15743v3`) under standard Lean axioms (with Theorem 1 necessity in
`Papers.arxiv_2407_15743.DoFConverse` and Section III's Examples 1 and 3 in
`Papers.arxiv_2407_15743.DoFExamples`). For the Algorithm 1 (`\label{alg:alg_1}`, `DoF.tex:344`,
`555`) tie-breaking counterexample (`greedy_random_tiebreak_counterexample`) and cyclic repair
(`greedySlotSet_bucket_count_bounds`), see `Papers/arxiv_2407_15743/README.md`
(`## Formalization Notes`):

1. **DoF feasibility bound and equivalences**: `IsDoFFeasible L G t Ω β`, pure-`ℕ` linear form,
   real rational form, ceiling-nullity inequality, and bounds `β ≤ L`, `Ω ≤ t + L`, and
   `(Ω - t - 1) * β < L`.
2. **Unicast placement, subpacketization, and greedy slot assignment**: `userPacketIndices`,
   covering subset count `card_coveringSubsets`, and the Algorithm 1 cyclic
   max-cardinality schedule `greedySlotSet` with exact minimax balance `≤ Nat.ceil (β / S)`.
3. **Equivalent interference channel, rank-nullity, and Theorem 2**: `equivInterfChannel`,
   `equivInterfChannelMap`, rank-nullity bound `L - (Ω - t - 1) * β ≤ finrank (ker ...)`,
   Algorithm 1 + rank-nullity schedule/beamformers `thm_dof_schedule_and_beamformers`,
   post-combined linear decoder `exists_post_combined_linear_decoder`, and the unified
   generic-channel achievability theorem `thm_dof_achievable` on an open, dense, almost-sure set
   of MIMO channels under both `iidComplexGaussianChannelMeasure` and Lebesgue `volume`.
4. **Corollary 1, prior-bound dominance, non-monotonicity, and zero-channel sanity**:
   `maxAchievableDoF`, minimum-`β*` optimal pairs `exists_min_beta_optimal_dof_pair`, generic
   achievability of `Ω * β` and `maxAchievableDoF` (`cor_dof_achievable`,
   `cor_maxAchievableDoF_achievable`), Lemma 1 (`omega_le_of_isDoFFeasible_full_rx`),
   Example 2 `G = 8` (`exmp2_dof_behavior_G8`), prior-bound dominance & gap bounds
   (`prior_dof_floor_le_maxAchievableDoF`, `maxAchievableDoF_sub_prior_le`),
   non-monotonicity in `β`, and zero-channel sanity `not_dof_achievable_zero_channel`.

## Main declarations

- `Papers.arxiv_2407_15743.IsDoFFeasible`, `Papers.arxiv_2407_15743.isDoFFeasible_iff_nat`,
  `Papers.arxiv_2407_15743.isDoFFeasible_iff_real`,
  `Papers.arxiv_2407_15743.isDoFFeasible_iff_ceil`,
  `Papers.arxiv_2407_15743.omega_le_add_of_isDoFFeasible`
- `Papers.arxiv_2407_15743.userPacketIndices`, `Papers.arxiv_2407_15743.coveringSubsets`,
  `Papers.arxiv_2407_15743.greedySlotSet`,
  `Papers.arxiv_2407_15743.greedySlotSet_bucket_count_bounds`,
  `Papers.arxiv_2407_15743.greedy_random_tiebreak_counterexample`
- `Papers.arxiv_2407_15743.equivInterfChannel`,
  `Papers.arxiv_2407_15743.equivInterfChannelMap`,
  `Papers.arxiv_2407_15743.finrank_ker_equivInterfChannelMap_ge`,
  `Papers.arxiv_2407_15743.thm_dof_schedule_and_beamformers`,
  `Papers.arxiv_2407_15743.exists_post_combined_linear_decoder`,
  `Papers.arxiv_2407_15743.thm_dof_achievable`
- `Papers.arxiv_2407_15743.maxAchievableDoF`,
  `Papers.arxiv_2407_15743.exists_min_beta_optimal_dof_pair`,
  `Papers.arxiv_2407_15743.cor_dof_achievable`,
  `Papers.arxiv_2407_15743.cor_maxAchievableDoF_achievable`,
  `Papers.arxiv_2407_15743.prior_dof_bound_le_maxAchievableDoF`,
  `Papers.arxiv_2407_15743.maxAchievableDoF_nonmonotone_in_beta`,
  `Papers.arxiv_2407_15743.omega_le_of_isDoFFeasible_full_rx`,
  `Papers.arxiv_2407_15743.exmp2_dof_behavior_G8`,
  `Papers.arxiv_2407_15743.prior_dof_floor_le_maxAchievableDoF`,
  `Papers.arxiv_2407_15743.maxAchievableDoF_sub_prior_le`,
  `Papers.arxiv_2407_15743.not_dof_achievable_zero_channel`

## Source correspondence

- `DoF.tex` (`\label{section:DoF}`, `\eqref{DoF_bndd}`, `\eqref{sig_model_uc}`,
  `\eqref{eq:equi_intf_chan}`,
  `\eqref{eq:beamforming_in_nullspace}`, `\eqref{eq:ceil_ineq_dof}`,
  `\eqref{eq:total_DoF}`).
-/

public section

namespace Papers.arxiv_2407_15743

/-! ### 1. DoF Feasibility Bound and Algebraic Equivalences -/

section DoFFeasibility

/-- Feasibility condition on the per-user stream count `β ≥ 1` when serving `Ω ≥ t + 1` users
with `L` transmit antennas, `G` receive antennas per user, and coded caching gain `t`. -/
@[expose] def IsDoFFeasible (L G t Ω β : ℕ) : Prop :=
  t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
    (β : ℤ) ≤ ((L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * (β : ℤ)) * (Nat.choose (Ω - 1) t : ℤ)

/-- Definitional unfolding of `IsDoFFeasible`. -/
lemma isDoFFeasible_def (L G t Ω β : ℕ) :
    IsDoFFeasible L G t Ω β ↔
      t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
        (β : ℤ) ≤ ((L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * (β : ℤ)) * (Nat.choose (Ω - 1) t : ℤ) :=
  Iff.rfl

/-- Decidability of `IsDoFFeasible`. -/
scoped instance instDecidableIsDoFFeasible (L G t Ω β : ℕ) :
    Decidable (IsDoFFeasible L G t Ω β) :=
  inferInstanceAs (Decidable (t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
    (β : ℤ) ≤ ((L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * (β : ℤ)) * (Nat.choose (Ω - 1) t : ℤ)))

/-- Pure-`ℕ` linear equivalence for `IsDoFFeasible`. -/
theorem isDoFFeasible_iff_nat {L G t Ω β : ℕ} :
    IsDoFFeasible L G t Ω β ↔
      t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
        β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t ≤ L * Nat.choose (Ω - 1) t := by
  rw [isDoFFeasible_def]
  constructor <;> rintro ⟨hΩ, hβ1, hβG, h⟩ <;> refine ⟨hΩ, hβ1, hβG, ?_⟩
  · exact Int.ofNat_le.mp (show ((β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t : ℕ) : ℤ) ≤
      ((L * Nat.choose (Ω - 1) t : ℕ) : ℤ) by push_cast; linarith)
  · have hZ : ((β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t : ℕ) : ℤ) ≤
        ((L * Nat.choose (Ω - 1) t : ℕ) : ℤ) := Int.ofNat_le.mpr h
    push_cast at hZ; linarith

/-- Real rational characterization of `IsDoFFeasible`. -/
theorem isDoFFeasible_iff_real {L G t Ω β : ℕ} :
    IsDoFFeasible L G t Ω β ↔
      t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
        (β : ℝ) ≤ ((L : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) /
          (1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) := by
  rw [isDoFFeasible_iff_nat]
  have hden : (0 : ℝ) < 1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ) := by positivity
  constructor <;> rintro ⟨hΩ, hβ1, hβG, h⟩ <;> refine ⟨hΩ, hβ1, hβG, ?_⟩
  · rw [le_div_iff₀ hden]
    have hR : ((β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t : ℕ) : ℝ) ≤
        ((L * Nat.choose (Ω - 1) t : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hR; linarith
  · rw [le_div_iff₀ hden] at h
    exact_mod_cast (show ((β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t : ℕ) : ℝ) ≤
      ((L * Nat.choose (Ω - 1) t : ℕ) : ℝ) by push_cast; linarith)

/-- Real `min`-form characterization of `IsDoFFeasible`. -/
theorem isDoFFeasible_iff_min_real {L G t Ω β : ℕ} :
    IsDoFFeasible L G t Ω β ↔
      t + 1 ≤ Ω ∧ 1 ≤ β ∧
        (β : ℝ) ≤ min (G : ℝ) (((L : ℝ) * (Nat.choose (Ω - 1) t : ℝ)) /
          (1 + ((Ω - t - 1 : ℕ) : ℝ) * (Nat.choose (Ω - 1) t : ℝ))) := by
  rw [isDoFFeasible_iff_real, le_min_iff, Nat.cast_le]

/-- Ceiling-nullity equivalence for `IsDoFFeasible`. -/
theorem isDoFFeasible_iff_ceil {L G t Ω β : ℕ} :
    IsDoFFeasible L G t Ω β ↔
      t + 1 ≤ Ω ∧ 1 ≤ β ∧ β ≤ G ∧
        (Nat.ceil ((β : ℚ) / (Nat.choose (Ω - 1) t : ℚ)) : ℤ) ≤
          (L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * (β : ℤ) := by
  rw [isDoFFeasible_def]
  constructor <;> rintro ⟨hΩ, hβ1, hβG, h⟩ <;> refine ⟨hΩ, hβ1, hβG, ?_⟩
  · have hS_pos : 0 < Nat.choose (Ω - 1) t := Nat.choose_pos (by omega)
    have hSZ : (0 : ℤ) < (Nat.choose (Ω - 1) t : ℤ) := by exact_mod_cast hS_pos
    have hSQ : (0 : ℚ) < (Nat.choose (Ω - 1) t : ℚ) := by exact_mod_cast hS_pos
    set R : ℤ := (L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * (β : ℤ)
    have hR0 : 0 ≤ R := by
      by_contra hneg; push Not at hneg
      have := mul_neg_of_neg_of_pos hneg hSZ; omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hR0
    rw [hn] at h ⊢; norm_cast; rw [Nat.ceil_le, div_le_iff₀ hSQ]; exact_mod_cast h
  · have hSQ : (0 : ℚ) < (Nat.choose (Ω - 1) t : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ Ω - 1)
    set R : ℤ := (L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * (β : ℤ)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) h)
    rw [hn] at h ⊢
    exact_mod_cast (div_le_iff₀ hSQ).mp (Nat.ceil_le.mp (Int.ofNat_le.mp h))

/-- Every feasible DoF tuple satisfies `(Ω - t - 1) * β ≤ L`. -/
theorem interfDim_le_L_of_isDoFFeasible {L G t Ω β : ℕ} (h : IsDoFFeasible L G t Ω β) :
    (Ω - t - 1) * β ≤ L := by
  obtain ⟨hΩ, _, _, hnat⟩ := isDoFFeasible_iff_nat.mp h
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_left _ _) hnat) (Nat.choose_pos (by omega))

/-- Every feasible DoF tuple satisfies the strict inequality `(Ω - t - 1) * β < L`. -/
theorem interfDim_lt_L_of_isDoFFeasible {L G t Ω β : ℕ} (h : IsDoFFeasible L G t Ω β) :
    (Ω - t - 1) * β < L := by
  obtain ⟨_, hβ, _, hnat⟩ := isDoFFeasible_iff_nat.mp h
  exact Nat.lt_of_mul_lt_mul_right (a := Nat.choose (Ω - 1) t) (by omega)

/-- Natural-number ceiling-nullity bound implied by `IsDoFFeasible`. -/
theorem ceil_le_sub_of_isDoFFeasible {L G t Ω β : ℕ} (h : IsDoFFeasible L G t Ω β) :
    Nat.ceil ((β : ℚ) / (Nat.choose (Ω - 1) t : ℚ)) ≤ L - (Ω - t - 1) * β := by
  have hle := interfDim_le_L_of_isDoFFeasible h
  obtain ⟨_, _, _, hceil⟩ := isDoFFeasible_iff_ceil.mp h
  exact Int.ofNat_le.mp (by rw [Int.ofNat_sub hle, Nat.cast_mul]; exact hceil)

/-- DoF feasibility automatically implies `β ≤ L`. -/
theorem beta_le_L_of_isDoFFeasible {L G t Ω β : ℕ} (h : IsDoFFeasible L G t Ω β) :
    β ≤ L := by
  obtain ⟨hΩ, _, _, hnat⟩ := isDoFFeasible_iff_nat.mp h
  by_cases hΩ1 : Ω = t + 1
  · subst hΩ1; simp only [Nat.add_sub_cancel, Nat.choose_self, mul_one] at hnat
    rw [show t + 1 - t - 1 = 0 by omega, zero_mul, add_zero] at hnat; exact hnat
  · have h1 := Nat.mul_le_mul_right (Nat.choose (Ω - 1) t)
      (Nat.le_mul_of_pos_left β (show 1 ≤ Ω - t - 1 by omega))
    exact Nat.le_of_mul_le_mul_right (le_trans h1 (le_trans (Nat.le_add_left _ _) hnat))
      (Nat.choose_pos (by omega))

/-- Every feasible DoF tuple satisfies `Ω ≤ t + L` (the upper range bound in
`\eqref{eq:total_DoF}`). -/
theorem omega_le_add_of_isDoFFeasible {L G t Ω β : ℕ} (h : IsDoFFeasible L G t Ω β) :
    Ω ≤ t + L := by
  obtain ⟨_, hβ, _, _⟩ := (isDoFFeasible_def L G t Ω β).mp h
  have hlt := interfDim_lt_L_of_isDoFFeasible h
  have hle : Ω - t - 1 ≤ (Ω - t - 1) * β := Nat.le_mul_of_pos_right _ hβ
  omega

end DoFFeasibility

/-! ### 2. Unicast Placement, Subpacketization, and Greedy Balanced Slot Assignment -/

section DeliverySchedule

open Finset

/-- Superset `P_k` of `t`-element packet indices `P ⊆ U \ {k}` requested by user `k ∈ U`. -/
@[expose] def userPacketIndices {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) := (U.erase k).powersetCard t

/-- Definitional unfolding of `userPacketIndices`. -/
lemma userPacketIndices_def {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    userPacketIndices U t k = (U.erase k).powersetCard t := rfl

/-- Membership characterization for `userPacketIndices`. -/
@[simp, grind =]
lemma mem_userPacketIndices_iff {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    {P : Finset (Fin K)} : P ∈ userPacketIndices U t k ↔ P ⊆ U.erase k ∧ #P = t := by
  simp [userPacketIndices]

/-- Every target user `k ∈ U` with `#U = Ω` has `Nat.choose (Ω - 1) t` packet index sets. -/
theorem card_userPacketIndices {K Ω t : ℕ} {U : Finset (Fin K)} (hU : #U = Ω)
    {k : Fin K} (hk : k ∈ U) : #(userPacketIndices U t k) = Nat.choose (Ω - 1) t := by
  rw [userPacketIndices_def, Finset.card_powersetCard, Finset.card_erase_of_mem hk, hU]

/-- All `Ω`-element user subsets `U ⊆ Finset.univ` covering user `k` and packet index `P`. -/
@[expose] def coveringSubsets {K : ℕ} (Ω : ℕ) (k : Fin K) (P : Finset (Fin K)) :
    Finset (Finset (Fin K)) :=
  ((Finset.univ : Finset (Fin K)).powersetCard Ω).filter fun U ↦ k ∈ U ∧ P ⊆ U

/-- Definitional unfolding of `coveringSubsets`. -/
lemma coveringSubsets_def {K : ℕ} (Ω : ℕ) (k : Fin K) (P : Finset (Fin K)) :
    coveringSubsets Ω k P =
      ((Finset.univ : Finset (Fin K)).powersetCard Ω).filter fun U ↦ k ∈ U ∧ P ⊆ U := rfl

/-- Membership characterization for `coveringSubsets`. -/
@[simp, grind =]
lemma mem_coveringSubsets_iff {K Ω : ℕ} {k : Fin K} {P U : Finset (Fin K)} :
    U ∈ coveringSubsets Ω k P ↔ #U = Ω ∧ k ∈ U ∧ P ⊆ U := by simp [coveringSubsets]

/-- Exact count of `Ω`-element target user subsets covering user `k` and missing `t`-element
packet index `P`: `#(coveringSubsets Ω k P) = Nat.choose (K - t - 1) (Ω - t - 1)`. -/
theorem card_coveringSubsets {K Ω t : ℕ} (hΩ : t + 1 ≤ Ω) {k : Fin K}
    {P : Finset (Fin K)} (hP : P ∈ (Finset.univ.erase k).powersetCard t) :
    #(coveringSubsets Ω k P) = Nat.choose (K - t - 1) (Ω - t - 1) := by
  have hkP : k ∉ P := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP).1 h)).1 rfl
  set A : Finset (Fin K) := insert k P
  have hAcard : #A = t + 1 := by
    rw [Finset.card_insert_of_notMem hkP, (Finset.mem_powersetCard.mp hP).2]
  have hEq : coveringSubsets Ω k P =
      ((Finset.univ \ A).powersetCard (Ω - t - 1)).image fun Q ↦ A ∪ Q := by
    ext U; simp only [mem_coveringSubsets_iff, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hU, hkU, hPU⟩
      have hAU : A ⊆ U := Finset.insert_subset_iff.mpr ⟨hkU, hPU⟩
      refine ⟨U \ A, ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        (Finset.mem_sdiff.mp hx).2⟩, by rw [Finset.card_sdiff_of_subset hAU, hU, hAcard]; omega⟩,
        Finset.union_sdiff_of_subset hAU⟩
    · rintro ⟨Q, ⟨hQsub, hQcard⟩, rfl⟩
      have hdisj : Disjoint A Q :=
        Finset.disjoint_left.mpr fun x hxA hxQ ↦ (Finset.mem_sdiff.mp (hQsub hxQ)).2 hxA
      exact ⟨by rw [Finset.card_union_of_disjoint hdisj, hAcard, hQcard]; omega,
        Finset.mem_union_left Q (Finset.mem_insert_self k P),
        (Finset.subset_insert k P).trans Finset.subset_union_left⟩
  rw [hEq, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_fin, hAcard, ← Nat.sub_sub]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hd₁ : Disjoint A Q₁ := Finset.disjoint_left.mpr fun x hxA hxQ ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hQ₁).1 hxQ)).2 hxA
    have hd₂ : Disjoint A Q₂ := Finset.disjoint_left.mpr fun x hxA hxQ ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hQ₂).1 hxQ)).2 hxA
    simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using
      congrArg (fun S : Finset (Fin K) ↦ S \ A) heq

/-- Delivery completeness: delivering `β` subpackets of `W_{P, k}` per covering `Ω`-subset
delivers `β * Nat.choose (K - t - 1) (Ω - t - 1)` subpackets. -/
theorem total_delivered_subpackets_eq {K Ω t : ℕ} (hΩ : t + 1 ≤ Ω) (β : ℕ) {k : Fin K}
    {P : Finset (Fin K)} (hP : P ∈ (Finset.univ.erase k).powersetCard t) :
    ∑ _U ∈ coveringSubsets Ω k P, β = β * Nat.choose (K - t - 1) (Ω - t - 1) := by
  rw [Finset.sum_const, smul_eq_mul, mul_comm, card_coveringSubsets hΩ hP]

/-- Exact equality `Nat.ceil (β / S) = (β + S - 1) / S` for all `β : ℕ` and `1 ≤ S`. -/
lemma nat_ceil_div_eq (β S : ℕ) (hS : 1 ≤ S) :
    Nat.ceil ((β : ℚ) / (S : ℚ)) = (β + S - 1) / S := by
  have hSQ : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  symm; apply le_antisymm
  · have hmul : ((β + S - 1) / S) * S ≤ β + S - 1 := Nat.div_mul_le_self _ _
    have hleQ : (β : ℚ) ≤ (Nat.ceil ((β : ℚ) / (S : ℚ)) : ℚ) * (S : ℚ) :=
      (div_le_iff₀ hSQ).mp (Nat.le_ceil _)
    have hnat : β ≤ Nat.ceil ((β : ℚ) / (S : ℚ)) * S := by exact_mod_cast hleQ
    have hlt : ((β + S - 1) / S) * S < (Nat.ceil ((β : ℚ) / (S : ℚ)) + 1) * S := by
      have : (Nat.ceil ((β : ℚ) / (S : ℚ)) + 1) * S = Nat.ceil ((β : ℚ) / (S : ℚ)) * S + S := by
        ring
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  · rw [Nat.ceil_le, div_le_iff₀ hSQ]
    have hdiv := Nat.div_add_mod (β + S - 1) S
    have hmod := Nat.mod_lt (β + S - 1) hS
    rw [mul_comm] at hdiv
    exact_mod_cast (show β ≤ ((β + S - 1) / S) * S by omega)

private lemma card_filter_mod_range_full (a S : ℕ) (hS : 1 ≤ S) (p : Fin S) :
    #((Finset.range S).filter fun i ↦ (a + i) % S = p.val) = 1 := by
  set i₀ : ℕ := (p.val + S - a % S) % S
  have hi₀_lt : i₀ < S := Nat.mod_lt _ hS
  have hi₀_mod : (a + i₀) % S = p.val := by
    have h1 : a + i₀ ≡ a % S + (p.val + S - a % S) [MOD S] :=
      (Nat.mod_modEq a S).symm.add (Nat.mod_modEq _ S)
    have h2 : a % S + (p.val + S - a % S) = p.val + S := by have := Nat.mod_lt a hS; omega
    rwa [Nat.ModEq, h2, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt] at h1
  have hEq : (Finset.range S).filter (fun i ↦ (a + i) % S = p.val) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨hi, hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨hi₀_lt, hi₀_mod⟩⟩
    have hc : i ≡ i₀ [MOD S] := Nat.ModEq.add_left_cancel' a (by rw [Nat.ModEq, hm, hi₀_mod])
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi₀_lt] at hc
  rw [hEq, Finset.card_singleton]

private lemma card_filter_mod_range_add (a S m n p : ℕ) :
    #((Finset.range (m + n)).filter fun i ↦ (a + i) % S = p) =
      #((Finset.range m).filter fun i ↦ (a + i) % S = p) +
        #((Finset.range n).filter fun i ↦ (a + m + i) % S = p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.range_add_one, Finset.filter_insert,
      Finset.range_add_one (n := n), Finset.filter_insert, show a + (m + n) = a + m + n by omega]
    split_ifs <;> simp [Finset.card_insert_of_notMem, ih, Nat.add_assoc]

private lemma card_filter_mod_range_split (a S n : ℕ) (hS : 1 ≤ S) (p : Fin S) :
    #((Finset.range n).filter fun i ↦ (a + i) % S = p.val) =
      n / S + #((Finset.range (n % S)).filter fun i ↦ (a + S * (n / S) + i) % S = p.val) := by
  have hmul : ∀ b q, #((Finset.range (S * q)).filter fun i ↦ (b + i) % S = p.val) = q := by
    intro b q; induction q generalizing b with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, card_filter_mod_range_add, ih, card_filter_mod_range_full _ S hS p]
  conv_lhs => rw [← Nat.div_add_mod n S]
  rw [card_filter_mod_range_add, hmul]

private lemma card_filter_mod_range_bounds (a β S : ℕ) (hS : 1 ≤ S) (p : Fin S) :
    β / S ≤ #((Finset.range β).filter fun i ↦ (a + i) % S = p.val) ∧
      #((Finset.range β).filter fun i ↦ (a + i) % S = p.val) ≤ (β + S - 1) / S := by
  have hdecomp := (Nat.div_add_mod β S).symm
  have hmod_lt : β % S < S := Nat.mod_lt β hS
  rw [card_filter_mod_range_split a S β hS p]; refine ⟨Nat.le_add_right _ _, ?_⟩
  by_cases hr : β % S = 0
  · rw [hr, Finset.range_zero, Finset.filter_empty, Finset.card_empty, add_zero,
      show β + S - 1 = S * (β / S) + (S - 1) by omega, Nat.mul_add_div hS,
      Nat.div_eq_of_lt (show S - 1 < S by omega), add_zero]
  · have hle1 : #((Finset.range (β % S)).filter fun i ↦
        (a + S * (β / S) + i) % S = p.val) ≤ 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmod_lt.le)))
        (le_of_eq (card_filter_mod_range_full _ S hS p))
    have h1 : β + S - 1 = S * (β / S + 1) + (β % S - 1) := by
      have : S * (β / S + 1) = S * (β / S) + S := by ring
      omega
    rw [h1, Nat.mul_add_div hS, Nat.div_eq_of_lt (show β % S - 1 < S by omega), add_zero]
    exact Nat.add_le_add_left hle1 (β / S)

private lemma card_filter_mod_range_zero (S n : ℕ) (hS : 1 ≤ S) (p : Fin S) :
    #((Finset.range n).filter fun i ↦ i % S = p.val) =
      n / S + if p.val < n % S then 1 else 0 := by
  have hmod_lt : n % S < S := Nat.mod_lt n hS
  have h0 : (Finset.range n).filter (fun i ↦ i % S = p.val) =
      (Finset.range n).filter fun i ↦ (0 + i) % S = p.val := by simp only [zero_add]
  rw [h0, card_filter_mod_range_split 0 S n hS p]; congr 1
  have hsimp : (Finset.range (n % S)).filter (fun i ↦ (0 + S * (n / S) + i) % S = p.val) =
      (Finset.range (n % S)).filter fun i ↦ i % S = p.val := by
    ext i; simp [Nat.add_mod]
  rw [hsimp]
  by_cases hp : p.val < n % S
  · simp only [hp, ↓reduceIte]
    have hEq : (Finset.range (n % S)).filter (fun i ↦ i % S = p.val) = {p.val} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hi, hm⟩ ↦ by rwa [Nat.mod_eq_of_lt (lt_trans hi hmod_lt)] at hm,
        by rintro rfl; exact ⟨hp, Nat.mod_eq_of_lt p.isLt⟩⟩
    rw [hEq, Finset.card_singleton]
  · simp only [hp, ↓reduceIte]
    have hEq : (Finset.range (n % S)).filter (fun i ↦ i % S = p.val) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro hi hm; rw [Nat.mod_eq_of_lt (lt_trans hi hmod_lt)] at hm; omega
    rw [hEq, Finset.card_empty]

/-- Bucket selected at global pick `n` by the cyclic max-cardinality greedy schedule. -/
def greedyPickBucket {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (n : ℕ) : Finset (Fin K) :=
  (e ⟨n % S, Nat.mod_lt n hS⟩).val

/-- Definitional unfolding of `greedyPickBucket`. -/
lemma greedyPickBucket_def {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (n : ℕ) :
    greedyPickBucket hS e n = (e ⟨n % S, Nat.mod_lt n hS⟩).val := by rfl

/-- Remaining undelivered subpackets in bucket `P` before global pick `n`. -/
def greedyRemainingCount {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β n : ℕ) (P : Finset (Fin K)) : ℕ :=
  β - #((Finset.range n).filter fun m ↦ greedyPickBucket hS e m = P)

/-- Definitional unfolding of `greedyRemainingCount`. -/
lemma greedyRemainingCount_def {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β n : ℕ) (P : Finset (Fin K)) :
    greedyRemainingCount hS e β n P =
      β - #((Finset.range n).filter fun m ↦ greedyPickBucket hS e m = P) := by rfl

/-- Set `M_k(s)` of `β` subpackets `(P, q)` assigned to transmission slot `s : Fin S` for user
`k ∈ U` by the cyclic greedy max-cardinality schedule. -/
def greedySlotSet {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ) (s : Fin S) :
    Finset (Finset (Fin K) × Fin β) :=
  (Finset.univ : Finset (Fin β)).image fun j ↦
    ((e ⟨(s.val * β + j.val) % S, Nat.mod_lt _ hS⟩).val,
      ⟨(s.val * β + j.val) / S, Nat.div_lt_of_lt_mul (by nlinarith [s.isLt, j.isLt])⟩)

/-- Definitional unfolding of `greedySlotSet`. -/
lemma greedySlotSet_def {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ) (s : Fin S) :
    greedySlotSet hS e β s = (Finset.univ : Finset (Fin β)).image fun j ↦
      ((e ⟨(s.val * β + j.val) % S, Nat.mod_lt _ hS⟩).val,
        ⟨(s.val * β + j.val) / S, Nat.div_lt_of_lt_mul (by nlinarith [s.isLt, j.isLt])⟩) := by
  rfl

private lemma greedySlotMap_inj {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ) (s : Fin S) :
    Function.Injective fun j : Fin β ↦
      ((e ⟨(s.val * β + j.val) % S, Nat.mod_lt _ hS⟩).val,
        (⟨(s.val * β + j.val) / S, Nat.div_lt_of_lt_mul (by nlinarith [s.isLt, j.isLt])⟩ :
          Fin β)) := by
  intro j₁ j₂ heq
  have hmod : (s.val * β + j₁.val) % S = (s.val * β + j₂.val) % S :=
    congrArg Fin.val (e.injective (Subtype.ext (congrArg Prod.fst heq)))
  have hdiv : (s.val * β + j₁.val) / S = (s.val * β + j₂.val) / S :=
    congrArg (fun x ↦ x.2.val) heq
  have h1 := Nat.div_add_mod (s.val * β + j₁.val) S
  have h2 := Nat.div_add_mod (s.val * β + j₂.val) S
  rw [hdiv, hmod] at h1; exact Fin.ext (by omega)

private lemma greedyPick_filter_eq_mod {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    (hS : 1 ≤ S) (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (n : ℕ) (p : Fin S) :
    (Finset.range n).filter (fun m ↦ greedyPickBucket hS e m = (e p).val) =
      (Finset.range n).filter fun m ↦ m % S = p.val := by
  ext m; rw [Finset.mem_filter, Finset.mem_filter, greedyPickBucket_def]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg Fin.val (e.injective (Subtype.ext h)),
    fun h ↦ by rw [show (⟨m % S, Nat.mod_lt m hS⟩ : Fin S) = p from Fin.ext h]⟩

/-- At every pick `n < S * β`, `greedyPickBucket` selects a bucket with positive remaining count
attaining the maximum remaining cardinality over `userPacketIndices U t k`. -/
theorem greedyPick_attains_max_remaining {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    (hS : 1 ≤ S) (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) {β n : ℕ} (hn : n < S * β) :
    1 ≤ greedyRemainingCount hS e β n (greedyPickBucket hS e n) ∧
      ∀ Q ∈ userPacketIndices U t k,
        greedyRemainingCount hS e β n Q ≤
          greedyRemainingCount hS e β n (greedyPickBucket hS e n) := by
  set p₀ : Fin S := ⟨n % S, Nat.mod_lt n hS⟩
  have hlt_β : n / S < β := Nat.div_lt_of_lt_mul (mul_comm S β ▸ hn)
  have hp₀_cnt : greedyRemainingCount hS e β n (e p₀).val = β - n / S := by
    rw [greedyRemainingCount_def, greedyPick_filter_eq_mod, card_filter_mod_range_zero S n hS p₀]
    simp [p₀]
  refine ⟨by rw [greedyPickBucket_def, hp₀_cnt]; omega, fun Q hQ ↦ ?_⟩
  set q : Fin S := e.symm ⟨Q, hQ⟩
  have hQe : (e q).val = Q := congrArg Subtype.val (e.apply_symm_apply ⟨Q, hQ⟩)
  rw [greedyPickBucket_def, hp₀_cnt, ← hQe, greedyRemainingCount_def,
    greedyPick_filter_eq_mod, card_filter_mod_range_zero S n hS q]; omega

/-- After all `S * β` picks, every bucket `P ∈ userPacketIndices U t k` is completely emptied. -/
theorem greedyRemainingCount_end_eq_zero {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    (hS : 1 ≤ S) (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ)
    {P : Finset (Fin K)} (hP : P ∈ userPacketIndices U t k) :
    greedyRemainingCount hS e β (S * β) P = 0 := by
  set p : Fin S := e.symm ⟨P, hP⟩
  have hPe : (e p).val = P := congrArg Subtype.val (e.apply_symm_apply ⟨P, hP⟩)
  rw [← hPe, greedyRemainingCount_def, greedyPick_filter_eq_mod,
    card_filter_mod_range_zero S (S * β) hS p, Nat.mul_div_right β hS, Nat.mul_mod_right]; simp

/-- Every subpacket `(P, q) ∈ greedySlotSet hS e β s` has `P ∈ userPacketIndices U t k`. -/
lemma fst_mem_userPacketIndices_of_mem_greedySlotSet {K S : ℕ} {U : Finset (Fin K)} {t : ℕ}
    {k : Fin K} (hS : 1 ≤ S) (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ)
    {s : Fin S} {pq : Finset (Fin K) × Fin β} (hmem : pq ∈ greedySlotSet hS e β s) :
    pq.1 ∈ userPacketIndices U t k := by
  rw [greedySlotSet_def, Finset.mem_image] at hmem; rcases hmem with ⟨j, _, rfl⟩
  exact (e ⟨(s.val * β + j.val) % S, Nat.mod_lt _ hS⟩).property

/-- Each transmission slot `greedySlotSet hS e β s` contains exactly `β` distinct subpackets. -/
theorem card_greedySlotSet {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ) (s : Fin S) :
    #(greedySlotSet hS e β s) = β := by
  rw [greedySlotSet_def, Finset.card_image_of_injective _ (greedySlotMap_inj hS e β s),
    Finset.card_fin]

/-- Distinct slots `s₁ ≠ s₂` in the greedy schedule receive disjoint subpacket sets. -/
theorem pairwiseDisjoint_greedySlotSet {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    (hS : 1 ≤ S) (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin S)) (greedySlotSet hS e β) := by
  intro s₁ _ s₂ _ hne
  change Disjoint (greedySlotSet hS e β s₁) (greedySlotSet hS e β s₂)
  rw [Finset.disjoint_left]; intro pq h1 h2
  rw [greedySlotSet_def, Finset.mem_image] at h1 h2
  rcases h1 with ⟨j₁, _, rfl⟩; rcases h2 with ⟨j₂, _, heq⟩
  have hmod : (s₂.val * β + j₂.val) % S = (s₁.val * β + j₁.val) % S :=
    congrArg Fin.val (e.injective (Subtype.ext (congrArg Prod.fst heq)))
  have hdiv : (s₂.val * β + j₂.val) / S = (s₁.val * β + j₁.val) / S :=
    congrArg (fun x ↦ x.2.val) heq
  have hd₁ := Nat.div_add_mod (s₁.val * β + j₁.val) S
  have hd₂ := Nat.div_add_mod (s₂.val * β + j₂.val) S
  rw [hdiv, hmod] at hd₂
  have hsum : s₂.val * β + j₂.val = s₁.val * β + j₁.val := by omega
  have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hq1 : (β * s₁.val + j₁.val) / β = s₁.val := by
    rw [Nat.mul_add_div hβ_pos, Nat.div_eq_of_lt j₁.isLt, add_zero]
  have hq2 : (β * s₂.val + j₂.val) / β = s₂.val := by
    rw [Nat.mul_add_div hβ_pos, Nat.div_eq_of_lt j₂.isLt, add_zero]
  exact hne (Fin.ext (by rw [← hq1, ← hq2, mul_comm β s₁.val, mul_comm β s₂.val, hsum]))

/-- Across all `S` slots, the greedy schedule covers `userPacketIndices U t k ×ˢ Finset.univ`. -/
theorem biUnion_greedySlotSet {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K} (hS : 1 ≤ S)
    (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ) :
    (Finset.univ : Finset (Fin S)).biUnion (greedySlotSet hS e β) =
      userPacketIndices U t k ×ˢ (Finset.univ : Finset (Fin β)) := by
  ext ⟨P, q⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, and_true]
  refine ⟨fun ⟨s, hm⟩ ↦ fst_mem_userPacketIndices_of_mem_greedySlotSet hS e β hm, fun hP ↦ ?_⟩
  set p : Fin S := e.symm ⟨P, hP⟩
  have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.zero_le _) q.isLt
  set s : Fin S := ⟨(S * q.val + p.val) / β, Nat.div_lt_of_lt_mul (by nlinarith [p.isLt, q.isLt])⟩
  set j : Fin β := ⟨(S * q.val + p.val) % β, Nat.mod_lt _ hβ_pos⟩
  refine ⟨s, ?_⟩; rw [greedySlotSet_def, Finset.mem_image]; refine ⟨j, Finset.mem_univ j, ?_⟩
  have hrecon : s.val * β + j.val = S * q.val + p.val := by
    dsimp only [s, j]; rw [mul_comm]; exact Nat.div_add_mod _ β
  apply Prod.ext
  · dsimp only
    have hmod : (s.val * β + j.val) % S = p.val := by
      rw [hrecon, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
    rw [show (⟨(s.val * β + j.val) % S, Nat.mod_lt _ hS⟩ : Fin S) = p from Fin.ext hmod]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨P, hP⟩)
  · apply Fin.ext; dsimp only; rw [hrecon, Nat.mul_add_div hS, Nat.div_eq_of_lt p.isLt, add_zero]

/-- Minimax balance bound for the cyclic greedy schedule: in every slot `s : Fin S` and for every
`P ∈ userPacketIndices U t k`, the bucket count equals either `β / S` or `(β + S - 1) / S`, and
is at most `Nat.ceil (β / S)`. -/
theorem greedySlotSet_bucket_count_bounds {K S : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    (hS : 1 ≤ S) (e : Fin S ≃ {P // P ∈ userPacketIndices U t k}) (β : ℕ) (s : Fin S)
    {P : Finset (Fin K)} (hP : P ∈ userPacketIndices U t k) :
    let cnt := #((greedySlotSet hS e β s).filter fun pq ↦ pq.1 = P)
    (cnt = β / S ∨ cnt = (β + S - 1) / S) ∧ cnt ≤ Nat.ceil ((β : ℚ) / (S : ℚ)) := by
  intro cnt
  set p : Fin S := e.symm ⟨P, hP⟩
  have hPe : (e p).val = P := congrArg Subtype.val (e.apply_symm_apply ⟨P, hP⟩)
  have hcnt_eq : cnt = #((Finset.range β).filter fun j ↦ (s.val * β + j) % S = p.val) := by
    dsimp only [cnt]
    rw [greedySlotSet_def, Finset.filter_image,
      Finset.card_image_of_injective _ (greedySlotMap_inj hS e β s)]
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      exact ⟨j.isLt, congrArg Fin.val (e.injective (Subtype.ext (hPe.symm ▸ hj)))⟩
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hPe]
      rw [show (⟨(s.val * β + i) % S, Nat.mod_lt _ hS⟩ : Fin S) = p from Fin.ext hi.2]
  obtain ⟨hlo, hhi⟩ := card_filter_mod_range_bounds (s.val * β) β S hS p
  rw [← hcnt_eq] at hlo hhi
  have hstep : (β + S - 1) / S ≤ β / S + 1 := by
    have hdecomp := Nat.div_add_mod β S
    have hmod := Nat.mod_lt β hS
    have h1 : β + S - 1 ≤ S * (β / S + 1) + (S - 1) := by
      have : S * (β / S + 1) = S * (β / S) + S := by ring
      omega
    have h2 : (S * (β / S + 1) + (S - 1)) / S = β / S + 1 := by
      rw [Nat.mul_add_div hS, Nat.div_eq_of_lt (show S - 1 < S by omega), add_zero]
    exact le_trans (Nat.div_le_div_right h1) (le_of_eq h2)
  exact ⟨by omega, by rw [nat_ceil_div_eq β S hS]; exact hhi⟩

/-- Counterexample to arbitrary tie-breaking in the max-cardinality greedy schedule: on the
DoF-feasible MIMO-CC parameters `(K = 4, L = 5, G = 2, t = 1, Ω = 4, β = 2)` (`S = 3`), selecting
a largest-remaining bucket from `userPacketIndices Finset.univ 1 0 = {{1}, {2}, {3}}` at every
step with arbitrary tie-breaking permits bucket `{3}` to appear twice in slot `1` (picks `2, 3`),
strictly exceeding both `Nat.ceil (2 / 3) = 1` and the ZF nullity `L - (Ω - t - 1) * β = 1`. -/
theorem greedy_random_tiebreak_counterexample :
    let U : Finset (Fin 4) := Finset.univ
    let pick : ℕ → Finset (Fin 4)
      | 0 => {1}
      | 1 => {2}
      | 2 => {3}
      | 3 => {3}
      | 4 => {1}
      | _ => {2}
    let rem (n : ℕ) (P : Finset (Fin 4)) : ℕ :=
      2 - #((Finset.range n).filter fun m ↦ pick m = P)
    IsDoFFeasible 5 2 1 4 2 ∧
      #(userPacketIndices U 1 0) = 3 ∧
      (∀ n < 6, pick n ∈ userPacketIndices U 1 0 ∧ 1 ≤ rem n (pick n) ∧
        ∀ Q ∈ userPacketIndices U 1 0, rem n Q ≤ rem n (pick n)) ∧
      (∀ P ∈ userPacketIndices U 1 0, rem 6 P = 0) ∧
      #((Finset.Ico 2 4).filter fun m ↦ pick m = {3}) = 2 ∧
      Nat.ceil ((2 : ℚ) / (3 : ℚ)) < #((Finset.Ico 2 4).filter fun m ↦ pick m = {3}) ∧
      5 - (4 - 1 - 1) * 2 < #((Finset.Ico 2 4).filter fun m ↦ pick m = {3}) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  have hceil : Nat.ceil ((2 : ℚ) / (3 : ℚ)) = 1 := by simpa using nat_ceil_div_eq 2 3 (by omega)
  rw [hceil]
  decide

end DeliverySchedule

/-! ### 3. Equivalent Interference Channel, Rank-Nullity, and Theorem 2 -/

section Theorem2

open Finset
open scoped Matrix

/-- Users `k' ∈ target \ (P ∪ {k})` to whom `W_{P, k}^q` causes uncached interference. -/
@[expose] def interfUsers {K : ℕ} (target : Finset (Fin K)) (k : Fin K) (P : Finset (Fin K)) :
    Finset (Fin K) := target \ insert k P

/-- Definitional unfolding of `interfUsers`. -/
lemma interfUsers_def {K : ℕ} (target : Finset (Fin K)) (k : Fin K) (P : Finset (Fin K)) :
    interfUsers target k P = target \ insert k P := rfl

/-- Membership characterization for `interfUsers`. -/
@[simp, grind =]
lemma mem_interfUsers_iff {K : ℕ} {target : Finset (Fin K)} {k k' : Fin K} {P : Finset (Fin K)} :
    k' ∈ interfUsers target k P ↔ k' ∈ target ∧ k' ≠ k ∧ k' ∉ P := by simp [interfUsers, not_or]

/-- For `#target = Ω`, `k ∈ target`, and `P ∈ userPacketIndices target t k`, there are
`Ω - t - 1` users to whom `W_{P, k}^q` must be zero-forced. -/
theorem card_interfUsers {K Ω t : ℕ} {target : Finset (Fin K)} (htarget : #target = Ω)
    {k : Fin K} (hk : k ∈ target) {P : Finset (Fin K)}
    (hP : P ∈ userPacketIndices target t k) : #(interfUsers target k P) = Ω - t - 1 := by
  obtain ⟨hPsub, hPcard⟩ := mem_userPacketIndices_iff.mp hP
  have hkP : k ∉ P := fun h ↦ (Finset.mem_erase.mp (hPsub h)).1 rfl
  have hins : insert k P ⊆ target :=
    Finset.insert_subset_iff.mpr ⟨hk, hPsub.trans (Finset.erase_subset k target)⟩
  rw [interfUsers_def, Finset.card_sdiff_of_subset hins, htarget,
    Finset.card_insert_of_notMem hkP, hPcard, ← Nat.sub_sub]

/-- Equivalent interference channel matrix
`H̄_{P, k} = [(H_{k'}ᴴ * U_{k'})ᴴ]_{k' ∈ target \ (P ∪ {k})}` of dimensions `(Ω - t - 1)β × L`. -/
@[expose] def equivInterfChannel {K L G β : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ) (target : Finset (Fin K)) (k : Fin K)
    (P : Finset (Fin K)) : Matrix ({k' // k' ∈ interfUsers target k P} × Fin β) (Fin L) ℂ :=
  Matrix.of fun ⟨k', j⟩ l ↦ ((U_rx k'.val)ᴴ * H k'.val) j l

/-- Definitional unfolding of `equivInterfChannel`. -/
lemma equivInterfChannel_def {K L G β : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ) (target : Finset (Fin K)) (k : Fin K)
    (P : Finset (Fin K)) :
    equivInterfChannel H U_rx target k P =
      Matrix.of fun ⟨k', j⟩ l ↦ ((U_rx k'.val)ᴴ * H k'.val) j l := rfl

/-- Linear map `ℂ^L → ℂ^{(Ω - t - 1)β}` associated with `equivInterfChannel`. -/
@[expose] def equivInterfChannelMap {K L G β : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ) (target : Finset (Fin K)) (k : Fin K)
    (P : Finset (Fin K)) :
    (Fin L → ℂ) →ₗ[ℂ] ({k' // k' ∈ interfUsers target k P} × Fin β → ℂ) :=
  Matrix.mulVecLin (equivInterfChannel H U_rx target k P)

/-- Definitional unfolding of `equivInterfChannelMap`. -/
lemma equivInterfChannelMap_def {K L G β : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ) (target : Finset (Fin K)) (k : Fin K)
    (P : Finset (Fin K)) :
    equivInterfChannelMap H U_rx target k P =
      Matrix.mulVecLin (equivInterfChannel H U_rx target k P) := rfl

/-- A beamformer `w` lies in `ker (equivInterfChannelMap H U_rx target k P)` iff it zero-forces
all `β` combined streams at every interfering user `k' ∈ target \ (P ∪ {k})`. -/
theorem mem_ker_equivInterfChannelMap_iff {K L G β : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ) (target : Finset (Fin K)) (k : Fin K)
    (P : Finset (Fin K)) (w : Fin L → ℂ) :
    w ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k P) ↔
      ∀ k' ∈ interfUsers target k P, (U_rx k')ᴴ *ᵥ (H k' *ᵥ w) = 0 := by
  rw [LinearMap.mem_ker, equivInterfChannelMap_def, Matrix.mulVecLin_apply]
  have hentry : ∀ k' (hk' : k' ∈ interfUsers target k P) (j : Fin β),
      (equivInterfChannel H U_rx target k P *ᵥ w) (⟨k', hk'⟩, j) =
        ((U_rx k')ᴴ *ᵥ (H k' *ᵥ w)) j := fun _ _ _ ↦ by rw [Matrix.mulVec_mulVec]; rfl
  refine ⟨fun hw k' hk' ↦ ?_, fun h ↦ ?_⟩
  · ext j; rw [← hentry k' hk' j, hw]; rfl
  · ext ⟨⟨k', hk'⟩, j⟩; rw [hentry k' hk' j, h k' hk']; rfl

private lemma finrank_equivInterfChannel_cod {K Ω t β : ℕ} {target : Finset (Fin K)}
    (htarget : #target = Ω) {k : Fin K} (hk : k ∈ target) {P : Finset (Fin K)}
    (hP : P ∈ userPacketIndices target t k) :
    Module.finrank ℂ ({k' // k' ∈ interfUsers target k P} × Fin β → ℂ) = (Ω - t - 1) * β := by
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    card_interfUsers htarget hk hP]

/-- Rank-nullity lower bound: `L - (Ω - t - 1) * β ≤ finrank (ker (equivInterfChannelMap ...))`. -/
theorem finrank_ker_equivInterfChannelMap_ge {K L G t Ω β : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    {target : Finset (Fin K)} (htarget : #target = Ω) {k : Fin K} (hk : k ∈ target)
    {P : Finset (Fin K)} (hP : P ∈ userPacketIndices target t k) :
    L - (Ω - t - 1) * β ≤
      Module.finrank ℂ (LinearMap.ker (equivInterfChannelMap H U_rx target k P)) := by
  set f := equivInterfChannelMap H U_rx target k P
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank ℂ (Fin L → ℂ) = L := by rw [Module.finrank_pi, Fintype.card_fin]
  have hrange : Module.finrank ℂ (LinearMap.range f) ≤ (Ω - t - 1) * β :=
    finrank_equivInterfChannel_cod htarget hk hP ▸ Submodule.finrank_le (LinearMap.range f)
  omega

/-- Exact rank-nullity equality `nullity(H̄_{P, k}) = L - (Ω - t - 1) * β` under surjectivity. -/
theorem finrank_ker_equivInterfChannelMap_eq_of_surjective {K L G t Ω β : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    {target : Finset (Fin K)} (htarget : #target = Ω) {k : Fin K} (hk : k ∈ target)
    {P : Finset (Fin K)} (hP : P ∈ userPacketIndices target t k)
    (hsurj : Function.Surjective (equivInterfChannelMap H U_rx target k P)) :
    Module.finrank ℂ (LinearMap.ker (equivInterfChannelMap H U_rx target k P)) =
      L - (Ω - t - 1) * β := by
  set f := equivInterfChannelMap H U_rx target k P
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank ℂ (Fin L → ℂ) = L := by rw [Module.finrank_pi, Fintype.card_fin]
  have hrange : Module.finrank ℂ (LinearMap.range f) = (Ω - t - 1) * β := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_equivInterfChannel_cod htarget hk hP]
  omega

/-- Existence of `m` linearly independent ZF beamformers in `ker (equivInterfChannelMap ...)`
under `IsDoFFeasible L G t Ω β` whenever `m ≤ Nat.ceil (β / Nat.choose (Ω - 1) t)`. -/
theorem exists_linearIndependent_zf_beamformers {K L G t Ω β m : ℕ}
    (hfeas : IsDoFFeasible L G t Ω β)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    {target : Finset (Fin K)} (htarget : #target = Ω) {k : Fin K} (hk : k ∈ target)
    {P : Finset (Fin K)} (hP : P ∈ userPacketIndices target t k)
    (hm : m ≤ Nat.ceil ((β : ℚ) / (Nat.choose (Ω - 1) t : ℚ))) :
    ∃ w : Fin m → Fin L → ℂ,
      LinearIndependent ℂ w ∧
        ∀ i : Fin m, w i ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k P) := by
  let kerSub := LinearMap.ker (equivInterfChannelMap H U_rx target k P)
  have hdim : m ≤ Module.finrank ℂ kerSub :=
    le_trans hm (le_trans (ceil_le_sub_of_isDoFFeasible hfeas)
      (finrank_ker_equivInterfChannelMap_ge H U_rx htarget hk hP))
  let b := Module.finBasis ℂ kerSub
  refine ⟨fun i ↦ (b (Fin.castLE hdim i)).val, ?_, fun i ↦ (b (Fin.castLE hdim i)).property⟩
  exact (b.linearIndependent.comp (Fin.castLE hdim) (Fin.castLE_injective hdim)).map'
    kerSub.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

/-- Active stream identifiers `(k', P, q)` transmitted during a unicast slot serving `target`. -/
def activeStreams {K β : ℕ} (target : Finset (Fin K))
    (M : Fin K → Finset (Finset (Fin K) × Fin β)) :
    Finset (Fin K × Finset (Fin K) × Fin β) :=
  target.biUnion fun k' ↦ (M k').image fun pq ↦ (k', pq)

/-- Definitional unfolding of `activeStreams`. -/
lemma activeStreams_def {K β : ℕ} (target : Finset (Fin K))
    (M : Fin K → Finset (Finset (Fin K) × Fin β)) :
    activeStreams target M = target.biUnion fun k' ↦ (M k').image fun pq ↦ (k', pq) := by rfl

/-- Membership characterization for `activeStreams`. -/
@[simp, grind =]
lemma mem_activeStreams_iff {K β : ℕ} {target : Finset (Fin K)}
    {M : Fin K → Finset (Finset (Fin K) × Fin β)} {st : Fin K × Finset (Fin K) × Fin β} :
    st ∈ activeStreams target M ↔ st.1 ∈ target ∧ st.2 ∈ M st.1 := by
  simp only [activeStreams_def, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨fun ⟨_, hk', _, hpq, h⟩ ↦ h ▸ ⟨hk', hpq⟩, fun ⟨hk', hpq⟩ ↦ ⟨st.1, hk', st.2, hpq, rfl⟩⟩

/-- Nested-sum expansion of `unicastTxSignal` on `activeStreams target M`. -/
theorem unicastTxSignal_activeStreams {K L β : ℕ} (target : Finset (Fin K))
    (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    (sym : Fin K × Finset (Fin K) × Fin β → ℂ) :
    unicastTxSignal w sym (activeStreams target M) =
      ∑ k' ∈ target, ∑ pq ∈ M k', sym (k', pq) • w (k', pq) := by
  rw [unicastTxSignal_def, activeStreams_def, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  · intro k₁ _ k₂ _ hne
    change Disjoint ((M k₁).image fun pq ↦ (k₁, pq)) ((M k₂).image fun pq ↦ (k₂, pq))
    rw [Finset.disjoint_left]; intro st h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- When every `k' ∈ target` has `#(M k') = β`, `activeStreams target M` contains `#target * β`
active streams. -/
theorem card_activeStreams {K β : ℕ} {target : Finset (Fin K)}
    {M : Fin K → Finset (Finset (Fin K) × Fin β)} (hM : ∀ k' ∈ target, #(M k') = β) :
    #(activeStreams target M) = #target * β := by
  rw [activeStreams_def, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun k' hk' ↦
      (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).trans (hM k' hk'),
      Finset.sum_const, smul_eq_mul]
  · intro k₁ _ k₂ _ hne
    change Disjoint ((M k₁).image fun pq ↦ (k₁, pq)) ((M k₂).image fun pq ↦ (k₂, pq))
    rw [Finset.disjoint_left]; intro st h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- Interfering streams in `activeStreams target M` whose packet index is cached at user `k`. -/
@[expose] def cachedInterfStreams {K β : ℕ} (target : Finset (Fin K))
    (M : Fin K → Finset (Finset (Fin K) × Fin β)) (k : Fin K) :
    Finset (Fin K × Finset (Fin K) × Fin β) :=
  (activeStreams target M).filter fun st ↦ st.1 ≠ k ∧ k ∈ st.2.1

/-- Definitional unfolding of `cachedInterfStreams`. -/
lemma cachedInterfStreams_def {K β : ℕ} (target : Finset (Fin K))
    (M : Fin K → Finset (Finset (Fin K) × Fin β)) (k : Fin K) :
    cachedInterfStreams target M k =
      (activeStreams target M).filter fun st ↦ st.1 ≠ k ∧ k ∈ st.2.1 := rfl

/-- Cached interfering streams form a subset of `activeStreams target M`. -/
lemma cachedInterfStreams_subset {K β : ℕ} (target : Finset (Fin K))
    (M : Fin K → Finset (Finset (Fin K) × Fin β)) (k : Fin K) :
    cachedInterfStreams target M k ⊆ activeStreams target M := Finset.filter_subset _ _

/-- Every stream in `cachedInterfStreams target M k` has its packet index in `cachedPackets`. -/
lemma cachedInterfStreams_mem_cachedPackets {K t β : ℕ} {target : Finset (Fin K)}
    {M : Fin K → Finset (Finset (Fin K) × Fin β)}
    (hM : ∀ k' ∈ target, ∀ pq ∈ M k', pq.1 ∈ userPacketIndices target t k')
    {k : Fin K} {st : Fin K × Finset (Fin K) × Fin β}
    (hst : st ∈ cachedInterfStreams target M k) : st.2.1 ∈ cachedPackets K t k := by
  rw [cachedInterfStreams_def, Finset.mem_filter, mem_activeStreams_iff] at hst
  rcases hst with ⟨⟨hk', hpq⟩, _, hkP⟩
  exact mem_cachedPackets_iff.mpr ⟨(mem_userPacketIndices_iff.mp (hM st.1 hk' st.2 hpq)).2, hkP⟩

/-- Exact zero inter-user interference: after cancelling cached interfering streams and applying
`(U_rx k)ᴴ`, every uncached interfering stream vanishes identically under the ZF condition. -/
theorem unicast_cache_cancel_zero_interference {K L G β : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (target : Finset (Fin K)) (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    (hw : ∀ k' ∈ target, ∀ pq ∈ M k',
      w (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k' pq.1))
    (sym : Fin K × Finset (Fin K) × Fin β → ℂ) (z : Fin K → Fin G → ℂ)
    {k : Fin K} (hk : k ∈ target) :
    (U_rx k)ᴴ *ᵥ (rxSignal (H k) (unicastTxSignal w sym (activeStreams target M)) (z k) -
        ∑ st ∈ cachedInterfStreams target M k, sym st • (H k *ᵥ w st)) =
      (∑ pq ∈ M k, sym (k, pq) • ((U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq)))) +
        (U_rx k)ᴴ *ᵥ (z k) := by
  rw [cancelCachedInterference (H k) w sym (cachedInterfStreams_subset target M k) (z k),
    Matrix.mulVec_add, Matrix.mulVec_sum]
  congr 1; rw [Finset.sum_congr rfl fun st _ ↦ Matrix.mulVec_smul _ _ _]
  let intended : Finset (Fin K × Finset (Fin K) × Fin β) := (M k).image fun pq ↦ (k, pq)
  have hint_sub : intended ⊆ activeStreams target M \ cachedInterfStreams target M k := by
    intro st hst; rcases Finset.mem_image.mp hst with ⟨pq, hpq, rfl⟩
    rw [Finset.mem_sdiff, mem_activeStreams_iff, cachedInterfStreams_def, Finset.mem_filter]
    exact ⟨⟨hk, hpq⟩, fun h ↦ h.2.1 rfl⟩
  rw [← Finset.sum_sdiff hint_sub]
  have hzero : ∑ st ∈ (activeStreams target M \ cachedInterfStreams target M k) \ intended,
      sym st • ((U_rx k)ᴴ *ᵥ (H k *ᵥ w st)) = 0 := by
    refine Finset.sum_eq_zero fun st hst ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_activeStreams_iff,
      cachedInterfStreams_def, Finset.mem_filter] at hst
    rcases hst with ⟨⟨⟨hk', hpq⟩, hnotc⟩, hnoti⟩
    have hne : st.1 ≠ k := fun heq ↦
      hnoti (Finset.mem_image.mpr ⟨st.2, by simpa [heq] using hpq, by ext <;> simp [heq]⟩)
    have hk_notP : k ∉ st.2.1 := fun hkP ↦
      hnotc ⟨mem_activeStreams_iff.mpr ⟨hk', hpq⟩, hne, hkP⟩
    have hnull := (mem_ker_equivInterfChannelMap_iff H U_rx target st.1 st.2.1 (w st)).mp
      (hw st.1 hk' st.2 hpq) k (mem_interfUsers_iff.mpr ⟨hk, hne.symm, hk_notP⟩)
    rw [hnull, smul_zero]
  rw [hzero, zero_add, Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]

/-- Post-multiplying every `U_rx k'` by `(C k')ᴴ` for invertible `C k'` preserves every
equivalent interference channel nullspace `ker (equivInterfChannelMap ...)` identically. -/
theorem ker_equivInterfChannelMap_post_mul {K L G β : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (C : Fin K → Matrix (Fin β) (Fin β) ℂ) (hC : ∀ k', IsUnit (C k'))
    (target : Finset (Fin K)) (k : Fin K) (P : Finset (Fin K)) :
    LinearMap.ker (equivInterfChannelMap H (fun k' ↦ U_rx k' * (C k')ᴴ) target k P) =
      LinearMap.ker (equivInterfChannelMap H U_rx target k P) := by
  ext w; rw [mem_ker_equivInterfChannelMap_iff, mem_ker_equivInterfChannelMap_iff]
  refine forall₂_congr fun k' _ ↦ ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  obtain ⟨u, hu⟩ := hC k'
  have h1 := congrArg (fun v ↦ (u⁻¹ : (Matrix (Fin β) (Fin β) ℂ)ˣ).val *ᵥ v) h
  rwa [Matrix.mulVec_mulVec, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h1

private lemma exists_greedy_slot_partition {K Ω t : ℕ} (hΩ : t + 1 ≤ Ω) (β : ℕ)
    {U : Finset (Fin K)} (hU : #U = Ω) :
    let nSlots := Nat.choose (Ω - 1) t
    ∃ M : Fin K → Fin nSlots → Finset (Finset (Fin K) × Fin β),
      ∀ u ∈ U,
        Set.PairwiseDisjoint (Finset.univ : Finset (Fin nSlots)) (M u) ∧
        (Finset.univ : Finset (Fin nSlots)).biUnion (M u) =
          userPacketIndices U t u ×ˢ (Finset.univ : Finset (Fin β)) ∧
        ∀ slot : Fin nSlots, #(M u slot) = β ∧
          (∀ pq ∈ M u slot, pq.1 ∈ userPacketIndices U t u) ∧
          (∀ P ∈ userPacketIndices U t u,
            #((M u slot).filter fun pq ↦ pq.1 = P) ≤ Nat.ceil ((β : ℚ) / (nSlots : ℚ))) := by
  classical
  intro nSlots
  have hS : 1 ≤ nSlots := Nat.choose_pos (by omega)
  let e : ∀ u : Fin K, u ∈ U → Fin nSlots ≃ {P // P ∈ userPacketIndices U t u} :=
    fun u hu ↦ ((userPacketIndices U t u).equivFinOfCardEq (card_userPacketIndices hU hu)).symm
  let M : Fin K → Fin nSlots → Finset (Finset (Fin K) × Fin β) :=
    fun u slot ↦ if hu : u ∈ U then greedySlotSet hS (e u hu) β slot else ∅
  refine ⟨M, fun u hu ↦ ?_⟩
  have hMu : M u = greedySlotSet hS (e u hu) β := by funext slot; simp only [M, hu, ↓reduceDIte]
  refine ⟨hMu ▸ pairwiseDisjoint_greedySlotSet hS (e u hu) β,
    hMu ▸ biUnion_greedySlotSet hS (e u hu) β, fun slot ↦ by
    rw [hMu]; exact ⟨card_greedySlotSet hS (e u hu) β slot,
      fun pq hpq ↦ fst_mem_userPacketIndices_of_mem_greedySlotSet hS (e u hu) β hpq,
      fun P hP ↦ (greedySlotSet_bucket_count_bounds hS (e u hu) β slot hP).2⟩⟩

/-- Steps 1–2 and Rank-Nullity combined: under `IsDoFFeasible L G t Ω β`, there exists a balanced
`S = Nat.choose (Ω - 1) t`-slot partition for every `k ∈ target` together with per-bucket
linearly independent ZF beamformers in `ker (equivInterfChannelMap ...)`. -/
theorem thm_dof_schedule_and_beamformers {K L G t Ω β : ℕ}
    (hfeas : IsDoFFeasible L G t Ω β)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    {target : Finset (Fin K)} (htarget : #target = Ω) :
    let S := Nat.choose (Ω - 1) t
    ∃ (M : Fin K → Fin S → Finset (Finset (Fin K) × Fin β))
      (w : Fin S → (Fin K × Finset (Fin K) × Fin β) → Fin L → ℂ),
      (∀ k ∈ target,
        Set.PairwiseDisjoint (Finset.univ : Finset (Fin S)) (M k) ∧
        (Finset.univ : Finset (Fin S)).biUnion (M k) =
          userPacketIndices target t k ×ˢ (Finset.univ : Finset (Fin β)) ∧
        ∀ s : Fin S, #(M k s) = β ∧
          (∀ pq ∈ M k s, pq.1 ∈ userPacketIndices target t k) ∧
          (∀ P ∈ userPacketIndices target t k,
            #((M k s).filter fun pq ↦ pq.1 = P) ≤ Nat.ceil ((β : ℚ) / (S : ℚ)))) ∧
      (∀ s : Fin S, ∀ k ∈ target, ∀ pq ∈ M k s,
        w s (k, pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k pq.1)) ∧
      (∀ s : Fin S, ∀ k ∈ target, ∀ P ∈ userPacketIndices target t k,
        LinearIndependent ℂ
          fun pq : {pq // pq ∈ (M k s).filter fun x ↦ x.1 = P} ↦ w s (k, pq.val)) := by
  classical
  intro S
  obtain ⟨M, hsched⟩ :=
    exists_greedy_slot_partition ((isDoFFeasible_def L G t Ω β).mp hfeas).1 β htarget
  have hbf : ∀ (s : Fin S) (k : Fin K) (hk : k ∈ target) (P : Finset (Fin K))
      (hP : P ∈ userPacketIndices target t k),
      ∃ f : {pq // pq ∈ (M k s).filter fun x ↦ x.1 = P} → Fin L → ℂ,
        LinearIndependent ℂ f ∧
          ∀ pq, f pq ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k P) := by
    intro s k hk P hP
    let bucket := (M k s).filter fun x ↦ x.1 = P
    obtain ⟨w₀, hli, hker⟩ := exists_linearIndependent_zf_beamformers hfeas H U_rx htarget hk hP
      (((hsched k hk).2.2 s).2.2 P hP)
    let eb : {pq // pq ∈ bucket} ≃ Fin #bucket := bucket.equivFin
    exact ⟨fun pq ↦ w₀ (eb pq), hli.comp eb eb.injective, fun pq ↦ hker (eb pq)⟩
  let w : Fin S → (Fin K × Finset (Fin K) × Fin β) → Fin L → ℂ := fun s st ↦
    if hk : st.1 ∈ target then
      if hP : st.2.1 ∈ userPacketIndices target t st.1 then
        if hmem : st.2 ∈ (M st.1 s).filter fun x ↦ x.1 = st.2.1 then
          (Classical.choose (hbf s st.1 hk st.2.1 hP)) ⟨st.2, hmem⟩
        else 0
      else 0
    else 0
  refine ⟨M, w, hsched, fun s k hk pq hpq ↦ ?_, fun s k hk P hP ↦ ?_⟩
  · have hP : pq.1 ∈ userPacketIndices target t k := ((hsched k hk).2.2 s).2.1 pq hpq
    have hmem : pq ∈ (M k s).filter fun x ↦ x.1 = pq.1 := Finset.mem_filter.mpr ⟨hpq, rfl⟩
    simp only [w, hk, hP, hmem, ↓reduceDIte]
    exact (Classical.choose_spec (hbf s k hk pq.1 hP)).2 ⟨pq, hmem⟩
  · have hfun : (fun pq : {pq // pq ∈ (M k s).filter fun x ↦ x.1 = P} ↦ w s (k, pq.val)) =
        Classical.choose (hbf s k hk P hP) := by
      funext ⟨pq, hpq⟩
      have hPeq : pq.1 = P := (Finset.mem_filter.mp hpq).2
      subst hPeq; simp only [w, hk, hP, hpq, ↓reduceDIte]
    rw [hfun]; exact (Classical.choose_spec (hbf s k hk P hP)).1

/-- Interference-free decoding of `β` parallel streams per user: given ZF beamformers and linearly
independent effective received signal columns at each `k ∈ target`, constructs post-combined
receive matrices `U_dec` preserving all inter-user ZF nullspaces and separating all `β` parallel
intended streams with exact unit gain. -/
theorem exists_post_combined_linear_decoder {K L G β : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (target : Finset (Fin K)) (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (e : ∀ k ∈ target, Fin β ≃ {pq // pq ∈ M k})
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    (hw : ∀ k' ∈ target, ∀ pq ∈ M k',
      w (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k' pq.1))
    (hli : ∀ k (hk : k ∈ target),
      LinearIndependent ℂ fun j : Fin β ↦ (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, (e k hk j).val))) :
    ∃ U_dec : Fin K → Matrix (Fin G) (Fin β) ℂ,
      (∀ k' P, LinearMap.ker (equivInterfChannelMap H U_dec target k' P) =
        LinearMap.ker (equivInterfChannelMap H U_rx target k' P)) ∧
      (∀ (sym : Fin K × Finset (Fin K) × Fin β → ℂ) (z : Fin K → Fin G → ℂ)
        k (hk : k ∈ target) (j : Fin β),
        ((U_dec k)ᴴ *ᵥ
          (rxSignal (H k) (unicastTxSignal w sym (activeStreams target M)) (z k) -
            ∑ st ∈ cachedInterfStreams target M k, sym st • (H k *ᵥ w st))) j =
          sym (k, (e k hk j).val) + ((U_dec k)ᴴ *ᵥ (z k)) j) := by
  classical
  let eff : ∀ k (hk : k ∈ target), Matrix (Fin β) (Fin β) ℂ := fun k hk ↦
    Matrix.of fun i j ↦ ((U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, (e k hk j).val))) i
  have heff_unit : ∀ k (hk : k ∈ target), IsUnit (eff k hk) := fun k hk ↦ by
    have hcol : (eff k hk).col =
        fun j : Fin β ↦ (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, (e k hk j).val)) := by ext j i; rfl
    exact Matrix.linearIndependent_col_iff_isUnit.mp (hcol.symm ▸ hli k hk)
  let C : Fin K → Matrix (Fin β) (Fin β) ℂ := fun k ↦
    if hk : k ∈ target then (eff k hk)⁻¹ else 1
  have hC_unit : ∀ k, IsUnit (C k) := fun k ↦ by
    dsimp only [C]; split_ifs with hk
    · exact isUnit_iff_exists_inv.mpr ⟨eff k hk,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (heff_unit k hk))⟩
    · exact isUnit_one
  let U_dec : Fin K → Matrix (Fin G) (Fin β) ℂ := fun k ↦ U_rx k * (C k)ᴴ
  refine ⟨U_dec, fun k' P ↦ ker_equivInterfChannelMap_post_mul H U_rx C hC_unit target k' P, ?_⟩
  intro sym z k hk j
  have hker_dec : ∀ k' ∈ target, ∀ pq ∈ M k',
      w (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_dec target k' pq.1) :=
    fun k' hk' pq hpq ↦ by
      rw [ker_equivInterfChannelMap_post_mul H U_rx C hC_unit target k' pq.1]
      exact hw k' hk' pq hpq
  rw [unicast_cache_cancel_zero_interference H U_dec target M w hker_dec sym z hk]
  simp only [Pi.add_apply]; congr 1
  have hU_conj : (U_dec k)ᴴ = (eff k hk)⁻¹ * (U_rx k)ᴴ := by
    simp only [U_dec, C, hk, ↓reduceDIte, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hsum_eq :
      (∑ pq ∈ M k, sym (k, pq) • ((U_dec k)ᴴ *ᵥ (H k *ᵥ w (k, pq)))) =
        ∑ m : Fin β, sym (k, (e k hk m).val) • ((eff k hk)⁻¹ *ᵥ (eff k hk).col m) := by
    rw [← Finset.sum_coe_sort (M k)]
    refine Fintype.sum_equiv (e k hk).symm _ _ fun pq ↦ ?_
    have heq : (e k hk ((e k hk).symm pq)).val = pq.val :=
      congrArg Subtype.val ((e k hk).apply_symm_apply pq)
    have hcol_m : (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq.val)) = (eff k hk).col ((e k hk).symm pq) := by
      ext i; simp only [Matrix.col, Matrix.transpose_apply, eff, Matrix.of_apply, heq]
    rw [heq, hU_conj, ← Matrix.mulVec_mulVec, hcol_m]
  rw [hsum_eq, Finset.sum_apply]
  have hinv_mul : (eff k hk)⁻¹ * eff k hk = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (heff_unit k hk))
  have hcol_id : ∀ m : Fin β, ((eff k hk)⁻¹ *ᵥ (eff k hk).col m) j = if j = m then 1 else 0 := by
    intro m
    have h1 : ((eff k hk)⁻¹ *ᵥ (eff k hk).col m) j = ((eff k hk)⁻¹ * eff k hk) j m := by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col]
    rw [h1, hinv_mul, Matrix.one_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hcol_id, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Theorem 2 (`\label{Th:linear_achievablity}`, `DoF.tex:311-314`): under
`IsDoFFeasible L G t Ω β`, for every target user set `target` of size `Ω`, there exist a balanced
`S = Nat.choose (Ω - 1) t`-slot greedy schedule `M`, slot-stream enumerations `e`, and an open,
dense, almost-sure (under both `iidComplexGaussianChannelMeasure K G L` and Lebesgue `volume`) set
`𝒰` of MIMO channel tuples on which every channel `H ∈ 𝒰` admits ZF transmit beamformers `w` and
receive combiners `U_dec` delivering all `β` parallel streams per target user interference-free
with exact unit gain. -/
theorem thm_dof_achievable {K L G t Ω β : ℕ}
    (hfeas : IsDoFFeasible L G t Ω β)
    {target : Finset (Fin K)} (htarget : #target = Ω) :
    let S := Nat.choose (Ω - 1) t
    ∃ (M : Fin K → Fin S → Finset (Finset (Fin K) × Fin β))
      (e : ∀ (s : Fin S) (k : Fin K), k ∈ target → Fin β ≃ {pq // pq ∈ M k s})
      (𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ)),
      (∀ k ∈ target,
        Set.PairwiseDisjoint (Finset.univ : Finset (Fin S)) (M k) ∧
        (Finset.univ : Finset (Fin S)).biUnion (M k) =
          userPacketIndices target t k ×ˢ (Finset.univ : Finset (Fin β)) ∧
        ∀ s : Fin S, #(M k s) = β ∧
          (∀ pq ∈ M k s, pq.1 ∈ userPacketIndices target t k) ∧
          (∀ P ∈ userPacketIndices target t k,
            #((M k s).filter fun pq ↦ pq.1 = P) ≤ Nat.ceil ((β : ℚ) / (S : ℚ)))) ∧
      IsOpen 𝒰 ∧ Dense 𝒰 ∧
      (∀ᵐ H ∂iidComplexGaussianChannelMeasure K G L, H ∈ 𝒰) ∧
      (∀ᵐ H ∂(MeasureTheory.volume :
          MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ)), H ∈ 𝒰) ∧
      ∀ H ∈ 𝒰,
        ∃ (w : Fin S → (Fin K × Finset (Fin K) × Fin β) → Fin L → ℂ)
          (U_dec : Fin S → Fin K → Matrix (Fin G) (Fin β) ℂ),
          (∀ s : Fin S, ∀ k' ∈ target, ∀ pq ∈ M k' s,
            w s (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H (U_dec s) target k' pq.1)) ∧
          (∀ (s : Fin S) (sym : Fin K × Finset (Fin K) × Fin β → ℂ)
            (z : Fin K → Fin G → ℂ) (k : Fin K) (hk : k ∈ target) (j : Fin β),
            ((U_dec s k)ᴴ *ᵥ
              (rxSignal (H k) (unicastTxSignal (w s) sym
                  (activeStreams target fun k' ↦ M k' s)) (z k) -
                ∑ st ∈ cachedInterfStreams target (fun k' ↦ M k' s) k,
                  sym st • (H k *ᵥ w s st))) j =
              sym (k, (e s k hk j).val) + ((U_dec s k)ᴴ *ᵥ (z k)) j) := by
  classical
  intro S
  obtain ⟨hΩ, _, hβG, _⟩ := (isDoFFeasible_def L G t Ω β).mp hfeas
  have hm : (Ω - t - 1) * β ≤ L := interfDim_le_L_of_isDoFFeasible hfeas
  have hceil : Nat.ceil ((β : ℚ) / (S : ℚ)) ≤ L - (Ω - t - 1) * β :=
    ceil_le_sub_of_isDoFFeasible hfeas
  obtain ⟨M, hsched⟩ := exists_greedy_slot_partition hΩ β htarget
  let e : ∀ (s : Fin S) (k : Fin K), k ∈ target → Fin β ≃ {pq // pq ∈ M k s} :=
    fun s k hk ↦ ((M k s).equivFinOfCardEq ((hsched k hk).2.2 s).1).symm
  let S_blk : Fin S → Finset (Fin K × Finset (Fin K) × Fin β) :=
    fun s ↦ activeStreams target fun k' ↦ M k' s
  let grp : Fin K × Finset (Fin K) × Fin β → Finset (Fin K) := fun st ↦ insert st.1 st.2.1
  let I : Fin S → Fin K → Finset (Fin K × Finset (Fin K) × Fin β) :=
    fun s k ↦ (M k s).image fun pq ↦ (k, pq)
  have hgrp : ∀ s, ∀ st ∈ S_blk s, grp st ∈ target.powersetCard (t + 1) := by
    intro s st hst
    obtain ⟨hk', hpq⟩ := mem_activeStreams_iff.mp hst
    obtain ⟨hPsub, hPcard⟩ :=
      mem_userPacketIndices_iff.mp (((hsched st.1 hk').2.2 s).2.1 st.2 hpq)
    have hk_not : st.1 ∉ st.2.1 := fun h ↦ (Finset.mem_erase.mp (hPsub h)).1 rfl
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hk', hPsub.trans (Finset.erase_subset st.1 target)⟩,
        by rw [Finset.card_insert_of_notMem hk_not, hPcard]⟩
  have hI_sub : ∀ s, ∀ k ∈ target, I s k ⊆ S_blk s := fun s k hk st hst ↦ by
    rcases Finset.mem_image.mp hst with ⟨pq, hpq, rfl⟩
    exact mem_activeStreams_iff.mpr ⟨hk, hpq⟩
  have hI_mem : ∀ s, ∀ k ∈ target, ∀ st ∈ I s k, k ∈ grp st := fun s k _ st hst ↦ by
    rcases Finset.mem_image.mp hst with ⟨pq, _, rfl⟩
    exact Finset.mem_insert_self k pq.1
  have hI_card : ∀ s, ∀ k ∈ target, (I s k).card = β := fun s k hk ↦
    (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).trans
      ((hsched k hk).2.2 s).1
  have hI_cap : ∀ s, ∀ k ∈ target, ∀ T ∈ target.powersetCard (t + 1),
      ((I s k).filter fun st ↦ grp st = T).card ≤ L - (Ω - t - 1) * β := by
    intro s k hk T hT
    by_cases hkT : k ∈ T
    · obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hP : T.erase k ∈ userPacketIndices target t k :=
        mem_userPacketIndices_iff.mpr
          ⟨Finset.erase_subset_erase k hTsub, by rw [Finset.card_erase_of_mem hkT, hTcard]; rfl⟩
      have hfilt : ((I s k).filter fun st ↦ grp st = T).card =
          #((M k s).filter fun pq ↦ pq.1 = T.erase k) := by
        dsimp only [I, grp]
        rw [Finset.filter_image, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
        congr 1; refine Finset.filter_congr fun pq hpq ↦ ?_
        have hsub := (mem_userPacketIndices_iff.mp (((hsched k hk).2.2 s).2.1 pq hpq)).1
        have hk_not : k ∉ pq.1 := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
        exact ⟨fun hEq ↦ hEq ▸ (Finset.erase_insert hk_not).symm,
          fun hEq ↦ hEq ▸ Finset.insert_erase hkT⟩
      exact hfilt ▸ le_trans (((hsched k hk).2.2 s).2.2 (T.erase k) hP) hceil
    · have hemp : ((I s k).filter fun st ↦ grp st = T) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun st hst hEq ↦ hkT (hEq ▸ hI_mem s k hk st hst)
      rw [hemp]; exact Nat.zero_le _
  obtain ⟨𝒰, hOpen, hDense, haeG, haeV, h𝒰⟩ :=
    exists_generic_channel_set_zf_blocks_decodable target htarget hΩ hβG hm S_blk grp I
      hgrp hI_sub hI_mem hI_card hI_cap
  refine ⟨M, e, 𝒰, hsched, hOpen, hDense, haeG, haeV, fun H hH ↦ ?_⟩
  obtain ⟨w, hw0, hli0⟩ := h𝒰 H hH
  let U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ := fun _ ↦ stdRxCombiner G β hβG
  have hw_s : ∀ s : Fin S, ∀ k' ∈ target, ∀ pq ∈ M k' s,
      w s (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k' pq.1) :=
    fun s k' hk' pq hpq ↦ (mem_ker_equivInterfChannelMap_iff H U_rx target k' pq.1 _).mpr
      fun u hu ↦ hw0 s (k', pq) (mem_activeStreams_iff.mpr ⟨hk', hpq⟩) u hu
  have hli_s : ∀ (s : Fin S) (k : Fin K) (hk : k ∈ target),
      LinearIndependent ℂ fun j : Fin β ↦ (U_rx k)ᴴ *ᵥ (H k *ᵥ w s (k, (e s k hk j).val)) := by
    intro s k hk
    let f : Fin β → {st // st ∈ I s k} := fun j ↦
      ⟨(k, (e s k hk j).val), Finset.mem_image_of_mem _ (e s k hk j).property⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
      (e s k hk).injective (Subtype.ext (Prod.mk.inj (congrArg Subtype.val h)).2)
    exact (hli0 s k hk).comp f hf_inj
  choose U_dec hU_ker hU_dec using fun s : Fin S ↦
    exists_post_combined_linear_decoder H U_rx target (fun k' ↦ M k' s) (fun k' hk' ↦ e s k' hk')
      (w s) (hw_s s) (hli_s s)
  exact ⟨w, U_dec, fun s k' hk' pq hpq ↦ by rw [hU_ker s k' pq.1]; exact hw_s s k' hk' pq hpq,
    fun s sym z k hk j ↦ hU_dec s sym z k hk j⟩

end Theorem2

/-! ### 4. Corollary 1, Prior-Bound Dominance, Non-Monotonicity, and Zero-Channel Sanity -/

section Corollary1

open Finset
open scoped Matrix

/-- Finite set of feasible `(Ω, β)` pairs with `t + 1 ≤ Ω ≤ K` and `1 ≤ β ≤ G`. -/
@[expose] def feasibleDoFPairs (K L G t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (t + 1) K ×ˢ Finset.Icc 1 G).filter fun p ↦ IsDoFFeasible L G t p.1 p.2

/-- Definitional unfolding of `feasibleDoFPairs`. -/
lemma feasibleDoFPairs_def (K L G t : ℕ) :
    feasibleDoFPairs K L G t =
      (Finset.Icc (t + 1) K ×ˢ Finset.Icc 1 G).filter fun p ↦ IsDoFFeasible L G t p.1 p.2 := rfl

/-- Membership characterization for `feasibleDoFPairs`. -/
@[grind =]
lemma mem_feasibleDoFPairs_iff {K L G t : ℕ} {p : ℕ × ℕ} :
    p ∈ feasibleDoFPairs K L G t ↔ p.1 ≤ K ∧ IsDoFFeasible L G t p.1 p.2 := by
  simp only [feasibleDoFPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨⟨⟨_, hK⟩, _⟩, hfeas⟩ ↦ ⟨hK, hfeas⟩, fun ⟨hK, hfeas⟩ ↦ ?_⟩
  obtain ⟨hΩ, hβ1, hβG, _⟩ := (isDoFFeasible_def L G t p.1 p.2).mp hfeas
  exact ⟨⟨⟨hΩ, hK⟩, ⟨hβ1, hβG⟩⟩, hfeas⟩

/-- Maximum achievable total DoF `max_{Ω, β} Ω * β` over feasible `(Ω, β)` with `t + 1 ≤ Ω ≤ K`. -/
@[expose] def maxAchievableDoF (K L G t : ℕ) : ℕ :=
  (feasibleDoFPairs K L G t).sup fun p ↦ p.1 * p.2

/-- Definitional unfolding of `maxAchievableDoF`. -/
lemma maxAchievableDoF_def (K L G t : ℕ) :
    maxAchievableDoF K L G t = (feasibleDoFPairs K L G t).sup fun p ↦ p.1 * p.2 := rfl

/-- Every feasible `(Ω, β)` with `Ω ≤ K` satisfies `Ω * β ≤ maxAchievableDoF K L G t`. -/
theorem mul_le_maxAchievableDoF {K L G t Ω β : ℕ} (hK : Ω ≤ K)
    (hfeas : IsDoFFeasible L G t Ω β) : Ω * β ≤ maxAchievableDoF K L G t := by
  rw [maxAchievableDoF_def]
  exact Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 * p.2) (b := (Ω, β))
    (mem_feasibleDoFPairs_iff.mpr ⟨hK, hfeas⟩)

/-- Whenever `t + 1 ≤ K`, `1 ≤ L`, and `1 ≤ G`, `maxAchievableDoF K L G t` is attained by some
feasible `(Ω, β)`. -/
theorem exists_optimal_dof_pair {K L G t : ℕ} (hK : t + 1 ≤ K) (hL : 1 ≤ L) (hG : 1 ≤ G) :
    ∃ Ω β, Ω ≤ K ∧ IsDoFFeasible L G t Ω β ∧ Ω * β = maxAchievableDoF K L G t := by
  have hne : (feasibleDoFPairs K L G t).Nonempty := by
    refine ⟨(t + 1, 1), mem_feasibleDoFPairs_iff.mpr ⟨hK,
      isDoFFeasible_iff_nat.mpr ⟨le_rfl, le_rfl, hG, ?_⟩⟩⟩
    rw [show t + 1 - t - 1 = 0 by omega, Nat.add_sub_cancel, Nat.choose_self]
    simpa using hL
  obtain ⟨⟨Ω, β⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_sup (feasibleDoFPairs K L G t) hne fun p ↦ p.1 * p.2
  obtain ⟨hΩK, hfeas⟩ := mem_feasibleDoFPairs_iff.mp hmem
  exact ⟨Ω, β, hΩK, hfeas, heq.symm⟩

/-- Minimum-`β*` optimal selection: whenever `t + 1 ≤ K`, `1 ≤ L`, and `1 ≤ G`, there exists an
optimal feasible pair `(Ω*, β*)` attaining `maxAchievableDoF K L G t` with minimum stream count
`β*`. -/
theorem exists_min_beta_optimal_dof_pair {K L G t : ℕ} (hK : t + 1 ≤ K) (hL : 1 ≤ L)
    (hG : 1 ≤ G) :
    ∃ Ω β, Ω ≤ K ∧ IsDoFFeasible L G t Ω β ∧ Ω * β = maxAchievableDoF K L G t ∧
      ∀ Ω' β', Ω' ≤ K → IsDoFFeasible L G t Ω' β' →
        Ω' * β' = maxAchievableDoF K L G t → β ≤ β' := by
  let opt := (feasibleDoFPairs K L G t).filter fun p ↦ p.1 * p.2 = maxAchievableDoF K L G t
  have hne : opt.Nonempty := by
    obtain ⟨Ω, β, hΩK, hfeas, heq⟩ := exists_optimal_dof_pair hK hL hG
    exact ⟨(Ω, β), Finset.mem_filter.mpr ⟨mem_feasibleDoFPairs_iff.mpr ⟨hΩK, hfeas⟩, heq⟩⟩
  obtain ⟨⟨Ω, β⟩, hmem, hmin⟩ := Finset.exists_min_image opt Prod.snd hne
  obtain ⟨hfeasPair, heq⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hΩK, hfeas⟩ := mem_feasibleDoFPairs_iff.mp hfeasPair
  exact ⟨Ω, β, hΩK, hfeas, heq, fun Ω' β' hΩ' hfeas' heq' ↦
    hmin (Ω', β') (Finset.mem_filter.mpr ⟨mem_feasibleDoFPairs_iff.mpr ⟨hΩ', hfeas'⟩, heq'⟩)⟩

/-- Whenever `1 ≤ G`, `G ∣ L`, and `1 ≤ L`, the pair `(Ω, β) = (t + L / G, G)` is DoF-feasible. -/
theorem isDoFFeasible_div_exact {L G t : ℕ} (hG : 1 ≤ G) (hdiv : G ∣ L) (hL : 1 ≤ L) :
    IsDoFFeasible L G t (t + L / G) G := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hL
  rw [Nat.mul_div_right q hG, isDoFFeasible_iff_nat]
  have hS : 1 ≤ Nat.choose (t + q - 1) t := Nat.choose_pos (by omega)
  refine ⟨by omega, hG, le_rfl, ?_⟩
  rw [show t + q - t - 1 = q - 1 by omega]
  have h1 := Nat.add_le_add_right (Nat.le_mul_of_pos_right G hS)
    ((q - 1) * G * Nat.choose (t + q - 1) t)
  have h2 : G * Nat.choose (t + q - 1) t + (q - 1) * G * Nat.choose (t + q - 1) t =
      G * q * Nat.choose (t + q - 1) t := by
    calc _ = (1 + (q - 1)) * G * Nat.choose (t + q - 1) t := by ring
      _ = q * G * Nat.choose (t + q - 1) t := by rw [show 1 + (q - 1) = q by omega]
      _ = G * q * Nat.choose (t + q - 1) t := by ring
  exact le_trans h1 (le_of_eq h2)

/-- Dominance over the prior `G * t + L` MIMO-CC DoF bound whenever `1 ≤ G`, `G ∣ L`, `1 ≤ L`,
and `t + L / G ≤ K`. -/
theorem prior_dof_bound_le_maxAchievableDoF {K L G t : ℕ} (hG : 1 ≤ G) (hdiv : G ∣ L)
    (hL : 1 ≤ L) (hK : t + L / G ≤ K) :
    G * t + L ≤ maxAchievableDoF K L G t := by
  have hmul := mul_le_maxAchievableDoF hK (isDoFFeasible_div_exact (t := t) hG hdiv hL)
  rwa [add_mul, mul_comm t G, Nat.div_mul_cancel hdiv] at hmul

/-- Non-monotonicity of achievable DoF in `β`: on `(K, L, G, t) = (10, 16, 4, 1)`, `(7, 3)` gives
`21 ≤ maxAchievableDoF 10 16 4 1`, while every feasible `Ω ≤ 10` at `β = 4` gives `≤ 20`. -/
theorem maxAchievableDoF_nonmonotone_in_beta :
    IsDoFFeasible 16 4 1 7 3 ∧ 21 ≤ maxAchievableDoF 10 16 4 1 ∧
      (∀ Ω ≤ 10, IsDoFFeasible 16 4 1 Ω 4 → Ω * 4 ≤ 20) := by
  have h73 : IsDoFFeasible 16 4 1 7 3 := by decide
  refine ⟨h73, mul_le_maxAchievableDoF (by norm_num) h73, fun Ω _ hfeas ↦ ?_⟩
  have hlt := interfDim_lt_L_of_isDoFFeasible hfeas
  omega

/-- Lemma 1: full-stream feasibility `β = G` bounds `Ω`. -/
theorem omega_le_of_isDoFFeasible_full_rx {L G t Ω : ℕ} (hG : 1 ≤ G)
    (hfeas : IsDoFFeasible L G t Ω G) : Ω ≤ L / G + t + 1 := by
  have hlt := interfDim_lt_L_of_isDoFFeasible hfeas
  have hsub : Ω - t - 1 < L / G + 1 := Nat.lt_of_mul_lt_mul_right (a := G) (by
    have := Nat.div_add_mod L G; have := Nat.mod_lt L hG
    linarith [show G * (L / G) = (L / G) * G from mul_comm _ _,
      show (L / G + 1) * G = (L / G) * G + G by ring])
  omega

/-- Example 2 (`G = 8`). -/
theorem exmp2_dof_behavior_G8 :
    IsDoFFeasible 16 8 1 3 8 ∧ IsDoFFeasible 16 8 1 4 6 ∧ maxAchievableDoF 30 16 8 1 = 24 := by
  have h38 : IsDoFFeasible 16 8 1 3 8 := by decide
  refine ⟨h38, by decide, le_antisymm ?_ (mul_le_maxAchievableDoF (by norm_num) h38)⟩
  rw [maxAchievableDoF_def, Finset.sup_le_iff]; rintro ⟨Ω, β⟩ hp
  obtain ⟨_, hfeas⟩ := mem_feasibleDoFPairs_iff.mp hp; dsimp only at hfeas ⊢
  have hlt := interfDim_lt_L_of_isDoFFeasible hfeas
  obtain ⟨hΩ, _, hβG, hnat⟩ := isDoFFeasible_iff_nat.mp hfeas
  rcases lt_or_ge Ω 7 with _ | _
  · simp only [Nat.choose_one_right] at hnat; interval_cases Ω <;> omega
  · have := Nat.mul_le_mul_right β (by omega : 5 ≤ Ω - 1 - 1)
    have : β ≤ 3 := by omega
    have : Ω = (Ω - 1 - 1) + 2 := by omega
    nlinarith

/-- Lemma 2a: `(t + L / G, G)` is feasible. -/
theorem isDoFFeasible_floor_div {L G t : ℕ} (hG : 1 ≤ G) (hLG : G ≤ L) :
    IsDoFFeasible L G t (t + L / G) G := by
  rw [isDoFFeasible_iff_nat]; set S := Nat.choose (t + L / G - 1) t
  have hq := Nat.div_pos hLG hG; have hS : 1 ≤ S := Nat.choose_pos (by omega)
  refine ⟨by omega, hG, le_rfl, ?_⟩
  rw [show t + L / G - t - 1 = L / G - 1 by omega]
  have h1 := Nat.add_le_add_right (Nat.le_mul_of_pos_right G hS) ((L / G - 1) * G * S)
  have h2 : G * S + (L / G - 1) * G * S = G * (L / G) * S := by zify [hq]; ring
  exact h1.trans (h2.le.trans (Nat.mul_le_mul_right S (Nat.mul_div_le L G)))

/-- Lemma 2b: floor prior DoF bound `G * (t + L / G) ≤ maxAchievableDoF K L G t`. -/
theorem prior_dof_floor_le_maxAchievableDoF {K L G t : ℕ} (hG : 1 ≤ G) (hLG : G ≤ L)
    (hK : t + L / G ≤ K) : G * (t + L / G) ≤ maxAchievableDoF K L G t := by
  simpa [mul_comm] using mul_le_maxAchievableDoF hK (isDoFFeasible_floor_div (t := t) hG hLG)

/-- Lemma 2c: per-pair gap `Ω * β ≤ G * (t + L / G) + 2 * (G - 1)` for feasible `(Ω, β)`. -/
theorem dof_sub_prior_le_of_isDoFFeasible {L G t Ω β : ℕ} (hG : 1 ≤ G)
    (hfeas : IsDoFFeasible L G t Ω β) : Ω * β ≤ G * (t + L / G) + 2 * (G - 1) := by
  obtain ⟨hΩ, _, hβG, _⟩ := (isDoFFeasible_def L G t Ω β).mp hfeas
  have hlt := interfDim_lt_L_of_isDoFFeasible hfeas
  have hdiv := Nat.div_add_mod L G; have hmod := Nat.mod_lt L hG
  have hsub : ((Ω - t - 1 : ℕ) : ℤ) = (Ω : ℤ) - t - 1 := by omega
  zify [hG] at hβG hdiv hmod ⊢
  have hltZ : ((Ω : ℤ) - t - 1) * β < L := by rw [← hsub]; exact_mod_cast hlt
  nlinarith [Int.natCast_nonneg t]

/-- Lemma 2d: `maxAchievableDoF` gap upper bound. -/
theorem maxAchievableDoF_sub_prior_le {K L G t : ℕ} (hG : 1 ≤ G) :
    maxAchievableDoF K L G t ≤ G * (t + L / G) + 2 * (G - 1) := by
  rw [maxAchievableDoF_def, Finset.sup_le_iff]
  exact fun _ hp ↦ dof_sub_prior_le_of_isDoFFeasible hG (mem_feasibleDoFPairs_iff.mp hp).2

/-- Corollary 1a: whenever `IsDoFFeasible L G t Ω β`, for every target user
set `target : Finset (Fin K)` of size `Ω`, the total DoF `#target * β = Ω * β` (bounded above by
`maxAchievableDoF K L G t`) is achieved per slot on an open, dense, almost-sure (under both
`iidComplexGaussianChannelMeasure K G L` and Lebesgue `volume`) set `𝒰` of MIMO channels by a
balanced `S`-slot ZF linear decoding scheme. -/
theorem cor_dof_achievable {K L G t Ω β : ℕ}
    (hfeas : IsDoFFeasible L G t Ω β)
    {target : Finset (Fin K)} (htarget : #target = Ω) :
    let S := Nat.choose (Ω - 1) t
    #target * β = Ω * β ∧
    Ω * β ≤ maxAchievableDoF K L G t ∧
    ∃ (M : Fin K → Fin S → Finset (Finset (Fin K) × Fin β))
      (e : ∀ (slot : Fin S) (u : Fin K), u ∈ target → Fin β ≃ {pq // pq ∈ M u slot})
      (𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ)),
      (∀ slot : Fin S, #(activeStreams target fun u' ↦ M u' slot) = Ω * β) ∧
      (∀ u ∈ target,
        Set.PairwiseDisjoint (Finset.univ : Finset (Fin S)) (M u) ∧
        (Finset.univ : Finset (Fin S)).biUnion (M u) =
          userPacketIndices target t u ×ˢ (Finset.univ : Finset (Fin β)) ∧
        ∀ slot : Fin S, #(M u slot) = β ∧
          (∀ pq ∈ M u slot, pq.1 ∈ userPacketIndices target t u) ∧
          (∀ P ∈ userPacketIndices target t u,
            #((M u slot).filter fun pq ↦ pq.1 = P) ≤ Nat.ceil ((β : ℚ) / (S : ℚ)))) ∧
      IsOpen 𝒰 ∧ Dense 𝒰 ∧
      (∀ᵐ H ∂iidComplexGaussianChannelMeasure K G L, H ∈ 𝒰) ∧
      (∀ᵐ H ∂(MeasureTheory.volume :
          MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ)), H ∈ 𝒰) ∧
      ∀ H ∈ 𝒰,
        ∃ (w : Fin S → (Fin K × Finset (Fin K) × Fin β) → Fin L → ℂ)
          (U_dec : Fin S → Fin K → Matrix (Fin G) (Fin β) ℂ),
          (∀ slot : Fin S, ∀ u' ∈ target, ∀ pq ∈ M u' slot,
            w slot (u', pq) ∈
              LinearMap.ker (equivInterfChannelMap H (U_dec slot) target u' pq.1)) ∧
          (∀ (slot : Fin S) (sym : Fin K × Finset (Fin K) × Fin β → ℂ)
            (z : Fin K → Fin G → ℂ) (u : Fin K) (hu : u ∈ target) (j : Fin β),
            ((U_dec slot u)ᴴ *ᵥ
              (rxSignal (H u) (unicastTxSignal (w slot) sym
                  (activeStreams target fun u' ↦ M u' slot)) (z u) -
                ∑ st ∈ cachedInterfStreams target (fun u' ↦ M u' slot) u,
                  sym st • (H u *ᵥ w slot st))) j =
              sym (u, (e slot u hu j).val) + ((U_dec slot u)ᴴ *ᵥ (z u)) j) := by
  intro S
  have hΩK : Ω ≤ K := htarget ▸ (target.card_le_univ.trans (by simp))
  obtain ⟨M, e, 𝒰, hsched, hOpen, hDense, haeG, haeV, h𝒰⟩ := thm_dof_achievable hfeas htarget
  refine ⟨by rw [htarget], mul_le_maxAchievableDoF hΩK hfeas, M, e, 𝒰, fun slot ↦ ?_,
    hsched, hOpen, hDense, haeG, haeV, h𝒰⟩
  rw [card_activeStreams (fun u' hu' ↦ ((hsched u' hu').2.2 slot).1), htarget]

/-- Corollary 1b (`\label{remark1-Dof}`, `\eqref{eq:total_DoF}`): whenever `t + 1 ≤ K`, `1 ≤ L`,
and `1 ≤ G`, there exist optimal parameters `(Ω*, β*)` attaining
`Ω* * β* = maxAchievableDoF K L G t` with minimum stream count `β*`, inhabited by a target user
set of size `Ω*`, such that for every `target` with `#target = Ω*`, an open, dense, almost-sure
(under both `iidComplexGaussianChannelMeasure K G L` and Lebesgue `volume`) set `𝒰` of MIMO
channels achieves `maxAchievableDoF K L G t` total parallel streams per slot via interference-free
linear ZF decoding of `β*` streams at each user in `target`. -/
theorem cor_maxAchievableDoF_achievable {K L G t : ℕ} (hK : t + 1 ≤ K) (hL : 1 ≤ L)
    (hG : 1 ≤ G) :
    ∃ Ωstar βstar : ℕ,
      Ωstar ≤ K ∧
      IsDoFFeasible L G t Ωstar βstar ∧
      Ωstar * βstar = maxAchievableDoF K L G t ∧
      (∀ Ω' β', Ω' ≤ K → IsDoFFeasible L G t Ω' β' →
        Ω' * β' = maxAchievableDoF K L G t → βstar ≤ β') ∧
      (∃ target : Finset (Fin K), #target = Ωstar) ∧
      ∀ target : Finset (Fin K), #target = Ωstar →
        let Sstar := Nat.choose (Ωstar - 1) t
        ∃ (M : Fin K → Fin Sstar → Finset (Finset (Fin K) × Fin βstar))
          (e : ∀ (b : Fin Sstar) (k : Fin K), k ∈ target → Fin βstar ≃ {pq // pq ∈ M k b})
          (𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ)),
          (∀ b : Fin Sstar,
            #(activeStreams target fun k' ↦ M k' b) = maxAchievableDoF K L G t) ∧
          (∀ k ∈ target,
            Set.PairwiseDisjoint (Finset.univ : Finset (Fin Sstar)) (M k) ∧
            (Finset.univ : Finset (Fin Sstar)).biUnion (M k) =
              userPacketIndices target t k ×ˢ (Finset.univ : Finset (Fin βstar)) ∧
            ∀ b : Fin Sstar, #(M k b) = βstar ∧
              (∀ pq ∈ M k b, pq.1 ∈ userPacketIndices target t k) ∧
              (∀ P ∈ userPacketIndices target t k,
                #((M k b).filter fun pq ↦ pq.1 = P) ≤ Nat.ceil ((βstar : ℚ) / (Sstar : ℚ)))) ∧
          IsOpen 𝒰 ∧ Dense 𝒰 ∧
          (∀ᵐ H ∂iidComplexGaussianChannelMeasure K G L, H ∈ 𝒰) ∧
          (∀ᵐ H ∂(MeasureTheory.volume :
              MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ)), H ∈ 𝒰) ∧
          ∀ H ∈ 𝒰,
            ∃ (w : Fin Sstar → (Fin K × Finset (Fin K) × Fin βstar) → Fin L → ℂ)
              (U_dec : Fin Sstar → Fin K → Matrix (Fin G) (Fin βstar) ℂ),
              (∀ b : Fin Sstar, ∀ k' ∈ target, ∀ pq ∈ M k' b,
                w b (k', pq) ∈
                  LinearMap.ker (equivInterfChannelMap H (U_dec b) target k' pq.1)) ∧
              (∀ (b : Fin Sstar) (sym : Fin K × Finset (Fin K) × Fin βstar → ℂ)
                (z : Fin K → Fin G → ℂ) (k : Fin K) (hk : k ∈ target) (j : Fin βstar),
                ((U_dec b k)ᴴ *ᵥ
                  (rxSignal (H k) (unicastTxSignal (w b) sym
                      (activeStreams target fun k' ↦ M k' b)) (z k) -
                    ∑ st ∈ cachedInterfStreams target (fun k' ↦ M k' b) k,
                      sym st • (H k *ᵥ w b st))) j =
                  sym (k, (e b k hk j).val) + ((U_dec b k)ᴴ *ᵥ (z k)) j) := by
  obtain ⟨Ωstar, βstar, hΩK, hfeas, hopt, hmin⟩ := exists_min_beta_optimal_dof_pair hK hL hG
  obtain ⟨target₀, _, hcard₀⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin K))) (by simpa using hΩK)
  refine ⟨Ωstar, βstar, hΩK, hfeas, hopt, hmin, ⟨target₀, hcard₀⟩, fun target htarget ↦ ?_⟩
  obtain ⟨_, _, M, e, 𝒰, hact, hsched, hOpen, hDense, haeG, haeV, h𝒰⟩ :=
    cor_dof_achievable hfeas htarget
  exact ⟨M, e, 𝒰, fun b ↦ (hact b).trans hopt, hsched, hOpen, hDense, haeG, haeV, h𝒰⟩

/-- Zero-channel sanity check: on the identically zero channel tuple `H = 0`, for any `1 ≤ β`,
`k ∈ target`, schedule `M`, beamformers `w`, and receive combiners `U_dec`, the post-cancellation
noiseless output `(U_dec k)ᴴ *ᵥ (rxSignal (H k) ... 0 - ∑ ...)` vanishes identically for every
symbol vector `sym` (so `sym = 0` and `sym = fun _ ↦ 1` yield identical zero output), making
unit-gain decoding of `β ≥ 1` streams impossible and confirming that generic / i.i.d. complex
Gaussian channel nondegeneracy is essential. -/
theorem not_dof_achievable_zero_channel {K L G β : ℕ} (hβ : 1 ≤ β)
    {target : Finset (Fin K)} {k : Fin K} (hk : k ∈ target)
    (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    (U_dec : Fin K → Matrix (Fin G) (Fin β) ℂ) :
    let H : Fin K → Matrix (Fin G) (Fin L) ℂ := 0
    (∀ sym : Fin K × Finset (Fin K) × Fin β → ℂ,
      (U_dec k)ᴴ *ᵥ
        (rxSignal (H k) (unicastTxSignal w sym (activeStreams target M)) 0 -
          ∑ st ∈ cachedInterfStreams target M k, sym st • (H k *ᵥ w st)) = 0) ∧
    ∀ e : ∀ k' ∈ target, Fin β ≃ {pq // pq ∈ M k'},
      ¬ ∀ (sym : Fin K × Finset (Fin K) × Fin β → ℂ) (z : Fin K → Fin G → ℂ)
          (k' : Fin K) (hk' : k' ∈ target) (j : Fin β),
        ((U_dec k')ᴴ *ᵥ
          (rxSignal (H k') (unicastTxSignal w sym (activeStreams target M)) (z k') -
            ∑ st ∈ cachedInterfStreams target M k', sym st • (H k' *ᵥ w st))) j =
          sym (k', (e k' hk' j).val) + ((U_dec k')ᴴ *ᵥ (z k')) j := by
  intro H
  have hzero : ∀ sym : Fin K × Finset (Fin K) × Fin β → ℂ,
      (U_dec k)ᴴ *ᵥ
        (rxSignal (H k) (unicastTxSignal w sym (activeStreams target M)) 0 -
          ∑ st ∈ cachedInterfStreams target M k, sym st • (H k *ᵥ w st)) = 0 := fun sym ↦ by
    simp [H, rxSignal_def]
  refine ⟨hzero, fun e hdec ↦ ?_⟩
  have h1 := hdec (fun _ ↦ 1) 0 k hk ⟨0, hβ⟩
  rw [Pi.zero_apply, hzero (fun _ ↦ 1)] at h1
  simp at h1

end Corollary1

end Papers.arxiv_2407_15743

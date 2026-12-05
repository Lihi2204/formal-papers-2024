module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2401_04516.DiscreteForwardDichotomy
public import Papers.arxiv_2401_04516.DiscreteBackwardDichotomy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time Nonautonomous Linear Systems: Main Theorems 1 and 2

This module establishes the discrete-time main results for nonautonomous linear difference
equations $x_{n+1} = A_n x_n$ indexed by $n \in \mathbb{Z}$ on a finite-dimensional real normed
space $E$.

## Main declarations

- **Sufficiency of exponential trichotomy for Hyers–Ulam stability**:
  `isDiscreteHyersUlamStable_of_admitsDiscreteExpTrichotomy`.
- **Main discrete characterization theorems**:
  `isDiscreteHyersUlamStable_iff_admitsDiscreteExpTrichotomy`,
  `isDiscreteHyersUlamStableUnique_iff_admitsDiscreteExpDichotomyOn_univ`.

## Source correspondence

Corresponds to Section 2 (Backes–Dragičević Corollary 1, and `\label{99}`) of Davor
Dragičević, *Hyers-Ulam stability for finite-dimensional nonautonomous dynamics*
(`arXiv:2401.04516v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_04516

open Dynamics Filter Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Sufficiency of discrete exponential trichotomy for Hyers–Ulam stability -/

section TrichotomyToHyersUlam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, if `x_{n+1} = A_n x_n` admits a discrete
exponential trichotomy, then it is Hyers–Ulam stable (Backes–Dragičević Corollary 1). -/
theorem isDiscreteHyersUlamStable_of_admitsDiscreteExpTrichotomy {A : ℤ → E →L[ℝ] E}
    (hTri : AdmitsDiscreteExpTrichotomy A) :
    IsDiscreteHyersUlamStable A := by
  rcases hTri with ⟨P_pos, P_neg, ⟨D₁, lam₁, hdic₁⟩, ⟨D₂, lam₂, hdic₂⟩, hPneg_pos, hPpos_neg⟩
  let D : ℝ := max D₁ D₂; let lam : ℝ := min lam₁ lam₂
  have hD : 0 < D := lt_of_lt_of_le hdic₁.1 (le_max_left _ _)
  have hlam : 0 < lam := lt_min hdic₁.2.1 hdic₂.2.1
  let r : ℝ := Real.exp (-lam)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hdicPos : HasDiscreteExpDichotomyOnWith (Set.Ici 0) A P_pos D lam :=
    ⟨hD, hlam, hdic₁.2.2.1, hdic₁.2.2.2.1,
      fun m hm n hn hnm ↦ (hdic₁.2.2.2.2.1 m hm n hn hnm).trans (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (by
          have hmn0 : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hnm
          nlinarith [min_le_left lam₁ lam₂])) (Real.exp_pos _).le hD.le),
      fun m hm n hn hmn ↦ (hdic₁.2.2.2.2.2 m hm n hn hmn).trans (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (by
          have hnm0 : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hmn
          nlinarith [min_le_left lam₁ lam₂])) (Real.exp_pos _).le hD.le)⟩
  have hdicNeg : HasDiscreteExpDichotomyOnWith (Set.Iic 0) A P_neg D lam :=
    ⟨hD, hlam, hdic₂.2.2.1, hdic₂.2.2.2.1,
      fun m hm n hn hnm ↦ (hdic₂.2.2.2.2.1 m hm n hn hnm).trans (mul_le_mul (le_max_right _ _)
        (Real.exp_le_exp.mpr (by
          have hmn0 : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hnm
          nlinarith [min_le_right lam₁ lam₂])) (Real.exp_pos _).le hD.le),
      fun m hm n hn hmn ↦ (hdic₂.2.2.2.2.2 m hm n hn hmn).trans (mul_le_mul (le_max_right _ _)
        (Real.exp_le_exp.mpr (by
          have hnm0 : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hmn
          nlinarith [min_le_right lam₁ lam₂])) (Real.exp_pos _).le hD.le)⟩
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let B : ℝ := D * (1 + r) * (1 - r)⁻¹; let L : ℝ := 2 * (1 + D) * B
  have hB_le : B ≤ (1 + D) * B := by nlinarith [show 0 ≤ B by positivity]
  have hgeom : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0.le hr1
  have hsum_geom : ∀ (f : ℕ → E) (C : ℝ), 0 ≤ C → (∀ k : ℕ, ‖f k‖ ≤ C * r ^ k) →
      Summable f ∧ ‖∑' k : ℕ, f k‖ ≤ C * (1 - r)⁻¹ := fun f C hC hf ↦ by
    have hsm : Summable f := Summable.of_norm_bounded (hgeom.mul_left C) hf
    have hsm_norm : Summable (fun k : ℕ ↦ ‖f k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf (hgeom.mul_left C)
    refine ⟨hsm, ?_⟩
    calc ‖∑' k : ℕ, f k‖ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hsm_norm
      _ ≤ ∑' k : ℕ, C * r ^ k := Summable.tsum_le_tsum hf hsm_norm (hgeom.mul_left C)
      _ = C * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  have hfin_geom : ∀ (f : ℕ → E) (C : ℝ) (n : ℕ), 0 ≤ C →
      (∀ k ∈ Finset.range n, ‖f k‖ ≤ C * r ^ (n - 1 - k)) →
      ‖∑ k ∈ Finset.range n, f k‖ ≤ C * (1 - r)⁻¹ := fun f C n hC hf ↦ by
    calc ‖∑ k ∈ Finset.range n, f k‖ ≤ ∑ k ∈ Finset.range n, ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, C * r ^ (n - 1 - k) := Finset.sum_le_sum hf
      _ = C * ∑ k ∈ Finset.range n, r ^ k := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_bij (fun k _ ↦ n - 1 - k)
            (fun k hk ↦ by simp only [Finset.mem_range] at hk ⊢; omega)
            (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_range] at hk₁ hk₂; omega)
            (fun j hj ↦ by
              simp only [Finset.mem_range] at hj ⊢; exact ⟨n - 1 - j, by omega, by omega⟩)
            (fun _ _ ↦ rfl)
      _ ≤ C * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left
          ((hgeom.sum_le_tsum (Finset.range n) fun _ _ ↦ pow_nonneg hr0.le _).trans_eq
            (tsum_geometric_of_lt_one hr0.le hr1)) hC
  refine ⟨L, by positivity, fun δ hδ y hy ↦ ?_⟩
  let w : ℤ → E := fun n ↦ y (n + 1) - A n (y n)
  have hterm1 : ∀ n k : ℕ,
      ‖discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + k + 1) (w ((n : ℤ) + k))‖ ≤
        (D * r * δ) * r ^ k := fun n k ↦ by
    have hexp : Real.exp (-lam * (((n : ℤ) + k + 1 - (n : ℤ) : ℤ) : ℝ)) = r * r ^ k := by
      have h1 : (((n : ℤ) + k + 1 - (n : ℤ) : ℤ) : ℝ) = 1 + (k : ℝ) := by push_cast; ring
      rw [h1, mul_add, mul_one, Real.exp_add, Real.exp_mul, Real.rpow_natCast]
    calc ‖discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + k + 1) (w ((n : ℤ) + k))‖
        ≤ ‖discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + k + 1)‖ * ‖w ((n : ℤ) + k)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D * (r * r ^ k)) * δ := mul_le_mul
          (hexp ▸ hdicPos.2.2.2.2.2 n (Set.mem_Ici.mpr (Int.natCast_nonneg n))
            ((n : ℤ) + k + 1) (Set.mem_Ici.mpr (by omega)) (by omega))
          (hy _) (norm_nonneg _) (by positivity)
      _ = (D * r * δ) * r ^ k := by ring
  have hsum1 : ∀ n : ℕ, Summable fun k : ℕ ↦
      discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + k + 1) (w ((n : ℤ) + k)) := fun n ↦
    (hsum_geom _ (D * r * δ) (by positivity) (hterm1 n)).1
  let u₁ : ℕ → E := fun n ↦
    (∑ k ∈ Finset.range n, discreteCocycle A n ((k : ℤ) + 1) (P_pos ((k : ℤ) + 1) (w k))) -
    ∑' k : ℕ, discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + k + 1) (w ((n : ℤ) + k))
  have hu₁_bd : ∀ n : ℕ, ‖u₁ n‖ ≤ B * δ := fun n ↦ by
    have hfin := hfin_geom
      (fun k ↦ discreteCocycle A n ((k : ℤ) + 1) (P_pos ((k : ℤ) + 1) (w k)))
      (D * δ) n (by positivity) fun k hk ↦ by
        simp only [Finset.mem_range] at hk
        have hz : (n : ℤ) - ((k : ℤ) + 1) = ((n - 1 - k : ℕ) : ℤ) := by omega
        have hexp : Real.exp (-lam * (((n : ℤ) - ((k : ℤ) + 1) : ℤ) : ℝ)) = r ^ (n - 1 - k) := by
          rw [show (((n : ℤ) - ((k : ℤ) + 1) : ℤ) : ℝ) = ((n - 1 - k : ℕ) : ℝ) by
            exact_mod_cast hz, Real.exp_mul, Real.rpow_natCast]
        calc ‖((discreteCocycle A n ((k : ℤ) + 1)).comp (P_pos ((k : ℤ) + 1))) (w k)‖
            ≤ ‖(discreteCocycle A n ((k : ℤ) + 1)).comp (P_pos ((k : ℤ) + 1))‖ * ‖w k‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (D * r ^ (n - 1 - k)) * δ := mul_le_mul
              (hexp ▸ hdicPos.2.2.2.2.1 n (Set.mem_Ici.mpr (Int.natCast_nonneg n))
                ((k : ℤ) + 1) (Set.mem_Ici.mpr (by omega)) (by omega))
              (hy k) (norm_nonneg _) (by positivity)
          _ = (D * δ) * r ^ (n - 1 - k) := by ring
    calc ‖u₁ n‖ ≤ _ := norm_sub_le _ _
      _ ≤ D * δ * (1 - r)⁻¹ + D * r * δ * (1 - r)⁻¹ :=
          add_le_add hfin (hsum_geom _ (D * r * δ) (by positivity) (hterm1 n)).2
      _ = B * δ := by dsimp only [B]; ring
  have hu₁_step : ∀ n : ℕ, u₁ (n + 1) = A n (u₁ n) + w n := fun n ↦ by
    dsimp only [u₁]
    have hsum1_shift : Summable (fun k : ℕ ↦
        discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + ((k + 1 : ℕ) : ℤ) + 1)
          (w ((n : ℤ) + ((k + 1 : ℕ) : ℤ)))) :=
      (hsum1 n).comp_injective (add_left_injective 1)
    rw [Finset.sum_range_succ, map_sub (A n), map_sum (A n),
      (hsum1 n).tsum_eq_zero_add, map_add (A n), (A n).map_tsum hsum1_shift]
    have h0 : A n (discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + (0 : ℕ) + 1)
        (w ((n : ℤ) + (0 : ℕ)))) = w n - P_pos ((n : ℤ) + 1) (w n) := by
      have hcomp := discreteCocycle_comp_discreteCocycleBack (by omega : (n : ℤ) ≤ (n : ℤ) + 1)
        (hdicPos.2.2.1 ((n : ℤ) + 1) (Set.mem_Ici.mpr (by omega)))
        (hdicPos.isKerIsomorphism_cocycle (Set.mem_Ici.mpr (Int.natCast_nonneg n))
          (Set.mem_Ici.mpr (by omega)) (by omega))
      rw [discreteCocycle_succ_self] at hcomp; simpa using DFunLike.congr_fun hcomp (w n)
    have hfin_congr : ∑ k ∈ Finset.range n,
        discreteCocycle A ((n + 1 : ℕ) : ℤ) ((k : ℤ) + 1) (P_pos ((k : ℤ) + 1) (w k)) =
        ∑ k ∈ Finset.range n,
          A n (discreteCocycle A n ((k : ℤ) + 1) (P_pos ((k : ℤ) + 1) (w k))) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [Finset.mem_range] at hk
        push_cast; rw [discreteCocycle_succ_left A (by omega), ContinuousLinearMap.comp_apply]
    have hinf_congr : (∑' k : ℕ,
        A n (discreteCocycleBack A P_pos (n : ℤ) ((n : ℤ) + ((k + 1 : ℕ) : ℤ) + 1)
          (w ((n : ℤ) + ((k + 1 : ℕ) : ℤ))))) =
        ∑' k : ℕ, discreteCocycleBack A P_pos ((n + 1 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) + k + 1)
          (w (((n + 1 : ℕ) : ℤ) + k)) := by
      refine tsum_congr fun k ↦ ?_
      have hcomp_back := discreteCocycleBack_comp (by omega : (n : ℤ) ≤ (n : ℤ) + 1)
        (by omega : (n : ℤ) + 1 ≤ (n : ℤ) + (k + 1) + 1)
        (hdicPos.2.2.1 ((n : ℤ) + 1) (Set.mem_Ici.mpr (by omega)))
        (hdicPos.2.2.1 ((n : ℤ) + (k + 1) + 1) (Set.mem_Ici.mpr (by omega)))
        (hdicPos.isKerIsomorphism_cocycle (Set.mem_Ici.mpr (Int.natCast_nonneg n))
          (Set.mem_Ici.mpr (by omega)) (by omega))
        (hdicPos.isKerIsomorphism_cocycle (Set.mem_Ici.mpr (by omega))
          (Set.mem_Ici.mpr (by omega)) (by omega))
      have hleft := discreteCocycle_comp_discreteCocycleBack (by omega : (n : ℤ) ≤ (n : ℤ) + 1)
        (hdicPos.2.2.1 ((n : ℤ) + 1) (Set.mem_Ici.mpr (by omega)))
        (hdicPos.isKerIsomorphism_cocycle (Set.mem_Ici.mpr (Int.natCast_nonneg n))
          (Set.mem_Ici.mpr (by omega)) (by omega))
      rw [discreteCocycle_succ_self] at hleft
      have hker : P_pos ((n : ℤ) + 1)
          (discreteCocycleBack A P_pos ((n : ℤ) + 1) ((n : ℤ) + (k + 1) + 1)
            (w ((n : ℤ) + (k + 1)))) = 0 :=
        discreteCocycleBack_apply_mem_ker (by omega : (n : ℤ) + 1 ≤ (n : ℤ) + (k + 1) + 1)
          (hdicPos.2.2.1 ((n : ℤ) + (k + 1) + 1) (Set.mem_Ici.mpr (by omega)))
          (hdicPos.isKerIsomorphism_cocycle (Set.mem_Ici.mpr (by omega))
            (Set.mem_Ici.mpr (by omega)) (by omega)) _
      have h1 := DFunLike.congr_fun hleft
        (discreteCocycleBack A P_pos ((n : ℤ) + 1) ((n : ℤ) + (k + 1) + 1) (w ((n : ℤ) + (k + 1))))
      have h2 := DFunLike.congr_fun hcomp_back (w ((n : ℤ) + (k + 1)))
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h1 h2
      push_cast; rw [h2, hker, sub_zero] at h1; rw [h1]; congr 2 <;> ring
    rw [h0, hfin_congr, hinf_congr]
    simp only [Nat.cast_add, Nat.cast_one, discreteCocycle_self, ContinuousLinearMap.id_apply]; abel
  have hu₁0_ker : P_neg 0 (u₁ 0) = 0 := by
    have hmem_pos : P_pos 0 (u₁ 0) = 0 := by
      rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker]
      dsimp only [u₁]; simp only [Finset.range_zero, Finset.sum_empty, zero_sub]
      exact (LinearMap.ker (P_pos 0 : E →ₗ[ℝ] E)).neg_mem
        (IsClosed.mem_of_tendsto (Submodule.isClosed_of_finiteDimensional _)
          (hsum1 0).hasSum.tendsto_sum_nat (Eventually.of_forall fun s ↦
            (LinearMap.ker (P_pos 0 : E →ₗ[ℝ] E)).sum_mem fun k _ ↦
              discreteCocycleBack_apply_mem_ker (by omega : (0 : ℤ) ≤ (0 : ℤ) + k + 1)
                (hdicPos.2.2.1 ((0 : ℤ) + k + 1) (Set.mem_Ici.mpr (by omega)))
                (hdicPos.isKerIsomorphism_cocycle (Set.mem_Ici.mpr le_rfl)
                  (Set.mem_Ici.mpr (by omega)) (by omega)) _))
    have h1 := DFunLike.congr_fun hPneg_pos (u₁ 0)
    rw [ContinuousLinearMap.comp_apply, hmem_pos, map_zero] at h1; exact h1
  let x₁ : ℤ → E := fun n ↦ if 0 ≤ n then u₁ n.toNat else discreteCocycleBack A P_neg n 0 (u₁ 0)
  have hx₁_step : ∀ n : ℤ, 0 ≤ n → x₁ (n + 1) = A n (x₁ n) + w n := fun n hn ↦ by
    have hkeq : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    simp only [x₁, hn, show 0 ≤ n + 1 by omega, ↓reduceIte,
      show (n + 1).toNat = n.toNat + 1 by omega, hu₁_step n.toNat, hkeq]
  have hx₁_hom_neg : ∀ n : ℤ, n ≤ -1 → x₁ (n + 1) = A n (x₁ n) := fun n hn ↦ by
    by_cases hn1 : n = -1
    · subst hn1
      simp only [x₁, show (0 : ℤ) ≤ -1 + 1 by omega, show ¬ (0 ≤ (-1 : ℤ)) by omega, ↓reduceIte]
      have hcomp := discreteCocycle_comp_discreteCocycleBack (by omega : (-1 : ℤ) ≤ 0)
        (hdicNeg.2.2.1 0 (Set.mem_Iic.mpr le_rfl))
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr le_rfl) (by omega))
      rw [show (0 : ℤ) = (-1 : ℤ) + 1 by ring, discreteCocycle_succ_self] at hcomp
      have h1 := DFunLike.congr_fun hcomp (u₁ 0)
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
        show (-1 : ℤ) + 1 = 0 by ring, hu₁0_ker, sub_zero] at h1
      exact h1.symm
    · have hn2 : n ≤ -2 := by omega
      simp only [x₁, show ¬ (0 ≤ n + 1) by omega, show ¬ (0 ≤ n) by omega, ↓reduceIte]
      have hcomp_back := discreteCocycleBack_comp (by omega : n ≤ n + 1) (by omega : n + 1 ≤ 0)
        (hdicNeg.2.2.1 (n + 1) (Set.mem_Iic.mpr (by omega)))
        (hdicNeg.2.2.1 0 (Set.mem_Iic.mpr le_rfl))
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) (by omega))
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr le_rfl) (by omega))
      have hleft := discreteCocycle_comp_discreteCocycleBack (by omega : n ≤ n + 1)
        (hdicNeg.2.2.1 (n + 1) (Set.mem_Iic.mpr (by omega)))
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) (by omega))
      rw [discreteCocycle_succ_self] at hleft
      have hker : P_neg (n + 1) (discreteCocycleBack A P_neg (n + 1) 0 (u₁ 0)) = 0 :=
        discreteCocycleBack_apply_mem_ker (by omega : n + 1 ≤ 0)
          (hdicNeg.2.2.1 0 (Set.mem_Iic.mpr le_rfl))
          (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
            (Set.mem_Iic.mpr le_rfl) (by omega)) _
      have h1 := DFunLike.congr_fun hleft (discreteCocycleBack A P_neg (n + 1) 0 (u₁ 0))
      have h2 := DFunLike.congr_fun hcomp_back (u₁ 0)
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h2, hker, sub_zero] at h1; exact h1.symm
  have hx₁_bd : ∀ n : ℤ, ‖x₁ n‖ ≤ (1 + D) * B * δ := fun n ↦ by
    by_cases hn : 0 ≤ n
    · simp only [x₁, hn, ↓reduceIte]
      exact (hu₁_bd n.toNat).trans (mul_le_mul_of_nonneg_right hB_le hδ.le)
    · push Not at hn; simp only [x₁, show ¬ (0 ≤ n) by omega, ↓reduceIte]
      have h0n : (0 : ℝ) ≤ ((0 - n : ℤ) : ℝ) := Int.cast_nonneg (by omega)
      have hexp : Real.exp (-lam * ((0 - n : ℤ) : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ‖discreteCocycleBack A P_neg n 0 (u₁ 0)‖
          ≤ ‖discreteCocycleBack A P_neg n 0‖ * ‖u₁ 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ D * (B * δ) := mul_le_mul
            ((hdicNeg.2.2.2.2.2 n (Set.mem_Iic.mpr (by omega)) 0 (Set.mem_Iic.mpr le_rfl)
              (by omega)).trans ((mul_le_mul_of_nonneg_left hexp hD.le).trans_eq (mul_one D)))
            (hu₁_bd 0) (norm_nonneg _) hD.le
        _ ≤ (1 + D) * B * δ := by nlinarith [show 0 ≤ B * δ by positivity]
  have hterm2 : ∀ n k : ℕ,
      ‖discreteCocycle A (-(n : ℤ)) (-((n + k : ℕ) : ℤ))
        (P_neg (-((n + k : ℕ) : ℤ)) (w (-((n + k + 1 : ℕ) : ℤ))))‖ ≤
        (D * δ) * r ^ k := fun n k ↦ by
    have hexp : Real.exp (-lam * (((-(n : ℤ)) - (-((n + k : ℕ) : ℤ)) : ℤ) : ℝ)) = r ^ k := by
      have h1 : (((-(n : ℤ)) - (-((n + k : ℕ) : ℤ)) : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
      rw [h1, Real.exp_mul, Real.rpow_natCast]
    calc ‖((discreteCocycle A (-(n : ℤ)) (-((n + k : ℕ) : ℤ))).comp
          (P_neg (-((n + k : ℕ) : ℤ)))) (w (-((n + k + 1 : ℕ) : ℤ)))‖
        ≤ ‖(discreteCocycle A (-(n : ℤ)) (-((n + k : ℕ) : ℤ))).comp
            (P_neg (-((n + k : ℕ) : ℤ)))‖ * ‖w (-((n + k + 1 : ℕ) : ℤ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (D * r ^ k) * δ := mul_le_mul
          (hexp ▸ hdicNeg.2.2.2.2.1 (-(n : ℤ)) (Set.mem_Iic.mpr (by omega))
            (-((n + k : ℕ) : ℤ)) (Set.mem_Iic.mpr (by omega)) (by omega))
          (hy _) (norm_nonneg _) (by positivity)
      _ = (D * δ) * r ^ k := by ring
  have hsum2 : ∀ n : ℕ, Summable fun k : ℕ ↦
      discreteCocycle A (-(n : ℤ)) (-((n + k : ℕ) : ℤ))
        (P_neg (-((n + k : ℕ) : ℤ)) (w (-((n + k + 1 : ℕ) : ℤ)))) := fun n ↦
    (hsum_geom _ (D * δ) (by positivity) (hterm2 n)).1
  let u₂ : ℕ → E := fun n ↦
    (∑' k : ℕ, discreteCocycle A (-(n : ℤ)) (-((n + k : ℕ) : ℤ))
      (P_neg (-((n + k : ℕ) : ℤ)) (w (-((n + k + 1 : ℕ) : ℤ))))) -
    ∑ k ∈ Finset.range n,
      discreteCocycleBack A P_neg (-(n : ℤ)) (-(k : ℤ)) (w (-((k + 1 : ℕ) : ℤ)))
  have hu₂_bd : ∀ n : ℕ, ‖u₂ n‖ ≤ B * δ := fun n ↦ by
    have hfin := hfin_geom
      (fun k ↦ discreteCocycleBack A P_neg (-(n : ℤ)) (-(k : ℤ)) (w (-((k + 1 : ℕ) : ℤ))))
      (D * r * δ) n (by positivity) fun k hk ↦ by
        simp only [Finset.mem_range] at hk
        have hz : -(k : ℤ) - (-(n : ℤ)) = 1 + ((n - 1 - k : ℕ) : ℤ) := by omega
        have hexp : Real.exp (-lam * (((-(k : ℤ)) - (-(n : ℤ)) : ℤ) : ℝ)) =
            r * r ^ (n - 1 - k) := by
          rw [show (((-(k : ℤ)) - (-(n : ℤ)) : ℤ) : ℝ) = 1 + ((n - 1 - k : ℕ) : ℝ) by
            exact_mod_cast hz, mul_add, mul_one, Real.exp_add, Real.exp_mul, Real.rpow_natCast]
        calc ‖discreteCocycleBack A P_neg (-(n : ℤ)) (-(k : ℤ)) (w (-((k + 1 : ℕ) : ℤ)))‖
            ≤ ‖discreteCocycleBack A P_neg (-(n : ℤ)) (-(k : ℤ))‖ *
                ‖w (-((k + 1 : ℕ) : ℤ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (D * (r * r ^ (n - 1 - k))) * δ := mul_le_mul
              (hexp ▸ hdicNeg.2.2.2.2.2 (-(n : ℤ)) (Set.mem_Iic.mpr (by omega))
                (-(k : ℤ)) (Set.mem_Iic.mpr (by omega)) (by omega))
              (hy _) (norm_nonneg _) (by positivity)
          _ = (D * r * δ) * r ^ (n - 1 - k) := by ring
    calc ‖u₂ n‖ ≤ _ := norm_sub_le _ _
      _ ≤ D * δ * (1 - r)⁻¹ + D * r * δ * (1 - r)⁻¹ :=
          add_le_add (hsum_geom _ (D * δ) (by positivity) (hterm2 n)).2 hfin
      _ = B * δ := by dsimp only [B]; ring
  have hu₂_step : ∀ n : ℕ,
      u₂ n = A (-((n + 1 : ℕ) : ℤ)) (u₂ (n + 1)) + w (-((n + 1 : ℕ) : ℤ)) := fun n ↦ by
    dsimp only [u₂]
    have hsum2_shift : Summable (fun k : ℕ ↦
        discreteCocycle A (-((n + 1 : ℕ) : ℤ)) (-((n + 1 + k : ℕ) : ℤ))
          (P_neg (-((n + 1 + k : ℕ) : ℤ)) (w (-((n + 1 + k + 1 : ℕ) : ℤ))))) := by
      simpa only [add_assoc, add_comm 1] using (hsum2 (n + 1))
    have htsum_split : (∑' k : ℕ, discreteCocycle A (-(n : ℤ)) (-((n + k : ℕ) : ℤ))
        (P_neg (-((n + k : ℕ) : ℤ)) (w (-((n + k + 1 : ℕ) : ℤ))))) =
        discreteCocycle A (-(n : ℤ)) (-((n + 0 : ℕ) : ℤ))
          (P_neg (-((n + 0 : ℕ) : ℤ)) (w (-((n + 0 + 1 : ℕ) : ℤ)))) +
        ∑' k : ℕ, discreteCocycle A (-(n : ℤ)) (-((n + (k + 1) : ℕ) : ℤ))
          (P_neg (-((n + (k + 1) : ℕ) : ℤ)) (w (-((n + (k + 1) + 1 : ℕ) : ℤ)))) :=
      (hsum2 n).tsum_eq_zero_add
    rw [htsum_split, Finset.sum_range_succ, map_sub (A (-((n + 1 : ℕ) : ℤ))),
      map_add (A (-((n + 1 : ℕ) : ℤ))), map_sum (A (-((n + 1 : ℕ) : ℤ))),
      (A (-((n + 1 : ℕ) : ℤ))).map_tsum hsum2_shift]
    have h0 : discreteCocycle A (-(n : ℤ)) (-((n + 0 : ℕ) : ℤ))
        (P_neg (-((n + 0 : ℕ) : ℤ)) (w (-((n + 0 + 1 : ℕ) : ℤ)))) =
        P_neg (-(n : ℤ)) (w (-((n + 1 : ℕ) : ℤ))) := by simp
    have hlast : A (-((n + 1 : ℕ) : ℤ))
        (discreteCocycleBack A P_neg (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (w (-((n + 1 : ℕ) : ℤ)))) =
        w (-((n + 1 : ℕ) : ℤ)) - P_neg (-(n : ℤ)) (w (-((n + 1 : ℕ) : ℤ))) := by
      have hcomp := discreteCocycle_comp_discreteCocycleBack
        (by omega : -((n + 1 : ℕ) : ℤ) ≤ -(n : ℤ))
        (hdicNeg.2.2.1 (-(n : ℤ)) (Set.mem_Iic.mpr (by omega)))
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) (by omega))
      rw [show -(n : ℤ) = (-((n + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
        discreteCocycle_succ_self] at hcomp
      simpa using DFunLike.congr_fun hcomp (w (-((n + 1 : ℕ) : ℤ)))
    have hinf_congr : (∑' k : ℕ, discreteCocycle A (-(n : ℤ)) (-((n + (k + 1) : ℕ) : ℤ))
        (P_neg (-((n + (k + 1) : ℕ) : ℤ)) (w (-((n + (k + 1) + 1 : ℕ) : ℤ))))) =
        ∑' k : ℕ, A (-((n + 1 : ℕ) : ℤ))
          (discreteCocycle A (-((n + 1 : ℕ) : ℤ)) (-((n + 1 + k : ℕ) : ℤ))
            (P_neg (-((n + 1 + k : ℕ) : ℤ)) (w (-((n + 1 + k + 1 : ℕ) : ℤ))))) := by
      refine tsum_congr fun k ↦ ?_
      have h1 := discreteCocycle_succ_left A
        (by omega : -((n + 1 + k : ℕ) : ℤ) ≤ -((n + 1 : ℕ) : ℤ))
      rw [show (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by push_cast; ring,
        show n + 1 + k = n + (k + 1) by ring] at h1
      rw [h1, ContinuousLinearMap.comp_apply, show n + (k + 1) = n + 1 + k by ring]
    have hfin_congr : (∑ k ∈ Finset.range n, A (-((n + 1 : ℕ) : ℤ))
        (discreteCocycleBack A P_neg (-((n + 1 : ℕ) : ℤ)) (-(k : ℤ)) (w (-((k + 1 : ℕ) : ℤ))))) =
        ∑ k ∈ Finset.range n,
          discreteCocycleBack A P_neg (-(n : ℤ)) (-(k : ℤ)) (w (-((k + 1 : ℕ) : ℤ))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      have hn1_le : -((n + 1 : ℕ) : ℤ) ≤ -(n : ℤ) := by omega
      have hcomp_back := discreteCocycleBack_comp hn1_le (by omega : -(n : ℤ) ≤ -(k : ℤ))
        (hdicNeg.2.2.1 (-(n : ℤ)) (Set.mem_Iic.mpr (by omega)))
        (hdicNeg.2.2.1 (-(k : ℤ)) (Set.mem_Iic.mpr (by omega)))
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) hn1_le)
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) (by omega))
      have hleft := discreteCocycle_comp_discreteCocycleBack hn1_le
        (hdicNeg.2.2.1 (-(n : ℤ)) (Set.mem_Iic.mpr (by omega)))
        (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) hn1_le)
      have hsucc : discreteCocycle A (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ)) = A (-((n + 1 : ℕ) : ℤ)) := by
        rw [show -(n : ℤ) = (-((n + 1 : ℕ) : ℤ)) + 1 by push_cast; ring, discreteCocycle_succ_self]
      rw [hsucc] at hleft
      have hker : P_neg (-(n : ℤ))
          (discreteCocycleBack A P_neg (-(n : ℤ)) (-(k : ℤ)) (w (-((k + 1 : ℕ) : ℤ)))) = 0 :=
        discreteCocycleBack_apply_mem_ker (by omega : -(n : ℤ) ≤ -(k : ℤ))
          (hdicNeg.2.2.1 (-(k : ℤ)) (Set.mem_Iic.mpr (by omega)))
          (hdicNeg.isKerIsomorphism_cocycle (Set.mem_Iic.mpr (by omega))
            (Set.mem_Iic.mpr (by omega)) (by omega)) _
      have h1 := DFunLike.congr_fun hleft
        (discreteCocycleBack A P_neg (-(n : ℤ)) (-(k : ℤ)) (w (-((k + 1 : ℕ) : ℤ))))
      have h2 := DFunLike.congr_fun hcomp_back (w (-((k + 1 : ℕ) : ℤ)))
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h2, hker, sub_zero] at h1; exact h1
    rw [h0, hlast, hinf_congr, hfin_congr]; abel
  have hu₂0_range : P_pos 0 (u₂ 0) = u₂ 0 := by
    have hmem_neg : u₂ 0 ∈ LinearMap.range (P_neg 0 : E →ₗ[ℝ] E) := by
      dsimp only [u₂]; simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      exact IsClosed.mem_of_tendsto (Submodule.isClosed_of_finiteDimensional _)
        (hsum2 0).hasSum.tendsto_sum_nat (Eventually.of_forall fun s ↦
          (LinearMap.range (P_neg 0 : E →ₗ[ℝ] E)).sum_mem fun k _ ↦ by
            have hcomm := DFunLike.congr_fun (hdicNeg.commute_cocycle
              (Set.mem_Iic.mpr (by omega : -((0 + k : ℕ) : ℤ) ≤ 0))
              (Set.mem_Iic.mpr le_rfl) (by omega)) (w (-((0 + k + 1 : ℕ) : ℤ)))
            simp only [ContinuousLinearMap.comp_apply] at hcomm
            rw [show -((0 : ℕ) : ℤ) = 0 by simp, ← hcomm]; exact LinearMap.mem_range_self _ _)
    rcases hmem_neg with ⟨v₀, hv₀⟩
    have hPneg_u₂ : P_neg 0 (u₂ 0) = u₂ 0 := by
      rw [← hv₀]; exact DFunLike.congr_fun (hdicNeg.2.2.1 0 (Set.mem_Iic.mpr le_rfl)) v₀
    have h1 := DFunLike.congr_fun hPpos_neg (u₂ 0)
    have h2 := DFunLike.congr_fun hPneg_pos (u₂ 0)
    simp only [ContinuousLinearMap.comp_apply, hPneg_u₂] at h1 h2
    rw [h1] at h2; exact h2.symm
  let x₂ : ℤ → E := fun n ↦ if n ≤ 0 then u₂ (-n).toNat else discreteCocycle A n 0 (u₂ 0)
  have hx₂_step : ∀ n : ℤ, n ≤ -1 → x₂ (n + 1) = A n (x₂ n) + w n := fun n hn ↦ by
    dsimp only [x₂]; let r : ℕ := (-n - 1).toNat
    have hkeq : n = -((r + 1 : ℕ) : ℤ) := by omega
    simp only [show n + 1 ≤ 0 by omega, show n ≤ 0 by omega, ↓reduceIte,
      show (-(n + 1)).toNat = r by omega, show (-n).toNat = r + 1 by omega]
    rw [hu₂_step r, ← hkeq]
  have hx₂_hom_pos : ∀ n : ℤ, 0 ≤ n → x₂ (n + 1) = A n (x₂ n) := fun n hn ↦ by
    dsimp only [x₂]
    rcases eq_or_lt_of_le hn with rfl | hnpos
    · simp only [le_refl, ↓reduceIte, neg_zero, Int.toNat_zero, zero_add]
      exact DFunLike.congr_fun (discreteCocycle_succ_self A 0) (u₂ 0)
    · simp only [show ¬ (n + 1 ≤ 0) by omega, show ¬ (n ≤ 0) by omega, ↓reduceIte]
      rw [discreteCocycle_succ_left A hn, ContinuousLinearMap.comp_apply]
  have hx₂_bd : ∀ n : ℤ, ‖x₂ n‖ ≤ (1 + D) * B * δ := fun n ↦ by
    by_cases hn : n ≤ 0
    · simp only [x₂, hn, ↓reduceIte]
      exact (hu₂_bd (-n).toNat).trans (mul_le_mul_of_nonneg_right hB_le hδ.le)
    · push Not at hn; simp only [x₂, show ¬ (n ≤ 0) by omega, ↓reduceIte]
      have hn0 : (0 : ℝ) ≤ ((n - 0 : ℤ) : ℝ) := Int.cast_nonneg (by omega)
      have hexp : Real.exp (-lam * ((n - 0 : ℤ) : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [← hu₂0_range, ← ContinuousLinearMap.comp_apply]
      calc ‖((discreteCocycle A n 0).comp (P_pos 0)) (u₂ 0)‖
          ≤ ‖(discreteCocycle A n 0).comp (P_pos 0)‖ * ‖u₂ 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ D * (B * δ) := mul_le_mul
            ((hdicPos.2.2.2.2.1 n (Set.mem_Ici.mpr (by omega)) 0 (Set.mem_Ici.mpr le_rfl)
              (by omega)).trans ((mul_le_mul_of_nonneg_left hexp hD.le).trans_eq (mul_one D)))
            (hu₂_bd 0) (norm_nonneg _) hD.le
        _ ≤ (1 + D) * B * δ := by nlinarith [show 0 ≤ B * δ by positivity]
  refine ⟨fun n ↦ y n - (x₁ n + x₂ n), fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp only
    by_cases hn : 0 ≤ n
    · have h1 := hx₁_step n hn; have h2 := hx₂_hom_pos n hn; dsimp only [w] at h1
      rw [h1, h2, map_sub, map_add]; abel
    · have hn1 : n ≤ -1 := by omega
      have h1 := hx₁_hom_neg n hn1; have h2 := hx₂_step n hn1; dsimp only [w] at h2
      rw [h1, h2, map_sub, map_add]; abel
  · simp only [sub_sub_cancel_left, norm_neg]
    calc ‖x₁ n + x₂ n‖ ≤ ‖x₁ n‖ + ‖x₂ n‖ := norm_add_le _ _
      _ ≤ (1 + D) * B * δ + (1 + D) * B * δ := add_le_add (hx₁_bd n) (hx₂_bd n)
      _ = L * δ := by dsimp only [L]; ring

end TrichotomyToHyersUlam

/-! ### 2. Main discrete characterization theorems (`\label{T}` and `\label{99}`) -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma exists_le_isCompl_of_sup_eq_top {U V : Submodule ℝ E} (hsup : U ⊔ V = ⊤) :
    ∃ Z : Submodule ℝ E, Z ≤ V ∧ IsCompl U Z := by
  let W : Submodule ℝ V := (U ⊓ V).comap V.subtype
  obtain ⟨Z₀, hZ₀⟩ := Submodule.exists_isCompl W
  refine ⟨Z₀.map V.subtype, fun x hx ↦ by
      rcases Submodule.mem_map.mp hx with ⟨v, _, rfl⟩; exact v.2, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]; rintro x ⟨hxU, hxZ⟩
    rcases Submodule.mem_map.mp hxZ with ⟨v, hvZ₀, rfl⟩
    have hvW : v ∈ W ⊓ Z₀ := ⟨⟨hxU, v.2⟩, hvZ₀⟩
    rw [hZ₀.disjoint.eq_bot, Submodule.mem_bot] at hvW; simp [hvW]
  · rw [eq_top_iff]; intro x _
    rcases Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : x ∈ U ⊔ V) with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_sup.mp (hZ₀.sup_eq_top ▸ Submodule.mem_top : (⟨v, hv⟩ : V) ∈ W ⊔ Z₀) with
      ⟨w, hw, z, hz, hwz⟩
    have hv_eq : v = (w : E) + (z : E) := (congrArg Subtype.val hwz).symm
    rw [hv_eq, ← add_assoc]
    exact Submodule.add_mem_sup (U.add_mem hu hw.1) (Submodule.mem_map.mpr ⟨z, hz, rfl⟩)

/-- **Theorem 1 (`\label{T}`, discrete case)**: In a finite-dimensional real normed space,
assuming the only bounded backward solution on `ℤ⁻` starting at `x_0 = 0` is `0`
(`HasUniqueBackwardBoundedZero A`), the discrete linear system `x_{n+1} = A_n x_n` is
Hyers–Ulam stable if and only if it admits a discrete exponential trichotomy. -/
theorem isDiscreteHyersUlamStable_iff_admitsDiscreteExpTrichotomy {A : ℤ → E →L[ℝ] E}
    (huniq0 : HasUniqueBackwardBoundedZero A) :
    IsDiscreteHyersUlamStable A ↔ AdmitsDiscreteExpTrichotomy A := by
  refine ⟨fun hHU ↦ ?_, isDiscreteHyersUlamStable_of_admitsDiscreteExpTrichotomy⟩
  have hsup := discreteStableSubspace_sup_discreteUnstableSubspace_eq_top hHU
  obtain ⟨Z, hZU, hcompl₁⟩ := exists_le_isCompl_of_sup_eq_top hsup
  obtain ⟨Z', hZ'S, hcompl₂⟩ := exists_le_isCompl_of_sup_eq_top
    ((sup_comm (discreteStableSubspace A) (discreteUnstableSubspace A)).symm.trans hsup)
  obtain ⟨P_pos, hdic₁, hrange₁, hker₁⟩ := hasDiscreteExpDichotomyOn_Ici_of_isCompl hHU hcompl₁
  obtain ⟨P_neg, hdic₂, hrange₂, hker₂⟩ :=
    hasDiscreteExpDichotomyOn_Iic_of_isCompl hHU huniq0 hcompl₂.symm
  have hPneg_pos : P_neg 0 = P_neg 0 ∘SL P_pos 0 := by
    ext x
    have hsub : x - P_pos 0 x ∈ LinearMap.ker (P_neg 0 : E →ₗ[ℝ] E) := by
      rw [hker₂]
      exact hZU ((SetLike.ext_iff.mp hker₁ (x - P_pos 0 x)).mp (by
        rw [LinearMap.mem_ker]; change P_pos 0 (x - P_pos 0 x) = 0
        rcases hdic₁ with ⟨_, _, _, _, hidem, _⟩
        have hid : P_pos 0 (P_pos 0 x) = P_pos 0 x :=
          DFunLike.congr_fun (hidem 0 (Set.mem_Ici.mpr le_rfl)) x
        rw [map_sub, hid, sub_self]))
    rw [LinearMap.mem_ker] at hsub; change P_neg 0 (x - P_pos 0 x) = 0 at hsub
    rw [map_sub, sub_eq_zero] at hsub; exact hsub
  refine ⟨P_pos, P_neg, hdic₁, hdic₂, hPneg_pos, ?_⟩
  ext x
  rcases (hrange₁ ▸ hZ'S ((SetLike.ext_iff.mp hrange₂ (P_neg 0 x)).mp
    (LinearMap.mem_range_self _ x)) : P_neg 0 x ∈ LinearMap.range (P_pos 0 : E →ₗ[ℝ] E)) with
    ⟨y, hy⟩
  rcases hdic₁ with ⟨_, _, _, _, hidem, _⟩
  have hid : P_pos 0 (P_pos 0 y) = P_pos 0 y :=
    DFunLike.congr_fun (hidem 0 (Set.mem_Ici.mpr le_rfl)) y
  change P_pos 0 y = P_neg 0 x at hy
  rw [← DFunLike.congr_fun hPneg_pos x, ← hy, ContinuousLinearMap.comp_apply, ← hy, hid]

/-- **Theorem 2 (`\label{99}`, discrete case)**: In a finite-dimensional real normed space, the
discrete linear system `x_{n+1} = A_n x_n` is Hyers–Ulam stable with uniqueness if and only if
it admits a discrete exponential dichotomy on `ℤ` (`Set.univ`). -/
theorem isDiscreteHyersUlamStableUnique_iff_admitsDiscreteExpDichotomyOn_univ
    {A : ℤ → E →L[ℝ] E} :
    IsDiscreteHyersUlamStableUnique A ↔ AdmitsDiscreteExpDichotomyOn Set.univ A := by
  constructor
  · intro hHUU
    obtain ⟨P_pos, P_neg, hdic₁, hdic₂, hPneg_pos, hPpos_neg⟩ :=
      (isDiscreteHyersUlamStable_iff_admitsDiscreteExpTrichotomy
        (hasUniqueBackwardBoundedZero_of_isDiscreteHyersUlamStableUnique hHUU)).mp
        hHUU.isDiscreteHyersUlamStable
    have hP0_eq : P_pos 0 = P_neg 0 := by
      have hrange_le : LinearMap.range (P_pos 0 : E →ₗ[ℝ] E) ≤
          LinearMap.range (P_neg 0 : E →ₗ[ℝ] E) := by
        rintro _ ⟨w, rfl⟩
        let v : E := P_pos 0 w; let v₁ : E := P_neg 0 v; let v₂ : E := v - v₁
        have hv₁_pos : P_pos 0 v₁ = v₁ := by
          have h1 := DFunLike.congr_fun hPpos_neg v
          have h2 := DFunLike.congr_fun hPneg_pos v
          simp only [ContinuousLinearMap.comp_apply] at h1 h2
          rw [← h2] at h1; exact h1.symm
        have hv_pos : P_pos 0 v = v := by
          rcases hdic₁ with ⟨_, _, _, _, hidem, _⟩
          exact DFunLike.congr_fun (hidem 0 (Set.mem_Ici.mpr le_rfl)) w
        have hv₂_pos : v₂ ∈ (LinearMap.range (P_pos 0 : E →ₗ[ℝ] E) : Set E) :=
          ⟨v₂, by change P_pos 0 (v - v₁) = v - v₁; rw [map_sub, hv_pos, hv₁_pos]⟩
        have hv₂_neg : v₂ ∈ (LinearMap.ker (P_neg 0 : E →ₗ[ℝ] E) : Set E) := by
          rw [SetLike.mem_coe, LinearMap.mem_ker]; change P_neg 0 (v - P_neg 0 v) = 0
          rcases hdic₂ with ⟨_, _, _, _, hidem, _⟩
          have hid : P_neg 0 (P_neg 0 v) = P_neg 0 v :=
            DFunLike.congr_fun (hidem 0 (Set.mem_Iic.mpr le_rfl)) v
          rw [map_sub, hid, sub_self]
        rw [hdic₁.range_proj_eq_boundedForward le_rfl] at hv₂_pos
        rw [hdic₂.ker_proj_eq_boundedBackward le_rfl] at hv₂_neg
        rcases hv₂_pos with ⟨C₁, hC₁⟩; rcases hv₂_neg with ⟨x_bwd, hx0, hxstep, C₂, hC₂⟩
        let xFull : ℤ → E := fun n ↦ if 0 ≤ n then discreteCocycle A n 0 v₂ else x_bwd n
        have hxFull_sol : IsDiscreteLinearSol A xFull := fun n ↦ by
          dsimp only [xFull]
          by_cases hn : 0 ≤ n
          · simp only [hn, show 0 ≤ n + 1 by omega, ↓reduceIte,
              discreteCocycle_succ_left A hn, ContinuousLinearMap.comp_apply]
          · by_cases hn1 : n = -1
            · subst hn1
              simp only [show (0 : ℤ) ≤ -1 + 1 by omega, show ¬ (0 ≤ (-1 : ℤ)) by omega,
                ↓reduceIte, ← hx0]
              simpa using hxstep 0 le_rfl
            · simp only [show ¬ (0 ≤ n + 1) by omega, show ¬ (0 ≤ n) by omega, ↓reduceIte]
              simpa [add_sub_cancel_right] using hxstep (n + 1) (by omega)
        have hxFull_bd : ∃ M : ℝ, ∀ n : ℤ, ‖xFull n‖ ≤ M := ⟨max C₁ C₂, fun n ↦ by
          by_cases hn : 0 ≤ n
          · simp only [xFull, hn, ↓reduceIte]; exact (hC₁ n hn).trans (le_max_left _ _)
          · simp only [xFull, hn, ↓reduceIte]; exact (hC₂ n (by omega)).trans (le_max_right _ _)⟩
        have hv₂_zero : v₂ = 0 := by
          have h0 := congrFun (eq_zero_of_isDiscreteHyersUlamStableUnique_of_bounded
            hHUU hxFull_sol hxFull_bd) 0
          simpa [xFull] using h0
        exact ⟨v, (sub_eq_zero.mp hv₂_zero).symm⟩
      ext x
      rcases hrange_le (LinearMap.mem_range_self (P_pos 0 : E →ₗ[ℝ] E) x) with ⟨y, hy⟩
      rcases hdic₂ with ⟨_, _, _, _, hidem, _⟩
      have hid : P_neg 0 (P_neg 0 y) = P_neg 0 y :=
        DFunLike.congr_fun (hidem 0 (Set.mem_Iic.mpr le_rfl)) y
      change P_neg 0 y = P_pos 0 x at hy
      have h1 := DFunLike.congr_fun hPneg_pos x
      conv_rhs at h1 => rw [ContinuousLinearMap.comp_apply, ← hy, hid]
      exact hy.symm.trans h1.symm
    exact ⟨_, HasDiscreteExpTrichotomy.hasDiscreteExpDichotomyOn_univ
      ⟨hdic₁, hdic₂, hPneg_pos, hPpos_neg⟩ hP0_eq⟩
  · rintro ⟨P, D, lam, hD, hlam, hidem, hstep, hfwd, hbwd⟩
    have hdic : HasDiscreteExpDichotomyOnWith Set.univ A P D lam :=
      ⟨hD, hlam, hidem, hstep, hfwd, hbwd⟩
    obtain ⟨L, hL, hstab⟩ := isDiscreteHyersUlamStable_of_admitsDiscreteExpTrichotomy
      (AdmitsDiscreteExpDichotomyOn.admitsDiscreteExpTrichotomy ⟨P, D, lam, hdic⟩)
    refine ⟨L, hL, fun δ hδ y hy ↦ ?_⟩
    obtain ⟨x, hx_sol, hx_bd⟩ := hstab δ hδ y hy
    refine ⟨x, ⟨hx_sol, hx_bd⟩, fun x' ⟨hx'_sol, hx'_bd⟩ ↦ ?_⟩
    let w : ℤ → E := fun n ↦ x' n - x n
    have hw_sol : IsDiscreteLinearSol A w := fun n ↦ by
      dsimp only [w]; rw [hx'_sol n, hx_sol n, map_sub]
    have hw_bd : ∀ n : ℤ, ‖w n‖ ≤ 2 * L * δ := fun n ↦ by
      calc ‖x' n - x n‖ = ‖(x' n - y n) - (x n - y n)‖ := by congr 1; abel
        _ ≤ ‖x' n - y n‖ + ‖x n - y n‖ := norm_sub_le _ _
        _ ≤ L * δ + L * δ := add_le_add (hx'_bd n) (hx_bd n)
        _ = 2 * L * δ := by ring
    ext n
    have hPn_zero : P n (w n) = 0 := by
      have hbound : ∀ d : ℕ, ‖P n (w n)‖ ≤ D * (2 * L * δ) * Real.exp (-lam * (d : ℝ)) := fun d ↦ by
        let m : ℤ := n - d; have hm : m ≤ n := by omega
        have hPnw : P n (w n) = ((discreteCocycle A n m).comp (P m)) (w m) := by
          rw [hw_sol.eq_discreteCocycle_apply hm, ← ContinuousLinearMap.comp_apply,
            hdic.commute_cocycle (Set.mem_univ m) (Set.mem_univ n) hm,
            ContinuousLinearMap.comp_apply]
        have hsub_d : ((n - m : ℤ) : ℝ) = (d : ℝ) := by simp [m]
        rw [hPnw]
        calc ‖((discreteCocycle A n m).comp (P m)) (w m)‖
            ≤ ‖(discreteCocycle A n m).comp (P m)‖ * ‖w m‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (D * Real.exp (-lam * ((n - m : ℤ) : ℝ))) * (2 * L * δ) :=
              mul_le_mul (hfwd n (Set.mem_univ n) m (Set.mem_univ m) hm) (hw_bd m)
                (norm_nonneg _) (by positivity)
          _ = D * (2 * L * δ) * Real.exp (-lam * (d : ℝ)) := by rw [hsub_d]; ring
      have htend : Tendsto (fun d : ℕ ↦ D * (2 * L * δ) * Real.exp (-lam * (d : ℝ)))
          atTop (𝓝 0) := by
        have h1 := (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr hlam) tendsto_natCast_atTop_atTop)).const_mul (D * (2 * L * δ))
        rwa [mul_zero] at h1
      exact norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound))
    have hQn_zero : (ContinuousLinearMap.id ℝ E - P n) (w n) = 0 := by
      have hbound : ∀ d : ℕ,
          ‖(ContinuousLinearMap.id ℝ E - P n) (w n)‖ ≤
            D * (2 * L * δ) * Real.exp (-lam * (d : ℝ)) := fun d ↦ by
        let m : ℤ := n + d; have hm : n ≤ m := by omega
        have hiso := hdic.isKerIsomorphism_cocycle (Set.mem_univ n) (Set.mem_univ m) hm
        have hcomm := hdic.commute_cocycle (Set.mem_univ n) (Set.mem_univ m) hm
        have hker : (ContinuousLinearMap.id ℝ E - P n) (w n) ∈
            LinearMap.ker (P n : E →ₗ[ℝ] E) := by
          rw [LinearMap.mem_ker]; change P n (w n - P n (w n)) = 0
          have hid : P n (P n (w n)) = P n (w n) :=
            DFunLike.congr_fun (hidem n (Set.mem_univ n)) (w n)
          rw [map_sub, hid, sub_self]
        have hback1 := discreteCocycleBack_apply_discreteCocycle_of_mem_ker hm
          (hidem m (Set.mem_univ m)) hiso hcomm hker
        have hwm_eq : w m = discreteCocycle A m n (w n) := hw_sol.eq_discreteCocycle_apply hm
        have hPmw : discreteCocycleBack A P n m (P m (w m)) = 0 :=
          DFunLike.congr_fun (discreteCocycleBack_comp_proj hm (hidem m (Set.mem_univ m)) hiso) _
        have hback2 : discreteCocycleBack A P n m (w m) =
            (ContinuousLinearMap.id ℝ E - P n) (w n) := by
          calc discreteCocycleBack A P n m (w m)
              = discreteCocycleBack A P n m (w m) - discreteCocycleBack A P n m (P m (w m)) := by
                rw [hPmw, sub_zero]
            _ = discreteCocycleBack A P n m (w m - P m (w m)) := (map_sub _ _ _).symm
            _ = discreteCocycleBack A P n m
                  (discreteCocycle A m n ((ContinuousLinearMap.id ℝ E - P n) (w n))) := by
                congr 1
                have hcomm_w := DFunLike.congr_fun hcomm (w n)
                simp only [ContinuousLinearMap.comp_apply] at hcomm_w
                rw [hwm_eq, hcomm_w, ← map_sub, sub_apply, ContinuousLinearMap.id_apply]
            _ = (ContinuousLinearMap.id ℝ E - P n) (w n) := hback1
        have hsub_d : ((m - n : ℤ) : ℝ) = (d : ℝ) := by simp [m]
        rw [← hback2]
        calc ‖discreteCocycleBack A P n m (w m)‖
            ≤ ‖discreteCocycleBack A P n m‖ * ‖w m‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (D * Real.exp (-lam * ((m - n : ℤ) : ℝ))) * (2 * L * δ) :=
              mul_le_mul (hbwd n (Set.mem_univ n) m (Set.mem_univ m) hm) (hw_bd m)
                (norm_nonneg _) (by positivity)
          _ = D * (2 * L * δ) * Real.exp (-lam * (d : ℝ)) := by rw [hsub_d]; ring
      have htend : Tendsto (fun d : ℕ ↦ D * (2 * L * δ) * Real.exp (-lam * (d : ℝ)))
          atTop (𝓝 0) := by
        have h1 := (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr hlam) tendsto_natCast_atTop_atTop)).const_mul (D * (2 * L * δ))
        rwa [mul_zero] at h1
      exact norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound))
    simp only [sub_apply, ContinuousLinearMap.id_apply] at hQn_zero
    rw [hPn_zero, sub_zero] at hQn_zero
    exact sub_eq_zero.mp hQn_zero

end MainTheorems

end Papers.arxiv_2401_04516

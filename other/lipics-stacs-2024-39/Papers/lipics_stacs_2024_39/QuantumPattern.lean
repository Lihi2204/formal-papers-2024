module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.ENat.Basic
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.PatternMatrix
public import Papers.lipics_stacs_2024_39.QuantumProto

import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.PMF
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Contraction Pattern-Matrix Lower Bound (Lemma 19)

This module proves **Lemma 19** (`lemma19_QStar_esetInc_special`):
for `2 * l₀ + 1 ≤ k`,
`√(k * (l₀ + 1 / 2)) / 40000` bounds `PublicCoinQuantum.QStar` on
`esetInc (4 * k) (2 * k) k (l₀ + 1 / 2) (1 / 2)` from below.

Using `acceptProb_eq_real_bilinear` from `QuantumProto`, each `c`-qubit protocol decomposes as a
sum of `2 * 4^c` real rank-bounded bilinear forms independent of the private workspace dimensions,
to which `bilinear_pattern_bound` and `exists_paturi_dual_witness` apply directly.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Probability Cslib.Quantum Finset Real

private theorem one_le_QStar_esetInc_special {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) :
    1 ≤ PublicCoinQuantum.QStar (esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2)) := by
  obtain ⟨x₁, x₂, _, y₂, _, h12, _, h22⟩ := exists_esetInc_special_submatrix hl
  rw [PublicCoinQuantum.QStar_eq_entangledComplexity, PublicCoinQuantum.le_entangledComplexity_iff]
  intro μ hμ
  by_contra hlt
  have hcost0 : μ.cost ≤ 0 := by
    cases hc : μ.cost with
    | top => simp [hc] at hlt
    | coe c =>
      rw [hc] at hlt
      have hlt' : (c : ℕ∞) < ((1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
      have : c = 0 := Nat.lt_one_iff.mp (WithTop.coe_lt_coe.mp hlt')
      simp [this]
  have hzero : ∀ P ∈ μ.support, P.steps = [] := by
    intro P hP
    have hle : (P.cost : ℕ∞) ≤ μ.cost := PMF.le_maxCost hP
    have hp0 : P.cost ≤ 0 := WithTop.coe_le_coe.mp (hle.trans hcost0)
    have hlen : P.steps.length = 0 := by
      have : P.steps.length ≤ 0 := hp0
      omega
    exact List.eq_nil_of_length_eq_zero hlen
  have hacc_eq : μ.acceptProb x₁ y₂ = μ.acceptProb x₂ y₂ := by
    change ∑' P, (μ P).toReal * P.acceptProb x₁ y₂ = ∑' P, (μ P).toReal * P.acceptProb x₂ y₂
    refine tsum_congr fun P ↦ ?_
    by_cases hP : P ∈ μ.support
    · rw [acceptProb_zero_cost_eq P (hzero P hP) x₁ x₂ y₂]
    · have hμ0 : μ P = 0 := (PMF.apply_eq_zero_iff μ P).mpr hP
      simp [hμ0]
  have herr1 : μ.acceptProb x₁ y₂ ≤ 1 / 3 := by
    have := hμ x₁ y₂; simp only [PublicCoinQuantum.errorProb_def, h12] at this; exact this
  have herr2 : 1 - μ.acceptProb x₂ y₂ ≤ 1 / 3 := by
    have := hμ x₂ y₂; simp only [PublicCoinQuantum.errorProb_def, h22] at this; exact this
  linarith

private theorem quantumProtocol_pat_bound {k d₀ : ℕ} (hd : d₀ ≤ k) {ψ : BitString k → ℝ}
    (hψ_l1 : ∑ z : BitString k, |ψ z| = 1)
    (hψ_orth : ∀ g ∈ lowDegree ℝ (Fin k) d₀, ∑ z : BitString k, ψ z * g z = 0)
    (P : QuantumProtocol (BitString (4 * k)) (BitString (4 * k))) :
    |∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
        ψ (patProj k X V + w) * (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))| ≤
      4 * (4 : ℝ) ^ P.steps.length * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀)) := by
  classical
  have hconst_zero : ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
      ψ (patProj k X V + w) * (1 : ℝ) = 0 := by
    have hswap : ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
          ψ (patProj k X V + w) * (1 : ℝ) =
        ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ Y : BitString k, ∑ z : BitString k, ψ z := by
      rw [Finset.sum_comm (s := univ) (t := univ)]
      trans ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ X : (Fin k × Bool) →
        Bool, ψ (patProj k X V + w)
      · refine Finset.sum_congr rfl fun V _ ↦ ?_
        rw [Finset.sum_comm (s := univ) (t := univ)]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun X _ ↦ mul_one _
      · refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← sum_patCombine_eq V w]
        refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        have hproj : patProj k (patCombine k V (z + w) Y) V + w = z := by
          rw [patProj_patCombine]
          ext i; simp only [Pi.add_apply, Bool.add_eq_xor]
          cases z i <;> cases w i <;> rfl
        rw [hproj]
    have hψ_const : ∑ z : BitString k, ψ z = 0 := by
      have h1 : (fun _ : BitString k ↦ (1 : ℝ)) = (1 : (Fin k → Bool) → ℝ) := rfl
      simpa [h1] using hψ_orth _ (one_mem_lowDegree d₀)
    rw [hswap]
    simp [hψ_const]
  have hlin : ∑ X, ∑ V, ∑ w,
        ψ (patProj k X V + w) * (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w)) =
      (-2 : ℝ) * ∑ X, ∑ V, ∑ w,
        ψ (patProj k X V + w) * P.acceptProb (patAlpha k X) (patBeta k V w) := by
    have h1 : ∀ X V w, ψ (patProj k X V +
      w) * (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w)) =
        ψ (patProj k X V + w) * 1 +
          (-2 : ℝ) * (ψ (patProj k X V + w) * P.acceptProb (patAlpha k X) (patBeta k V w)) :=
      fun X V w ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, hconst_zero, zero_add, ← Finset.mul_sum]
  rw [hlin, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  let QType := BitString P.steps.length × BitString P.steps.length × Bool
  let uR : QType → Fin P.dA × Fin P.dB → ((Fin k × Bool) → Bool) → ℝ := fun q idx X ↦
    if q.2.2 then -(qVecU P (patAlpha k X) q.1 q.2.1 idx).im
    else (qVecU P (patAlpha k X) q.1 q.2.1 idx).re
  let vR : QType → Fin P.dA × Fin P.dB → (Fin k → Bool) → BitString k → ℝ := fun q idx V w ↦
    if q.2.2 then (qVecV P (patBeta k V w) q.1 q.2.1 idx).im
    else (qVecV P (patBeta k V w) q.1 q.2.1 idx).re
  have hq_bound : ∀ q : QType,
      |∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
          ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w| ≤
        (2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀) := by
    intro q
    have hswap : ∑ X, ∑ V, ∑ w,
          ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w =
        ∑ idx : Fin P.dA × Fin P.dB, ∑ X, ∑ V, ∑ w,
          ψ (patProj k X V + w) * uR q idx X * vR q idx V w := by
      simp_rw [Finset.mul_sum]
      have hvw : ∀ X V, ∑ w, ∑ idx : Fin P.dA × Fin P.dB,
            ψ (patProj k X V + w) * (uR q idx X * vR q idx V w) =
          ∑ idx : Fin P.dA × Fin P.dB, ∑ w,
            ψ (patProj k X V + w) * uR q idx X * vR q idx V w := fun X V ↦ by
        rw [Finset.sum_comm (s := univ) (t := univ)]
        refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
      simp_rw [hvw]
      have hv_idx : ∀ X, ∑ V, ∑ idx : Fin P.dA × Fin P.dB, ∑ w,
            ψ (patProj k X V + w) * uR q idx X * vR q idx V w =
          ∑ idx : Fin P.dA × Fin P.dB, ∑ V, ∑ w,
            ψ (patProj k X V + w) * uR q idx X * vR q idx V w :=
        fun X ↦ Finset.sum_comm (s := univ) (t := univ)
      simp_rw [hv_idx]
      exact Finset.sum_comm (s := univ) (t := univ)
    rw [hswap]
    have hu_total : ∑ idx : Fin P.dA × Fin P.dB, ∑ X : (Fin k × Bool) → Bool, uR q idx X ^ 2 ≤
        (2 : ℝ) ^ (2 * k) := by
      rw [Finset.sum_comm (s := univ) (t := univ)]
      calc ∑ X : (Fin k × Bool) → Bool, ∑ idx : Fin P.dA × Fin P.dB, uR q idx X ^ 2
          ≤ ∑ X : (Fin k × Bool) → Bool, ∑ idx : Fin P.dA × Fin P.dB,
              ‖qVecU P (patAlpha k X) q.1 q.2.1 idx‖ ^ 2 := by
            refine Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun idx _ ↦ ?_
            dsimp only [uR]
            split_ifs
            · rw [neg_sq]; exact im_sq_le_norm_sq _
            · exact re_sq_le_norm_sq _
        _ ≤ ∑ _X : (Fin k × Bool) → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun X _ ↦ sum_norm_sq_qVecU_le_one P (patAlpha k X) q.1 q.2.1
        _ = (2 : ℝ) ^ (2 * k) := by simp [mul_comm]
    have hv_total : ∑ idx : Fin P.dA × Fin P.dB, ∑ V : Fin k → Bool, ∑ w : BitString k,
          vR q idx V w ^ 2 ≤ (2 : ℝ) ^ (2 * k) := by
      have hv_swap : ∑ idx : Fin P.dA × Fin P.dB, ∑ V : Fin k → Bool, ∑ w : BitString k,
            vR q idx V w ^ 2 =
          ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ idx : Fin P.dA × Fin P.dB,
            vR q idx V w ^ 2 := by
        rw [Finset.sum_comm (s := univ) (t := univ)]
        exact Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm (s := univ) (t := univ)
      rw [hv_swap]
      calc ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ idx : Fin P.dA × Fin P.dB, vR q idx V w ^ 2
            ≤ ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ idx : Fin P.dA × Fin P.dB,
                ‖qVecV P (patBeta k V w) q.1 q.2.1 idx‖ ^ 2 := by
              refine Finset.sum_le_sum fun V _ ↦ Finset.sum_le_sum fun w _ ↦
                Finset.sum_le_sum fun idx _ ↦ ?_
              dsimp only [vR]
              split_ifs
              · exact im_sq_le_norm_sq _
              · exact re_sq_le_norm_sq _
          _ ≤ ∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 : ℝ) :=
              Finset.sum_le_sum fun V _ ↦ Finset.sum_le_sum fun w _ ↦
                sum_norm_sq_qVecV_le_one P (patBeta k V w) q.1 q.2.1
          _ = (2 : ℝ) ^ (2 * k) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
              rw [← pow_add, show k + k = 2 * k by omega]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin P.dA × Fin P.dB))
      (fun idx ↦ Real.sqrt (∑ X, uR q idx X ^ 2))
      (fun idx ↦ Real.sqrt (∑ V, ∑ w, vR q idx V w ^ 2))
    have hcs_sqrt : ∑ idx : Fin P.dA × Fin P.dB,
          Real.sqrt (∑ X, uR q idx X ^ 2) * Real.sqrt (∑ V, ∑ w, vR q idx V w ^ 2) ≤
        (2 : ℝ) ^ (2 * k) := by
      have hsq := Real.sqrt_le_sqrt hcs
      have hsq_u : ∀ idx, (Real.sqrt (∑ X, uR q idx X ^ 2)) ^ 2 = ∑ X, uR q idx X ^ 2 :=
        fun _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsq_v : ∀ idx, (Real.sqrt (∑ V, ∑ w, vR q idx V w ^ 2)) ^ 2 =
        ∑ V, ∑ w, vR q idx V w ^ 2 :=
        fun _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp_rw [hsq_u, hsq_v] at hsq
      have hnn1 : 0 ≤ ∑ idx : Fin P.dA × Fin P.dB, ∑ X : (Fin k × Bool) → Bool,
          uR q idx X ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ∑ idx : Fin P.dA × Fin P.dB,
          Real.sqrt (∑ X, uR q idx X ^ 2) * Real.sqrt (∑ V, ∑ w, vR q idx V w ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.sqrt_mul hnn1, Real.sqrt_sq hnn2] at hsq
      calc ∑ idx : Fin P.dA × Fin P.dB,
            Real.sqrt (∑ X, uR q idx X ^ 2) * Real.sqrt (∑ V, ∑ w, vR q idx V w ^ 2)
          ≤ Real.sqrt (∑ idx, ∑ X, uR q idx X ^ 2) *
              Real.sqrt (∑ idx, ∑ V, ∑ w, vR q idx V w ^ 2) := hsq
        _ ≤ Real.sqrt ((2 : ℝ) ^ (2 * k)) * Real.sqrt ((2 : ℝ) ^ (2 * k)) := by gcongr
        _ = (2 : ℝ) ^ (2 * k) := Real.mul_self_sqrt (by positivity)
    calc |∑ idx : Fin P.dA × Fin P.dB, ∑ X, ∑ V, ∑ w,
            ψ (patProj k X V + w) * uR q idx X * vR q idx V w|
        ≤ ∑ idx : Fin P.dA × Fin P.dB, |∑ X, ∑ V, ∑ w,
            ψ (patProj k X V + w) * uR q idx X * vR q idx V w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ idx : Fin P.dA × Fin P.dB,
            ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) *
              (Real.sqrt (∑ X, uR q idx X ^ 2) * Real.sqrt (∑ V, ∑ w, vR q idx V w ^ 2)) := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            have hb := bilinear_pattern_bound hd hψ_l1 hψ_orth (uR q idx) (vR q idx)
            linarith
      _ = ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) *
            ∑ idx, Real.sqrt (∑ X, uR q idx X ^ 2) * Real.sqrt (∑ V, ∑ w, vR q idx V w ^ 2) := by
            rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ d₀)) * (2 : ℝ) ^ (2 * k) := by gcongr
      _ = (2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀) := by
            rw [div_mul_eq_mul_div, ← pow_add, show k + 2 * k = 3 * k by omega]
  have hcard_q : (#(univ : Finset QType) : ℝ) = 2 * (4 : ℝ) ^ P.steps.length := by
    simp only [QType, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    rw [← mul_assoc, ← mul_pow, show (2 * 2 : ℝ) = 4 by norm_num, mul_comm _ (2 : ℝ)]
  have hsum_acc : ∑ X, ∑ V, ∑ w,
        ψ (patProj k X V + w) * P.acceptProb (patAlpha k X) (patBeta k V w) =
      ∑ q : QType, ∑ X, ∑ V, ∑ w,
        ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w := by
    have hpt : ∀ X V w,
        ψ (patProj k X V + w) * P.acceptProb (patAlpha k X) (patBeta k V w) =
          ∑ q : QType, ψ (patProj k X V + w) *
            ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w := fun X V w ↦ by
      rw [acceptProb_eq_real_bilinear, Finset.mul_sum]
    simp_rw [hpt]
    have h1 : ∀ X V, ∑ w, ∑ q : QType,
          ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w =
        ∑ q : QType, ∑ w,
          ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w :=
      fun X V ↦ Finset.sum_comm (s := univ) (t := univ)
    simp_rw [h1]
    have h2 : ∀ X, ∑ V, ∑ q : QType, ∑ w,
          ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w =
        ∑ q : QType, ∑ V, ∑ w,
          ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w :=
      fun X ↦ Finset.sum_comm (s := univ) (t := univ)
    simp_rw [h2]
    exact Finset.sum_comm (s := univ) (t := univ)
  rw [hsum_acc]
  have hbound_sum : |∑ q : QType, ∑ X, ∑ V, ∑ w,
        ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w| ≤
      2 * (4 : ℝ) ^ P.steps.length * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀)) := by
    calc |∑ q : QType, ∑ X, ∑ V, ∑ w,
            ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w|
        ≤ ∑ q : QType, |∑ X, ∑ V, ∑ w,
            ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : QType, (2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀) :=
          Finset.sum_le_sum fun q _ ↦ hq_bound q
      _ = (#(univ : Finset QType) : ℝ) * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (4 : ℝ) ^ P.steps.length * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀)) := by
          rw [hcard_q]
  calc 2 * |∑ q : QType, ∑ X, ∑ V, ∑ w,
          ψ (patProj k X V + w) * ∑ idx : Fin P.dA × Fin P.dB, uR q idx X * vR q idx V w|
      ≤ 2 * (2 * (4 : ℝ) ^ P.steps.length * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀))) := by
        gcongr
    _ = 4 * (4 : ℝ) ^ P.steps.length * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀)) := by ring

private theorem finset_tsum_comm {ι γ : Type*} (s : Finset ι)
    (f : ι → γ → ℝ) (hf : ∀ i ∈ s, Summable (f i)) :
    ∑ i ∈ s, ∑' P, f i P = ∑' P, ∑ i ∈ s, f i P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    have hs_sum : Summable fun P ↦ ∑ i ∈ s, f i P :=
      summable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [← (hf a (Finset.mem_insert_self a s)).tsum_add hs_sum]
    refine tsum_congr fun P ↦ ?_
    rw [Finset.sum_insert ha]

/-- **Lemma 19**: for `2 * l₀ + 1 ≤ k`, every `c`-qubit public-coin quantum protocol solving
`esetInc (4 * k) (2 * k) k (l₀ + 1 / 2) (1 / 2)` with error `1 / 3` satisfies
`√(k * (l₀ + 1 / 2)) / 40000 ≤ c`. -/
theorem lemma19_QStar_esetInc_special {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) :
    ∀ c : ℕ, PublicCoinQuantum.QStar (esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2)) ≤
      (c : ℕ∞) → Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1 / 2)) / 40000 ≤ (c : ℝ) := by
  intro c hc
  let F := esetInc (4 * k) (2 * k) k ((l₀ : ℝ) + 1 / 2) (1 / 2)
  let R : ℝ := Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))
  have hR_ge_half : Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1 / 2)) ≤ R :=
    Real.sqrt_le_sqrt (by gcongr; norm_num)
  by_cases hsmall : R / 40000 ≤ 1
  · have h1 : (1 : ℕ∞) ≤ (c : ℕ∞) := (one_le_QStar_esetInc_special hl).trans hc
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c from Nat.cast_le.mp h1)
    exact ((div_le_div_of_nonneg_right hR_ge_half (by norm_num)).trans hsmall).trans hc1
  · push Not at hsmall
    have hR_big : (40000 : ℝ) < R := by linarith
    have hex : ∃ μ : PublicCoinQuantum (BitString (4 * k)) (BitString (4 * k)),
        μ.Solves (1 / 3) F ∧ μ.cost ≤ (c : ℕ∞) := by
      by_contra hno; push Not at hno
      have hge : (c + 1 : ℕ∞) ≤ PublicCoinQuantum.QStar F := by
        rw [PublicCoinQuantum.QStar_eq_entangledComplexity,
          PublicCoinQuantum.le_entangledComplexity_iff]
        intro μ hμ; exact Order.add_one_le_of_lt (hno μ hμ)
      have hc1 : c + 1 ≤ c := Nat.cast_le.mp (by simpa using hge.trans hc)
      omega
    obtain ⟨μ, hμ, hcost⟩ := hex
    let d₀ : ℕ := Nat.floor (R / 2001)
    have hd₀_lt : (d₀ : ℝ) < R / 2000 := by
      have h1 : (d₀ : ℝ) ≤ R / 2001 := Nat.floor_le (by positivity)
      linarith
    have hd₀_ge19 : 19 ≤ d₀ := by
      refine Nat.le_floor ?_
      have : (19 : ℝ) ≤ 40000 / 2001 := by norm_num
      linarith
    have hR_le_k : R ≤ (k : ℝ) := by
      have hkl : (l₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : l₀ + 1 ≤ k)
      have hsq : (k : ℝ) * ((l₀ : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc R = Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := rfl
        _ ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (k : ℝ) := Real.sqrt_sq (Nat.cast_nonneg k)
    have hd₀_le_k : d₀ ≤ k := by
      have : (d₀ : ℝ) ≤ (k : ℝ) := hd₀_lt.le.trans (by linarith)
      exact_mod_cast this
    obtain ⟨ψ, hψ_l1, hψ_orth, hψ_dual⟩ := exists_paturi_dual_witness hl hd₀_lt
    let A' : ((Fin k × Bool) → Bool) → (Fin k → Bool) × BitString k → ℝ := fun X p ↦
      1 - 2 * μ.acceptProb (patAlpha k X) (patBeta k p.1 p.2)
    have hA'_abs : ∀ X V w, |A' X (V, w)| ≤ 1 := fun X V w ↦ by
      have h0 := μ.acceptProb_nonneg (patAlpha k X) (patBeta k V w)
      have h1 := μ.acceptProb_le_one (patAlpha k X) (patBeta k V w)
      rw [abs_le]; constructor <;> linarith
    have h_eq_add : ((l₀ + 1 : ℕ) : ℝ) = (l₀ : ℝ) + 1 / 2 + 1 / 2 := by push_cast; ring
    have h_ne_sub : (l₀ : ℝ) + 1 / 2 + 1 / 2 ≠ (l₀ : ℝ) + 1 / 2 - 1 / 2 := by linarith
    have h_eq_sub : (l₀ : ℝ) = (l₀ : ℝ) + 1 / 2 - 1 / 2 := by ring
    have hA'_l0 : ∀ X V w, weight (patProj k X V + w) = l₀ → A' X (V, w) ≤ -(1 / 3 : ℝ) := by
      intro X V w hw
      have hF : F (patAlpha k X) (patBeta k V w) = some true := by
        dsimp only [F]; rw [esetInc_apply]
        simp only [weight_patAlpha, weight_patBeta, weight_bitAnd_pat, hw, and_self,
          ↓reduceIte, ← h_eq_sub]
      have herr := hμ (patAlpha k X) (patBeta k V w)
      simp only [PublicCoinQuantum.errorProb_def, hF] at herr; dsimp only [A']; linarith
    have hA'_l1 : ∀ X V w, weight (patProj k X V + w) = l₀ + 1 →
        (1 / 3 : ℝ) ≤ A' X (V, w) := by
      intro X V w hw
      have hF : F (patAlpha k X) (patBeta k V w) = some false := by
        dsimp only [F]; rw [esetInc_apply]
        simp only [weight_patAlpha, weight_patBeta, weight_bitAnd_pat, hw, and_self,
          ↓reduceIte, h_eq_add, h_ne_sub]
      have herr := hμ (patAlpha k X) (patBeta k V w)
      simp only [PublicCoinQuantum.errorProb_def, hF] at herr; dsimp only [A']; linarith
    let hFun (Y : BitString k) (z : BitString k) : ℝ :=
      (1 / (2 : ℝ) ^ (2 * k)) *
        ∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w)
    have hproj_id : ∀ z V w Y : BitString k, patProj k (patCombine k V (z + w) Y) V + w = z := by
      intro z V w Y; rw [patProj_patCombine]; ext i; simp only [Pi.add_apply, Bool.add_eq_xor]
      cases z i <;> cases w i <;> rfl
    have hcard_prod : (∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 : ℝ)) = (2 : ℝ) ^ (2 * k) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      rw [← pow_add, show k + k = 2 * k by omega]
    have hh_abs : ∀ Y z, |hFun Y z| ≤ 1 := fun Y z ↦ by
      dsimp only [hFun]; rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (2 : ℝ) ^ (2 * k)) *
            |∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w)|
          ≤ (1 / (2 : ℝ) ^ (2 * k)) *
              ∑ V : Fin k → Bool, ∑ w : BitString k, |A' (patCombine k V (z + w) Y) (V, w)| := by
            gcongr
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (1 / (2 : ℝ) ^ (2 * k)) * ∑ _V : Fin k → Bool, ∑ _w : BitString k, (1 : ℝ) := by
            gcongr with V _ w _; exact hA'_abs _ _ _
        _ = 1 := by rw [hcard_prod, one_div_mul_cancel (by positivity)]
    have hsum_const (c₀ : ℝ) :
        (1 / (2 : ℝ) ^ (2 * k)) * ∑ _V : Fin k → Bool, ∑ _w : BitString k, c₀ = c₀ := by
      have hc : (∑ _V : Fin k → Bool, ∑ _w : BitString k, c₀) = c₀ * (2 : ℝ) ^ (2 * k) := by
        rw [← hcard_prod]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hc]; field_simp
    have hh_l0 : ∀ Y z, weight z = l₀ → hFun Y z ≤ -(1 / 3 : ℝ) := fun Y z hz ↦ by
      dsimp only [hFun]
      calc (1 / (2 : ℝ) ^ (2 * k)) *
            ∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w)
          ≤ (1 / (2 : ℝ) ^ (2 * k)) * ∑ _V : Fin k → Bool, ∑ _w : BitString k, -(1 / 3 : ℝ) := by
            gcongr with V _ w _; exact hA'_l0 _ _ _ (by rw [hproj_id, hz])
        _ = -(1 / 3 : ℝ) := hsum_const (-(1 / 3 : ℝ))
    have hh_l1 : ∀ Y z, weight z = l₀ + 1 → (1 / 3 : ℝ) ≤ hFun Y z := fun Y z hz ↦ by
      dsimp only [hFun]
      calc (1 / 3 : ℝ) = (1 / (2 : ℝ) ^ (2 * k)) * ∑ _V : Fin k → Bool, ∑ _w : BitString k,
            (1 / 3 : ℝ) := (hsum_const (1 / 3 : ℝ)).symm
        _ ≤ (1 / (2 : ℝ) ^ (2 * k)) *
            ∑ V : Fin k → Bool, ∑ w : BitString k, A' (patCombine k V (z + w) Y) (V, w) := by
            gcongr with V _ w _; exact hA'_l1 _ _ _ (by rw [hproj_id, hz])
    have havg_lb : (1 / 7 : ℝ) < (1 / (2 : ℝ) ^ (3 * k)) *
        ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
          ψ (patProj k X V + w) * A' X (V, w) := by
      have hY_lt : ∀ Y : BitString k, (1 / 7 : ℝ) < ∑ z : BitString k, ψ z * hFun Y z :=
        fun Y ↦ hψ_dual (hFun Y) (hh_abs Y) (hh_l0 Y) (hh_l1 Y)
      have hsum_Y : (2 : ℝ) ^ k * (1 / 7 : ℝ) <
          ∑ Y : BitString k, ∑ z : BitString k, ψ z * hFun Y z := by
        have hcardY : (∑ _Y : BitString k, (1 / 7 : ℝ)) = (2 : ℝ) ^ k * (1 / 7 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← hcardY]
        exact Finset.sum_lt_sum (fun Y _ ↦ (hY_lt Y).le) ⟨fun _ ↦ false, mem_univ _, hY_lt _⟩
      have hid : ∑ Y : BitString k, ∑ z : BitString k, ψ z * hFun Y z =
          (1 / (2 : ℝ) ^ (2 * k)) *
            ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
              ψ (patProj k X V + w) * A' X (V, w) := by
        have h1 : ∀ Y z : BitString k, ψ z * hFun Y z =
            (1 / (2 : ℝ) ^ (2 * k)) * ∑ V : Fin k → Bool, ∑ w : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w) := fun Y z ↦ by
          dsimp only [hFun]
          rw [← mul_assoc, mul_comm (ψ z) (1 / (2 : ℝ) ^ (2 * k)), mul_assoc, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun V _ ↦ ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by rw [hproj_id]
        simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm]
        refine congrArg ((1 / (2 : ℝ) ^ (2 * k)) * ·) ?_
        have h2 : ∑ z : BitString k, ∑ Y : BitString k, ∑ V : Fin k → Bool, ∑ w : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w) =
            ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ Y : BitString k, ∑ z : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w) := by
          rw [Finset.sum_comm]
          trans ∑ Y : BitString k, ∑ V : Fin k → Bool, ∑ w : BitString k, ∑ z : BitString k,
              ψ (patProj k (patCombine k V (z + w) Y) V + w) *
                A' (patCombine k V (z + w) Y) (V, w)
          · refine Finset.sum_congr rfl fun Y _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
        rw [h2]
        trans ∑ V : Fin k → Bool, ∑ w : BitString k,
            ∑ X : (Fin k × Bool) → Bool, ψ (patProj k X V + w) * A' X (V, w)
        · exact Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun w _ ↦
            sum_patCombine_eq V w (fun X ↦ ψ (patProj k X V + w) * A' X (V, w))
        · trans ∑ V : Fin k → Bool, ∑ X : (Fin k × Bool) → Bool, ∑ w : BitString k,
              ψ (patProj k X V + w) * A' X (V, w)
          · exact Finset.sum_congr rfl fun V _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
      rw [hid] at hsum_Y
      have hdiv := div_lt_div_of_pos_right hsum_Y (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      have hpow : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k := by
        rw [← pow_add, show 2 * k + k = 3 * k by omega]
      calc (1 / 7 : ℝ) = ((2 : ℝ) ^ k * (1 / 7 : ℝ)) / (2 : ℝ) ^ k := by field_simp
        _ < ((1 / (2 : ℝ) ^ (2 * k)) * _) / (2 : ℝ) ^ k := hdiv
        _ = (1 / (2 : ℝ) ^ (3 * k)) * _ := by rw [hpow]; ring
    have hsμ : Summable fun P : QuantumProtocol (BitString (4 * k)) (BitString (4 * k)) ↦
        (μ P).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have htsμ : ∑' P : QuantumProtocol (BitString (4 * k)) (BitString (4 * k)),
        (μ P).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun P ↦ μ.apply_ne_top P), μ.tsum_coe, ENNReal.toReal_one]
    let gP : QuantumProtocol (BitString (4 * k)) (BitString (4 * k)) → ℝ := fun P ↦
      (μ P).toReal * ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
        ψ (patProj k X V + w) * (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))
    let B : ℝ := 4 * (4 : ℝ) ^ c * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀))
    have hB_nonneg : 0 ≤ B := by positivity
    have hgP_bound : ∀ P, ‖gP P‖ ≤ (μ P).toReal * B := fun P ↦ by
      dsimp only [gP]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hP : P ∈ μ.support
      · have hle : P.steps.length ≤ c :=
          WithTop.coe_le_coe.mp ((PMF.le_maxCost hP).trans hcost)
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc |∑ X, ∑ V, ∑ w,
                ψ (patProj k X V + w) * (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))|
            ≤ 4 * (4 : ℝ) ^ P.steps.length * ((2 : ℝ) ^ (3 * k) / Real.sqrt ((2 : ℝ) ^ d₀)) :=
              quantumProtocol_pat_bound hd₀_le_k hψ_l1 hψ_orth P
          _ ≤ B := by dsimp only [B]; gcongr; norm_num
      · have h0 : (μ P).toReal = 0 := by simp [(PMF.apply_eq_zero_iff μ P).mpr hP]
        rw [h0, zero_mul, zero_mul]
    have hterm_eq : ∀ X V w, ψ (patProj k X V + w) * A' X (V, w) =
        ∑' P : QuantumProtocol (BitString (4 * k)) (BitString (4 * k)),
          (μ P).toReal * (ψ (patProj k X V + w) *
            (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))) := by
      intro X V w; let x := patAlpha k X; let y := patBeta k V w
      have hs1 := PublicCoinQuantum.summable_acceptProb μ x y
      have hs2 : Summable fun P ↦ (μ P).toReal * (2 * P.acceptProb x y) := by
        simpa only [mul_left_comm] using hs1.mul_left 2
      have h2acc : 2 * μ.acceptProb x y = ∑' P, (μ P).toReal * (2 * P.acceptProb x y) := by
        change 2 * ∑' P, (μ P).toReal * P.acceptProb x y = _
        rw [← tsum_mul_left]; refine tsum_congr fun P ↦ by ring
      have hts_sub : (1 : ℝ) - 2 * μ.acceptProb x y =
          ∑' P, (μ P).toReal * (1 - 2 * P.acceptProb x y) := by
        calc (1 : ℝ) - 2 * μ.acceptProb x y
            = (∑' P, (μ P).toReal) - ∑' P, (μ P).toReal * (2 * P.acceptProb x y) := by
              rw [htsμ, h2acc]
          _ = ∑' P, ((μ P).toReal - (μ P).toReal * (2 * P.acceptProb x y)) :=
              (hsμ.tsum_sub hs2).symm
          _ = ∑' P, (μ P).toReal * (1 - 2 * P.acceptProb x y) := tsum_congr fun P ↦ by ring
      change ψ (patProj k X V + w) * (1 - 2 * μ.acceptProb x y) = _
      rw [hts_sub, ← tsum_mul_left]; exact tsum_congr fun P ↦ by ring
    have hterm_summable : ∀ X V w,
        Summable fun P : QuantumProtocol (BitString (4 * k)) (BitString (4 * k)) ↦
          (μ P).toReal * (ψ (patProj k X V + w) *
            (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))) := by
      intro X V w
      refine Summable.of_norm_bounded (hsμ.mul_right |ψ (patProj k X V + w)|) fun P ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have h0 := P.acceptProb_nonneg (patAlpha k X) (patBeta k V w)
      have h1 := P.acceptProb_le_one (patAlpha k X) (patBeta k V w)
      have habs : |1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc (μ P).toReal * (|ψ (patProj k X V + w)| *
              |1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w)|)
          ≤ (μ P).toReal * (|ψ (patProj k X V + w)| * 1) := by gcongr
        _ = (μ P).toReal * |ψ (patProj k X V + w)| := by rw [mul_one]
    have hsum_eq : ∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
          ψ (patProj k X V + w) * A' X (V, w) = ∑' P, gP P := by
      have hvw : ∀ X V,
          ∑ w : BitString k, ∑' P, (μ P).toReal * (ψ (patProj k X V + w) *
              (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))) =
            ∑' P, ∑ w : BitString k, (μ P).toReal * (ψ (patProj k X V + w) *
              (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))) := fun X V ↦
        finset_tsum_comm univ _ fun w _ ↦ hterm_summable X V w
      have hv : ∀ X,
          ∑ V : Fin k → Bool, ∑ w : BitString k, ∑' P, (μ P).toReal * (ψ (patProj k X V + w) *
              (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))) =
            ∑' P, ∑ V : Fin k → Bool, ∑ w : BitString k, (μ P).toReal * (ψ (patProj k X V + w) *
              (1 - 2 * P.acceptProb (patAlpha k X) (patBeta k V w))) := by
        intro X; simp_rw [hvw X]
        exact finset_tsum_comm univ _ fun V _ ↦ summable_sum fun w _ ↦ hterm_summable X V w
      simp_rw [hterm_eq, hv]
      rw [finset_tsum_comm univ _ fun X _ ↦
        summable_sum fun V _ ↦ summable_sum fun w _ ↦ hterm_summable X V w]
      refine tsum_congr fun P ↦ ?_; dsimp only [gP]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun V _ ↦ (Finset.mul_sum _ _ _).symm
    have hs_norm_gP : Summable fun P ↦ ‖gP P‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgP_bound (hsμ.mul_right B)
    have hupper : |∑ X : (Fin k × Bool) → Bool, ∑ V : Fin k → Bool, ∑ w : BitString k,
          ψ (patProj k X V + w) * A' X (V, w)| ≤ B := by
      rw [hsum_eq]
      calc |∑' P, gP P| = ‖∑' P, gP P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' P, ‖gP P‖ := norm_tsum_le_tsum_norm hs_norm_gP
        _ ≤ ∑' P, (μ P).toReal * B := hs_norm_gP.tsum_le_tsum hgP_bound (hsμ.mul_right B)
        _ = (∑' P, (μ P).toReal) * B := tsum_mul_right
        _ = B := by rw [htsμ, one_mul]
    have hcontra : (1 / 7 : ℝ) < 4 * (4 : ℝ) ^ c / Real.sqrt ((2 : ℝ) ^ d₀) := by
      have h1 : (1 / (2 : ℝ) ^ (3 * k)) *
            ∑ X, ∑ V, ∑ w, ψ (patProj k X V + w) * A' X (V, w) ≤
          (1 / (2 : ℝ) ^ (3 * k)) * B :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hupper) (by positivity)
      have h2 : (1 / (2 : ℝ) ^ (3 * k)) * B = 4 * (4 : ℝ) ^ c / Real.sqrt ((2 : ℝ) ^ d₀) := by
        dsimp only [B]; field_simp
      linarith
    have hpow_lt : (2 : ℝ) ^ d₀ < 784 * (2 : ℝ) ^ (4 * c) := by
      have hlt_sq : (1 / 7 : ℝ) ^ 2 < (4 * (4 : ℝ) ^ c / Real.sqrt ((2 : ℝ) ^ d₀)) ^ 2 :=
        pow_lt_pow_left₀ hcontra (by positivity) two_ne_zero
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), one_pow] at hlt_sq
      have h4pow : ((4 : ℝ) ^ c) ^ 2 = (2 : ℝ) ^ (4 * c) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_mul]
        congr 1; omega
      rw [h4pow] at hlt_sq
      have hdiv_lt : (1 / 49 : ℝ) < 16 * (2 : ℝ) ^ (4 * c) / (2 : ℝ) ^ d₀ := by linarith
      rw [lt_div_iff₀ (by positivity)] at hdiv_lt; linarith
    have hpow_lt2 : (2 : ℝ) ^ d₀ < (2 : ℝ) ^ (4 * c + 10) := by
      have hpow_split : (2 : ℝ) ^ (4 * c + 10) = 1024 * (2 : ℝ) ^ (4 * c) := by
        rw [pow_add, show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num, mul_comm]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (4 * c) := by positivity
      linarith
    have hd₀_lt_nat : d₀ < 4 * c + 10 :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_lt2
    have hc_pos : 1 ≤ c := by omega
    have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have hd₀_bound : (d₀ : ℝ) + 1 ≤ 4 * (c : ℝ) + 10 := by
      exact_mod_cast (by omega : d₀ + 1 ≤ 4 * c + 10)
    have hR_lt_fl : R / 2001 < (d₀ : ℝ) + 1 := Nat.lt_floor_add_one (R / 2001)
    have hR_le_c : R / 40000 ≤ (c : ℝ) := by nlinarith
    exact (div_le_div_of_nonneg_right hR_ge_half (by norm_num)).trans hR_le_c

end Papers.lipics_stacs_2024_39

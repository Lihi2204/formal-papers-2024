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
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Papers.lipics_stacs_2024_39.CoppersmithRivlin

/-!
# Paturi's Approximation Degree Lower Bound and Dual Witness

This module establishes:

* `paturi_degree_lower`: if `p : ℝ[X]` satisfies `|p(i)| ≤ 1` for all `i ≤ k` and
  `1/3 ≤ |p(l₀ + 1) - p(l₀)|` with `2 * l₀ + 1 ≤ k`, then `√(k * (l₀ + 1)) / 2000 ≤ p.natDegree`.
* `exists_paturi_dual_witness`: Hahn–Banach separation combined with Minsky–Papert symmetrization
  produces a dual function `ψ : BitString k → ℝ` with `∑ z, |ψ z| = 1`, orthogonal to
  `lowDegree ℝ (Fin k) d₀`, and achieving `1/7 < ∑ z, ψ z * h z` for every `2/3`-approximator
  `h` on weights `l₀` and `l₀ + 1`.
-/

public section

open Finset Real Polynomial
open Set (Icc)
open Cslib Cslib.BitString

namespace Papers.lipics_stacs_2024_39

/-! ### Fejér Cosine Kernel and Chebyshev Symmetrization -/

private noncomputable def fejerPolyBase (m : ℕ) : ℝ[X] :=
  C (1 / (m : ℝ)) +
    C (2 / (m : ℝ) ^ 2) * ∑ j ∈ Finset.Ico 1 m, C ((m - j : ℕ) : ℝ) * Chebyshev.T ℝ j

private lemma natDegree_fejerPolyBase_le (m : ℕ) : (fejerPolyBase m).natDegree ≤ m - 1 := by
  dsimp only [fejerPolyBase]
  refine (natDegree_add_le _ _).trans (max_le (by simp [natDegree_C]) ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Chebyshev.natDegree_T]
  simp only [Int.natAbs_natCast]
  omega

private lemma eval_fejerPolyBase_cos (m : ℕ) (α : ℝ) :
    (fejerPolyBase m).eval (Real.cos α) =
      1 / (m : ℝ) + 2 / (m : ℝ) ^ 2 *
        ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * α) := by
  simp only [fejerPolyBase, eval_add, eval_C, eval_mul, eval_finsetSum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Chebyshev.T_real_cos]
  norm_cast

private lemma sum_Ico_sub_eq_tri (m : ℕ) :
    ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) / 2 := by
  have hnat : ∑ j ∈ Finset.Ico 1 m, (m - j) = ∑ k ∈ Finset.range m, k := by
    rcases m with _ | m'
    · simp
    · have h1 : ∑ j ∈ Finset.Ico 1 (m' + 1), (m' + 1 - j) =
          ∑ k ∈ Finset.range m', (m' - k) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; omega
      have h2 : ∑ k ∈ Finset.range (m' + 1), (m' - k) = ∑ k ∈ Finset.range m', (m' - k) := by
        rw [Finset.sum_range_succ, Nat.sub_self, add_zero]
      rw [h1, ← h2]
      simpa using Finset.sum_range_reflect (fun k ↦ k) (m' + 1)
  have htri_nat : 2 * ∑ k ∈ Finset.range m, k = m * (m - 1) := by
    simpa [Nat.mul_comm 2] using Finset.sum_range_id_mul_two m
  have hreal : (2 : ℝ) * ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul, hnat, htri_nat]
  linarith

private lemma fejerPolyBase_eval_cos_le_one {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    (fejerPolyBase m).eval (Real.cos α) ≤ 1 := by
  rw [eval_fejerPolyBase_cos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum : ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * α) ≤
      ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  calc 1 / (m : ℝ) + 2 / (m : ℝ) ^ 2 *
        ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * α)
      ≤ 1 / (m : ℝ) + 2 / (m : ℝ) ^ 2 * (((m * (m - 1) : ℕ) : ℝ) / 2) := by
        gcongr; exact hsum.trans_eq (sum_Ico_sub_eq_tri m)
    _ = 1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) := by
        have : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hm]; simp
        rw [this]; field_simp [hm_pos.ne']
    _ = 1 := by field_simp [hm_pos.ne']; ring

private lemma one_sub_cos_mul_fejerPolyBase (m : ℕ) (α : ℝ) :
    (m : ℝ) ^ 2 * (1 - Real.cos α) * (fejerPolyBase m).eval (Real.cos α) =
      1 - Real.cos ((m : ℝ) * α) := by
  induction m with
  | zero => simp [fejerPolyBase]
  | succ m ih =>
    rw [eval_fejerPolyBase_cos] at ih ⊢
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      set S₁ : ℝ := ∑ j ∈ Finset.Ico 1 (m + 1), (((m + 1) - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * α)
      set S₀ : ℝ := ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * α)
      have hlhs : ((m + 1 : ℕ) : ℝ) ^ 2 * (1 - Real.cos α) *
          (1 / ((m + 1 : ℕ) : ℝ) + 2 / ((m + 1 : ℕ) : ℝ) ^ 2 * S₁) =
          (1 - Real.cos α) * (((m : ℝ) + 1) + 2 * S₁) := by
        push_cast; field_simp [hm1_ne]
      have hlhs_m : (m : ℝ) ^ 2 * (1 - Real.cos α) *
          (1 / (m : ℝ) + 2 / (m : ℝ) ^ 2 * S₀) =
          (1 - Real.cos α) * ((m : ℝ) + 2 * S₀) := by
        field_simp [hm_ne]
      rw [hlhs_m] at ih
      rw [hlhs]
      have hsplit : S₁ = S₀ + ∑ j ∈ Finset.Ico 1 (m + 1), Real.cos ((j : ℝ) * α) := by
        dsimp only [S₁, S₀]
        rw [Finset.sum_Ico_succ_top hm, show m + 1 - m = 1 by omega, Nat.cast_one, one_mul,
          Finset.sum_Ico_succ_top hm]
        have hsum_add : ∑ j ∈ Finset.Ico 1 m, ((m + 1 - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * α) =
            (∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) * Real.cos ((j : ℝ) * α)) +
              ∑ j ∈ Finset.Ico 1 m, Real.cos ((j : ℝ) * α) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hsub : m + 1 - j = (m - j) + 1 := by omega
          rw [hsub]; push_cast; ring
        rw [hsum_add]; ring
      have htel : (1 - Real.cos α) * (1 + 2 * ∑ j ∈ Finset.Ico 1 (m + 1), Real.cos ((j : ℝ) * α)) =
          Real.cos ((m : ℝ) * α) - Real.cos (((m + 1 : ℕ) : ℝ) * α) := by
        have hterm : ∀ j ∈ Finset.Ico 1 (m + 1),
            2 * (1 - Real.cos α) * Real.cos ((j : ℝ) * α) =
              (Real.cos ((j : ℝ) * α) - Real.cos (((j : ℝ) - 1) * α)) -
                (Real.cos (((j + 1 : ℕ) : ℝ) * α) - Real.cos ((j : ℝ) * α)) := by
          intro j _
          set c₀ := Real.cos ((j : ℝ) * α)
          set c₁ := Real.cos (((j : ℝ) - 1) * α)
          set c₂ := Real.cos (((j + 1 : ℕ) : ℝ) * α)
          have hc1 : c₁ + c₂ = 2 * c₀ * Real.cos α := by
            have ha : ((j : ℝ) - 1) * α = (j : ℝ) * α - α := by ring
            have hb : ((j + 1 : ℕ) : ℝ) * α = (j : ℝ) * α + α := by push_cast; ring
            dsimp only [c₁, c₂, c₀]
            rw [ha, hb, Real.cos_sub, Real.cos_add]
            ring
          calc 2 * (1 - Real.cos α) * c₀
              = 2 * c₀ - (2 * c₀ * Real.cos α) := by ring
            _ = 2 * c₀ - (c₁ + c₂) := by rw [hc1]
            _ = (c₀ - c₁) - (c₂ - c₀) := by ring
        have hsum_tel : ∑ j ∈ Finset.Ico 1 (m + 1), 2 * (1 - Real.cos α) * Real.cos ((j : ℝ) * α) =
            (Real.cos α - 1) - (Real.cos (((m + 1 : ℕ) : ℝ) * α) - Real.cos ((m : ℝ) * α)) := by
          have hsub_t : ∀ n : ℕ, 1 ≤ n →
              ∑ j ∈ Finset.Ico 1 n,
                ((Real.cos ((j : ℝ) * α) - Real.cos (((j : ℝ) - 1) * α)) -
                  (Real.cos (((j + 1 : ℕ) : ℝ) * α) - Real.cos ((j : ℝ) * α))) =
                (Real.cos α - 1) -
                  (Real.cos ((n : ℝ) * α) - Real.cos (((n : ℝ) - 1) * α)) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp [Real.cos_zero]
            | succ k hk ihk =>
              rw [Finset.sum_Ico_succ_top hk, ihk]
              have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
              rw [hcast]
              ring
          rw [Finset.sum_congr rfl hterm, hsub_t (m + 1) (by omega)]
          have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
          rw [hcast]
        have hdist : (1 - Real.cos α) * (1 + 2 * ∑ j ∈ Finset.Ico 1 (m +
          1), Real.cos ((j : ℝ) * α)) =
            (1 - Real.cos α) +
              ∑ j ∈ Finset.Ico 1 (m + 1), 2 * (1 - Real.cos α) * Real.cos ((j : ℝ) * α) := by
          rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hdist, hsum_tel]
        ring
      have hdecomp : (1 - Real.cos α) * (((m : ℝ) + 1) + 2 * S₁) =
          (1 - Real.cos α) * ((m : ℝ) + 2 * S₀) +
            (1 - Real.cos α) * (1 + 2 * ∑ j ∈ Finset.Ico 1 (m + 1), Real.cos ((j : ℝ) * α)) := by
        rw [hsplit]; ring
      rw [hdecomp, ih, htel]
      push_cast; ring

private lemma fejerPolyBase_eval_cos_nonneg {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    0 ≤ (fejerPolyBase m).eval (Real.cos α) := by
  by_cases hc : Real.cos α = 1
  · have hcos_j : ∀ j : ℕ, Real.cos ((j : ℝ) * α) = 1 := by
      intro j
      have : (Chebyshev.T ℝ j).eval (Real.cos α) = Real.cos ((j : ℝ) * α) := by
        rw [Chebyshev.T_real_cos]; norm_cast
      rw [← this, hc]
      simp
    rw [eval_fejerPolyBase_cos]
    simp_rw [hcos_j]
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) * 1 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  · have hpos : 0 < 1 - Real.cos α := sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one α) hc)
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have heq := one_sub_cos_mul_fejerPolyBase m α
    have hge : 0 ≤ 1 - Real.cos ((m : ℝ) * α) := sub_nonneg.mpr (Real.cos_le_one _)
    rw [← heq] at hge
    exact nonneg_of_mul_nonneg_right hge (mul_pos hm_pos hpos)

private lemma fejerPolyBase_eval_cos_zero {m : ℕ} (hm : 1 ≤ m) :
    (fejerPolyBase m).eval (Real.cos 0) = 1 := by
  rw [eval_fejerPolyBase_cos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  simp only [mul_zero, Real.cos_zero, mul_one, sum_Ico_sub_eq_tri m]
  have : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hm]; simp
  rw [this]; field_simp [hm_pos.ne']; ring

private lemma fejerPolyBase_eval_cos_le_div {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hc : Real.cos α < 1) :
    (fejerPolyBase m).eval (Real.cos α) ≤ 2 / ((m : ℝ) ^ 2 * (1 - Real.cos α)) := by
  have hpos : 0 < (m : ℝ) ^ 2 * (1 - Real.cos α) := by
    have : 0 < 1 - Real.cos α := by linarith
    positivity
  rw [le_div_iff₀ hpos, show (fejerPolyBase m).eval (Real.cos α) * ((m : ℝ) ^ 2 * (1 -
    Real.cos α)) =
    (m : ℝ) ^ 2 * (1 - Real.cos α) * (fejerPolyBase m).eval (Real.cos α) by ring,
    one_sub_cos_mul_fejerPolyBase]
  linarith [Real.neg_one_le_cos ((m : ℝ) * α)]

private lemma exists_chebyshev_repr (f : ℝ[X]) :
    ∃ a : ℕ → ℝ, (∀ j, f.natDegree < j → a j = 0) ∧
      f = ∑ j ∈ Finset.range (f.natDegree + 1), C (a j) * Chebyshev.T ℝ j := by
  have hind : ∀ n : ℕ, ∀ g : ℝ[X], g.natDegree ≤ n →
      ∃ a : ℕ → ℝ, (∀ j, n < j → a j = 0) ∧
        g = ∑ j ∈ Finset.range (n + 1), C (a j) * Chebyshev.T ℝ j := by
    intro n
    induction n with
    | zero =>
      intro g hg
      refine ⟨fun j ↦ if j = 0 then g.coeff 0 else 0, fun j hj ↦ by simp [show j ≠ 0 by omega], ?_⟩
      rw [Finset.range_one, Finset.sum_singleton]
      simp only [↓reduceIte, Nat.cast_zero, Chebyshev.T_zero, mul_one]
      exact eq_C_of_natDegree_le_zero hg
    | succ n ih =>
      intro g hg
      by_cases hgn : g.natDegree ≤ n
      · obtain ⟨a, ha0, hrep⟩ := ih g hgn
        refine ⟨a, fun j hj ↦ ha0 j (by omega), ?_⟩
        rw [Finset.sum_range_succ, ha0 (n + 1) (by omega), map_zero, zero_mul, add_zero]
        exact hrep
      · have hg_eq : g.natDegree = n + 1 := by omega
        let c : ℝ := g.leadingCoeff / ((2 : ℝ) ^ n)
        let g' : ℝ[X] := g - C c * Chebyshev.T ℝ (n + 1)
        have hg'_deg : g'.natDegree ≤ n := by
          have hl : g'.leadingCoeff = 0 ∨ g'.natDegree < n + 1 := by
            by_cases h0 : g' = 0
            · left; simp [h0]
            · right
              have hlc1 : g.coeff (n + 1) = g.leadingCoeff := by rw [← hg_eq]; rfl
              have hT_deg' : (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).natDegree = n + 1 := by
                rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
              have hT_lc : (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).leadingCoeff = 2 ^ n := by
                rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast]; simp
              have hlc2 : (C c * Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).coeff (n + 1) =
                  g.leadingCoeff := by
                have hcof : (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).coeff (n + 1) = 2 ^ n := by
                  have h1 : (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).coeff
                      (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).natDegree = 2 ^ n := hT_lc
                  rwa [hT_deg'] at h1
                rw [coeff_C_mul, hcof]
                dsimp only [c]; field_simp
              have hlc2' : (C c * Chebyshev.T ℝ (n + 1)).coeff (n + 1) = g.leadingCoeff := by
                simpa using hlc2
              have hsub_coeff : g'.coeff (n + 1) = 0 := by
                dsimp only [g']; rw [coeff_sub, hlc1, hlc2', sub_self]
              have hdeg_le : g'.natDegree ≤ n + 1 := by
                refine (natDegree_sub_le _ _).trans (max_le hg ?_)
                refine (natDegree_C_mul_le _ _).trans ?_
                have hTle : (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).natDegree ≤ n + 1 := hT_deg'.le
                simpa using hTle
              by_contra hge
              have : g'.natDegree = n + 1 := by omega
              have hnz : g'.coeff g'.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
              rw [this, hsub_coeff] at hnz
              exact hnz rfl
          rcases hl with h0 | hlt
          · have : g' = 0 := leadingCoeff_eq_zero.mp h0
            simp [this]
          · omega
        obtain ⟨a, ha0, hrep⟩ := ih g' hg'_deg
        refine ⟨fun j ↦ if j = n + 1 then c else a j, fun j hj ↦ ?_, ?_⟩
        · simp only [show j ≠ n + 1 by omega, ↓reduceIte]; exact ha0 j (by omega)
        · rw [Finset.sum_range_succ]; simp only [↓reduceIte]
          have hcongr : ∑ j ∈ Finset.range (n + 1), C (if j =
            n + 1 then c else a j) * Chebyshev.T ℝ j =
              ∑ j ∈ Finset.range (n + 1), C (a j) * Chebyshev.T ℝ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            simp only [show j ≠ n + 1 by omega, ↓reduceIte]
          rw [hcongr, ← hrep]
          dsimp only [g']; push_cast; ring
  exact hind f.natDegree f le_rfl

private noncomputable def symmetrizeCheb (f : ℝ[X]) (u₀ : ℝ) : ℝ[X] :=
  let a := (exists_chebyshev_repr f).choose
  ∑ j ∈ Finset.range (f.natDegree + 1), C (a j * (Chebyshev.T ℝ j).eval u₀) * Chebyshev.T ℝ j

private lemma natDegree_symmetrizeCheb_le (f : ℝ[X]) (u₀ : ℝ) :
    (symmetrizeCheb f u₀).natDegree ≤ f.natDegree := by
  dsimp only [symmetrizeCheb]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; omega

private lemma eval_symmetrizeCheb_cos (f : ℝ[X]) (θ θ₀ : ℝ) :
    (symmetrizeCheb f (Real.cos θ₀)).eval (Real.cos θ) =
      (f.eval (Real.cos (θ - θ₀)) + f.eval (Real.cos (θ + θ₀))) / 2 := by
  have hspec := (exists_chebyshev_repr f).choose_spec.2
  dsimp only [symmetrizeCheb]
  rw [eval_finsetSum]
  conv_rhs => rw [hspec, eval_finsetSum, eval_finsetSum]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C]
  have h1 : (Chebyshev.T ℝ j).eval (Real.cos θ₀) = Real.cos ((j : ℝ) * θ₀) := by
    rw [Chebyshev.T_real_cos]; norm_cast
  have h2 : (Chebyshev.T ℝ j).eval (Real.cos θ) = Real.cos ((j : ℝ) * θ) := by
    rw [Chebyshev.T_real_cos]; norm_cast
  have h3 : (Chebyshev.T ℝ j).eval (Real.cos (θ - θ₀)) = Real.cos ((j : ℝ) * (θ - θ₀)) := by
    rw [Chebyshev.T_real_cos]; norm_cast
  have h4 : (Chebyshev.T ℝ j).eval (Real.cos (θ + θ₀)) = Real.cos ((j : ℝ) * (θ + θ₀)) := by
    rw [Chebyshev.T_real_cos]; norm_cast
  rw [h1, h2, h3, h4]
  have hcos : Real.cos ((j : ℝ) * (θ - θ₀)) + Real.cos ((j : ℝ) * (θ + θ₀)) =
      2 * Real.cos ((j : ℝ) * θ) * Real.cos ((j : ℝ) * θ₀) := by
    have ha : (j : ℝ) * (θ - θ₀) = (j : ℝ) * θ - (j : ℝ) * θ₀ := by ring
    have hb : (j : ℝ) * (θ + θ₀) = (j : ℝ) * θ + (j : ℝ) * θ₀ := by ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
  set c := (exists_chebyshev_repr f).choose j
  have hscaled := congrArg (fun x ↦ c * x / 2) hcos
  linarith

private lemma bernstein_Icc {R : ℝ[X]} {k d : ℕ} (hk : 0 < k) (hdeg : R.natDegree ≤ d)
    {M : ℝ} (hbound : ∀ x ∈ Icc (0 : ℝ) (k : ℝ), |R.eval x| ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (k : ℝ)) :
    Real.sqrt (t * ((k : ℝ) - t)) * |R.derivative.eval t| ≤ (d : ℝ) * M := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let a : ℝ := (k : ℝ) / 2
  let q : ℝ[X] := R.comp (C a * (1 + X))
  have hq_deg : q.natDegree ≤ d := by
    calc q.natDegree ≤ R.natDegree * (C a * (1 + X)).natDegree := natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul hdeg ((natDegree_C_mul_le _ _).trans (by simp))
      _ = d := mul_one d
  have hq_bound : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ M := by
    intro u hu
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hval1 : 0 ≤ a * (1 + u) := mul_nonneg ha (by linarith [hu.1])
    have hval2 : a * (1 + u) ≤ (k : ℝ) := by
      calc a * (1 + u) ≤ a * 2 := mul_le_mul_of_nonneg_left (by linarith [hu.2]) ha
        _ = (k : ℝ) := by dsimp only [a]; ring
    simpa [q, eval_comp] using hbound (a * (1 + u)) ⟨hval1, hval2⟩
  let u : ℝ := 2 * t / (k : ℝ) - 1
  have hu_mem : u ∈ Icc (-1 : ℝ) 1 := by
    have h1 : 0 ≤ 2 * t / (k : ℝ) := div_nonneg (mul_nonneg (by norm_num) ht.1) hk_pos.le
    have h2 : 2 * t / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith [ht.2]
    dsimp only [u]; exact ⟨by linarith, by linarith⟩
  have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hq_deg hq_bound hu_mem
  have hsqrt_eq : Real.sqrt (1 - u ^ 2) = 2 / (k : ℝ) * Real.sqrt (t * ((k : ℝ) - t)) := by
    have h1u : 1 - u ^ 2 = (2 / (k : ℝ)) ^ 2 * (t * ((k : ℝ) - t)) := by
      dsimp only [u]; field_simp [hk_pos.ne']; ring
    rw [h1u, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hqderiv : q.derivative.eval u = a * R.derivative.eval t := by
    have hcomp : q.derivative =
        (C a * (1 + X)).derivative * (R.derivative.comp (C a * (1 + X))) :=
      derivative_comp R (C a * (1 + X))
    have hlin : (C a * (1 + X)).derivative = C a := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, derivative_one,
        derivative_X, zero_add, mul_one]
    have heval : (C a * (1 + X)).eval u = t := by
      simp only [eval_mul, eval_C, eval_add, eval_one, eval_X, a, u]
      field_simp [hk_pos.ne']
      ring
    rw [hcomp, hlin, eval_mul, eval_comp, eval_C, heval]
  rw [hsqrt_eq, hqderiv, abs_mul, abs_of_pos (by dsimp only [a]; positivity : 0 < a)] at hbern
  have hcancel : (2 / (k : ℝ) * Real.sqrt (t * ((k : ℝ) - t))) * (a * |R.derivative.eval t|) =
      Real.sqrt (t * ((k : ℝ) - t)) * |R.derivative.eval t| := by
    dsimp only [a]; field_simp [hk_pos.ne']
  rwa [← hcancel]

private lemma mid_sqrt_ge {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) (hl_ge : 10 ^ 5 ≤ l₀)
    {t : ℝ} (ht : t ∈ Icc (l₀ : ℝ) ((l₀ + 1 : ℕ) : ℝ)) :
    (2 / 3 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) ≤ Real.sqrt (t * ((k : ℝ) - t)) := by
  have hk_ge : 2 * 10 ^ 5 + 1 ≤ k := by omega
  have ht1 : (l₀ : ℝ) ≤ t := ht.1
  have ht2 : (k : ℝ) / 2 - 1 ≤ (k : ℝ) - t := by
    have : (2 : ℝ) * (l₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hl
    have ht_le : t ≤ (l₀ : ℝ) + 1 := by push_cast at ht; exact ht.2
    linarith
  have hl_real : (10 ^ 5 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl_ge
  have hk_real : (2 * 10 ^ 5 + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hk2_nn : (0 : ℝ) ≤ (k : ℝ) / 2 - 1 := by linarith
  have hprod : (4 / 9 : ℝ) * ((k : ℝ) * ((l₀ : ℝ) + 1)) ≤ t * ((k : ℝ) - t) := by
    have h1 : (4 / 9 : ℝ) * ((k : ℝ) * ((l₀ : ℝ) + 1)) ≤ (l₀ : ℝ) * ((k : ℝ) / 2 - 1) := by
      nlinarith
    exact h1.trans (mul_le_mul ht1 ht2 hk2_nn (by linarith))
  have hsq : (2 / 3 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) =
      Real.sqrt ((4 / 9 : ℝ) * ((k : ℝ) * ((l₀ : ℝ) + 1))) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; ring
  rw [hsq]
  exact Real.sqrt_le_sqrt hprod

private lemma trig_pair_min_ge {u u₀ : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hu₀ : u₀ ∈ Icc (-1 : ℝ) 1)
    {l₀ k : ℕ} (hl : 2 * l₀ + 1 ≤ k) (hl_ge : 10 ^ 5 ≤ l₀)
    (hx₀ : u₀ = 2 * ((l₀ : ℝ) + 1 / 2) / (k : ℝ) - 1)
    (htail : u ≤ 2 * ((l₀ : ℝ) / 9) / (k : ℝ) - 1 ∨
      2 * ((k : ℝ) - (l₀ : ℝ) / 9) / (k : ℝ) - 1 ≤ u)
    {A B : ℝ} (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hAB_mul : A * B = (u - u₀) ^ 2) (hAB_add : A + B = 2 * (1 - u * u₀)) :
    (1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ≤ min A B := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_real : (10 ^ 5 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl_ge
  have h2lk : 2 * (l₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * l₀ ≤ k)
  have hAB_pos : ∀ {c : ℝ}, 0 < c → c ≤ A * B → 0 < A + B := by
    intro c hc hle
    by_contra hnot
    push Not at hnot
    have h0 : A + B = 0 := le_antisymm hnot (add_nonneg hA_nn hB_nn)
    have hA0 : A = 0 := by linarith
    rw [hA0, zero_mul] at hle
    linarith
  rcases htail with hx_left | hx_right
  · have hdu : (16 / 9 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ≤ u₀ - u := by
      rw [hx₀]
      have h1 : 2 * ((l₀ : ℝ) + 1 / 2) / (k : ℝ) - 1 - (2 * ((l₀ : ℝ) / 9) / (k : ℝ) - 1) =
          (16 / 9 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) + 1 / (k : ℝ) := by ring
      have hpos : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith
    have hAB_sq : ((16 / 9 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) ^ 2 ≤ A * B := by
      have hnn : 0 ≤ (16 / 9 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) := by positivity
      have hsq : ((16 / 9 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) ^ 2 ≤ (u₀ - u) ^ 2 :=
        pow_le_pow_left₀ hnn hdu 2
      rw [hAB_mul]
      calc ((16 / 9 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) ^ 2 ≤ (u₀ - u) ^ 2 := hsq
        _ = (u - u₀) ^ 2 := by ring
    have hAB_sum_le : A + B ≤ 6 * ((l₀ : ℝ) / (k : ℝ)) := by
      rw [hAB_add]
      have h1 : 1 + u ≤ 2 / 9 * ((l₀ : ℝ) / (k : ℝ)) := by
        have : 1 + (2 * ((l₀ : ℝ) / 9) / (k : ℝ) - 1) = 2 / 9 * ((l₀ : ℝ) / (k : ℝ)) := by ring
        linarith
      have h2 : 1 + u₀ = 2 * ((l₀ : ℝ) / (k : ℝ)) + 1 / (k : ℝ) := by rw [hx₀]; ring
      have h1u : 1 - u * u₀ = (1 + u) + (1 + u₀) - (1 + u) * (1 + u₀) := by ring
      have hprod_nn : 0 ≤ (1 + u) * (1 + u₀) :=
        mul_nonneg (by linarith [hu.1]) (by linarith [hu₀.1])
      have hlk : 1 / (k : ℝ) ≤ ((l₀ : ℝ) / 10) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hk_pos.le
      have hlk' : ((l₀ : ℝ) / 10) / (k : ℝ) = 1 / 10 * ((l₀ : ℝ) / (k : ℝ)) := by ring
      linarith
    have hsum_pos : 0 < A + B := hAB_pos (by positivity) hAB_sq
    have hchain : ((1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) * (A + B) ≤ A * B := by
      calc ((1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) * (A + B)
          ≤ ((1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) * (6 * ((l₀ : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hAB_sum_le (by positivity)
        _ = (3 / 2 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ^ 2 := by ring
        _ ≤ (256 / 81 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ^ 2 := by
            have hsq_nn : 0 ≤ ((l₀ : ℝ) / (k : ℝ)) ^ 2 := sq_nonneg _
            linarith
        _ = ((16 / 9 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) ^ 2 := by ring
        _ ≤ A * B := hAB_sq
    rw [le_min_iff]
    constructor
    · rw [← mul_le_mul_iff_of_pos_right hsum_pos]
      exact hchain.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hA_nn)
    · rw [← mul_le_mul_iff_of_pos_right hsum_pos]
      exact hchain.trans
        (by rw [mul_comm A B]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_nn) hB_nn)
  · have hdu : (8 / 9 : ℝ) ≤ u - u₀ := by
      have h1 : 2 * ((k : ℝ) - (l₀ : ℝ) / 9) / (k : ℝ) - 1 =
          1 - 2 / 9 * ((l₀ : ℝ) / (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      have h2 : (l₀ : ℝ) / (k : ℝ) ≤ 1 / 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
      have h3 : u₀ ≤ 0 := by
        rw [hx₀, sub_nonpos, div_le_one hk_pos]
        have : 2 * (l₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hl
        linarith
      linarith
    have hAB_sq : (8 / 9 : ℝ) ^ 2 ≤ A * B := by
      have hsq : (8 / 9 : ℝ) ^ 2 ≤ (u - u₀) ^ 2 := pow_le_pow_left₀ (by norm_num) hdu 2
      rwa [hAB_mul]
    have hAB_sum_le : A + B ≤ 4 := by
      rw [hAB_add]
      have hmul : -1 ≤ u * u₀ := by nlinarith [hu.1, hu.2, hu₀.1, hu₀.2]
      linarith
    have hsum_pos : 0 < A + B := hAB_pos (by norm_num) hAB_sq
    have hlk : (l₀ : ℝ) / (k : ℝ) ≤ 1 / 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
    have hchain : ((1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) * (A + B) ≤ A * B := by
      calc ((1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ))) * (A + B)
          ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ)) * 4 := by gcongr
        _ ≤ (8 / 9 : ℝ) ^ 2 := by norm_num
        _ ≤ A * B := hAB_sq
    rw [le_min_iff]
    constructor
    · rw [← mul_le_mul_iff_of_pos_right hsum_pos]
      exact hchain.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hA_nn)
    · rw [← mul_le_mul_iff_of_pos_right hsum_pos]
      exact hchain.trans
        (by rw [mul_comm A B]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_nn) hB_nn)

private lemma exists_localization_poly {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) (hl_ge : 10 ^ 5 ≤ l₀) :
    ∃ Q : ℝ[X],
      (Polynomial.natDegree Q : ℝ) ≤ (1 / 18 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) (k : ℝ), 0 ≤ Q.eval x ∧ Q.eval x ≤ 1) ∧
      (∀ x ∈ Icc (0 : ℝ) (k : ℝ),
        x ≤ (l₀ : ℝ) / 9 ∨ (k : ℝ) - (l₀ : ℝ) / 9 ≤ x →
        Q.eval x ≤ 2 * (1 / 4 : ℝ) ^ (l₀ / 150)) ∧
      (17 / 20 : ℝ) ≤ Q.eval ((l₀ + 1 : ℕ) : ℝ) ∧
      |Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval (l₀ : ℝ)| ≤ 1 / 12 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hl_pos : (0 : ℝ) < (l₀ : ℝ) := by exact_mod_cast (by omega : 0 < l₀)
  let m : ℕ := Nat.ceil (6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ))) + 1
  let r : ℕ := l₀ / 150
  have hr_ge : 600 ≤ r := by dsimp only [r]; omega
  have hr_le : (r : ℝ) ≤ (l₀ : ℝ) / 150 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self l₀ 150
  have hm_ge : 6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  let x₀ : ℝ := (l₀ : ℝ) + 1 / 2
  let u₀ : ℝ := 2 * x₀ / (k : ℝ) - 1
  have hu₀_mem : u₀ ∈ Icc (-1 : ℝ) 1 := by
    have hk' : x₀ ≤ (k : ℝ) / 2 := by
      dsimp only [x₀]
      have : (2 : ℝ) * (l₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hl
      linarith
    have h0 : 0 ≤ 2 * x₀ / (k : ℝ) := by dsimp only [x₀]; positivity
    have h1 : 2 * x₀ / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    dsimp only [u₀]; exact ⟨by linarith, by linarith⟩
  have hu₀_nonpos : u₀ ≤ 0 := by
    have hk' : 2 * x₀ ≤ (k : ℝ) := by
      dsimp only [x₀]
      have : (2 : ℝ) * (l₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hl
      linarith
    dsimp only [u₀]; rw [sub_nonpos, div_le_one hk_pos]; exact hk'
  let θ₀ : ℝ := Real.arccos u₀
  have hθ₀_cos : Real.cos θ₀ = u₀ := Real.cos_arccos hu₀_mem.1 hu₀_mem.2
  let basePow : ℝ[X] := (fejerPolyBase m) ^ r
  let Q₀ : ℝ[X] := symmetrizeCheb basePow u₀
  let cNorm : ℝ := 2 / (1 + (1 / 16 : ℝ) ^ r)
  let Q₁ : ℝ[X] := C cNorm * Q₀
  let Q : ℝ[X] := Q₁.comp (C (2 / (k : ℝ)) * X - 1)
  have hdegQ : Q.natDegree ≤ (r * (m - 1)) := by
    calc Q.natDegree ≤ Q₁.natDegree * (C (2 / (k : ℝ)) * X - 1).natDegree := natDegree_comp_le
      _ ≤ Q₁.natDegree * 1 := by
          gcongr
          exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
            (by simp))
      _ = Q₁.natDegree := mul_one _
      _ ≤ Q₀.natDegree := natDegree_C_mul_le _ _
      _ ≤ basePow.natDegree := natDegree_symmetrizeCheb_le _ _
      _ ≤ r * (fejerPolyBase m).natDegree := natDegree_pow_le
      _ ≤ r * (m - 1) := Nat.mul_le_mul_left r (natDegree_fejerPolyBase_le m)
  have hdegQ_real : (Q.natDegree : ℝ) ≤ (1 / 18 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ)))
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ 6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ)) + 1 := by
      push_cast [hm_pos]; dsimp only [m] at *; push_cast; linarith
    have hrm : (Q.natDegree : ℝ) ≤ ((l₀ : ℝ) / 150) * (6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ)) + 1) :=
      (by exact_mod_cast hdegQ : (Q.natDegree : ℝ) ≤ (r : ℝ) * ((m - 1 : ℕ) : ℝ)).trans
        (mul_le_mul hr_le hm1 (by positivity) (by positivity))
    have hsqrt_prod : (l₀ : ℝ) * Real.sqrt ((k : ℝ) / (l₀ : ℝ)) =
        Real.sqrt ((k : ℝ) * (l₀ : ℝ)) := by
      rw [Real.sqrt_div hk_pos.le, Real.sqrt_mul hk_pos.le]
      have hsq : Real.sqrt (l₀ : ℝ) * Real.sqrt (l₀ : ℝ) = (l₀ : ℝ) :=
        Real.mul_self_sqrt hl_pos.le
      have hsp : (0 : ℝ) < Real.sqrt (l₀ : ℝ) := Real.sqrt_pos.mpr hl_pos
      calc (l₀ : ℝ) * (Real.sqrt (k : ℝ) / Real.sqrt (l₀ : ℝ))
          = (Real.sqrt (l₀ : ℝ) * Real.sqrt (l₀ : ℝ)) *
              (Real.sqrt (k : ℝ) / Real.sqrt (l₀ : ℝ)) := by rw [hsq]
        _ = Real.sqrt (k : ℝ) * Real.sqrt (l₀ : ℝ) := by field_simp [hsp.ne']
    have hl_sqrt : (l₀ : ℝ) ≤ Real.sqrt ((k : ℝ) * (l₀ : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_sq hl_pos.le]
      apply Real.sqrt_le_sqrt
      have : (l₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : l₀ ≤ k)
      nlinarith
    have hkl_mono : Real.sqrt ((k : ℝ) * (l₀ : ℝ)) ≤ Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) :=
      Real.sqrt_le_sqrt (by gcongr; linarith)
    calc (Q.natDegree : ℝ)
        ≤ (l₀ : ℝ) / 150 * (6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ)) + 1) := hrm
      _ = 6 / 150 * ((l₀ : ℝ) * Real.sqrt ((k : ℝ) / (l₀ : ℝ))) + (l₀ : ℝ) / 150 := by ring
      _ = 6 / 150 * Real.sqrt ((k : ℝ) * (l₀ : ℝ)) + (l₀ : ℝ) / 150 := by rw [hsqrt_prod]
      _ ≤ 6 / 150 * Real.sqrt ((k : ℝ) * (l₀ : ℝ)) +
            Real.sqrt ((k : ℝ) * (l₀ : ℝ)) / 150 := by gcongr
      _ = (7 / 150 : ℝ) * Real.sqrt ((k : ℝ) * (l₀ : ℝ)) := by ring
      _ ≤ (1 / 18 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := by
          have : (0 : ℝ) ≤ Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := Real.sqrt_nonneg _
          nlinarith
  have hQ_eval : ∀ x : ℝ, ∀ θ : ℝ, Real.cos θ = 2 * x / (k : ℝ) - 1 →
      Q.eval x = cNorm * (((fejerPolyBase m).eval (Real.cos (θ - θ₀))) ^ r +
        ((fejerPolyBase m).eval (Real.cos (θ + θ₀))) ^ r) / 2 := by
    intro x θ hθ
    have hlin : (C (2 / (k : ℝ)) * X - 1).eval x = Real.cos θ := by simp [hθ]; ring
    rw [show Q.eval x = Q₁.eval (Real.cos θ) from by simp [Q, eval_comp, hlin]]
    simp only [Q₁, Q₀, eval_mul, eval_C]
    rw [← hθ₀_cos, eval_symmetrizeCheb_cos]
    simp only [basePow, eval_pow]
    ring
  have hcNorm_le : cNorm ≤ 2 := by
    dsimp only [cNorm]
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ r := by positivity
    linarith
  have hm_sq : 36 * (k : ℝ) / (l₀ : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hpow : (6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ))) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    have heq : (6 * Real.sqrt ((k : ℝ) / (l₀ : ℝ))) ^ 2 = 36 * (k : ℝ) / (l₀ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  have hfejer_of_gap : ∀ {α c : ℝ}, 0 < c → c * ((l₀ : ℝ) / (k : ℝ)) ≤ 1 - Real.cos α →
      (fejerPolyBase m).eval (Real.cos α) ≤ 2 / (36 * c) := by
    intro α c hc_pos hgap
    have hc_lt : Real.cos α < 1 := by
      have : 0 < c * ((l₀ : ℝ) / (k : ℝ)) := by positivity
      linarith
    refine (fejerPolyBase_eval_cos_le_div hm_pos hc_lt).trans ?_
    have hden_ge : 36 * c ≤ (m : ℝ) ^ 2 * (1 - Real.cos α) := by
      calc 36 * c = (36 * (k : ℝ) / (l₀ : ℝ)) * (c * ((l₀ : ℝ) / (k : ℝ))) := by
            field_simp [hl_pos.ne', hk_pos.ne']
        _ ≤ (m : ℝ) ^ 2 * (1 - Real.cos α) :=
            mul_le_mul hm_sq hgap (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
  have hcos_pair : ∀ θ θ₀ : ℝ,
      (1 - Real.cos (θ - θ₀)) * (1 - Real.cos (θ + θ₀)) = (Real.cos θ - Real.cos θ₀) ^ 2 ∧
      (1 - Real.cos (θ - θ₀)) + (1 - Real.cos (θ + θ₀)) = 2 * (1 - Real.cos θ * Real.cos θ₀) := by
    intro θ θ₀
    rw [Real.cos_sub, Real.cos_add]
    have htrig : Real.sin θ ^ 2 * Real.sin θ₀ ^ 2 =
        (1 - Real.cos θ ^ 2) * (1 - Real.cos θ₀ ^ 2) := by
      rw [Real.sin_sq, Real.sin_sq]
    constructor <;> nlinarith [htrig]
  have hQ_bound : ∀ x ∈ Icc (0 : ℝ) (k : ℝ), 0 ≤ Q.eval x ∧ Q.eval x ≤ 1 := by
    intro x hx
    let u : ℝ := 2 * x / (k : ℝ) - 1
    have hu_mem : u ∈ Icc (-1 : ℝ) 1 := by
      have h1 : 0 ≤ 2 * x / (k : ℝ) := div_nonneg (mul_nonneg (by norm_num) hx.1) hk_pos.le
      have h2 : 2 * x / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith [hx.2]
      dsimp only [u]; exact ⟨by linarith, by linarith⟩
    let θ : ℝ := Real.arccos u
    have hθ : Real.cos θ = 2 * x / (k : ℝ) - 1 := Real.cos_arccos hu_mem.1 hu_mem.2
    rw [hQ_eval x θ hθ]
    have hg1 : 0 ≤ (fejerPolyBase m).eval (Real.cos (θ - θ₀)) :=
      fejerPolyBase_eval_cos_nonneg hm_pos _
    have hg2 : 0 ≤ (fejerPolyBase m).eval (Real.cos (θ + θ₀)) :=
      fejerPolyBase_eval_cos_nonneg hm_pos _
    have hg1_le : (fejerPolyBase m).eval (Real.cos (θ - θ₀)) ≤ 1 :=
      fejerPolyBase_eval_cos_le_one hm_pos _
    have hg2_le : (fejerPolyBase m).eval (Real.cos (θ + θ₀)) ≤ 1 :=
      fejerPolyBase_eval_cos_le_one hm_pos _
    have hsum_2 : 2 * (l₀ : ℝ) / (k : ℝ) ≤ (1 - Real.cos (θ - θ₀)) + (1 - Real.cos (θ + θ₀)) := by
      rw [(hcos_pair θ θ₀).2, hθ, hθ₀_cos]
      change 2 * (l₀ : ℝ) / (k : ℝ) ≤ 2 * (1 - u * u₀)
      have h1u0 : 2 * (l₀ : ℝ) / (k : ℝ) ≤ 1 + u₀ := by
        have hk' : (2 : ℝ) * (l₀ : ℝ) ≤ (2 * (l₀ : ℝ) + 1) := by linarith
        have hu0_eq : 1 + u₀ = (2 * (l₀ : ℝ) + 1) / (k : ℝ) := by
          dsimp only [u₀, x₀]; ring
        rw [hu0_eq]; exact div_le_div_of_nonneg_right hk' hk_pos.le
      have huu0 : u * u₀ ≤ -u₀ := by nlinarith [hu_mem.1, hu₀_nonpos]
      have hnn : 0 ≤ 2 * (l₀ : ℝ) / (k : ℝ) := by positivity
      linarith
    have hmax_1 : (l₀ : ℝ) / (k : ℝ) ≤ max (1 - Real.cos (θ - θ₀)) (1 - Real.cos (θ + θ₀)) := by
      set A := 1 - Real.cos (θ - θ₀)
      set B := 1 - Real.cos (θ + θ₀)
      have hleA : A ≤ max A B := le_max_left A B
      have hleB : B ≤ max A B := le_max_right A B
      have hdiv : 2 * ((l₀ : ℝ) / (k : ℝ)) = 2 * (l₀ : ℝ) / (k : ℝ) := by ring
      linarith
    have hone_small : (fejerPolyBase m).eval (Real.cos (θ - θ₀)) ≤ 1 / 16 ∨
        (fejerPolyBase m).eval (Real.cos (θ + θ₀)) ≤ 1 / 16 := by
      have h16 : (2 : ℝ) / (36 * 1) ≤ 1 / 16 := by norm_num
      rcases le_or_gt (1 - Real.cos (θ - θ₀)) (1 - Real.cos (θ + θ₀)) with hle | hlt
      · right
        have hgap : (1 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ≤ 1 - Real.cos (θ + θ₀) := by
          linarith [max_eq_right hle]
        exact (hfejer_of_gap one_pos hgap).trans h16
      · left
        have hgap : (1 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ≤ 1 - Real.cos (θ - θ₀) := by
          linarith [max_eq_left hlt.le]
        exact (hfejer_of_gap one_pos hgap).trans h16
    have hpow_sum : ((fejerPolyBase m).eval (Real.cos (θ - θ₀))) ^ r +
        ((fejerPolyBase m).eval (Real.cos (θ + θ₀))) ^ r ≤ 1 + (1 / 16 : ℝ) ^ r := by
      rcases hone_small with h1 | h2
      · have hp1 : ((fejerPolyBase m).eval (Real.cos (θ - θ₀))) ^ r ≤ (1 / 16 : ℝ) ^ r :=
          pow_le_pow_left₀ hg1 h1 r
        have hp2 : ((fejerPolyBase m).eval (Real.cos (θ + θ₀))) ^ r ≤ 1 :=
          pow_le_one₀ hg2 hg2_le
        linarith
      · have hp1 : ((fejerPolyBase m).eval (Real.cos (θ - θ₀))) ^ r ≤ 1 :=
          pow_le_one₀ hg1 hg1_le
        have hp2 : ((fejerPolyBase m).eval (Real.cos (θ + θ₀))) ^ r ≤ (1 / 16 : ℝ) ^ r :=
          pow_le_pow_left₀ hg2 h2 r
        linarith
    constructor
    · positivity
    · calc cNorm * (((fejerPolyBase m).eval (Real.cos (θ - θ₀))) ^ r +
            ((fejerPolyBase m).eval (Real.cos (θ + θ₀))) ^ r) / 2
          ≤ cNorm * (1 + (1 / 16 : ℝ) ^ r) / 2 := by gcongr
        _ = 1 := by dsimp only [cNorm]; field_simp
  have hQ_tail : ∀ x ∈ Icc (0 : ℝ) (k : ℝ),
      x ≤ (l₀ : ℝ) / 9 ∨ (k : ℝ) - (l₀ : ℝ) / 9 ≤ x →
      Q.eval x ≤ 2 * (1 / 4 : ℝ) ^ r := by
    intro x hx htail
    let u : ℝ := 2 * x / (k : ℝ) - 1
    have hu_mem : u ∈ Icc (-1 : ℝ) 1 := by
      have h1 : 0 ≤ 2 * x / (k : ℝ) := div_nonneg (mul_nonneg (by norm_num) hx.1) hk_pos.le
      have h2 : 2 * x / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith [hx.2]
      dsimp only [u]; exact ⟨by linarith, by linarith⟩
    let θ : ℝ := Real.arccos u
    have hθ : Real.cos θ = 2 * x / (k : ℝ) - 1 := Real.cos_arccos hu_mem.1 hu_mem.2
    rw [hQ_eval x θ hθ]
    set A : ℝ := 1 - Real.cos (θ - θ₀)
    set B : ℝ := 1 - Real.cos (θ + θ₀)
    have hA_nn : 0 ≤ A := sub_nonneg.mpr (Real.cos_le_one _)
    have hB_nn : 0 ≤ B := sub_nonneg.mpr (Real.cos_le_one _)
    have hAB_mul : A * B = (u - u₀) ^ 2 := by
      have h1 := (hcos_pair θ θ₀).1
      rw [hθ, hθ₀_cos] at h1
      exact h1
    have hAB_add : A + B = 2 * (1 - u * u₀) := by
      have h1 := (hcos_pair θ θ₀).2
      rw [hθ, hθ₀_cos] at h1
      exact h1
    have hu_tail : u ≤ 2 * ((l₀ : ℝ) / 9) / (k : ℝ) - 1 ∨
        2 * ((k : ℝ) - (l₀ : ℝ) / 9) / (k : ℝ) - 1 ≤ u := by
      rcases htail with hx_l | hx_r
      · left; dsimp only [u]; gcongr
      · right; dsimp only [u]; gcongr
    have hmin_ge : (1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ≤ min A B :=
      trig_pair_min_ge hu_mem hu₀_mem hl hl_ge rfl hu_tail hA_nn hB_nn hAB_mul hAB_add
    have hg1_le : (fejerPolyBase m).eval (Real.cos (θ - θ₀)) ≤ 1 / 4 := by
      have hgap : (1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ≤ A := (min_le_left A B).trans' hmin_ge
      exact (hfejer_of_gap (by norm_num) hgap).trans (by norm_num)
    have hg2_le : (fejerPolyBase m).eval (Real.cos (θ + θ₀)) ≤ 1 / 4 := by
      have hgap : (1 / 4 : ℝ) * ((l₀ : ℝ) / (k : ℝ)) ≤ B := (min_le_right A B).trans' hmin_ge
      exact (hfejer_of_gap (by norm_num) hgap).trans (by norm_num)
    have hg1 : 0 ≤ (fejerPolyBase m).eval (Real.cos (θ - θ₀)) :=
      fejerPolyBase_eval_cos_nonneg hm_pos _
    have hg2 : 0 ≤ (fejerPolyBase m).eval (Real.cos (θ + θ₀)) :=
      fejerPolyBase_eval_cos_nonneg hm_pos _
    have hp1 : ((fejerPolyBase m).eval (Real.cos (θ - θ₀))) ^ r ≤ (1 / 4 : ℝ) ^ r :=
      pow_le_pow_left₀ hg1 hg1_le r
    have hp2 : ((fejerPolyBase m).eval (Real.cos (θ + θ₀))) ^ r ≤ (1 / 4 : ℝ) ^ r :=
      pow_le_pow_left₀ hg2 hg2_le r
    calc cNorm * (((fejerPolyBase m).eval (Real.cos (θ - θ₀))) ^ r +
            ((fejerPolyBase m).eval (Real.cos (θ + θ₀))) ^ r) / 2
        ≤ 2 * ((1 / 4 : ℝ) ^ r + (1 / 4 : ℝ) ^ r) / 2 := by gcongr
      _ = 2 * (1 / 4 : ℝ) ^ r := by ring
  have hQ_deriv_le : ∀ t ∈ Icc (l₀ : ℝ) ((l₀ + 1 : ℕ) : ℝ), |Q.derivative.eval t| ≤ 1 / 12 := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) (k : ℝ) :=
      ⟨by linarith [ht.1, show (0 : ℝ) ≤ (l₀ : ℝ) by positivity], by
      have : ((l₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : l₀ + 1 ≤ k)
      linarith [ht.2]⟩
    have hbern := bernstein_Icc (by omega : 0 < k) le_rfl (fun y hy ↦ by
      rw [abs_of_nonneg (hQ_bound y hy).1]; exact (hQ_bound y hy).2) ht_Icc
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
    have h1 := ((mul_le_mul_of_nonneg_right (mid_sqrt_ge hl hl_ge ht)
      (abs_nonneg _)).trans hbern).trans (by simpa only [mul_one] using hdegQ_real)
    have h2 : ((2 / 3 : ℝ) * |Q.derivative.eval t|) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) ≤
        (1 / 18 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := by linarith
    have h3 : (2 / 3 : ℝ) * |Q.derivative.eval t| ≤ 1 / 18 := le_of_mul_le_mul_right h2 hsqrt_pos
    linarith
  have hQx₀ : 16 / 17 ≤ Q.eval x₀ := by
    rw [hQ_eval x₀ θ₀ hθ₀_cos, sub_self, fejerPolyBase_eval_cos_zero hm_pos, one_pow]
    have hnn : 0 ≤ ((fejerPolyBase m).eval (Real.cos (θ₀ + θ₀))) ^ r :=
      pow_nonneg (fejerPolyBase_eval_cos_nonneg hm_pos _) r
    have hpow1 : (1 / 16 : ℝ) ^ r ≤ (1 / 16 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ r)
    have hcn : (16 / 17 : ℝ) ≤ cNorm / 2 := by
      dsimp only [cNorm]
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith [hpow1]
    nlinarith [show 0 ≤ cNorm by positivity]
  have hQl1 : (17 / 20 : ℝ) ≤ Q.eval ((l₀ + 1 : ℕ) : ℝ) := by
    have hlt : x₀ < ((l₀ + 1 : ℕ) : ℝ) := by dsimp only [x₀]; push_cast; linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Q.eval t)
      (fun t ↦ Q.derivative.eval t) hlt (fun t _ ↦ Q.continuousAt.continuousWithinAt)
      (fun t _ ↦ Q.hasDerivAt t)
    have hξ_Icc : ξ ∈ Icc (l₀ : ℝ) ((l₀ + 1 : ℕ) : ℝ) := ⟨by
      have : (l₀ : ℝ) ≤ x₀ := by dsimp only [x₀]; linarith
      linarith [hξ_mem.1], hξ_mem.2.le⟩
    have hslope := hQ_deriv_le ξ hξ_Icc
    have hdiff : Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval x₀ =
        Q.derivative.eval ξ * (((l₀ + 1 : ℕ) : ℝ) - x₀) := by
      rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hwidth : ((l₀ + 1 : ℕ) : ℝ) - x₀ = 1 / 2 := by dsimp only [x₀]; push_cast; ring
    have habs : |Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval x₀| ≤ 1 / 24 := by
      rw [hdiff, hwidth, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    linarith [(abs_le.mp habs).1]
  have hQdiff : |Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval (l₀ : ℝ)| ≤ 1 / 12 := by
    have hlt : (l₀ : ℝ) < ((l₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Q.eval t)
      (fun t ↦ Q.derivative.eval t) hlt (fun t _ ↦ Q.continuousAt.continuousWithinAt)
      (fun t _ ↦ Q.hasDerivAt t)
    have hsub1 : ((l₀ + 1 : ℕ) : ℝ) - (l₀ : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hξ_eq
    rw [← hξ_eq]
    exact hQ_deriv_le ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  exact ⟨Q, hdegQ_real, hQ_bound, hQ_tail, hQl1, hQdiff⟩

/-- **Paturi's approximation degree lower bound**: if a real polynomial `p` satisfies `|p(i)| ≤ 1`
at all integers `0, …, k` and `1/3 ≤ |p(l₀ + 1) - p(l₀)|` with `2 * l₀ + 1 ≤ k`, then
`√(k * (l₀ + 1)) / 2000 ≤ Polynomial.natDegree p`. -/
theorem paturi_degree_lower {k l₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k) {p : ℝ[X]}
    (hp : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1)
    (hjump : (1 / 3 : ℝ) ≤ |p.eval ((l₀ + 1 : ℕ) : ℝ) - p.eval (l₀ : ℝ)|) :
    Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) / 2000 ≤ (Polynomial.natDegree p : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hl_small : l₀ < 10 ^ 5
  · have hlt : (l₀ : ℝ) < ((l₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ p.eval t)
      (fun t ↦ p.derivative.eval t) hlt (fun t _ ↦ p.continuousAt.continuousWithinAt)
      (fun t _ ↦ p.hasDerivAt t)
    have hsub1 : ((l₀ + 1 : ℕ) : ℝ) - (l₀ : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hξ_eq
    have hξ_der : (1 / 3 : ℝ) ≤ |p.derivative.eval ξ| := by rwa [hξ_eq]
    have hξ_Icc : ξ ∈ Icc (0 : ℝ) (k : ℝ) := ⟨by
      have : (0 : ℝ) ≤ (l₀ : ℝ) := by positivity
      linarith [hξ_mem.1], by
      have : ((l₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : l₀ + 1 ≤ k)
      linarith [hξ_mem.2]⟩
    have hmarkov := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative (d := Polynomial.natDegree p)
      le_rfl (by omega : 0 < k) (fun i hi ↦ abs_le.mp (hp i hi)) hξ_Icc
      (by norm_num : (0 : ℝ) ≤ 1 / 3) hξ_der
    have hkd : (k : ℝ) ≤ 7 * (Polynomial.natDegree p : ℝ) ^ 2 := by linarith
    have hkl : (k : ℝ) * ((l₀ : ℝ) + 1) ≤ (2000 * (Polynomial.natDegree p : ℝ)) ^ 2 := by
      have hl1 : (l₀ : ℝ) + 1 ≤ 10 ^ 5 := by exact_mod_cast hl_small
      nlinarith
    rw [div_le_iff₀ (by norm_num)]
    rw [mul_comm (Polynomial.natDegree p : ℝ) 2000,
      ← Real.sqrt_sq (by positivity : 0 ≤ 2000 * (Polynomial.natDegree p : ℝ))]
    exact Real.sqrt_le_sqrt hkl
  push Not at hl_small
  have hl_ge : 10 ^ 5 ≤ l₀ := hl_small
  by_contra hcontra
  push Not at hcontra
  set d : ℕ := Polynomial.natDegree p
  have hd_bound : (d : ℝ) < Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) / 2000 := hcontra
  have hdsq : (d : ℝ) ^ 2 < (k : ℝ) * ((l₀ : ℝ) + 1) / 4000000 := by
    have h1 : 2000 * (d : ℝ) < Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := by linarith
    have hsq := sq_lt_sq' (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]) h1
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hk2d : 2 * d ≤ k := by
    have h2 : (2 * (d : ℝ)) ^ 2 < (k : ℝ) ^ 2 := by
      have hlk : ((l₀ : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast (by omega : l₀ + 1 ≤ k)
      nlinarith
    have h3 : 2 * (d : ℝ) < (k : ℝ) := by nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    exact_mod_cast h3.le
  have hcr : ∀ x ∈ Icc (0 : ℝ) (k : ℝ), |p.eval x| ≤ Real.exp ((l₀ : ℝ) / 200) := by
    intro x hx
    refine (abs_eval_le_exp_of_forall_nat hk2d le_rfl hp hx).trans (Real.exp_le_exp.mpr ?_)
    have h1 : 45 * (d : ℝ) ^ 2 / (k : ℝ) ≤ 45 * ((l₀ : ℝ) + 1) / 4000000 := by
      rw [div_le_iff₀ hk_pos]
      have : 45 * (d : ℝ) ^ 2 < 45 * ((k : ℝ) * ((l₀ : ℝ) + 1) / 4000000) := by linarith
      linarith
    have hl_real : (10 ^ 5 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl_ge
    linarith
  obtain ⟨Q, hdegQ_real, hQ_bound, hQ_tail, hQl1, hQdiff⟩ := exists_localization_poly hl hl_ge
  let r : ℕ := l₀ / 150
  have hr_ge_real : (l₀ : ℝ) / 150 - 1 ≤ (r : ℝ) := by
    have hdiv : l₀ < (r + 1) * 150 := by dsimp only [r]; omega
    have h1 : (l₀ : ℝ) < ((r : ℝ) + 1) * 150 := by exact_mod_cast hdiv
    linarith
  let R : ℝ[X] := p * Q
  have hdegR_real : (R.natDegree : ℝ) ≤ (1 / 17 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := by
    have hdegR : R.natDegree ≤ Polynomial.natDegree p + Q.natDegree := natDegree_mul_le
    have h1 : (R.natDegree : ℝ) ≤ (d : ℝ) + (Q.natDegree : ℝ) := by exact_mod_cast hdegR
    linarith
  have hR_tail : ∀ x ∈ Icc (0 : ℝ) (k : ℝ),
      x ≤ (l₀ : ℝ) / 9 ∨ (k : ℝ) - (l₀ : ℝ) / 9 ≤ x →
      |R.eval x| ≤ 1 := by
    intro x hx htail
    rw [show R.eval x = p.eval x * Q.eval x from by simp [R], abs_mul]
    have hQ0 : 0 ≤ Q.eval x := (hQ_bound x hx).1
    rw [abs_of_nonneg hQ0]
    have hcrx := hcr x hx
    have hqt := hQ_tail x hx htail
    have hq_exp : (1 / 4 : ℝ) ^ r ≤ Real.exp (-(r : ℝ)) := by
      have h4 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      calc (1 / 4 : ℝ) ^ r ≤ (Real.exp (-1)) ^ r := pow_le_pow_left₀ (by norm_num) h4 r
        _ = Real.exp ((r : ℝ) * (-1)) := (Real.exp_nat_mul (-1) r).symm
        _ = Real.exp (-(r : ℝ)) := by ring_nf
    calc |p.eval x| * Q.eval x
        ≤ Real.exp ((l₀ : ℝ) / 200) * (2 * Real.exp (-(r : ℝ))) := by
          gcongr; exact hqt.trans (by linarith [hq_exp])
      _ ≤ Real.exp ((l₀ : ℝ) / 200) * (Real.exp 1 * Real.exp (-(r : ℝ))) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          gcongr
      _ = Real.exp ((l₀ : ℝ) / 200 + 1 - (r : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := by
          refine Real.exp_le_exp.mpr ?_
          have hl_real : (10 ^ 5 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl_ge
          linarith
      _ = 1 := Real.exp_zero
  have hR_bound : ∀ x ∈ Icc (0 : ℝ) (k : ℝ), |R.eval x| ≤ 2 := by
    obtain ⟨x_m, hx_m_mem, hx_m_max⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := (k : ℝ))).exists_isMaxOn
        ⟨0, by simp⟩ (R.continuous.abs.continuousOn)
    have hmax_val : ∀ y ∈ Icc (0 : ℝ) (k : ℝ), |R.eval y| ≤ |R.eval x_m| :=
      fun y hy ↦ hx_m_max hy
    have hm_le2 : |R.eval x_m| ≤ 2 := by
      by_contra hm_gt2
      push Not at hm_gt2
      have hx_m_mid : (l₀ : ℝ) / 9 < x_m ∧ x_m < (k : ℝ) - (l₀ : ℝ) / 9 := by
        constructor <;> by_contra hle <;> push Not at hle
        · exact absurd (hR_tail x_m hx_m_mem (Or.inl hle)) (by linarith)
        · exact absurd (hR_tail x_m hx_m_mem (Or.inr hle)) (by linarith)
      let i₀ : ℕ := if x_m - (Nat.floor x_m : ℝ) ≤ 1 / 2 then Nat.floor x_m else Nat.floor x_m + 1
      have hi₀_k : i₀ ≤ k := by
        have hfl_lt : (Nat.floor x_m : ℝ) ≤ x_m := Nat.floor_le hx_m_mem.1
        have hlt1 : x_m < (k : ℝ) := by
          have : 0 < (l₀ : ℝ) / 9 := by positivity
          linarith [hx_m_mid.2]
        have hfl_lt_k : Nat.floor x_m < k := Nat.floor_lt hx_m_mem.1 |>.mpr hlt1
        dsimp only [i₀]; split_ifs <;> omega
      have hdist : |x_m - (i₀ : ℝ)| ≤ 1 / 2 := by
        have h1 : (Nat.floor x_m : ℝ) ≤ x_m := Nat.floor_le hx_m_mem.1
        have h2 : x_m < (Nat.floor x_m : ℝ) + 1 := Nat.lt_floor_add_one x_m
        dsimp only [i₀]
        split_ifs with hhalf
        · rw [abs_of_nonneg (by linarith)]; exact hhalf
        · push Not at hhalf
          push_cast
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hi₀_val : |R.eval (i₀ : ℝ)| ≤ 1 := by
        rw [show R.eval (i₀ : ℝ) = p.eval (i₀ : ℝ) * Q.eval (i₀ : ℝ) from by simp [R], abs_mul]
        have hi₀_Icc : (i₀ : ℝ) ∈ Icc (0 : ℝ) (k : ℝ) := ⟨by positivity, by exact_mod_cast hi₀_k⟩
        have hqi : |Q.eval (i₀ : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (hQ_bound _ hi₀_Icc).1]
          exact (hQ_bound _ hi₀_Icc).2
        have hpi := hp i₀ hi₀_k
        exact (mul_le_mul hpi hqi (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hderiv_seg : ∀ t ∈ Icc (min x_m (i₀ : ℝ)) (max x_m (i₀ : ℝ)),
          |R.derivative.eval t| ≤ |R.eval x_m| / 3 := by
        intro t ht
        have ht_mid : (l₀ : ℝ) / 10 ≤ t ∧ t ≤ (k : ℝ) - (l₀ : ℝ) / 10 := by
          have hl10 : 1 ≤ (l₀ : ℝ) / 9 - (l₀ : ℝ) / 10 := by
            have : (10 ^ 5 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl_ge
            linarith
          have h1 : x_m - 1 / 2 ≤ min x_m (i₀ : ℝ) :=
            le_min (by linarith) (by linarith [(abs_le.mp hdist).2])
          have h2 : max x_m (i₀ : ℝ) ≤ x_m + 1 / 2 :=
            max_le (by linarith) (by linarith [(abs_le.mp hdist).1])
          exact ⟨by linarith [hx_m_mid.1, h1, ht.1], by linarith [hx_m_mid.2, h2, ht.2]⟩
        have ht_Icc : t ∈ Icc (0 : ℝ) (k : ℝ) := by
          have hpos10 : 0 ≤ (l₀ : ℝ) / 10 := by positivity
          exact ⟨by linarith [ht_mid.1], by linarith [ht_mid.2]⟩
        have hbern := bernstein_Icc (by omega : 0 < k) le_rfl hmax_val ht_Icc
        have htk : (k : ℝ) * ((l₀ : ℝ) + 1) / 25 ≤ t * ((k : ℝ) - t) := by
          have hl_ge_r : (10 ^ 5 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast hl_ge
          have hk_le : 2 * (l₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hl
          have hquad : ((l₀ : ℝ) / 10) * ((k : ℝ) - (l₀ : ℝ) / 10) ≤ t * ((k : ℝ) - t) := by
            have hmul : 0 ≤ (t - (l₀ : ℝ) / 10) * (((k : ℝ) - (l₀ : ℝ) / 10) - t) :=
              mul_nonneg (sub_nonneg.mpr ht_mid.1) (sub_nonneg.mpr ht_mid.2)
            linarith
          have h2 : (k : ℝ) * (19 / 20) ≤ (k : ℝ) - (l₀ : ℝ) / 10 := by linarith
          have h3 : ((l₀ : ℝ) / 10) * ((k : ℝ) * (19 / 20)) ≤
              ((l₀ : ℝ) / 10) * ((k : ℝ) - (l₀ : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have h4 : (k : ℝ) * ((l₀ : ℝ) + 1) / 25 ≤ ((l₀ : ℝ) / 10) * ((k : ℝ) * (19 / 20)) := by
            nlinarith [hk_pos]
          exact h4.trans (h3.trans hquad)
        have hsqrt_ge : (1 / 5 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) ≤
            Real.sqrt (t * ((k : ℝ) - t)) := by
          rw [show (1 / 5 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) =
            Real.sqrt ((1 / 5 : ℝ) ^ 2 * ((k : ℝ) * ((l₀ : ℝ) + 1))) from by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]]
          apply Real.sqrt_le_sqrt
          linarith
        have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) :=
          Real.sqrt_pos.mpr (by positivity)
        have hcomb : ((1 / 5 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))) * |R.derivative.eval t| ≤
            ((1 / 17 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))) * |R.eval x_m| := by
          calc ((1 / 5 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))) * |R.derivative.eval t|
              ≤ Real.sqrt (t * ((k : ℝ) - t)) * |R.derivative.eval t| :=
                mul_le_mul_of_nonneg_right hsqrt_ge (abs_nonneg _)
            _ ≤ (R.natDegree : ℝ) * |R.eval x_m| := hbern
            _ ≤ ((1 / 17 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))) * |R.eval x_m| :=
                mul_le_mul_of_nonneg_right hdegR_real (abs_nonneg _)
        have hcancel : (1 / 5 : ℝ) * |R.derivative.eval t| ≤ (1 / 17 : ℝ) * |R.eval x_m| :=
          le_of_mul_le_mul_right (by linarith : (1 / 5 * |R.derivative.eval t|) *
            Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) ≤
            (1 / 17 * |R.eval x_m|) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))) hsqrt_pos
        linarith
      have hdiff_le : |R.eval x_m - R.eval (i₀ : ℝ)| ≤ |R.eval x_m| / 6 := by
        rcases lt_trichotomy x_m (i₀ : ℝ) with hlt | heq | hgt
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ R.eval t)
            (fun t ↦ R.derivative.eval t) hlt (fun t _ ↦ R.continuousAt.continuousWithinAt)
            (fun t _ ↦ R.hasDerivAt t)
          have hξ_seg : ξ ∈ Icc (min x_m (i₀ : ℝ)) (max x_m (i₀ : ℝ)) := by
            rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨hξ_mem.1.le, hξ_mem.2.le⟩
          have hd_ξ := hderiv_seg ξ hξ_seg
          have hsub : R.eval (i₀ : ℝ) - R.eval x_m = R.derivative.eval ξ * ((i₀ : ℝ) - x_m) := by
            rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
          have habs_sub : |R.eval x_m - R.eval (i₀ : ℝ)| = |R.eval (i₀ : ℝ) - R.eval x_m| :=
            abs_sub_comm _ _
          rw [habs_sub, hsub, abs_mul, abs_sub_comm (i₀ : ℝ) x_m]
          calc |R.derivative.eval ξ| * |x_m - (i₀ : ℝ)|
              ≤ (|R.eval x_m| / 3) * (1 / 2) := mul_le_mul hd_ξ hdist (abs_nonneg _) (by positivity)
            _ = |R.eval x_m| / 6 := by ring
        · rw [heq, sub_self, abs_zero]; positivity
        · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ R.eval t)
            (fun t ↦ R.derivative.eval t) hgt (fun t _ ↦ R.continuousAt.continuousWithinAt)
            (fun t _ ↦ R.hasDerivAt t)
          have hξ_seg : ξ ∈ Icc (min x_m (i₀ : ℝ)) (max x_m (i₀ : ℝ)) := by
            rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨hξ_mem.1.le, hξ_mem.2.le⟩
          have hd_ξ := hderiv_seg ξ hξ_seg
          have hsub : R.eval x_m - R.eval (i₀ : ℝ) = R.derivative.eval ξ * (x_m - (i₀ : ℝ)) := by
            rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
          rw [hsub, abs_mul]
          calc |R.derivative.eval ξ| * |x_m - (i₀ : ℝ)|
              ≤ (|R.eval x_m| / 3) * (1 / 2) := mul_le_mul hd_ξ hdist (abs_nonneg _) (by positivity)
            _ = |R.eval x_m| / 6 := by ring
      have htri : |R.eval x_m| ≤ |R.eval x_m - R.eval (i₀ : ℝ)| + |R.eval (i₀ : ℝ)| := by
        simpa using abs_add_le (R.eval x_m - R.eval (i₀ : ℝ)) (R.eval (i₀ : ℝ))
      linarith
    intro y hy
    exact (hmax_val y hy).trans hm_le2
  have hR_jump : (1 / 5 : ℝ) ≤ |R.eval ((l₀ + 1 : ℕ) : ℝ) - R.eval (l₀ : ℝ)| := by
    have hid' : (p.eval ((l₀ + 1 : ℕ) : ℝ) - p.eval (l₀ : ℝ)) * Q.eval ((l₀ + 1 : ℕ) : ℝ) =
        (R.eval ((l₀ + 1 : ℕ) : ℝ) - R.eval (l₀ : ℝ)) -
          p.eval (l₀ : ℝ) * (Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval (l₀ : ℝ)) := by
      simp only [R, eval_mul]; ring
    have htri : |p.eval ((l₀ + 1 : ℕ) : ℝ) - p.eval (l₀ : ℝ)| * Q.eval ((l₀ + 1 : ℕ) : ℝ) ≤
        |R.eval ((l₀ + 1 : ℕ) : ℝ) - R.eval (l₀ : ℝ)| +
          |p.eval (l₀ : ℝ) * (Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval (l₀ : ℝ))| := by
      have hle := abs_sub (R.eval ((l₀ + 1 : ℕ) : ℝ) - R.eval (l₀ : ℝ))
        (p.eval (l₀ : ℝ) * (Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval (l₀ : ℝ)))
      rw [← hid', abs_mul, abs_of_nonneg (by linarith [hQl1] : 0 ≤
        Q.eval ((l₀ + 1 : ℕ) : ℝ))] at hle
      exact hle
    have h1 : (1 / 3 : ℝ) * (17 / 20 : ℝ) ≤
        |p.eval ((l₀ + 1 : ℕ) : ℝ) - p.eval (l₀ : ℝ)| * Q.eval ((l₀ + 1 : ℕ) : ℝ) := by
      gcongr
    have h2 : |p.eval (l₀ : ℝ) * (Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval (l₀ : ℝ))| ≤ 1 / 12 := by
      rw [abs_mul]
      have hp0 := hp l₀ (by omega)
      calc |p.eval (l₀ : ℝ)| * |Q.eval ((l₀ + 1 : ℕ) : ℝ) - Q.eval (l₀ : ℝ)|
          ≤ 1 * (1 / 12) := mul_le_mul hp0 hQdiff (abs_nonneg _) (by positivity)
        _ = 1 / 12 := one_mul _
    linarith
  have hR_deriv : |R.eval ((l₀ + 1 : ℕ) : ℝ) - R.eval (l₀ : ℝ)| ≤ 3 / 17 := by
    have hlt : (l₀ : ℝ) < ((l₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ R.eval t)
      (fun t ↦ R.derivative.eval t) hlt (fun t _ ↦ R.continuousAt.continuousWithinAt)
      (fun t _ ↦ R.hasDerivAt t)
    have hsub1 : ((l₀ + 1 : ℕ) : ℝ) - (l₀ : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hξ_eq
    rw [← hξ_eq]
    have hξ_Icc : ξ ∈ Icc (0 : ℝ) (k : ℝ) := by
      have hl0_nn : (0 : ℝ) ≤ (l₀ : ℝ) := by positivity
      have hk_ge : ((l₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : l₀ + 1 ≤ k)
      exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
    have hbern := bernstein_Icc (by omega : 0 < k) le_rfl hR_bound hξ_Icc
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
    have h1 := (mul_le_mul_of_nonneg_right (mid_sqrt_ge hl hl_ge ⟨hξ_mem.1.le, hξ_mem.2.le⟩)
      (abs_nonneg _)).trans hbern
    have h2 : ((2 / 3 : ℝ) * |R.derivative.eval ξ|) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) ≤
        ((2 / 17 : ℝ)) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := by
      calc ((2 / 3 : ℝ) * |R.derivative.eval ξ|) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))
          ≤ (R.natDegree : ℝ) * 2 := by linarith
        _ ≤ ((1 / 17 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1))) * 2 := by gcongr
        _ = (2 / 17 : ℝ) * Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) := by ring
    have h3 : (2 / 3 : ℝ) * |R.derivative.eval ξ| ≤ 2 / 17 := le_of_mul_le_mul_right h2 hsqrt_pos
    linarith
  linarith

/-! ### Part 3: Hahn–Banach Dual Witness via Minsky–Papert Symmetrization -/

private lemma exists_bitstring_weight_eq {k w : ℕ} (hw : w ≤ k) :
    ∃ z : BitString k, weight z = w := by
  have hpos : 0 < #{z : BitString k | weight z = w} := by
    rw [card_filter_weight_eq]
    exact Nat.choose_pos (by simpa using hw)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  exact ⟨z, (Finset.mem_filter.mp hz).2⟩

/-- **Paturi dual witness**: whenever `2 * l₀ + 1 ≤ k` and `d₀ < √(k * (l₀ + 1)) / 2000`, there
exists a real dual function `ψ : BitString k → ℝ` with `∑ z, |ψ z| = 1`, orthogonal to every
function of degree at most `d₀`, and satisfying `1 / 7 < ∑ z, ψ z * h z` for all `h` with
`‖h‖_∞ ≤ 1`, `h(z) ≤ -1/3` on weight `l₀`, and `h(z) ≥ 1/3` on weight `l₀ + 1`. -/
theorem exists_paturi_dual_witness {k l₀ d₀ : ℕ} (hl : 2 * l₀ + 1 ≤ k)
    (hd : (d₀ : ℝ) < Real.sqrt ((k : ℝ) * ((l₀ : ℝ) + 1)) / 2000) :
    ∃ ψ : BitString k → ℝ,
      (∑ z : BitString k, |ψ z| = 1) ∧
      (∀ g ∈ lowDegree ℝ (Fin k) d₀, ∑ z : BitString k, ψ z * g z = 0) ∧
      (∀ h : BitString k → ℝ,
        (∀ z, |h z| ≤ 1) →
        (∀ z, weight z = l₀ → h z ≤ -(1 / 3 : ℝ)) →
        (∀ z, weight z = l₀ + 1 → (1 / 3 : ℝ) ≤ h z) →
        (1 / 7 : ℝ) < ∑ z : BitString k, ψ z * h z) := by
  let E := BitString k → ℝ
  let K : Set E := { h | (∀ z, |h z| ≤ 1) ∧
    (∀ z, weight z = l₀ → h z ≤ -(1 / 6 : ℝ)) ∧
    (∀ z, weight z = l₀ + 1 → (1 / 6 : ℝ) ≤ h z) }
  let L : Set E := (lowDegree ℝ (Fin k) d₀ : Set E)
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · calc |(a • x + b • y) z| = |a * x z + b * y z| := rfl
        _ ≤ |a * x z| + |b * y z| := abs_add_le _ _
        _ = a * |x z| + b * |y z| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by
            gcongr
            · exact hx.1 z
            · exact hy.1 z
        _ = 1 := by linarith
    · change a * x z + b * y z ≤ -(1 / 6 : ℝ)
      nlinarith [hx.2.1 z hz, hy.2.1 z hz]
    · change (1 / 6 : ℝ) ≤ a * x z + b * y z
      nlinarith [hx.2.2 z hz, hy.2.2 z hz]
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { h : E | ∀ z, |h z| ≤ 1 } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun z ↦ isClosed_le (continuous_apply z).abs continuous_const
    have h2 : IsClosed { h : E | ∀ z, weight z = l₀ → h z ≤ -(1 / 6 : ℝ) } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_apply z) continuous_const
    have h3 : IsClosed { h : E | ∀ z, weight z = l₀ + 1 → (1 / 6 : ℝ) ≤ h z } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
          isClosed_le continuous_const (continuous_apply z)
    have hK_eq : K = { h : E | ∀ z, |h z| ≤ 1 } ∩
        ({ h : E | ∀ z, weight z = l₀ → h z ≤ -(1 / 6 : ℝ) } ∩
          { h : E | ∀ z, weight z = l₀ + 1 → (1 / 6 : ℝ) ≤ h z }) := by
      ext h; simp [K]
    rw [hK_eq]
    exact h1.inter (h2.inter h3)
  have hK_sub_ball : K ⊆ Metric.closedBall (0 : E) 1 := by
    intro h hh
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun z ↦ by simpa [Real.norm_eq_abs] using hh.1 z
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset hK_closed hK_sub_ball
  have hL_conv : Convex ℝ L := (lowDegree ℝ (Fin k) d₀).convex
  have hL_closed : IsClosed L := (lowDegree ℝ (Fin k) d₀).isClosed_of_finiteDimensional
  have hdisj : Disjoint K L := by
    rw [Set.disjoint_left]
    intro g hgK hgL
    obtain ⟨p, hp_deg, hp_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hgL
    have hp_bound : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1 := by
      intro i hi
      rw [hp_eval i (by simpa using hi)]
      have hne : ({z : BitString k | weight z = i} : Finset (BitString k)).Nonempty := by
        obtain ⟨z, hz⟩ := exists_bitstring_weight_eq hi
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      rw [layerAverage, expect_eq_sum_div_card]
      rw [abs_div, Nat.abs_cast, div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z ∈ {z : BitString k | weight z = i}, |g z|
          ≤ ∑ _z ∈ {z : BitString k | weight z = i}, (1 : ℝ) :=
            Finset.sum_le_sum fun z _ ↦ hgK.1 z
        _ = _ := by simp
    have hpl0 : p.eval (l₀ : ℝ) ≤ -(1 / 6 : ℝ) := by
      rw [hp_eval l₀ (by simpa using (by omega : l₀ ≤ k)), layerAverage, expect_eq_sum_div_card]
      have hne : ({z : BitString k | weight z = l₀} : Finset (BitString k)).Nonempty := by
        obtain ⟨z, hz⟩ := exists_bitstring_weight_eq (by omega : l₀ ≤ k)
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))]
      calc ∑ z ∈ {z : BitString k | weight z = l₀}, g z
          ≤ ∑ _z ∈ {z : BitString k | weight z = l₀}, -(1 / 6 : ℝ) :=
            Finset.sum_le_sum fun z hz ↦ hgK.2.1 z (Finset.mem_filter.mp hz).2
        _ = _ := by simp; ring
    have hpl1 : (1 / 6 : ℝ) ≤ p.eval ((l₀ + 1 : ℕ) : ℝ) := by
      rw [hp_eval (l₀ + 1) (by simpa using (by omega : l₀ + 1 ≤ k)), layerAverage,
        expect_eq_sum_div_card]
      have hne : ({z : BitString k | weight z = l₀ + 1} : Finset (BitString k)).Nonempty := by
        obtain ⟨z, hz⟩ := exists_bitstring_weight_eq (by omega : l₀ + 1 ≤ k)
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))]
      calc (1 / 6 : ℝ) * (#{z : BitString k | weight z = l₀ + 1} : ℝ)
          = ∑ _z ∈ {z : BitString k | weight z = l₀ + 1}, (1 / 6 : ℝ) := by simp; ring
        _ ≤ ∑ z ∈ {z : BitString k | weight z = l₀ + 1}, g z :=
            Finset.sum_le_sum fun z hz ↦ hgK.2.2 z (Finset.mem_filter.mp hz).2
    have hjump : (1 / 3 : ℝ) ≤ |p.eval ((l₀ + 1 : ℕ) : ℝ) - p.eval (l₀ : ℝ)| := by
      have : (1 / 3 : ℝ) ≤ p.eval ((l₀ + 1 : ℕ) : ℝ) - p.eval (l₀ : ℝ) := by linarith
      exact this.trans (le_abs_self _)
    have hdeg_ge := paturi_degree_lower hl hp_bound hjump
    have : (Polynomial.natDegree p : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hp_deg
    linarith
  obtain ⟨f, u, v, hfK, huv, hfL⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hL_conv hL_closed hdisj
  have h0L : (0 : E) ∈ L := (lowDegree ℝ (Fin k) d₀).zero_mem
  have hv_neg : v < 0 := by simpa using hfL 0 h0L
  have hL_zero : ∀ g ∈ L, f g = 0 := by
    intro g hg
    by_contra hne
    let t : ℝ := (v - 1) / f g
    have htg : t • g ∈ L := (lowDegree ℝ (Fin k) d₀).smul_mem t hg
    have hlt := hfL (t • g) htg
    rw [map_smul, smul_eq_mul] at hlt
    have hmul : t * f g = v - 1 := div_mul_cancel₀ _ hne
    linarith
  let φ : BitString k → ℝ := fun z ↦ -(f (Pi.single z 1))
  have hφ_eval : ∀ x : E, -(f x) = ∑ z : BitString k, φ z * x z := by
    intro x
    have hx : x = ∑ z : BitString k, x z • Pi.single z (1 : ℝ) := by
      ext z
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    dsimp only [φ]
    ring
  have hK_pos : ∀ h ∈ K, 0 < ∑ z : BitString k, φ z * h z := by
    intro h hh
    rw [← hφ_eval]
    linarith [hfK h hh]
  let h₀ : E := fun z ↦ if weight z = l₀ then -1 else if weight z = l₀ + 1 then 1 else 0
  have hh₀_mem : h₀ ∈ K := ⟨fun z ↦ by dsimp only [h₀]; split_ifs <;> norm_num,
    fun z hz ↦ by dsimp only [h₀]; simp only [hz, ↓reduceIte]; norm_num,
    fun z hz ↦ by
      dsimp only [h₀]
      simp only [hz, ↓reduceIte]
      split_ifs with hne
      · exfalso; omega
      · norm_num⟩
  have hnorm_pos : 0 < ∑ z : BitString k, |φ z| := by
    have hlt : 0 < ∑ z : BitString k, φ z * h₀ z := hK_pos h₀ hh₀_mem
    have hle : ∑ z : BitString k, φ z * h₀ z ≤ ∑ z : BitString k, |φ z| := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have h1 : φ z * h₀ z ≤ |φ z * h₀ z| := le_abs_self _
      have h2 : |φ z * h₀ z| ≤ |φ z| * 1 := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hh₀_mem.1 z) (abs_nonneg _)
      linarith
    linarith
  let N : ℝ := ∑ z : BitString k, |φ z|
  refine ⟨fun z ↦ φ z / N, ?_, ?_, ?_⟩
  · have : ∑ z : BitString k, |φ z / N| = (∑ z : BitString k, |φ z|) / N := by
      simp_rw [abs_div, abs_of_pos (show 0 < N from hnorm_pos), ← Finset.sum_div]
    rw [this, div_self hnorm_pos.ne']
  · intro g hg
    have hfg : ∑ z : BitString k, φ z * g z = 0 := by
      rw [← hφ_eval, hL_zero g hg, neg_zero]
    have heq : ∑ z : BitString k, (φ z / N) * g z = (∑ z : BitString k, φ z * g z) / N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [heq, hfg, zero_div]
  · intro h hh1 hh2 hh3
    let ψ : BitString k → ℝ := fun z ↦ φ z / N
    let s : BitString k → ℝ := fun z ↦ if 0 ≤ ψ z then 1 else -1
    let h' : E := fun z ↦ (7 / 8 : ℝ) * h z - (1 / 8 : ℝ) * s z
    have hh'_mem : h' ∈ K := by
      refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · have hs1 : |s z| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        dsimp only [h']
        calc |(7 / 8 : ℝ) * h z - (1 / 8 : ℝ) * s z|
            ≤ |(7 / 8 : ℝ) * h z| + |(1 / 8 : ℝ) * s z| := abs_sub _ _
          _ = (7 / 8 : ℝ) * |h z| + (1 / 8 : ℝ) * |s z| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
          _ ≤ (7 / 8 : ℝ) * 1 + (1 / 8 : ℝ) * 1 := by
              gcongr
              · exact hh1 z
              · linarith
          _ = 1 := by norm_num
      · have hs_le : -1 ≤ s z := by dsimp only [s]; split_ifs <;> norm_num
        dsimp only [h']; linarith [hh2 z hz]
      · have hs_ge : s z ≤ 1 := by dsimp only [s]; split_ifs <;> norm_num
        dsimp only [h']; linarith [hh3 z hz]
    have hpos' : 0 < ∑ z : BitString k, φ z * h' z := hK_pos h' hh'_mem
    have hpos_div : 0 < ∑ z : BitString k, ψ z * h' z := by
      have : ∑ z : BitString k, ψ z * h' z = (∑ z : BitString k, φ z * h' z) / N := by
        dsimp only [ψ]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ ↦ by ring
      rw [this]; exact div_pos hpos' hnorm_pos
    have hnorm_ψ : ∑ z : BitString k, |ψ z| = 1 := by
      have : ∑ z : BitString k, |φ z / N| = (∑ z : BitString k, |φ z|) / N := by
        simp_rw [abs_div, abs_of_pos (show 0 < N from hnorm_pos), ← Finset.sum_div]
      exact this.trans (div_self hnorm_pos.ne')
    have hsum_s : ∑ z : BitString k, ψ z * s z = 1 := by
      rw [← hnorm_ψ]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [s]
      split_ifs with hz
      · rw [mul_one, abs_of_nonneg hz]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hz)]
    have hexpand : ∑ z : BitString k, ψ z * h' z =
        (7 / 8 : ℝ) * ∑ z : BitString k, ψ z * h z -
          (1 / 8 : ℝ) * ∑ z : BitString k, ψ z * s z := by
      have h1 : ∀ z : BitString k, ψ z * h' z =
        (7 / 8 : ℝ) * (ψ z * h z) - (1 / 8 : ℝ) * (ψ z * s z) :=
        fun z ↦ by dsimp only [h']; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexpand, hsum_s, mul_one] at hpos_div
    linarith

end Papers.lipics_stacs_2024_39

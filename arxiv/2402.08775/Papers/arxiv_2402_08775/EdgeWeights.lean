module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Defs
public import Papers.arxiv_2402_08775.FractionalLower
public import Papers.arxiv_2402_08775.EdgeWeightsGrid
public import Papers.arxiv_2402_08775.EdgeWeightsDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Weighted Fractional Online Hypergraph Matching with Free Disposal

This module formalizes the continuous dual Claim (`main.tex:707-713`), Theorem `thm:edge_weights`
(`main.tex:667-673`), and the counterexample to the literal `≤ 1` stopping condition printed in
Algorithm 2 (`main.tex:653-654`) of Thorben Tröbst and Rajan Udwani, *Almost Tight Bounds for
Online Hypergraph Matching* (`arXiv:2402.08775`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_08775.weightedWfError`: explicit non-negative `o(1)` error function for
  Theorem `thm:edge_weights`.

## Main results

* `Papers.arxiv_2402_08775.weighted_primal_dual_claim` (Claim, `main.tex:707-713`): continuous
  dual edge bound `u_e + ∑_{i ∈ e} r_i ≥ w_e * (1 - 1 / ln k) / (ln k + ln(ln k))`.
* `Papers.arxiv_2402_08775.thm_edge_weights` (`thm:edge_weights`, `main.tex:667-673`): existence
  of a non-negative `f(k) → 0` such that Algorithm 2 (`weightedWaterFillingAlg V k`) is
  `(1 - f(k)) / ln(k)`-competitive for online fractional weighted `k`-uniform hypergraph matching
  with free disposal for all `k ≥ 2`.
* `Papers.arxiv_2402_08775.weighted_wf_literal_threshold_counterexample`: compiling witness that
  the literal `≤ 1` stopping threshold in `main.tex:653-654` rejects a single `k`-uniform edge of
  weight `2 ln k`.
-/

public section

namespace Papers.arxiv_2402_08775

open MeasureTheory

section MainResults

/-- **Claim (`main.tex:707-713`)**: in the continuous primal-dual analysis of Algorithm 2, any
non-negative edge utility `u_e` and vertex revenues `r_i` satisfying the dual inequalities
`main.tex:721` and `main.tex:725-728` obey
`u_e + ∑_{i ∈ e} r_i ≥ w_e * (1 - 1 / ln k) / (ln k + ln(ln k))`. -/
theorem weighted_primal_dual_claim {V : Type*} {k : ℕ} (hk : 3 ≤ k)
    {e : Finset V} (hcard : e.card ≤ k) {w_e : ℝ} (hw : 0 ≤ w_e)
    {f : V → ℝ → ℝ} {u_e : ℝ} {r : V → ℝ}
    (hu_nn : 0 ≤ u_e)
    (hu_ge : w_e - ∑ i ∈ e, ∫ t in (0 : ℝ)..w_e, (wfBase k) ^ (f i t - 1) ≤ u_e)
    (hr_ge : ∀ i ∈ e,
      ∫ t in (0 : ℝ)..w_e,
        ((wfBase k) ^ (f i t - 1) - (wfBase k) ^ (-1 : ℝ)) / Real.log (wfBase k) ≤ r i)
    (hint : ∀ i ∈ e, IntervalIntegrable (fun t ↦ (wfBase k) ^ (f i t - 1)) volume 0 w_e) :
    w_e * ((1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) ≤
      u_e + ∑ i ∈ e, r i := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog
  have hL1 : 1 < Real.log (wfBase k) := one_lt_log_wfBase hk
  have hLpos : 0 < Real.log (wfBase k) := lt_trans zero_lt_one hL1
  set Q := ∑ i ∈ e, ∫ t in (0 : ℝ)..w_e, (wfBase k) ^ (f i t - 1)
  have hrev_sum : (Q - (e.card : ℝ) * w_e * (wfBase k) ^ (-1 : ℝ)) / Real.log (wfBase k) ≤
      ∑ i ∈ e, r i := by
    have hterm : ∀ i ∈ e,
        ((∫ t in (0 : ℝ)..w_e, (wfBase k) ^ (f i t - 1)) - w_e * (wfBase k) ^ (-1 : ℝ)) /
          Real.log (wfBase k) ≤ r i := by
      intro i hi
      have hsub := intervalIntegral.integral_sub (hint i hi)
        (intervalIntegrable_const (c := (wfBase k) ^ (-1 : ℝ)))
      have hdiv := intervalIntegral.integral_div (Real.log (wfBase k))
        (fun t ↦ (wfBase k) ^ (f i t - 1) - (wfBase k) ^ (-1 : ℝ)) (a := 0) (b := w_e) (μ := volume)
      have hconst : (∫ _t in (0 : ℝ)..w_e, (wfBase k) ^ (-1 : ℝ)) =
          w_e * (wfBase k) ^ (-1 : ℝ) := by
        simp [intervalIntegral.integral_const]
      have heq : (∫ t in (0 : ℝ)..w_e,
          ((wfBase k) ^ (f i t - 1) - (wfBase k) ^ (-1 : ℝ)) / Real.log (wfBase k)) =
          ((∫ t in (0 : ℝ)..w_e, (wfBase k) ^ (f i t - 1)) - w_e * (wfBase k) ^ (-1 : ℝ)) /
            Real.log (wfBase k) := by
        rw [hdiv, hsub, hconst]
      linarith [hr_ge i hi]
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    simpa [Q, mul_assoc] using hsum
  have hcard_bound : (e.card : ℝ) * w_e * (wfBase k) ^ (-1 : ℝ) ≤ w_e / Real.log (k : ℝ) := by
    have hcardR : (e.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
    have h1 : (e.card : ℝ) * w_e * (wfBase k) ^ (-1 : ℝ) ≤
        (k : ℝ) * w_e * (wfBase k) ^ (-1 : ℝ) := by
      have hnn : 0 ≤ w_e * (wfBase k) ^ (-1 : ℝ) :=
        mul_nonneg hw (Real.rpow_pos_of_pos (wfBase_pos hk) _).le
      have := mul_le_mul_of_nonneg_right hcardR hnn
      linarith
    have h2 : (k : ℝ) * w_e * (wfBase k) ^ (-1 : ℝ) = w_e / Real.log (k : ℝ) := by
      rw [Real.rpow_neg_one, wfBase_eq]
      field_simp [hkpos.ne', hlogpos.ne']
    linarith
  have hrev_Q : (Q - w_e / Real.log (k : ℝ)) / Real.log (wfBase k) ≤ ∑ i ∈ e, r i :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hLpos.le) hrev_sum
  have hrhs_eq :
      w_e * ((1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) =
        (w_e - w_e / Real.log (k : ℝ)) / Real.log (wfBase k) := by
    rw [log_wfBase hk]
    ring
  rw [hrhs_eq]
  by_cases hQ : Q ≤ w_e
  · have hdiff : 0 ≤ (w_e - Q) * (1 - 1 / Real.log (wfBase k)) := by
      have h1 : 1 / Real.log (wfBase k) ≤ 1 := (div_le_one hLpos).mpr hL1.le
      exact mul_nonneg (by linarith) (by linarith)
    have hident :
        (w_e - Q) + (Q - w_e / Real.log (k : ℝ)) / Real.log (wfBase k) =
          (w_e - w_e / Real.log (k : ℝ)) / Real.log (wfBase k) +
            (w_e - Q) * (1 - 1 / Real.log (wfBase k)) := by
      field_simp [hLpos.ne']
      ring
    linarith
  · have hQgt : w_e < Q := not_le.mp hQ
    have h1 : (w_e - w_e / Real.log (k : ℝ)) / Real.log (wfBase k) ≤
        (Q - w_e / Real.log (k : ℝ)) / Real.log (wfBase k) :=
      div_le_div_of_nonneg_right (by linarith) hLpos.le
    linarith

/-- Explicit non-negative `o(1)` error function for Theorem `thm:edge_weights`:
`weightedWfError k = wfError k + (2 / k) * (1 - wfError k)` for `k ≥ 3`, and `1` for `k < 3`. -/
noncomputable def weightedWfError (k : ℕ) : ℝ :=
  if 3 ≤ k then
    wfError k + (2 / (k : ℝ)) * (1 - wfError k)
  else 1

/-- `weightedWfError` is a non-negative `o(1)` function (`AsymptoticError weightedWfError`). -/
theorem asymptoticError_weightedWfError : AsymptoticError weightedWfError := by
  have hwf := asymptoticError_iff.mp asymptoticError_wfError
  rw [asymptoticError_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · unfold weightedWfError
    split_ifs with hk
    · have hwf_le1 : wfError k ≤ 1 := wfError_le_one k
      have hwf_nn := hwf.1 k
      have hk_nn : 0 ≤ 2 / (k : ℝ) := by positivity
      have : 0 ≤ (2 / (k : ℝ)) * (1 - wfError k) := mul_nonneg hk_nn (by linarith)
      linarith
    · exact zero_le_one
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hwf.2) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε)
    refine ⟨max 3 (max N₁ N₂), fun k hk ↦ ?_⟩
    have hk3 : 3 ≤ k := le_trans (le_max_left _ _) hk
    have hkN₁ : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hkN₂ : N₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hwf_lt : wfError k < ε / 2 := by
      have h := hN₁ k hkN₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hwf.1 k)] at h
      exact h
    have h2k_lt : 2 / (k : ℝ) < ε / 2 := by
      have hgt : 4 / ε < (k : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hkN₂)
      have hmul : 4 < ε * (k : ℝ) := by
        have := (div_lt_iff₀ hε).mp hgt
        linarith
      rw [div_lt_iff₀ hkpos]
      linarith
    have hwf_nn := hwf.1 k
    have hwf_le1 : wfError k ≤ 1 := wfError_le_one k
    have hval_nn : 0 ≤ weightedWfError k := by
      simp only [weightedWfError, hk3, ↓reduceIte]
      have : 0 ≤ (2 / (k : ℝ)) * (1 - wfError k) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hval_lt : weightedWfError k < ε := by
      simp only [weightedWfError, hk3, ↓reduceIte]
      have h1 : (2 / (k : ℝ)) * (1 - wfError k) ≤ 2 / (k : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ 2 / (k : ℝ) by positivity]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
    exact hval_lt

/-- **Theorem (`thm:edge_weights`, `main.tex:667-673`)**: there exists a non-negative function
`f(k)` with `lim_{k → ∞} f(k) = 0` such that Algorithm 2 (`weightedWaterFillingAlg V k`) is
`(1 - f(k)) / ln(k)`-competitive for the online fractional weighted `k`-uniform hypergraph matching
problem with free disposal for every `k ≥ 2`. -/
theorem thm_edge_weights :
    ∃ f : ℕ → ℝ, AsymptoticError f ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type*) [DecidableEq V],
        (weightedWaterFillingAlg V k).IsWeightedFracCompetitive k
          ((1 - f k) / Real.log (k : ℝ)) := by
  refine ⟨weightedWfError, asymptoticError_weightedWfError, fun k hk V _ ↦ ?_⟩
  by_cases hk3 : 3 ≤ k
  · have hlog : 1 < Real.log (k : ℝ) := one_lt_log_of_three_le hk3
    have hlogpos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog
    have hLpos : 0 < Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
      have := Real.log_pos hlog; linarith
    have heq :
        (1 - weightedWfError k) / Real.log (k : ℝ) =
          (1 - 2 / (k : ℝ)) *
            ((1 - 1 / Real.log (k : ℝ)) / (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) := by
      simp only [weightedWfError, hk3, ↓reduceIte]
      rw [wfError_of_three_le hk3]
      field_simp [hlogpos.ne', hLpos.ne']
      ring
    rw [heq]
    exact weightedWaterFillingAlg_competitive_exact V hk3
  · have hk2 : k = 2 := by omega
    subst hk2
    rw [DetWeightedFreeDisposalAlg.isWeightedFracCompetitive_iff]
    refine ⟨weightedWaterFillingAlg_isValid V (by omega), fun arrivals _ hnn x _ ↦ ?_⟩
    simp only [weightedWfError, show ¬ (3 ≤ 2) by omega, ↓reduceIte, sub_self, zero_div, zero_mul]
    rw [DetWeightedFreeDisposalAlg.totalWeightedVal_eq, weightedFracMatchingVal_eq_sum]
    have hrun_zero : ∀ l : List (Finset V × ℝ),
        (weightedWaterFillingAlg V 2).run l = List.replicate l.length 0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton h a ih =>
        rw [DetWeightedFreeDisposalAlg.run_append_singleton, ih, weightedWaterFillingAlg_step_eq]
        simp [List.replicate_succ']
    have hrep_getD : ∀ (m i : ℕ), (List.replicate m (0 : ℝ)).getD i 0 = 0 := by
      intro m i
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    have hzero :
        (∑ j : Fin arrivals.length,
            (arrivals[j.1]).2 * (weightedWaterFillingAlg V 2).runVec arrivals j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [DetWeightedFreeDisposalAlg.runVec_apply, hrun_zero, hrep_getD, mul_zero]
    linarith

/-- Counterexample to the literal `≤ 1` stopping condition printed in Algorithm 2
(`alg:weighted_wf`, `main.tex:653-654`): for every `k ≥ 2` and any single `k`-uniform hyperedge `e`
of weight `w_e = 2 * ln k`, the initial integral price at `y = 0` (`f_i ≡ 0`) equals `2 > 1`, so
the literal `≤ 1` threshold exits immediately and matches `0` on an instance with
`OPT = 2 * ln k > 0`. -/
theorem weighted_wf_literal_threshold_counterexample {V : Type*} [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) {e : Finset V} (hcard : e.card = k) :
    let w_e : ℝ := 2 * Real.log (k : ℝ)
    0 < w_e ∧
    (∑ i ∈ e, ∫ t in (0 : ℝ)..w_e,
      (wfBase k) ^ (fillLevel ([] : List (Finset V × ℝ)) [] i t - 1)) = 2 ∧
    (1 : ℝ) <
      ∑ i ∈ e, ∫ t in (0 : ℝ)..w_e,
        (wfBase k) ^ (fillLevel ([] : List (Finset V × ℝ)) [] i t - 1) := by
  intro w_e
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hw_pos : 0 < w_e := by dsimp [w_e]; linarith
  have hsum_eq :
      (∑ i ∈ e, ∫ t in (0 : ℝ)..w_e,
        (wfBase k) ^ (fillLevel ([] : List (Finset V × ℝ)) [] i t - 1)) = 2 := by
    have hfill0 : ∀ i t, fillLevel ([] : List (Finset V × ℝ)) [] i t = 0 := fun i t ↦ by
      rw [fillLevel_eq_sum]; simp
    simp_rw [hfill0, zero_sub, Real.rpow_neg_one, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp [w_e]
    rw [wfBase_eq]
    field_simp [hkpos.ne', hlogpos.ne']
  exact ⟨hw_pos, hsum_eq, by linarith⟩

end MainResults

end Papers.arxiv_2402_08775

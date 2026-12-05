module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Li Shen, Zerui Tao, Yan Sun,
   Guodong Zheng, Dacheng Tao, "A Unified Analysis for Finite Weight Averaging",
   arXiv:2411.13169 (v1), https://arxiv.org/abs/2411.13169. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13169.UniformSampling
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convex Stability and Generalization Bounds for Finite Weight Averaging

Section 3.1 (Convex Losses) of *A Unified Analysis for Finite Weight Averaging*
(`arXiv:2411.13169v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.13169».integral_abs_sub_le_of_lipschitz`,
  `Papers.«arxiv-2411.13169».integral_abs_sub_le_of_lipschitz_unifIdx`, and
  `Papers.«arxiv-2411.13169».expected_norm_sgdIterate_sub_le`: Lipschitz reduction and expected SGD
  iterate divergence under uniform sampling with replacement.
* `Papers.«arxiv-2411.13169».fwa_integral_abs_sub_convex`,
  `Papers.«arxiv-2411.13169».fwa_uniformStability_convex`,
  `Papers.«arxiv-2411.13169».fwa_genError_convex`,
  `Papers.«arxiv-2411.13169».fwa_integral_abs_sub_convex_unitWeights`, and
  `Papers.«arxiv-2411.13169».fwa_uniformStability_convex_unitWeights`: general-weight and
  unit-weight (`ρ ≡ 1`) convex FWA stability and generalization-in-expectation bounds.
* `Papers.«arxiv-2411.13169».fwa_integral_abs_sub_convex_const`,
  `Papers.«arxiv-2411.13169».fwa_uniformStability_convex_const`,
  `Papers.«arxiv-2411.13169».swa_integral_abs_sub_convex_const`,
  `Papers.«arxiv-2411.13169».swa_uniformStability_convex_const`,
  `Papers.«arxiv-2411.13169».fwa_uniformStability_convex_inv_T`,
  `Papers.«arxiv-2411.13169».fwa_integral_abs_sub_convex_decay`, and
  `Papers.«arxiv-2411.13169».fwa_uniformStability_convex_decay`: constant, SWA (`k = T`),
  horizon-scaled (`α = c / T`), and decaying (`α_i = c / i`) convex stability bounds.
* `Papers.«arxiv-2411.13169».not_fwa_uniformStability_convex_general_rho`,
  `Papers.«arxiv-2411.13169».not_fwa_uniformStability_convex_const_paper`,
  `Papers.«arxiv-2411.13169».not_swa_uniformStability_convex_const_paper`, and
  `Papers.«arxiv-2411.13169».exists_nontrivial_convex_fwa_stability`: sharpness counterexamples and
  nonlinear convex witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Corresponds to `convex.tex:12-98` and
`appendix.tex:50-94` (`arXiv:2411.13169v1`):
* `\label{convex-basic}` (`convex.tex:13-18`), `\label{pro-con}`, `\label{proof-thm-con-with}`
  (`appendix.tex:50-89`): `integral_abs_sub_le_of_lipschitz`, `abs_expectation_sub_le_of_lipschitz`,
  `integral_abs_sub_le_of_lipschitz_unifIdx`, `abs_expectation_sub_le_of_lipschitz_unifIdx`,
  `expected_norm_sgdIterate_sub_le`, `sum_Icc_tail_sum_eq`.
* Theorem `\label{thm:stability-con-with}` (`convex.tex:22-28`, `appendix.tex:90-93`) and Theorem
  `\label{Generalization in Expectation}` (`preliminary.tex:105-110`):
  `fwa_integral_abs_sub_convex`, `fwa_uniformStability_convex`, `fwa_genError_convex`,
  `fwa_integral_abs_sub_convex_unitWeights`, `fwa_uniformStability_convex_unitWeights`.
* Corollary `\label{thm:stability-con-with-cor}` (`convex.tex:70-76`), Remark (`convex.tex:82-84`),
  and SWA Corollary (`convex.tex:86-92`): `fwa_integral_abs_sub_convex_const`,
  `fwa_uniformStability_convex_const`, `fwa_uniformStability_convex_inv_T`,
  `fwa_integral_abs_sub_convex_decay`, `fwa_uniformStability_convex_decay`,
  `swa_integral_abs_sub_convex_const`, `swa_uniformStability_convex_const`.

## Formalization notes

1. `convex.tex:25` (`\label{thm:stability-con-with}`) and `appendix.tex:91` place `ρ_i` /
   `ρ_{i - (t - k)}` inside the inner sum rather than weighting `ρ_{t - (T - k)}`
   (`fwa_uniformStability_convex`, agreeing for `ρ ≡ 1` in
   `fwa_uniformStability_convex_unitWeights`; refuted for `ρ_j ∈ {0, 1}` at `n = 2, T = 4, k = 2`,
   `5 / 2 > 3 / 2`, in `not_fwa_uniformStability_convex_general_rho`).
2. `convex.tex:74` (`\label{thm:stability-con-with-cor}`) and `convex.tex:83` write `T - k / 2`
   instead of `T - (k - 1) / 2` (`fwa_uniformStability_convex_const`,
   `fwa_uniformStability_convex_inv_T`; refuted at `n = 2, T = 4, k = 2`, `1 < k < T`, `7 / 2 > 3`,
   in `not_fwa_uniformStability_convex_const_paper`).
3. `convex.tex:90` (SWA, `k = T`) writes `α T L^2 / n` instead of `α (T + 1) L^2 / n`
   (`swa_uniformStability_convex_const`; refuted at `n = 2, T = 2`, `1 < T`, `3 / 2 > 1`, in
   `not_swa_uniformStability_convex_const_paper`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace Topology

namespace Papers.arxiv_2411_13169

section BasicBounds
variable {E Z : Type*}

/-- Expected absolute loss difference bound `∫ ω, |F (wbar ω) z - F (wbar' ω) z| ∂μ ≤
L * ∫ ω, ‖wbar ω - wbar' ω‖ ∂μ` for an `L`-Lipschitz loss `u ↦ F u z`. -/
theorem integral_abs_sub_le_of_lipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {wbar wbar' : Ω → E} {F : E → Z → ℝ} {z : Z} {L : ℝ}
    (hLip : ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖)
    (hint_F : Integrable (fun ω ↦ |F (wbar ω) z - F (wbar' ω) z|) μ)
    (hint_w : Integrable (fun ω ↦ ‖wbar ω - wbar' ω‖) μ) :
    ∫ ω, |F (wbar ω) z - F (wbar' ω) z| ∂μ ≤ L * ∫ ω, ‖wbar ω - wbar' ω‖ ∂μ :=
  (integral_mono hint_F (hint_w.const_mul L) fun ω ↦ hLip (wbar ω) (wbar' ω)).trans_eq
    (integral_const_mul L _)

/-- Absolute expected loss difference bound `|∫ ω, (F (wbar ω) z - F (wbar' ω) z) ∂μ| ≤
L * ∫ ω, ‖wbar ω - wbar' ω‖ ∂μ` for an `L`-Lipschitz loss `u ↦ F u z`. -/
theorem abs_expectation_sub_le_of_lipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {wbar wbar' : Ω → E} {F : E → Z → ℝ} {z : Z} {L : ℝ}
    (hLip : ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖)
    (hint_F : Integrable (fun ω ↦ |F (wbar ω) z - F (wbar' ω) z|) μ)
    (hint_w : Integrable (fun ω ↦ ‖wbar ω - wbar' ω‖) μ) :
    |∫ ω, (F (wbar ω) z - F (wbar' ω) z) ∂μ| ≤ L * ∫ ω, ‖wbar ω - wbar' ω‖ ∂μ :=
  abs_integral_le_integral_abs.trans (integral_abs_sub_le_of_lipschitz hLip hint_F hint_w)

/-- Expected absolute loss difference bound under `unifIdxMeasure n T` (`n > 0`) for an
`L`-Lipschitz loss `u ↦ F u z`. -/
theorem integral_abs_sub_le_of_lipschitz_unifIdx {n T : ℕ} [NeZero n] [NormedAddCommGroup E]
    {wbar wbar' : (Fin T → Fin n) → E} {F : E → Z → ℝ} {z : Z} {L : ℝ}
    (hLip : ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖) :
    ∫ ω, |F (wbar ω) z - F (wbar' ω) z| ∂(unifIdxMeasure n T) ≤
      L * ∫ ω, ‖wbar ω - wbar' ω‖ ∂(unifIdxMeasure n T) :=
  have := isProbabilityMeasure_unifIdxMeasure n T
  integral_abs_sub_le_of_lipschitz hLip Integrable.of_finite Integrable.of_finite

/-- Absolute expected loss difference bound under `unifIdxMeasure n T` (`n > 0`) for an
`L`-Lipschitz loss `u ↦ F u z`. -/
theorem abs_expectation_sub_le_of_lipschitz_unifIdx {n T : ℕ} [NeZero n] [NormedAddCommGroup E]
    {wbar wbar' : (Fin T → Fin n) → E} {F : E → Z → ℝ} {z : Z} {L : ℝ}
    (hLip : ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖) :
    |∫ ω, (F (wbar ω) z - F (wbar' ω) z) ∂(unifIdxMeasure n T)| ≤
      L * ∫ ω, ‖wbar ω - wbar' ω‖ ∂(unifIdxMeasure n T) :=
  have := isProbabilityMeasure_unifIdxMeasure n T
  abs_expectation_sub_le_of_lipschitz hLip Integrable.of_finite Integrable.of_finite
end BasicBounds

section IndexIdentities
/-- Double-sum reindexing identity for `1 ≤ k ≤ T`: the tail sum of prefix sums over
`t ∈ Icc (T - k + 1) T` equals the sum of window sums of length at most `k` over `t ∈ Icc 1 T`. -/
theorem sum_Icc_tail_sum_eq {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) (α : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc (T - k + 1) T, ∑ i ∈ Finset.Icc 1 t, α i =
      ∑ t ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc 1 t, α i +
        ∑ t ∈ Finset.Icc (k + 1) T, ∑ i ∈ Finset.Icc (t - k + 1) t, α i := by
  induction T, hkT using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hL : ∑ t ∈ Finset.Icc (m - k + 1) (m + 1), ∑ i ∈ Finset.Icc 1 t, α i =
        (∑ i ∈ Finset.Icc 1 (m - k + 1), α i) +
          ∑ t ∈ Finset.Icc (m + 1 - k + 1) (m + 1), ∑ i ∈ Finset.Icc 1 t, α i := by
      rw [show Finset.Icc (m - k + 1) (m + 1) =
        insert (m - k + 1) (Finset.Icc (m + 1 - k + 1) (m + 1)) by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hsplit : ∑ i ∈ Finset.Icc 1 (m + 1), α i =
        (∑ i ∈ Finset.Icc 1 (m - k + 1), α i) + ∑ i ∈ Finset.Icc (m + 1 - k + 1) (m + 1), α i := by
      rw [show Finset.Icc 1 (m + 1) =
        Finset.Icc 1 (m - k + 1) ∪ Finset.Icc (m + 1 - k + 1) (m + 1) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega)]
    rw [Finset.sum_Icc_succ_top (by omega : m - k + 1 ≤ m + 1), ih] at hL
    rw [Finset.sum_Icc_succ_top (by omega : k + 1 ≤ m + 1)]; linarith

private lemma sum_Icc_tail_natCast {k T : ℕ} (hkT : k ≤ T) :
    ∑ t ∈ Finset.Icc (T - k + 1) T, (t : ℝ) = (k : ℝ) * ((T : ℝ) - ((k : ℝ) - 1) / 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc (T - (m + 1) + 1) T = insert (T - m) (Finset.Icc (T - m + 1) T) by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hkT),
      Nat.cast_sub (Nat.le_of_succ_le hkT), Nat.cast_succ]; ring
end IndexIdentities

section ConvexStabilityBounds
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L β : ℝ} (hL : 0 ≤ L) (hβ : 0 < β) {F : E → Z → ℝ} {gradF : E → Z → E}
  (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ F w z))
  (hLip : ∀ z : Z, ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖)
  (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
include hL hβ hconv hLip hsmooth

private lemma integral_unifIdxMeasure_norm_sgdIterate_sub_le {n : ℕ} [NeZero n] {α : ℕ → ℝ}
    (w₀ : E) {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S') (t : ℕ)
    (hα : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i ∧ α i ≤ 2 / β) :
    ∫ ω : Fin t → Fin n, ‖sgdIterate gradF S α w₀ (extendIdx ω) t -
        sgdIterate gradF S' α w₀ (extendIdx ω) t‖ ∂(unifIdxMeasure n t) ≤
      (2 * L / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 t, α i := by
  have hgrad (w : E) (z : Z) : ‖gradF w z‖ ≤ L :=
    norm_grad_le_of_lipschitz hL (hLip z) (g := fun u ↦ gradF u z) ((hsmooth z).hasFDerivAt w)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [differInAtMostOne_iff] at hdiff; rcases hdiff with ⟨i₀, hi₀⟩ | rfl
  · induction t with
    | zero => simp
    | succ s ih =>
      have ih' := ih fun i hi ↦ hα i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ s)⟩)
      have hα_next := hα (s + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos s, le_rfl⟩)
      have := isProbabilityMeasure_unifIdxMeasure n s; rw [integral_unifIdxMeasure_snoc n s]
      let ws (m : ℕ) (ω : Fin m → Fin n) := sgdIterate gradF S α w₀ (extendIdx ω) m
      let ws' (m : ℕ) (ω : Fin m → Fin n) := sgdIterate gradF S' α w₀ (extendIdx ω) m
      let D (ω' : Fin s → Fin n) : ℝ := ‖ws s ω' - ws' s ω'‖
      have hcongr (j : Fin n) (ω' : Fin s → Fin n) :
          ws (s + 1) (Fin.snoc ω' j) = sgdStep (fun w ↦ gradF w (S j)) (α (s + 1)) (ws s ω') ∧
          ws' (s + 1) (Fin.snoc ω' j) = sgdStep (fun w ↦ gradF w (S' j)) (α (s + 1)) (ws' s ω') :=
        ⟨by dsimp only [ws]; rw [sgdIterate_succ, extendIdx_snoc_last, sgdStep_apply,
          sgdIterate_congr_idx _ _ _ _ fun _ hk ↦ extendIdx_snoc_lt ω' j hk],
         by dsimp only [ws']; rw [sgdIterate_succ, extendIdx_snoc_last, sgdStep_apply,
          sgdIterate_congr_idx _ _ _ _ fun _ hk ↦ extendIdx_snoc_lt ω' j hk]⟩
      have h_ne (j : Fin n) (hj : j ≠ i₀) :
          ∫ ω', ‖ws (s + 1) (Fin.snoc ω' j) - ws' (s + 1) (Fin.snoc ω' j)‖
            ∂(unifIdxMeasure n s) ≤ ∫ ω', D ω' ∂(unifIdxMeasure n s) :=
        integral_mono Integrable.of_finite Integrable.of_finite fun ω' ↦ by
          obtain ⟨h1, h2⟩ := hcongr j ω'; rw [h1, h2, hi₀ j hj]
          exact norm_sgdStep_sub_le_of_convex_smooth hβ (hconv (S' j)) (hsmooth (S' j))
            hα_next.1 hα_next.2 _ _
      have h_eq : ∫ ω', ‖ws (s + 1) (Fin.snoc ω' i₀) - ws' (s + 1) (Fin.snoc ω' i₀)‖
            ∂(unifIdxMeasure n s) ≤ (∫ ω', D ω' ∂(unifIdxMeasure n s)) + 2 * α (s + 1) * L := by
        rw [← show ∫ ω', (D ω' + 2 * α (s + 1) * L) ∂(unifIdxMeasure n s) =
            (∫ ω', D ω' ∂(unifIdxMeasure n s)) + 2 * α (s + 1) * L from by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const]; simp]
        refine integral_mono Integrable.of_finite Integrable.of_finite fun ω' ↦ ?_
        obtain ⟨h1, h2⟩ := hcongr i₀ ω'; rw [h1, h2, sgdStep_apply, sgdStep_apply]
        set u := ws s ω'; set v := ws' s ω'
        have hnorm := norm_add_le (u - v) (α (s + 1) • gradF v (S' i₀) - α (s + 1) • gradF u (S i₀))
        rw [show (u - v) + (α (s + 1) • gradF v (S' i₀) - α (s + 1) • gradF u (S i₀)) =
            (u - α (s + 1) • gradF u (S i₀)) - (v - α (s + 1) • gradF v (S' i₀)) by abel,
          show ‖u - v‖ = D ω' from rfl] at hnorm
        have hsub := norm_sub_le (α (s + 1) • gradF v (S' i₀)) (α (s + 1) • gradF u (S i₀))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_next.1] at hsub
        nlinarith [hgrad v (S' i₀), hgrad u (S i₀), hα_next.1]
      have hsplit : ∑ j : Fin n, ∫ ω',
            ‖ws (s + 1) (Fin.snoc ω' j) - ws' (s + 1) (Fin.snoc ω' j)‖ ∂(unifIdxMeasure n s) ≤
          (n : ℝ) * (∫ ω', D ω' ∂(unifIdxMeasure n s)) + 2 * α (s + 1) * L := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hrest := (Finset.sum_le_sum fun j hj ↦ h_ne j (Finset.mem_erase.mp hj).1).trans_eq
          (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos n), Nat.cast_one])
        linarith
      calc (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω',
              ‖ws (s + 1) (Fin.snoc ω' j) - ws' (s + 1) (Fin.snoc ω' j)‖ ∂(unifIdxMeasure n s)
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (∫ ω', D ω' ∂(unifIdxMeasure n s)) + 2 * α (s + 1) * L) := by
            gcongr
        _ = (∫ ω', D ω' ∂(unifIdxMeasure n s)) + (2 * L / (n : ℝ)) * α (s + 1) := by
            field_simp [hn_pos.ne']
        _ ≤ (2 * L / (n : ℝ)) * (∑ i ∈ Finset.Icc 1 s, α i) + (2 * L / (n : ℝ)) * α (s + 1) := by
            gcongr
        _ = (2 * L / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (s + 1), α i := by
            rw [Finset.sum_Icc_succ_top (Nat.succ_pos s)]; ring
  · simp only [sub_self, norm_zero, integral_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hL) hn_pos.le)
      (Finset.sum_nonneg fun i hi ↦ (hα i hi).1)

/-- Expected parameter divergence `∫ ω, ‖w_t - w'_t‖ ∂(unifIdxMeasure n T) ≤
(2 * L / n) * ∑ i ∈ Icc 1 t, α i` after `t ≤ T` uniform-with-replacement SGD steps (`0 ≤ α i ≤ 2/β`)
on convex, `L`-Lipschitz, `β`-smooth losses and datasets differing in at most one coordinate. -/
theorem expected_norm_sgdIterate_sub_le {n t T : ℕ} [NeZero n] (htT : t ≤ T)
    {α : ℕ → ℝ} (hα : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i ∧ α i ≤ 2 / β) (w₀ : E)
    {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S') :
    ∫ ω : Fin T → Fin n, ‖sgdIterate gradF S α w₀ (extendIdx ω) t -
        sgdIterate gradF S' α w₀ (extendIdx ω) t‖ ∂(unifIdxMeasure n T) ≤
      (2 * L / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 t, α i := by
  have hcongr (S₀ : Fin n → Z) (ω : Fin T → Fin n) :
      sgdIterate gradF S₀ α w₀ (extendIdx ω) t = sgdIterate gradF S₀ α w₀
        (extendIdx (fun s : Fin t ↦ ω ⟨(s : ℕ), lt_of_lt_of_le s.isLt htT⟩)) t :=
    sgdIterate_congr_idx gradF S₀ α w₀ fun s hs ↦ by
      rw [extendIdx_apply_lt _ (lt_of_lt_of_le hs htT), extendIdx_apply_lt _ hs]
  simp_rw [hcongr S, hcongr S']
  rw [integral_unifIdxMeasure_comp_restrict htT (fun ω' : Fin t → Fin n ↦
    ‖sgdIterate gradF S α w₀ (extendIdx ω') t - sgdIterate gradF S' α w₀ (extendIdx ω') t‖)]
  exact integral_unifIdxMeasure_norm_sgdIterate_sub_le hL hβ hconv hLip hsmooth w₀ hdiff t hα

/-- Expected absolute loss difference bound for `T`-step uniform-with-replacement FWA (`1 ≤ k ≤ T`,
`ρ j ≥ 0`, `0 ≤ α i ≤ 2 / β`) on convex, `L`-Lipschitz, `β`-smooth losses. -/
theorem fwa_integral_abs_sub_convex {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {α ρ : ℕ → ℝ} (hα : ∀ i ∈ Finset.Icc 1 T, 0 ≤ α i ∧ α i ≤ 2 / β)
    (hρ : ∀ j ∈ Finset.Icc 1 k, 0 ≤ ρ j) (w₀ : E)
    {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S') (z : Z) :
    ∫ ω : Fin T → Fin n, |F (fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k) z -
        F (fwaIterate (sgdIterate gradF S' α w₀ (extendIdx ω)) ρ T k) z| ∂(unifIdxMeasure n T) ≤
      (2 * L ^ 2 / ((n : ℝ) * k)) *
        ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ i ∈ Finset.Icc 1 t, α i := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have := isProbabilityMeasure_unifIdxMeasure n T
  let wS (ω : Fin T → Fin n) (t : ℕ) := sgdIterate gradF S α w₀ (extendIdx ω) t
  let wS' (ω : Fin T → Fin n) (t : ℕ) := sgdIterate gradF S' α w₀ (extendIdx ω) t
  have hnorm_le (ω : Fin T → Fin n) : ‖fwaIterate (wS ω) ρ T k - fwaIterate (wS' ω) ρ T k‖ ≤
      (k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ‖wS ω t - wS' ω t‖ := by
    rw [fwaIterate_eq_sum_Icc _ _ hkT, fwaIterate_eq_sum_Icc _ _ hkT, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (inv_nonneg.mpr hk_pos.le)
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg
        (hρ _ (Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at ht ⊢; omega)))]
  have hi : ∫ ω, ‖fwaIterate (wS ω) ρ T k - fwaIterate (wS' ω) ρ T k‖ ∂(unifIdxMeasure n T) ≤
      (k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - k + 1) T,
        ρ (t - (T - k)) * ∫ ω, ‖wS ω t - wS' ω t‖ ∂(unifIdxMeasure n T) := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hnorm_le).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul]
  have hint_le : ∫ ω, ‖fwaIterate (wS ω) ρ T k - fwaIterate (wS' ω) ρ T k‖ ∂(unifIdxMeasure n T) ≤
      (k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - k + 1) T,
        ρ (t - (T - k)) * ((2 * L / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 t, α i) :=
    hi.trans <| mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
      have ht' := Finset.mem_Icc.mp ht
      mul_le_mul_of_nonneg_left
        (expected_norm_sgdIterate_sub_le hL hβ hconv hLip hsmooth ht'.2 (fun i hi ↦ hα i
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht'.2⟩))
          w₀ hdiff) (hρ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))) (inv_nonneg.mpr hk_pos.le)
  calc ∫ ω, |F (fwaIterate (wS ω) ρ T k) z - F (fwaIterate (wS' ω) ρ T k) z| ∂(unifIdxMeasure n T)
      ≤ L * ∫ ω, ‖fwaIterate (wS ω) ρ T k - fwaIterate (wS' ω) ρ T k‖ ∂(unifIdxMeasure n T) :=
        integral_abs_sub_le_of_lipschitz_unifIdx (hLip z)
    _ ≤ L * ((k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - k + 1) T,
          ρ (t - (T - k)) * ((2 * L / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 t, α i)) :=
        mul_le_mul_of_nonneg_left hint_le hL
    _ = (2 * L ^ 2 / ((n : ℝ) * k)) *
          ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ i ∈ Finset.Icc 1 t, α i := by
        have hrw (t : ℕ) : ρ (t - (T - k)) * ((2 * L / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 t, α i) =
            (2 * L / (n : ℝ)) * (ρ (t - (T - k)) * ∑ i ∈ Finset.Icc 1 t, α i) := by ring
        simp_rw [hrw, ← Finset.mul_sum]; ring

/-- Uniform stability bound for `T`-step uniform-with-replacement FWA (`1 ≤ k ≤ T`, `ρ j ≥ 0` on
`Icc 1 k`, `0 ≤ α i ≤ 2 / β` on `Icc 1 T`) on convex, `L`-Lipschitz, `β`-smooth losses. -/
theorem fwa_uniformStability_convex {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {α ρ : ℕ → ℝ} (hα : ∀ i ∈ Finset.Icc 1 T, 0 ≤ α i ∧ α i ≤ 2 / β)
    (hρ : ∀ j ∈ Finset.Icc 1 k, 0 ≤ ρ j) (w₀ : E) :
    IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
        fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
      (unifIdxMeasure n T) F ((2 * L ^ 2 / ((n : ℝ) * k)) *
        ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ i ∈ Finset.Icc 1 t, α i) :=
  isUniformlyStable_unifIdx_of_integral_abs_sub_le fun _ _ hdiff z ↦
    fwa_integral_abs_sub_convex hL hβ hconv hLip hsmooth hk hkT hα hρ w₀ hdiff z

/-- Expected generalization error bound for `T`-step uniform-with-replacement FWA over i.i.d.
samples `S ~ Dⁿ` under convex, `L`-Lipschitz, `β`-smooth losses and joint integrability. -/
theorem fwa_genError_convex [MeasurableSpace Z] {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    (D : Measure Z) [IsProbabilityMeasure D] {α ρ : ℕ → ℝ}
    (hα : ∀ i ∈ Finset.Icc 1 T, 0 ≤ α i ∧ α i ≤ 2 / β) (hρ : ∀ j ∈ Finset.Icc 1 k, 0 ≤ ρ j) (w₀ : E)
    (h_int : Integrable (fun p : ((Fin n → Z) × Z) × (Fin T → Fin n) ↦
        F (fwaIterate (sgdIterate gradF p.1.1 α w₀ (extendIdx p.2)) ρ T k) p.1.2)
      (((Measure.pi (fun _ : Fin n ↦ D)).prod D).prod (unifIdxMeasure n T)))
    (h_int_diag : ∀ i : Fin n, Integrable (fun p : (Fin n → Z) × (Fin T → Fin n) ↦
        F (fwaIterate (sgdIterate gradF p.1 α w₀ (extendIdx p.2)) ρ T k) (p.1 i))
      ((Measure.pi (fun _ : Fin n ↦ D)).prod (unifIdxMeasure n T))) :
    |∫ S : Fin n → Z, ∫ ω : Fin T → Fin n,
        genError D F S (fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
        ∂(unifIdxMeasure n T) ∂(Measure.pi (fun _ : Fin n ↦ D))| ≤
      (2 * L ^ 2 / ((n : ℝ) * k)) *
        ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ i ∈ Finset.Icc 1 t, α i :=
  generalization_in_expectation_unifIdx D _ F
    (fwa_uniformStability_convex hL hβ hconv hLip hsmooth hk hkT hα hρ w₀) h_int h_int_diag

/-- Expected absolute loss difference bound for `T`-step uniform-with-replacement FWA under unit
weights (`ρ j = 1` on `Icc 1 k`, `1 ≤ k ≤ T`, `0 ≤ α i ≤ 2 / β`) on convex, `L`-Lipschitz,
`β`-smooth losses. -/
theorem fwa_integral_abs_sub_convex_unitWeights {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {α ρ : ℕ → ℝ} (hα : ∀ i ∈ Finset.Icc 1 T, 0 ≤ α i ∧ α i ≤ 2 / β)
    (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) (w₀ : E)
    {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S') (z : Z) :
    ∫ ω : Fin T → Fin n, |F (fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k) z -
        F (fwaIterate (sgdIterate gradF S' α w₀ (extendIdx ω)) ρ T k) z| ∂(unifIdxMeasure n T) ≤
      (2 * L ^ 2 / ((n : ℝ) * k)) * (∑ t ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc 1 t, α i +
        ∑ t ∈ Finset.Icc (k + 1) T, ∑ i ∈ Finset.Icc (t - k + 1) t, α i) := by
  have hbound := fwa_integral_abs_sub_convex (n := n) (α := α) (ρ := ρ) hL hβ hconv hLip hsmooth
    hk hkT hα (fun j hj ↦ by rw [hρ j hj]; exact zero_le_one) w₀ hdiff z
  have heq : ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ i ∈ Finset.Icc 1 t, α i =
      ∑ t ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc 1 t, α i +
        ∑ t ∈ Finset.Icc (k + 1) T, ∑ i ∈ Finset.Icc (t - k + 1) t, α i := by
    rw [← sum_Icc_tail_sum_eq hk hkT α]; exact Finset.sum_congr rfl fun t ht ↦ by
      rw [hρ _ (Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at ht; omega)), one_mul]
  rwa [heq] at hbound

/-- Uniform stability bound for `T`-step uniform-with-replacement FWA under unit weights (`ρ j = 1`
on `Icc 1 k`), `1 ≤ k ≤ T`, `0 ≤ α i ≤ 2 / β`, and convex, `L`-Lipschitz, `β`-smooth losses. -/
theorem fwa_uniformStability_convex_unitWeights {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {α ρ : ℕ → ℝ} (hα : ∀ i ∈ Finset.Icc 1 T, 0 ≤ α i ∧ α i ≤ 2 / β)
    (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) (w₀ : E) :
    IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
        fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
      (unifIdxMeasure n T) F ((2 * L ^ 2 / ((n : ℝ) * k)) *
        (∑ t ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc 1 t, α i +
          ∑ t ∈ Finset.Icc (k + 1) T, ∑ i ∈ Finset.Icc (t - k + 1) t, α i)) :=
  isUniformlyStable_unifIdx_of_integral_abs_sub_le fun _ _ hdiff z ↦
    fwa_integral_abs_sub_convex_unitWeights hL hβ hconv hLip hsmooth hk hkT hα hρ w₀ hdiff z

/-- Expected absolute loss difference bound `(2 * α * L ^ 2 / n) * (T - (k - 1) / 2)` for `T`-step
constant-stepsize FWA (`1 ≤ k ≤ T`, `0 ≤ α ≤ 2 / β`, unit weights) on convex smooth losses. -/
theorem fwa_integral_abs_sub_convex_const {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {α : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ 2 / β) (w₀ : E) {ρ : ℕ → ℝ}
    (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S')
    (z : Z) :
    ∫ ω : Fin T → Fin n, |F (fwaIterate (sgdIterate gradF S (fun _ ↦ α) w₀ (extendIdx ω)) ρ T k) z -
        F (fwaIterate (sgdIterate gradF S' (fun _ ↦ α) w₀ (extendIdx ω)) ρ T k) z|
        ∂(unifIdxMeasure n T) ≤
      (2 * α * L ^ 2 / (n : ℝ)) * ((T : ℝ) - ((k : ℝ) - 1) / 2) := by
  have hbound := fwa_integral_abs_sub_convex (n := n) (α := fun _ ↦ α) (ρ := ρ) hL hβ hconv hLip
    hsmooth hk hkT (fun _ _ ↦ ⟨hα0, hαβ⟩) (fun j hj ↦ by rw [hρ j hj]; exact zero_le_one) w₀ hdiff z
  have hsum_t : ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ _i ∈ Finset.Icc 1 t, α =
      α * ((k : ℝ) * ((T : ℝ) - ((k : ℝ) - 1) / 2)) := by
    rw [show ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ _i ∈ Finset.Icc 1 t, α =
        α * ∑ t ∈ Finset.Icc (T - k + 1) T, (t : ℝ) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hρ _ (Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at ht; omega)),
        one_mul, Finset.sum_const, Nat.card_Icc]; simp [mul_comm], sum_Icc_tail_natCast hkT]
  rw [hsum_t] at hbound; refine hbound.trans_eq ?_; field_simp [(Nat.cast_pos.mpr hk).ne']

/-- Uniform stability bound `(2 * α * L ^ 2 / n) * (T - (k - 1) / 2)` for `T`-step constant-stepsize
FWA (`1 ≤ k ≤ T`, `0 ≤ α ≤ 2 / β`, unit weights) on convex, `L`-Lipschitz, `β`-smooth losses. -/
theorem fwa_uniformStability_convex_const {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {α : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ 2 / β) (w₀ : E) {ρ : ℕ → ℝ}
    (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) :
    IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
        fwaIterate (sgdIterate gradF S (fun _ ↦ α) w₀ (extendIdx ω)) ρ T k)
      (unifIdxMeasure n T) F ((2 * α * L ^ 2 / (n : ℝ)) * ((T : ℝ) - ((k : ℝ) - 1) / 2)) :=
  isUniformlyStable_unifIdx_of_integral_abs_sub_le fun _ _ hdiff z ↦
    fwa_integral_abs_sub_convex_const hL hβ hconv hLip hsmooth hk hkT hα0 hαβ w₀ hρ hdiff z

/-- Expected absolute loss difference bound `α * (T + 1) * L ^ 2 / n` for `T`-step (`1 ≤ T`)
constant-stepsize SWA (`k = T`, `0 ≤ α ≤ 2 / β`, unit weights) on convex smooth losses. -/
theorem swa_integral_abs_sub_convex_const {n T : ℕ} [NeZero n] (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ 2 / β) (w₀ : E) {ρ : ℕ → ℝ}
    (hρ : ∀ j ∈ Finset.Icc 1 T, ρ j = 1) {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S')
    (z : Z) :
    ∫ ω : Fin T → Fin n, |F (fwaIterate (sgdIterate gradF S (fun _ ↦ α) w₀ (extendIdx ω)) ρ T T) z -
        F (fwaIterate (sgdIterate gradF S' (fun _ ↦ α) w₀ (extendIdx ω)) ρ T T) z|
        ∂(unifIdxMeasure n T) ≤ α * ((T : ℝ) + 1) * L ^ 2 / (n : ℝ) :=
  (fwa_integral_abs_sub_convex_const hL hβ hconv hLip hsmooth hT le_rfl hα0 hαβ w₀ hρ
    hdiff z).trans_eq (by ring)

/-- Uniform stability bound `α * (T + 1) * L ^ 2 / n` for `T`-step (`1 ≤ T`) constant-stepsize SWA
(`k = T`, `0 ≤ α ≤ 2 / β`, unit weights) on convex, `L`-Lipschitz, `β`-smooth losses. -/
theorem swa_uniformStability_convex_const {n T : ℕ} [NeZero n] (hT : 1 ≤ T)
    {α : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ 2 / β) (w₀ : E) {ρ : ℕ → ℝ}
    (hρ : ∀ j ∈ Finset.Icc 1 T, ρ j = 1) :
    IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
        fwaIterate (sgdIterate gradF S (fun _ ↦ α) w₀ (extendIdx ω)) ρ T T)
      (unifIdxMeasure n T) F (α * ((T : ℝ) + 1) * L ^ 2 / (n : ℝ)) :=
  isUniformlyStable_unifIdx_of_integral_abs_sub_le fun _ _ hdiff z ↦
    swa_integral_abs_sub_convex_const hL hβ hconv hLip hsmooth hT hα0 hαβ w₀ hρ hdiff z

/-- Uniform stability bound `(2 * c * L ^ 2 / n) * (1 - (k - 1) / (2 * T))` for `T`-step FWA with
constant step size `α = c / T` (`0 ≤ c`, `c / T ≤ 2 / β`, `1 ≤ k ≤ T`, unit weights). -/
theorem fwa_uniformStability_convex_inv_T {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    (c : ℝ) (hc0 : 0 ≤ c) (hcβ : c / (T : ℝ) ≤ 2 / β) (w₀ : E) {ρ : ℕ → ℝ}
    (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) :
    IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
        fwaIterate (sgdIterate gradF S (fun _ ↦ c / (T : ℝ)) w₀ (extendIdx ω)) ρ T k)
      (unifIdxMeasure n T) F ((2 * c * L ^ 2 / (n : ℝ)) * (1 - ((k : ℝ) - 1) / (2 * (T : ℝ)))) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (hk.trans hkT)
  convert fwa_uniformStability_convex_const (n := n) (ρ := ρ) hL hβ hconv hLip hsmooth hk hkT
    (div_nonneg hc0 hT_pos.le) hcβ w₀ hρ using 1
  field_simp [hT_pos.ne']

/-- Expected absolute loss difference bound `(2 * c * L ^ 2 / n) * (1 + Real.log T)` for `T`-step
FWA with decaying step sizes `α i = c / i` (`0 ≤ c ≤ 2 / β`, `1 ≤ k ≤ T`, unit weights). -/
theorem fwa_integral_abs_sub_convex_decay {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    (c : ℝ) (hc0 : 0 ≤ c) (hcβ : c ≤ 2 / β) (w₀ : E) {ρ : ℕ → ℝ}
    (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S')
    (z : Z) :
    ∫ ω : Fin T → Fin n,
        |F (fwaIterate (sgdIterate gradF S (fun i ↦ c / (i : ℝ)) w₀ (extendIdx ω)) ρ T k) z -
          F (fwaIterate (sgdIterate gradF S' (fun i ↦ c / (i : ℝ)) w₀ (extendIdx ω)) ρ T k) z|
        ∂(unifIdxMeasure n T) ≤
      (2 * c * L ^ 2 / (n : ℝ)) * (1 + Real.log (T : ℝ)) := by
  have hT : 1 ≤ T := hk.trans hkT
  have hbound := fwa_integral_abs_sub_convex (n := n) (α := fun i ↦ c / (i : ℝ)) (ρ := ρ)
    hL hβ hconv hLip hsmooth hk hkT
    (fun i hi ↦ have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      ⟨div_nonneg hc0 (by linarith), (div_le_self hc0 hi1).trans hcβ⟩)
    (fun j hj ↦ by rw [hρ j hj]; exact zero_le_one) w₀ hdiff z
  have hharm : ∑ i ∈ Finset.Icc 1 T, (1 : ℝ) / (i : ℝ) ≤ 1 + Real.log (T : ℝ) := by
    have hshift (d : ℕ) : ∑ i ∈ Finset.Icc 1 (d + 1), (1 : ℝ) / (i : ℝ) =
        1 + ∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / ((j : ℝ) + 1) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos _), ih,
          Finset.sum_Icc_succ_top (Nat.succ_pos _), Nat.cast_succ]; ring
    rcases T with _ | m; · omega
    rw [hshift m, Nat.cast_succ]; linarith [Optimization.sum_inv_succ_le_log m]
  have hsum_le : ∑ t ∈ Finset.Icc (T - k + 1) T,
        ρ (t - (T - k)) * ∑ i ∈ Finset.Icc 1 t, c / (i : ℝ) ≤
      (k : ℝ) * (c * (1 + Real.log (T : ℝ))) := by
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show T + 1 - (T - k + 1) = k by omega])
    have ht' := Finset.mem_Icc.mp ht; rw [hρ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), one_mul]
    calc ∑ i ∈ Finset.Icc 1 t, c / (i : ℝ)
        ≤ ∑ i ∈ Finset.Icc 1 T, c / (i : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ht'.2⟩) fun _ _ _ ↦ by
              positivity
      _ = c * ∑ i ∈ Finset.Icc 1 T, (1 : ℝ) / (i : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ c * (1 + Real.log (T : ℝ)) := mul_le_mul_of_nonneg_left hharm hc0
  refine hbound.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_)
  field_simp [(Nat.cast_pos.mpr hk).ne']

/-- Uniform stability bound `(2 * c * L ^ 2 / n) * (1 + Real.log T)` for `T`-step FWA with decaying
step sizes `α i = c / i` (`0 ≤ c ≤ 2 / β`, `1 ≤ k ≤ T`, unit weights) on convex smooth losses. -/
theorem fwa_uniformStability_convex_decay {n T k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    (c : ℝ) (hc0 : 0 ≤ c) (hcβ : c ≤ 2 / β) (w₀ : E) {ρ : ℕ → ℝ}
    (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) :
    IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
        fwaIterate (sgdIterate gradF S (fun i ↦ c / (i : ℝ)) w₀ (extendIdx ω)) ρ T k)
      (unifIdxMeasure n T) F ((2 * c * L ^ 2 / (n : ℝ)) * (1 + Real.log (T : ℝ))) :=
  isUniformlyStable_unifIdx_of_integral_abs_sub_le fun _ _ hdiff z ↦
    fwa_integral_abs_sub_convex_decay hL hβ hconv hLip hsmooth hk hkT c hc0 hcβ w₀ hρ hdiff z

end ConvexStabilityBounds

section Counterexamples
private def boolLinLoss (w : ℝ) (b : Bool) : ℝ := (if b then (1 : ℝ) else -1) * w
private def boolLinGrad (_ : ℝ) (b : Bool) : ℝ := if b then (1 : ℝ) else -1
private def boolDataset₀ : Fin 2 → Bool := fun _ ↦ false
private def boolDataset₁ : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
private lemma differInAtMostOne_boolDataset : DifferInAtMostOne boolDataset₀ boolDataset₁ :=
  differInAtMostOne_iff.mpr (Or.inl ⟨1, fun j hj ↦ by fin_cases j <;> [rfl; exact absurd rfl hj]⟩)
private lemma boolLinLoss_convex (z : Bool) : ConvexOn ℝ Set.univ (fun w ↦ boolLinLoss w z) :=
  ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by dsimp only [boolLinLoss, smul_eq_mul]; linarith⟩
private lemma boolLinLoss_lipschitz (z : Bool) (u v : ℝ) :
    |boolLinLoss u z - boolLinLoss v z| ≤ 1 * ‖u - v‖ := by
  rw [show boolLinLoss u z - boolLinLoss v z = (if z then (1 : ℝ) else -1) * (u - v) by
    dsimp only [boolLinLoss]; ring, abs_mul, one_mul, Real.norm_eq_abs]; cases z <;> simp
private lemma boolLinLoss_smooth (z : Bool) :
    TauCeti.HasLipschitzGrad 1 (fun w ↦ boolLinLoss w z) (fun w ↦ boolLinGrad w z) :=
  ⟨zero_le_one, fun w ↦ ((hasDerivAt_id w).const_mul _).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext_ring (by simp [boolLinGrad])), fun _ _ ↦ by simp [boolLinGrad]⟩
private lemma sgdIterate_boolLinGrad {n : ℕ} (S : Fin n → Bool) (α : ℕ → ℝ) (idx : ℕ → Fin n)
    (t : ℕ) : sgdIterate boolLinGrad S α 0 idx t =
      -∑ s ∈ Finset.range t, α (s + 1) * (if S (idx s) then (1 : ℝ) else -1) := by
  induction t with
  | zero => simp [sgdIterate_zero]
  | succ k ih =>
    rw [sgdIterate_succ, ih, Finset.sum_range_succ, smul_eq_mul]; simp only [boolLinGrad]; ring

private lemma integral_boolLinLoss_fwaIterate_sub {T k : ℕ} (hkT : k ≤ T) (α ρ : ℕ → ℝ) :
    ∫ ω : Fin T → Fin 2,
        (boolLinLoss (fwaIterate (sgdIterate boolLinGrad boolDataset₀ α 0 (extendIdx ω)) ρ T k)
          true - boolLinLoss
            (fwaIterate (sgdIterate boolLinGrad boolDataset₁ α 0 (extendIdx ω)) ρ T k) true)
        ∂(unifIdxMeasure 2 T) = (k : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ s ∈ Finset.range t, α (s + 1) := by
  have := isProbabilityMeasure_unifIdxMeasure 2 T
  let C := (k : ℝ)⁻¹ *
    ∑ t ∈ Finset.Icc (T - k + 1) T, ρ (t - (T - k)) * ∑ s ∈ Finset.range t, α (s + 1)
  let g (ω : Fin T → Fin 2) :=
    fwaIterate (sgdIterate boolLinGrad boolDataset₁ α 0 (extendIdx ω)) ρ T k
  have hS₀ (ω : Fin T → Fin 2) :
      fwaIterate (sgdIterate boolLinGrad boolDataset₀ α 0 (extendIdx ω)) ρ T k = C := by
    rw [fwaIterate_eq_sum_Icc _ _ hkT]; simp only [sgdIterate_boolLinGrad, boolDataset₀,
      Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Finset.sum_neg_distrib, neg_neg,
      smul_eq_mul, C]
  let flip : (Fin T → Fin 2) ≃ (Fin T → Fin 2) :=
    Equiv.piCongrRight fun _ ↦ Equiv.swap (0 : Fin 2) 1
  have hbit (b : Fin 2) : (if boolDataset₁ (Equiv.swap (0 : Fin 2) 1 b) then (1 : ℝ) else -1) =
      -(if boolDataset₁ b then (1 : ℝ) else -1) := by fin_cases b <;> simp [boolDataset₁]
  have hsgd (ω : Fin T → Fin 2) {t : ℕ} (htT : t ≤ T) :
      sgdIterate boolLinGrad boolDataset₁ α 0 (extendIdx (flip ω)) t =
        -sgdIterate boolLinGrad boolDataset₁ α 0 (extendIdx ω) t := by
    rw [sgdIterate_boolLinGrad, sgdIterate_boolLinGrad, neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsT : s < T := lt_of_lt_of_le (Finset.mem_range.mp hs) htT
    rw [extendIdx_apply_lt _ hsT, extendIdx_apply_lt _ hsT]
    simp only [flip, Equiv.piCongrRight_apply, Pi.map_apply, hbit, mul_neg, neg_neg]
  have hg_flip (ω : Fin T → Fin 2) : g (flip ω) = -g ω := by
    dsimp only [g]; rw [fwaIterate_eq_sum_Icc _ _ hkT, fwaIterate_eq_sum_Icc _ _ hkT]
    simp only [smul_eq_mul]; rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun t ht ↦ by rw [hsgd ω (Finset.mem_Icc.mp ht).2, mul_neg]
  have hg_sum : ∑ ω : Fin T → Fin 2, g ω = 0 := by
    have hflip := Equiv.sum_comp flip g
    simp_rw [hg_flip, Finset.sum_neg_distrib] at hflip; linarith
  have hfun : (fun ω : Fin T → Fin 2 ↦
        boolLinLoss (fwaIterate (sgdIterate boolLinGrad boolDataset₀ α 0 (extendIdx ω)) ρ T k)
          true - boolLinLoss
            (fwaIterate (sgdIterate boolLinGrad boolDataset₁ α 0 (extendIdx ω)) ρ T k) true) =
      fun ω ↦ C - g ω := funext fun ω ↦ by rw [hS₀ ω]; simp [boolLinLoss, g]
  rw [hfun, integral_sub (integrable_const C) Integrable.of_finite, integral_const,
    integral_unifIdxMeasure, hg_sum, mul_zero, sub_zero]; simp [C]

private lemma integral_boolLinLoss_fwaIterate_sub_const {T k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    ∫ ω : Fin T → Fin 2,
        (boolLinLoss (fwaIterate (sgdIterate boolLinGrad boolDataset₀ (fun _ ↦ 1) 0 (extendIdx ω))
            (fun _ ↦ 1) T k) true -
          boolLinLoss (fwaIterate (sgdIterate boolLinGrad boolDataset₁ (fun _ ↦ 1) 0 (extendIdx ω))
            (fun _ ↦ 1) T k) true) ∂(unifIdxMeasure 2 T) = (T : ℝ) - ((k : ℝ) - 1) / 2 := by
  rw [integral_boolLinLoss_fwaIterate_sub hkT]
  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [sum_Icc_tail_natCast hkT, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hk).ne']

/-- Existence of a convex, `1`-Lipschitz, `1`-smooth loss on `ℝ × Bool` with `n = 2`, `T = 4`,
`k = 2`, binary weights `ρ j ∈ {0, 1}`, and `0 ≤ α i ≤ 2 / β` for which FWA is not uniformly stable
at `(2 * L ^ 2 / (n * k)) * (∑ t ∈ Icc 1 k, ∑ i ∈ Icc 1 t, ρ i * α i +
  ∑ t ∈ Icc (k + 1) T, ∑ i ∈ Icc (t - k + 1) t, ρ (i - (t - k)) * α i)`. -/
theorem not_fwa_uniformStability_convex_general_rho :
    ∃ (n T k : ℕ) (hn : NeZero n) (F gradF : ℝ → Bool → ℝ) (α ρ : ℕ → ℝ) (w₀ L β : ℝ),
      0 ≤ L ∧ 0 < β ∧ 1 ≤ k ∧ k ≤ T ∧ (∀ z, ConvexOn ℝ Set.univ (fun w ↦ F w z)) ∧
      (∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖) ∧
      (∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z)) ∧
      (∀ i ∈ Finset.Icc 1 T, 0 ≤ α i ∧ α i ≤ 2 / β) ∧ (∀ j ∈ Finset.Icc 1 k, ρ j = 0 ∨ ρ j = 1) ∧
      ¬ IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
          fwaIterate (sgdIterate gradF S α w₀ (@extendIdx n T hn ω)) ρ T k)
        (unifIdxMeasure n T) F ((2 * L ^ 2 / ((n : ℝ) * k)) *
          (∑ t ∈ Finset.Icc 1 k, ∑ i ∈ Finset.Icc 1 t, ρ i * α i + ∑ t ∈ Finset.Icc (k + 1) T,
            ∑ i ∈ Finset.Icc (t - k + 1) t, ρ (i - (t - k)) * α i)) := by
  let α : ℕ → ℝ := fun i ↦ if i = 1 then 2 else 1
  let ρ : ℕ → ℝ := fun j ↦ if j = 2 then 1 else 0
  refine ⟨2, 4, 2, inferInstance, boolLinLoss, boolLinGrad, α, ρ, 0, 1, 1, zero_le_one, one_pos,
    by decide, by decide, boolLinLoss_convex, boolLinLoss_lipschitz, boolLinLoss_smooth,
    (fun i _ ↦ by dsimp only [α]; split_ifs <;> norm_num),
    (fun j _ ↦ by dsimp only [ρ]; split_ifs <;> simp), fun hstab ↦ ?_⟩
  have hle := (isUniformlyStable_iff.mp hstab) boolDataset₀ boolDataset₁
    differInAtMostOne_boolDataset true
  rw [integral_boolLinLoss_fwaIterate_sub (by decide : 2 ≤ 4) α ρ] at hle
  simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.sum_Icc_succ_top (by decide : 3 ≤ 4), Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, α, ρ] at hle; norm_num at hle

/-- Existence of a convex, `1`-Lipschitz, `1`-smooth loss on `ℝ × Bool` with `n = 2`, `1 < k < T`
(`T = 4, k = 2`), constant `0 ≤ α ≤ 2 / β`, and unit weights `ρ j = 1` for which FWA is not
`(2 * α * L ^ 2 / n) * (T - k / 2)`-uniformly stable. -/
theorem not_fwa_uniformStability_convex_const_paper :
    ∃ (n T k : ℕ) (hn : NeZero n) (F gradF : ℝ → Bool → ℝ) (ρ : ℕ → ℝ) (w₀ L β α : ℝ),
      0 ≤ L ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 2 / β ∧ 1 < k ∧ k < T ∧
      (∀ z, ConvexOn ℝ Set.univ (fun w ↦ F w z)) ∧ (∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖) ∧
      (∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z)) ∧
      (∀ j ∈ Finset.Icc 1 k, ρ j = 1) ∧
      ¬ IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
          fwaIterate (sgdIterate gradF S (fun _ ↦ α) w₀ (@extendIdx n T hn ω)) ρ T k)
        (unifIdxMeasure n T) F ((2 * α * L ^ 2 / (n : ℝ)) * ((T : ℝ) - (k : ℝ) / 2)) := by
  refine ⟨2, 4, 2, inferInstance, boolLinLoss, boolLinGrad, (fun _ ↦ 1), 0, 1, 1, 1, zero_le_one,
    one_pos, zero_le_one, by norm_num, by decide, by decide, boolLinLoss_convex,
    boolLinLoss_lipschitz, boolLinLoss_smooth, fun _ _ ↦ rfl, fun hstab ↦ ?_⟩
  have hle := (isUniformlyStable_iff.mp hstab) boolDataset₀ boolDataset₁
    differInAtMostOne_boolDataset true
  rw [integral_boolLinLoss_fwaIterate_sub_const (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)] at hle
  norm_num at hle

/-- Existence of a convex, `1`-Lipschitz, `1`-smooth loss on `ℝ × Bool` with `n = 2`, `1 < T`
(`T = 2`), constant `0 ≤ α ≤ 2 / β`, and unit weights `ρ j = 1` for which SWA (`k = T`) is not
`(α * T * L ^ 2 / n)`-uniformly stable. -/
theorem not_swa_uniformStability_convex_const_paper :
    ∃ (n T : ℕ) (hn : NeZero n) (F gradF : ℝ → Bool → ℝ) (ρ : ℕ → ℝ) (w₀ L β α : ℝ),
      0 ≤ L ∧ 0 < β ∧ 0 ≤ α ∧ α ≤ 2 / β ∧ 1 < T ∧
      (∀ z, ConvexOn ℝ Set.univ (fun w ↦ F w z)) ∧ (∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖) ∧
      (∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z)) ∧
      (∀ j ∈ Finset.Icc 1 T, ρ j = 1) ∧
      ¬ IsUniformlyStable (fun S (ω : Fin T → Fin n) ↦
          fwaIterate (sgdIterate gradF S (fun _ ↦ α) w₀ (@extendIdx n T hn ω)) ρ T T)
        (unifIdxMeasure n T) F (α * (T : ℝ) * L ^ 2 / (n : ℝ)) := by
  refine ⟨2, 2, inferInstance, boolLinLoss, boolLinGrad, (fun _ ↦ 1), 0, 1, 1, 1, zero_le_one,
    one_pos, zero_le_one, by norm_num, by decide, boolLinLoss_convex, boolLinLoss_lipschitz,
    boolLinLoss_smooth, fun _ _ ↦ rfl, fun hstab ↦ ?_⟩
  have hle := (isUniformlyStable_iff.mp hstab) boolDataset₀ boolDataset₁
    differInAtMostOne_boolDataset true
  rw [integral_boolLinLoss_fwaIterate_sub_const (by decide : 1 ≤ 2) le_rfl] at hle; norm_num at hle
end Counterexamples

section NonVacuity
private lemma convexOn_sqrt_one_add_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have hcs : 1 + ‖x‖ * ‖y‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  calc 1 + ‖a • x + b • y‖ ^ 2 ≤ (a + b) ^ 2 + (a * ‖x‖ + b * ‖y‖) ^ 2 := by
        rw [hab, one_pow]; gcongr
    _ = a ^ 2 * (1 + ‖x‖ ^ 2) + b ^ 2 * (1 + ‖y‖ ^ 2) + 2 * a * b * (1 + ‖x‖ * ‖y‖) := by ring
    _ ≤ a ^ 2 * (Real.sqrt (1 + ‖x‖ ^ 2) ^ 2) + b ^ 2 * (Real.sqrt (1 + ‖y‖ ^ 2) ^ 2) +
          2 * a * b * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; gcongr
    _ = (a * Real.sqrt (1 + ‖x‖ ^ 2) + b * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 := by ring

private lemma lipschitz_sqrt_one_add_norm_sq {E : Type*} [NormedAddCommGroup E] (u v : E) :
    |Real.sqrt (1 + ‖u‖ ^ 2) - Real.sqrt (1 + ‖v‖ ^ 2)| ≤ ‖u - v‖ := by
  set su := Real.sqrt (1 + ‖u‖ ^ 2); set sv := Real.sqrt (1 + ‖v‖ ^ 2)
  have hsum_pos : 0 < su + sv := by positivity
  have hdiff_sq : |su - sv| * (su + sv) = |‖u‖ ^ 2 - ‖v‖ ^ 2| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ‖u‖ ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)]
  have hnorm_sq : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (su + sv) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)), mul_comm]
    exact mul_le_mul (abs_norm_sub_norm_le u v) (add_le_add (Real.le_sqrt_of_sq_le (by linarith))
      (Real.le_sqrt_of_sq_le (by linarith)))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  exact le_of_mul_le_mul_right (hdiff_sq ▸ hnorm_sq) hsum_pos

private lemma hasLipschitzGrad_sqrt_one_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : TauCeti.HasLipschitzGrad 1 (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ 2))
      (fun x : E ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) := by
  refine ⟨zero_le_one, fun x ↦ (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1).sqrt
    (by positivity : 1 + ‖x‖ ^ 2 ≠ 0) |>.congr_fderiv (by ext v; simp [smul_eq_mul]; ring),
    fun u v ↦ ?_⟩
  set su := Real.sqrt (1 + ‖u‖ ^ 2); set sv := Real.sqrt (1 + ‖v‖ ^ 2)
  have hsu_ge : 1 ≤ su := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖u‖])
  have hsv_ge : 1 ≤ sv := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])
  have hsu_pos : 0 < su := zero_lt_one.trans_le hsu_ge
  have hsv_pos : 0 < sv := zero_lt_one.trans_le hsv_ge
  have hinner := norm_sub_sq_real u v
  have hgrad_sq : ‖su⁻¹ • u - sv⁻¹ • v‖ ^ 2 =
      (‖u - v‖ ^ 2 - (su - sv) ^ 2) / (su * sv) - (su⁻¹ - sv⁻¹) ^ 2 := by
    have hsu2 : su ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hsv2 : sv ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsu_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hsv_pos.le), real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, show ‖u‖ ^ 2 = su ^ 2 - 1 by linarith,
      show ‖v‖ ^ 2 = sv ^ 2 - 1 by linarith,
      show ⟪u, v⟫_ℝ = (su ^ 2 + sv ^ 2 - 2 - ‖u - v‖ ^ 2) / 2 by linarith]
    field_simp [hsu_pos.ne', hsv_pos.ne']; ring
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
  rw [one_mul, hgrad_sq]
  have h1 := div_le_div_of_nonneg_right (sub_le_self (‖u - v‖ ^ 2) (sq_nonneg (su - sv)))
    (mul_pos hsu_pos hsv_pos).le
  linarith [div_le_self (sq_nonneg ‖u - v‖) (by nlinarith : 1 ≤ su * sv), sq_nonneg (su⁻¹ - sv⁻¹)]

/-- Existence of distinct datasets `S, S' : Fin 2 → EuclideanSpace ℝ (Fin 2)` differing in one
coordinate and a nonlinear convex, `1`-Lipschitz, `1`-smooth loss `F w z = √(1 + ‖w - z‖ ^ 2)`
satisfying all hypotheses of convex FWA stability (`n = 2, T = 3, k = 2`, bound `5 / 2`). -/
theorem exists_nontrivial_convex_fwa_stability :
    ∃ (w₀ : EuclideanSpace ℝ (Fin 2))
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α ρ : ℕ → ℝ) (S S' : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun w z ↦ Real.sqrt (1 + ‖w - z‖ ^ 2)
      S 0 ≠ S' 0 ∧ DifferInAtMostOne S S' ∧ (∀ z, ConvexOn ℝ Set.univ (fun w ↦ F w z)) ∧
      (∀ z u v, |F u z - F v z| ≤ 1 * ‖u - v‖) ∧
      (∀ z, TauCeti.HasLipschitzGrad 1 (fun w ↦ F w z) (fun w ↦ gradF w z)) ∧
      (∀ i ∈ Finset.Icc 1 3, 0 ≤ α i ∧ α i ≤ 2 / 1) ∧ (∀ j ∈ Finset.Icc 1 2, 0 ≤ ρ j) ∧
      IsUniformlyStable (fun D (ω : Fin 3 → Fin 2) ↦
          fwaIterate (sgdIterate gradF D α w₀ (extendIdx ω)) ρ 3 2)
        (unifIdxMeasure 2 3) F (5 / 2) := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 : ℝ), 0] : Fin 2 → ℝ)
  let gradF (w z : EuclideanSpace ℝ (Fin 2)) := (Real.sqrt (1 + ‖w - z‖ ^ 2))⁻¹ • (w - z)
  let F (w z : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sqrt (1 + ‖w - z‖ ^ 2)
  let S : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ z₀
  let S' : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then z₁ else z₀
  have hconv : ∀ z, ConvexOn ℝ Set.univ (fun w ↦ F w z) := fun z ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have haff : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      simpa [F, haff] using (convexOn_sqrt_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 2))).2
        (mem_univ (x - z)) (mem_univ (y - z)) ha hb hab⟩
  have hLip : ∀ z u v, |F u z - F v z| ≤ 1 * ‖u - v‖ := fun z u v ↦ by
    simpa [F, one_mul, sub_sub_sub_cancel_right] using
      lipschitz_sqrt_one_add_norm_sq (u - z) (v - z)
  have hsmooth : ∀ z, TauCeti.HasLipschitzGrad 1 (fun w ↦ F w z) (fun w ↦ gradF w z) := fun z ↦
    have hbase := hasLipschitzGrad_sqrt_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 2))
    ⟨zero_le_one, fun w ↦ by simpa [F, gradF, Function.comp_def] using
      (hbase.hasFDerivAt (w - z)).comp w ((hasFDerivAt_id w).sub_const z),
      fun u v ↦ by simpa [gradF, sub_sub_sub_cancel_right] using hbase.lipschitz (u - z) (v - z)⟩
  refine ⟨0, gradF, fun _ ↦ 1, fun _ ↦ 1, S, S', fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [S, S', z₀, z₁] at h0,
    differInAtMostOne_iff.mpr (Or.inl ⟨0, fun j hj ↦ by
      fin_cases j <;> [exact absurd rfl hj; rfl]⟩),
    hconv, hLip, hsmooth, fun _ _ ↦ ⟨zero_le_one, by norm_num⟩, fun _ _ ↦ zero_le_one, ?_⟩
  convert fwa_uniformStability_convex (n := 2) (T := 3) (k := 2) zero_le_one one_pos hconv hLip
    hsmooth (by decide) (by decide) (α := fun _ ↦ 1) (ρ := fun _ ↦ 1)
    (fun _ _ ↦ ⟨zero_le_one, by norm_num⟩) (fun _ _ ↦ zero_le_one)
    (0 : EuclideanSpace ℝ (Fin 2)) using 1
  rw [Finset.sum_Icc_succ_top (by decide : 2 ≤ 3), Finset.Icc_self, Finset.sum_singleton]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
end NonVacuity
end Papers.arxiv_2411_13169

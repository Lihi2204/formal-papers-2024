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

public import Papers.arxiv_2411_13169.ProjectedSgd
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Convergence Bounds for Tail-Averaging FWA, Last-Iterate SGD, and LAWA

`O(log T / √T)` convergence bounds for uniform tail-averaging FWA, last-iterate projected SGD, and
Latest Weight Averaging (LAWA) for all `1 ≤ k ≤ E_epochs`, plus a 2D non-smooth convex witness,
from *A Unified Analysis for Finite Weight Averaging* (`arXiv:2411.13169v1`) under standard axioms.

## Main declarations
* `Papers.«arxiv-2411.13169».fwa_projectedSgd_convergence_tail`,
  `Papers.«arxiv-2411.13169».sgd_projected_last_iterate_convergence`,
  `Papers.«arxiv-2411.13169».lawaIterate`, `Papers.«arxiv-2411.13169».lawaIterate_eq_fwaIterate`,
  `Papers.«arxiv-2411.13169».lawa_projectedSgd_convergence`,
  `Papers.«arxiv-2411.13169».exists_nontrivial_projectedSgd_lawa`,
  `Papers.«arxiv-2411.13169».not_lawa_projectedSgd_convergence_paper_range`.

## Source correspondence
* LAWA (`preliminary.tex`, `\label{LAWA-rules}`); Theorem 4 (`convergence.tex:20-26`,
  `\label{thm:convergence-cor}`, `appendix.tex:398-435`); Theorem 5 (`convergence.tex:28-34`,
  `\label{thm:convergence-sgd}`, `appendix.tex:436-454`); Theorem 6 (`convergence.tex:46-52`,
  `\label{thm:convergence-LAWA}`, `appendix.tex:456-532`, `\label{proof-thm-convergence-LAWA}`).

## Formalization notes
* In `convergence.tex:46-52` (Theorem 6, `\label{thm:convergence-LAWA}`), LAWA averages the final
  `k` end-of-epoch checkpoints `i ∈ [E - k + 1, E]` over `E` epochs of length `d` (`T = E d`), so
  `k` is an epoch count `1 ≤ k ≤ E`; the printed `1 ≤ k ≤ E d / 2` allows `k > E` (reaching
  non-positive epoch indices `i ≤ 0`) and, for `k > (e ^ 2 / 2) * E`, makes `2 d + d log(T /
  (2 k d)) < 0` (`not_lawa_projectedSgd_convergence_paper_range`). `lawa_projectedSgd_convergence`
  proves the bound for all `1 ≤ k ≤ E`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace Papers.arxiv_2411_13169

private lemma inv_nat_le_log_sub_pred {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ)⁻¹ ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hm1_pos)
  rw [Real.log_div hm_pos.ne' hm1_pos.ne', inv_div] at hlog
  linarith [show 1 - ((m - 1 : ℕ) : ℝ) / m = (m : ℝ)⁻¹ by
    rw [show ((m - 1 : ℕ) : ℝ) = m - 1 by push_cast [show 1 ≤ m by omega]; rfl]
    field_simp [hm_pos.ne']; ring]
private lemma sum_Icc_inv_le_one_add_log {k M : ℕ} (hk : 1 ≤ k) (hkM : k < M) :
    ∑ m ∈ Finset.Icc k (M - 1), (m : ℝ)⁻¹ ≤ 1 + Real.log ((M : ℝ) / (k : ℝ)) := by
  rw [show Finset.Icc k (M - 1) = insert k (Finset.Icc (k + 1) (M - 1)) by
    ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp [Finset.mem_Icc])]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hsum_le := (Finset.sum_le_sum (s := Finset.Icc (k + 1) (M - 1)) fun m hm ↦
    inv_nat_le_log_sub_pred (by simp only [Finset.mem_Icc] at hm; omega)).trans_eq
    (sum_Icc_sub_pred_eq (by omega) fun m ↦ Real.log (m : ℝ))
  have hlog_mono : Real.log ((M - 1 : ℕ) : ℝ) - Real.log k ≤ Real.log ((M : ℝ) / k) := by
    have : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div hM_pos.ne' hk_pos.ne']; gcongr; exact_mod_cast Nat.sub_le M 1
  linarith [inv_le_one_of_one_le₀ (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
private lemma sum_range_cast_eq {d : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range d, (j : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have hid : ((∑ j ∈ Finset.range d, j) * 2 : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_range_id_mul_two d
  simp only [Nat.cast_mul, Nat.cast_sum] at hid
  rw [show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by push_cast [hd]; rfl] at hid; linarith

section LawaDefs
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- Latest Weight Averaging (LAWA) iterate: uniform average of the end-of-epoch checkpoints
`w (e * d)` over the final `k` epochs `e ∈ Finset.Icc (E_epochs - k + 1) E_epochs`. -/
def lawaIterate (w : ℕ → E) (E_epochs d k : ℕ) : E :=
  (k : ℝ)⁻¹ • ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, w (e * d)

/-- Explicit sum expansion of `lawaIterate`. -/
theorem lawaIterate_def (w : ℕ → E) (E_epochs d k : ℕ) : lawaIterate w E_epochs d k =
    (k : ℝ)⁻¹ • ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, w (e * d) := by rfl

/-- Simplification lemma unfolding `lawaIterate`. -/
@[simp] theorem lawaIterate_apply (w : ℕ → E) (E_epochs d k : ℕ) : lawaIterate w E_epochs d k =
    (k : ℝ)⁻¹ • ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, w (e * d) := by rfl

/-- Representation of `lawaIterate` as `fwaIterate` over `E_epochs * d` total steps and window
`k * d` (`1 ≤ d`, `k ≤ E_epochs`) with end-of-epoch weights `ρ j = if d ∣ j then d else 0`. -/
theorem lawaIterate_eq_fwaIterate (w : ℕ → E) {E_epochs d k : ℕ} (hd : 1 ≤ d) (hkE : k ≤ E_epochs) :
    lawaIterate w E_epochs d k =
      fwaIterate w (fun j ↦ if d ∣ j then (d : ℝ) else 0) (E_epochs * d) (k * d) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [lawaIterate_def, fwaIterate_def]
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (k * d),
      (if d ∣ j then (d : ℝ) else 0) • w (E_epochs * d - k * d + j) =
      (d : ℝ) • ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, w (e * d) := by
    rw [show ∑ j ∈ Finset.Icc 1 (k * d),
        (if d ∣ j then (d : ℝ) else 0) • w (E_epochs * d - k * d + j) =
        ∑ j ∈ (Finset.Icc 1 (k * d)).filter (d ∣ ·), (d : ℝ) • w (E_epochs * d - k * d + j) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp,
      ← Finset.smul_sum]
    congr 1; refine Finset.sum_bij (fun j _ ↦ E_epochs - k + j / d) (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hj.2) (by omega)
        have := Nat.div_le_of_le_mul (show j ≤ d * k by linarith); omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        rw [← Nat.div_mul_cancel hj₁.2, ← Nat.div_mul_cancel hj₂.2, show j₁ / d = j₂ / d by omega])
      (fun e he ↦ by
        simp only [Finset.mem_Icc] at he; exact ⟨(e - (E_epochs - k)) * d, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by nlinarith [show 1 ≤ e - (E_epochs - k) by omega],
            by nlinarith [show e - (E_epochs - k) ≤ k by omega]⟩, dvd_mul_left d _⟩,
          by rw [Nat.mul_div_cancel _ (by omega)]; omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_filter] at hj; rw [(Nat.sub_mul E_epochs k d).symm,
        Nat.add_mul, Nat.div_mul_cancel hj.2])
  rw [hsum_eq, Nat.cast_mul, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
end LawaDefs

private lemma lawa_block_sum_eq (g : ℕ → ℝ) {E_epochs d k : ℕ} (hkE : k ≤ E_epochs) :
    ∑ t ∈ Finset.Icc (E_epochs * d - k * d + 1) (E_epochs * d), g t =
      ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, ∑ j ∈ Finset.range d, g (e * d - j) := by
  rw [(Nat.sub_mul E_epochs k d).symm]; induction k with
  | zero => simp
  | succ k' ih =>
      let e₀ := E_epochs - k'; have hle := Nat.mul_le_mul_right d (Nat.sub_le E_epochs k')
      have hstep : (E_epochs - (k' + 1)) * d + d = (E_epochs - k') * d := by
        rw [show E_epochs - k' = (E_epochs - (k' + 1)) + 1 by omega, Nat.add_mul, one_mul]
      have hsingle : ∑ t ∈ Finset.Icc ((E_epochs - (k' + 1)) * d + 1) ((E_epochs - k') * d), g t =
          ∑ j ∈ Finset.range d, g (e₀ * d - j) := by
        refine Finset.sum_bij (fun t _ ↦ e₀ * d - t) (fun _ ht ↦ ?_) (fun _ ht₁ _ ht₂ _ ↦ ?_)
          (fun j hj ↦ ⟨e₀ * d - j, ?_, ?_⟩) (fun _ ht ↦ ?_)
        · simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; dsimp [e₀]; omega
        · simp only [Finset.mem_Icc] at ht₁ ht₂; dsimp [e₀] at *; omega
        · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; dsimp [e₀]; omega
        · simp only [Finset.mem_range] at hj; dsimp [e₀]; omega
        · simp only [Finset.mem_Icc] at ht; rw [Nat.sub_sub_self (by dsimp [e₀]; omega)]
      rw [show Finset.Icc ((E_epochs - (k' + 1)) * d + 1) (E_epochs * d) =
          Finset.Icc ((E_epochs - (k' + 1)) * d + 1) ((E_epochs - k') * d) ∪
            Finset.Icc ((E_epochs - k') * d + 1) (E_epochs * d) by
        ext; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega), hsingle, ih (by omega),
        show Finset.Icc (E_epochs - (k' + 1) + 1) E_epochs =
          insert e₀ (Finset.Icc (E_epochs - k' + 1) E_epochs) by
          ext; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp [e₀]; omega,
        Finset.sum_insert (by simp [Finset.mem_Icc]; dsimp [e₀]; omega)]

section ConvergenceBounds
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [mΩ : MeasurableSpace Ω] {W : Set E} {F : E → ℝ} {gradF : E → E} {D : ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {α : ℕ → ℝ} {w ghat : ℕ → Ω → E} {G : ℝ}
section Helpers
variable (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
  (hF_cont : ContinuousOn F W) (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v)
  (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G)
include hW_ne hW_closed hW_conv hF_cont hgrad hD htraj
private lemma tail_avg_val_projectedSgd_le {c : ℝ} (hc : 0 < c)
    (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {T k : ℕ} (hT : 1 < T) (hk1 : 1 ≤ k)
    (hkT : k ≤ T / 2) {wStar : E} (hwStar : wStar ∈ W) :
    (k : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - k + 1) T, ∫ ω, (F (w t ω) - F wStar) ∂μ ≤
      ((2 + Real.log ((T : ℝ) / (2 * k))) / Real.sqrt T) * (D ^ 2 / c + 2 * c * G ^ 2) := by
  have hw_mem := htraj.mem_W hW_ne hW_closed hW_conv
  have hT_pos : (0 : ℝ) < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by positivity)
  let M : ℕ := T / 2; have hM1 : 1 ≤ M := by dsimp [M]; omega
  let A : ℝ := D ^ 2 / c + 2 * c * G ^ 2; have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  let g : ℕ → ℝ := fun t ↦ ∫ ω, (F (w t ω) - F wStar) ∂μ
  let V : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - m + 1) T, g t
  have hV_M : V M ≤ (3 / 2 / Real.sqrt (T : ℝ)) * A := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hT_le_3M : (T : ℝ) ≤ 3 * M := by exact_mod_cast (show T ≤ 3 * M by dsimp [M]; omega)
    have hsqrt_div : Real.sqrt T / (2 * (M : ℝ)) ≤ 3 / 2 / Real.sqrt T := by
      rw [div_le_div_iff₀ (by positivity) hT_pos]
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg T)]
    exact (mul_le_mul_of_nonneg_left (sum_Icc_F_sub_wStar_le hW_ne hW_closed hW_conv hF_cont hgrad
      hD htraj hc hα (a := T - M + 1) (T := T) (by omega) (by omega) hwStar)
      (inv_nonneg.mpr hM_pos.le)).trans (by
      rw [show (M : ℝ)⁻¹ * ((Real.sqrt T / 2) * A) = (Real.sqrt T / (2 * (M : ℝ))) * A by ring]
      exact mul_le_mul_of_nonneg_right hsqrt_div hA_nn)
  have hstep_m : ∀ m ∈ Finset.Icc k (M - 1),
      V m - V (m + 1) ≤ (1 / (2 * (m : ℝ) * Real.sqrt (T : ℝ))) * A := by
    intro m hm; simp only [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hTm1 : 1 ≤ T - m := by dsimp [M] at hm; omega
    have h2Tm : T ≤ 2 * (T - m) := by dsimp [M] at hm; omega
    have hsum_m := sum_Icc_F_sub_rv_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα
      (a := T - m) (T := T) hTm1 (by omega) (htraj.stronglyMeasurable_iterate hTm1)
      (hw_mem (T - m) hTm1) (htraj.integrable_sq_gradF hTm1)
    rw [show ∫ ω, ‖w (T - m) ω - w (T - m) ω‖ ^ 2 ∂μ = 0 by simp, zero_div, zero_add] at hsum_m
    have hsqrt_diff : Real.sqrt T - Real.sqrt ((T - m : ℕ) : ℝ) ≤ (m : ℝ) / Real.sqrt T := by
      have hprod : (Real.sqrt T - Real.sqrt ((T - m : ℕ) : ℝ)) *
          (Real.sqrt T + Real.sqrt ((T - m : ℕ) : ℝ)) = m := by
        have : ((T - m : ℕ) : ℝ) = T - m := by push_cast [show m ≤ T by omega]; rfl
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg T), Real.sq_sqrt (Nat.cast_nonneg (T - m))]
      exact (le_div_iff₀ hT_pos).mpr ((mul_le_mul_of_nonneg_left
        (by linarith [Real.sqrt_nonneg ((T - m : ℕ) : ℝ)])
        (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le T m)))).trans_eq hprod)
    have hcard : (Finset.Icc (T - m) T).card = m + 1 := by simp; omega
    have hα_sum_m : ∑ t ∈ Finset.Icc (T - m) T, α t ≤ ((m : ℝ) + 1) * (2 * c / Real.sqrt T) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ 2 * c / Real.sqrt T) fun t ht ↦ ?_).trans_eq
        (by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl)
      simp only [Finset.mem_Icc] at ht; rw [hα t (by omega)]
      have hsq_le : Real.sqrt (T : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
        rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : T ≤ 2 ^ 2 * t))
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hT_pos]; nlinarith
    have hV_diff_eq : V m - V (m + 1) = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ *
        ∑ t ∈ Finset.Icc (T - m) T, ∫ ω, (F (w t ω) - F (w (T - m) ω)) ∂μ := by
      have hsplit : ∑ t ∈ Finset.Icc (T - m) T, g t =
          g (T - m) + ∑ t ∈ Finset.Icc (T - m + 1) T, g t := by
        rw [show Finset.Icc (T - m) T = insert (T - m) (Finset.Icc (T - m + 1) T) by
          ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hcongr : ∀ t ∈ Finset.Icc (T - m) T,
          ∫ ω, (F (w t ω) - F (w (T - m) ω)) ∂μ = g t - g (T - m) := fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht; dsimp [g]
        rw [← integral_sub (integrable_F_sub_of_diam hW_ne hW_closed hW_conv hF_cont hgrad hD
          htraj hwStar (by omega)) (integrable_F_sub_of_diam hW_ne hW_closed hW_conv hF_cont
          hgrad hD htraj hwStar hTm1)]; congr 1; ext ω; ring
      have hsub_eq : ∑ t ∈ Finset.Icc (T - m) T, ∫ ω, (F (w t ω) - F (w (T - m) ω)) ∂μ =
          (∑ t ∈ Finset.Icc (T - m) T, g t) - ((m : ℝ) + 1) * g (T - m) := by
        rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, hcard,
          nsmul_eq_mul]; push_cast; rfl
      rw [show V (m + 1) = ((m : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.Icc (T - m) T, g t by
        dsimp [V]; rw [show T - (m + 1) + 1 = T - m by omega]; push_cast; rfl, hsub_eq]
      dsimp [V]; rw [hsplit]; field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]; ring
    have hsum_m' : ∑ t ∈ Finset.Icc (T - m) T, ∫ ω, (F (w t ω) - F (w (T - m) ω)) ∂μ ≤
        ((m : ℝ) + 1) * (1 / (2 * Real.sqrt T)) * A := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_diff (by positivity : 0 ≤ D ^ 2 / (2 * c))
      have h2 : (m : ℝ) * (1 / (2 * Real.sqrt T)) * (D ^ 2 / c) ≤
          ((m : ℝ) + 1) * (1 / (2 * Real.sqrt T)) * (D ^ 2 / c) := by gcongr; linarith
      have h3 := mul_le_mul_of_nonneg_left hα_sum_m (by positivity : 0 ≤ G ^ 2 / 2)
      dsimp [A]; linarith [show (D ^ 2 / (2 * c)) * ((m : ℝ) / Real.sqrt T) =
        (m : ℝ) * (1 / (2 * Real.sqrt T)) * (D ^ 2 / c) by ring,
        show (G ^ 2 / 2) * (((m : ℝ) + 1) * (2 * c / Real.sqrt T)) =
        ((m : ℝ) + 1) * (1 / (2 * Real.sqrt T)) * (2 * c * G ^ 2) by ring]
    rw [hV_diff_eq]; exact (mul_le_mul_of_nonneg_left hsum_m' (by positivity)).trans_eq
      (by field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)])
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) / (2 * (k : ℝ))) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : 2 * k ≤ T)))
  have hVk_VM : V k - V M ≤ ((1 + Real.log ((T : ℝ) / (2 * k))) / (2 * Real.sqrt T)) * A := by
    by_cases hk_eq : k = M
    · subst hk_eq; rw [sub_self]; positivity
    · have hkM_lt : k < M := lt_of_le_of_ne hkT hk_eq
      have htel : V k - V M = ∑ m ∈ Finset.Icc k (M - 1), (V m - V (m + 1)) := by
        rw [show V k - V M = V (k - 1 + 1) - V ((M - 1) + 1) by congr 2 <;> omega,
          ← sum_Icc_sub_succ_eq (by omega : k - 1 ≤ M - 1) V, show k - 1 + 1 = k by omega]
      have hsum_V : ∑ m ∈ Finset.Icc k (M - 1), (V m - V (m + 1)) ≤
          ((1 / (2 * Real.sqrt T)) * A) * ∑ m ∈ Finset.Icc k (M - 1), (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ (hstep_m m hm).trans_eq (by ring)
      have hlog_M : Real.log ((M : ℝ) / k) ≤ Real.log ((T : ℝ) / (2 * k)) := by
        have h2M : (2 : ℝ) * M ≤ T := by exact_mod_cast (by dsimp [M]; omega : 2 * M ≤ T)
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        exact Real.log_le_log (div_pos (Nat.cast_pos.mpr hM1) hk_pos)
          (by rw [div_le_div_iff₀ hk_pos (by positivity)]; nlinarith)
      rw [htel]; exact (hsum_V.trans (mul_le_mul_of_nonneg_left
        ((sum_Icc_inv_le_one_add_log hk1 hkM_lt).trans (add_le_add_right hlog_M 1))
        (by positivity))).trans_eq (by ring)
  have hcomb : V k ≤ ((2 + Real.log ((T : ℝ) / (2 * k)) / 2) / Real.sqrt T) * A := by
    linarith [show ((1 + Real.log ((T : ℝ) / (2 * k))) / (2 * Real.sqrt T)) * A +
      (3 / 2 / Real.sqrt T) * A =
      ((2 + Real.log ((T : ℝ) / (2 * k)) / 2) / Real.sqrt T) * A by ring]
  exact hcomb.trans (by gcongr; linarith)
private lemma lawa_jensen_le (hF_conv : ConvexOn ℝ W F) {E_epochs d k : ℕ}
    (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkE : k ≤ E_epochs) {wStar : E} (hwStar : wStar ∈ W) :
    ∫ ω, (F (lawaIterate (fun t ↦ w t ω) E_epochs d k) - F wStar) ∂μ ≤
      (k : ℝ)⁻¹ * ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs,
        ∫ ω, (F (w (e * d) ω) - F wStar) ∂μ := by
  let ρ : ℕ → ℝ := fun j ↦ if d ∣ j then (d : ℝ) else 0
  have hkd1 : 1 ≤ k * d := Nat.mul_pos (by omega) (by omega)
  have hkd_le : k * d ≤ E_epochs * d := Nat.mul_le_mul_right d hkE
  have hcard : (Finset.Icc (E_epochs - k + 1) E_epochs).card = k := by simp; omega
  have hρ_sum : ∑ j ∈ Finset.Icc 1 (k * d), ρ j = ((k * d : ℕ) : ℝ) := by
    have h1 := lawaIterate_eq_fwaIterate (fun _ ↦ (1 : ℝ)) hd hkE
    rw [lawaIterate_def, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), fwaIterate_def] at h1
    simp only [smul_eq_mul, mul_one] at h1
    exact ((inv_mul_eq_one₀ (Nat.cast_ne_zero.mpr (by omega))).mp h1.symm).symm
  have hj := fwa_jensen_integral_le hW_ne hW_closed hW_conv hF_conv hF_cont hgrad htraj hkd1
    hkd_le (ρ := ρ) (fun _ _ ↦ by dsimp [ρ]; split_ifs <;> positivity) hρ_sum hwStar
    (integrable_sq_sub_of_bounded hW_ne hW_closed hW_conv hD htraj le_rfl
      stronglyMeasurable_const (fun _ ↦ hwStar))
  rw [show (fun ω ↦ F (lawaIterate (fun t ↦ w t ω) E_epochs d k) - F wStar) =
      fun ω ↦ F (fwaIterate (fun t ↦ w t ω) ρ (E_epochs * d) (k * d)) - F wStar from
    funext fun ω ↦ by rw [lawaIterate_eq_fwaIterate _ hd hkE]]
  refine hj.trans_eq ?_; let g : ℕ → ℝ := fun t ↦ ∫ ω, (F (w t ω) - F wStar) ∂μ
  have hrhs := lawaIterate_eq_fwaIterate g hd hkE
  rw [fwaIterate_eq_sum_Icc g ρ hkd_le, Finset.smul_sum] at hrhs
  simpa only [lawaIterate_def, smul_eq_mul, mul_assoc] using hrhs.symm
private lemma epoch_offset_drift_le (hα_nn : ∀ t, 1 ≤ t → 0 ≤ α t) {wStar : E} (hwStar : wStar ∈ W)
    {e d j : ℕ} (he : 1 ≤ e) (hj : j < d) :
    (∫ ω, (F (w (e * d) ω) - F wStar) ∂μ) - ∫ ω, (F (w (e * d - j) ω) - F wStar) ∂μ ≤
      G ^ 2 * ∑ s ∈ Finset.range j, α (e * d - j + s) := by
  have hw_mem := htraj.mem_W hW_ne hW_closed hW_conv; have hed_ge : d ≤ e * d := by nlinarith
  have hed_j1 : 1 ≤ e * d - j := (by omega); have hed1 : 1 ≤ e * d := by omega
  rw [← integral_sub (integrable_F_sub_of_diam hW_ne hW_closed hW_conv hF_cont hgrad hD htraj
      hwStar hed1) (integrable_F_sub_of_diam hW_ne hW_closed hW_conv hF_cont hgrad hD htraj
      hwStar hed_j1),
    show (fun ω ↦ (F (w (e * d) ω) - F wStar) - (F (w (e * d - j) ω) - F wStar)) =
      fun ω ↦ F (w (e * d) ω) - F (w (e * d - j) ω) from funext fun _ ↦ by ring]
  have hpt (ω : Ω) : F (w (e * d) ω) - F (w (e * d - j) ω) ≤ ∑ s ∈ Finset.range j,
      α (e * d - j + s) * ((‖gradF (w (e * d) ω)‖ ^ 2 + ‖ghat (e * d - j + s) ω‖ ^ 2) / 2) := by
    have hsub := hgrad (w (e * d) ω) (hw_mem (e * d) hed1 ω)
      (w (e * d - j) ω) (hw_mem (e * d - j) hed_j1 ω)
    rw [show w (e * d - j) ω - w (e * d) ω = -(w (e * d) ω - w (e * d - j) ω) by abel,
      inner_neg_right] at hsub
    have hgen : ∀ m ≤ e * d, w (e * d - j + m) ω - w (e * d - j) ω =
        ∑ s ∈ Finset.range m, (w (e * d - j + s + 1) ω - w (e * d - j + s) ω) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih => intro hm; rw [Finset.sum_range_succ, ← ih (by omega), ← add_assoc]; abel
    have hnorm_sum : ‖w (e * d) ω - w (e * d - j) ω‖ ≤
        ∑ s ∈ Finset.range j, α (e * d - j + s) * ‖ghat (e * d - j + s) ω‖ := by
      have htel_w := hgen j (by omega); rw [Nat.sub_add_cancel (by omega)] at htel_w; rw [htel_w]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      have hs1 : 1 ≤ e * d - j + s := by omega
      rw [htraj.step_eq hs1 ω]; refine (metricProj_step_norm_le (hw_mem _ hs1 ω) _).trans_eq ?_
      rw [sub_self, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (hα_nn _ hs1)]
    have hmul : ‖gradF (w (e * d) ω)‖ * ‖w (e * d) ω - w (e * d - j) ω‖ ≤ ∑ s ∈ Finset.range j,
        α (e * d - j + s) * ((‖gradF (w (e * d) ω)‖ ^ 2 + ‖ghat (e * d - j + s) ω‖ ^ 2) / 2) := by
      refine (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      have := hα_nn _ (by omega : 1 ≤ e * d - j + s)
      nlinarith [sq_nonneg (‖gradF (w (e * d) ω)‖ - ‖ghat (e * d - j + s) ω‖)]
    linarith [(abs_le.mp (abs_real_inner_le_norm (gradF (w (e * d) ω))
      (w (e * d) ω - w (e * d - j) ω))).2]
  have hterm_int : ∀ s ∈ Finset.range j, Integrable (fun ω ↦ α (e * d - j + s) *
      ((‖gradF (w (e * d) ω)‖ ^ 2 + ‖ghat (e * d - j + s) ω‖ ^ 2) / 2)) μ := fun s _ ↦
    (((htraj.integrable_sq_gradF hed1).add
      (htraj.integrable_ghat_sq (by omega))).div_const 2).const_mul _
  refine (integral_mono (integrable_F_sub_of_gradF hW_ne hW_closed hW_conv hF_cont hgrad
    ((htraj.stronglyMeasurable_iterate hed1).mono (ℱ.le _))
    ((htraj.stronglyMeasurable_iterate hed_j1).mono (ℱ.le _)) (hw_mem _ hed1) (hw_mem _ hed_j1)
    (htraj.integrable_sq_gradF hed1) (htraj.integrable_sq_gradF hed_j1)
    (integrable_sq_sub_of_bounded hW_ne hW_closed hW_conv hD htraj hed1
      ((htraj.stronglyMeasurable_iterate hed_j1).mono (ℱ.le _)) (hw_mem _ hed_j1)))
    (integrable_finsetSum _ hterm_int) hpt).trans ?_
  rw [integral_finsetSum _ hterm_int, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [integral_const_mul, integral_div,
    integral_add (htraj.integrable_sq_gradF hed1) (htraj.integrable_ghat_sq (by omega))]
  have hmid :
      ((∫ ω, ‖gradF (w (e * d) ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ghat (e * d - j + s) ω‖ ^ 2 ∂μ) / 2 ≤ G ^ 2 := by
    linarith [integral_norm_sq_gradF_le htraj hed1,
      htraj.integral_ghat_sq_le (t := e * d - j + s) (by omega)]
  exact (mul_le_mul_of_nonneg_left hmid (hα_nn _ (by omega))).trans_eq (mul_comm _ _)
private lemma epoch_block_drift_le (hα_nn : ∀ t, 1 ≤ t → 0 ≤ α t) {wStar : E} (hwStar : wStar ∈ W)
    {e d : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) {B : ℝ} (hB : ∀ j < d, ∀ s < j, α (e * d - j + s) ≤ B) :
    ∑ j ∈ Finset.range d, ((∫ ω, (F (w (e * d) ω) - F wStar) ∂μ) -
        ∫ ω, (F (w (e * d - j) ω) - F wStar) ∂μ) ≤ ((d : ℝ) * ((d : ℝ) - 1) / 2) * (G ^ 2 * B) :=
  (Finset.sum_le_sum (g := fun j : ℕ ↦ (j : ℝ) * (G ^ 2 * B)) fun j hj ↦ by
    have hj' := Finset.mem_range.mp hj
    exact (epoch_offset_drift_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hα_nn hwStar he
      hj').trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ B) fun s hs ↦
        hB j hj' s (Finset.mem_range.mp hs)) (sq_nonneg G)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))).trans_eq
    (by rw [← Finset.sum_mul, sum_range_cast_eq hd])
private lemma epoch_sum_drift_ge2_le {c : ℝ} (hc : 0 < c)
    (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {wStar : E} (hwStar : wStar ∈ W)
    (a E_epochs d : ℕ) (ha2 : 2 ≤ a) (haE : a ≤ E_epochs) (hd : 1 < d) :
    ∑ e ∈ Finset.Icc a E_epochs, ∑ j ∈ Finset.range d,
        ((∫ ω, (F (w (e * d) ω) - F wStar) ∂μ) - ∫ ω, (F (w (e * d - j) ω) - F wStar) ∂μ) ≤
      (((d : ℝ) * ((d : ℝ) - 1) / 2) * (c * G ^ 2 / Real.sqrt (d : ℝ))) *
        (2 * (Real.sqrt ((E_epochs - 1 : ℕ) : ℝ) - Real.sqrt ((a - 2 : ℕ) : ℝ))) := by
  have hα_nn : ∀ t, 1 ≤ t → 0 ≤ α t := fun t ht ↦ by rw [hα t ht]; positivity
  have hd_pos : (0 : ℝ) < d := (by positivity); have hd1 : (1 : ℝ) ≤ d := mod_cast hd.le
  have hper_e : ∀ e ∈ Finset.Icc a E_epochs, ∑ j ∈ Finset.range d,
      ((∫ ω, (F (w (e * d) ω) - F wStar) ∂μ) - ∫ ω, (F (w (e * d - j) ω) - F wStar) ∂μ) ≤
      (((d : ℝ) * ((d : ℝ) - 1) / 2) * (c * G ^ 2 / Real.sqrt d)) *
        (Real.sqrt ((e - 1 : ℕ) : ℝ))⁻¹ := by
    intro e he; simp only [Finset.mem_Icc] at he
    have he1_pos : 0 < (e - 1) * d := Nat.mul_pos (by omega) (by omega)
    refine (epoch_block_drift_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hα_nn hwStar
      (by omega) (by omega) (B := c / (Real.sqrt ((e - 1 : ℕ) : ℝ) * Real.sqrt d))
      fun j hj s _ ↦ ?_).trans_eq (by ring)
    have : e * d = (e - 1) * d + d := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, Nat.add_mul, one_mul]
    rw [hα _ (by omega), ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
    exact div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he1_pos))
      (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : (e - 1) * d ≤ e * d - j + s)))
  have hbij_e : ∑ e ∈ Finset.Icc a E_epochs, (Real.sqrt ((e - 1 : ℕ) : ℝ))⁻¹ =
      ∑ m ∈ Finset.Icc (a - 1) (E_epochs - 1), (Real.sqrt (m : ℝ))⁻¹ :=
    Finset.sum_bij (fun e _ ↦ e - 1) (fun _ he ↦ by simp only [Finset.mem_Icc] at he ⊢; omega)
      (fun _ he₁ _ he₂ _ ↦ by simp only [Finset.mem_Icc] at he₁ he₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at hm; omega,
        by simp only [Finset.mem_Icc] at hm; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
  refine (Finset.sum_le_sum hper_e).trans ?_; rw [← Finset.mul_sum, hbij_e]
  exact mul_le_mul_of_nonneg_left ((sum_Icc_inv_sqrt_sub_le (by omega) (by omega)).trans_eq
    (by rw [show a - 1 - 1 = a - 2 by omega]))
    (mul_nonneg (div_nonneg (mul_nonneg hd_pos.le (by linarith)) zero_le_two) (by positivity))
private lemma lawa_drift_lt_le {c : ℝ} (hc : 0 < c)
    (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {E_epochs d k : ℕ} (hE : 1 < E_epochs)
    (hd : 1 < d) (hk1 : 1 ≤ k) (hk_lt : k < E_epochs) {wStar : E} (hwStar : wStar ∈ W) :
    ((k * d : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs,
        ∑ j ∈ Finset.range d, ((∫ ω, (F (w (e * d) ω) - F wStar) ∂μ) -
          ∫ ω, (F (w (e * d - j) ω) - F wStar) ∂μ) ≤
      (((d : ℝ) - 1) / Real.sqrt ((E_epochs * d : ℕ) : ℝ)) * (D ^ 2 / c + 2 * c * G ^ 2) := by
  have hd_pos : (0 : ℝ) < d := (by positivity); have hk_pos : (0 : ℝ) < k := by positivity
  have hE_pos : (0 : ℝ) < E_epochs := (by positivity); have hd1 : (1 : ℝ) ≤ d := mod_cast hd.le
  have hraw := epoch_sum_drift_ge2_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα hwStar
    (E_epochs - k + 1) E_epochs d (by omega) (by omega) hd
  rw [show E_epochs - k + 1 - 2 = E_epochs - k - 1 by omega] at hraw
  let x := Real.sqrt ((E_epochs - 1 : ℕ) : ℝ); let y := Real.sqrt ((E_epochs - k - 1 : ℕ) : ℝ)
  have hxy_prod : (x - y) * (x + y) = k := by
    have : ((E_epochs - 1 : ℕ) : ℝ) = ((E_epochs - k - 1 : ℕ) : ℝ) + k := by
      exact_mod_cast (by omega : E_epochs - 1 = E_epochs - k - 1 + k)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (E_epochs - 1)),
      Real.sq_sqrt (Nat.cast_nonneg (E_epochs - k - 1))]
  have hsqrtE_le : Real.sqrt E_epochs ≤ 2 * (x + y) := by
    have h4 : Real.sqrt (E_epochs : ℝ) ≤ 2 * x := by
      rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : E_epochs ≤ 2 ^ 2 * (E_epochs - 1)))
    linarith [Real.sqrt_nonneg ((E_epochs - k - 1 : ℕ) : ℝ)]
  have hxy_nn : 0 ≤ x - y := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : E_epochs - k - 1 ≤ E_epochs - 1)))
  have h2xy_le : 2 * (x - y) ≤ 4 * (k : ℝ) / Real.sqrt E_epochs := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hE_pos)]
    nlinarith [mul_le_mul_of_nonneg_left hsqrtE_le hxy_nn]
  refine (mul_le_mul_of_nonneg_left (hraw.trans (mul_le_mul_of_nonneg_left h2xy_le
    (mul_nonneg (div_nonneg (mul_nonneg hd_pos.le (by linarith)) zero_le_two) (by positivity))))
    (by positivity)).trans ?_
  have hid : ((k * d : ℕ) : ℝ)⁻¹ * ((((d : ℝ) * ((d : ℝ) - 1) / 2) * (c * G ^ 2 / Real.sqrt d)) *
      (4 * (k : ℝ) / Real.sqrt E_epochs)) =
      (((d : ℝ) - 1) / Real.sqrt ((E_epochs * d : ℕ) : ℝ)) * (2 * c * G ^ 2) := by
    simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg E_epochs)]
    field_simp [hk_pos.ne', hd_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne',
      (Real.sqrt_pos.mpr hE_pos).ne']; ring
  rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith [div_nonneg (sq_nonneg D) hc.le])
    (div_nonneg (by linarith) (Real.sqrt_nonneg _))
private lemma epoch_one_drift_le {c : ℝ} (hc : 0 < c)
    (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {wStar : E} (hwStar : wStar ∈ W) (d : ℕ) :
    ∑ j ∈ Finset.range d, ((∫ ω, (F (w (1 * d) ω) - F wStar) ∂μ) -
        ∫ ω, (F (w (1 * d - j) ω) - F wStar) ∂μ) ≤
      (d : ℝ) * Real.sqrt (d : ℝ) * (D ^ 2 / c + 2 * c * G ^ 2) := by
  have hα_nn : ∀ t, 1 ≤ t → 0 ≤ α t := fun t ht ↦ by rw [hα t ht]; positivity
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.sqrt d * (D ^ 2 / c + 2 * c * G ^ 2))
    fun j hj ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hj' := Finset.mem_range.mp hj; rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
  · rw [Nat.sub_zero, sub_self]; positivity
  · have h1 := epoch_offset_drift_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hα_nn
      hwStar (e := 1) le_rfl hj'; rw [one_mul] at h1 ⊢
    have hbij_s : ∑ s ∈ Finset.range j, c * (Real.sqrt ((s + 1 : ℕ) : ℝ))⁻¹ =
        ∑ t ∈ Finset.Icc 1 j, c * (Real.sqrt (t : ℝ))⁻¹ := Finset.sum_bij (fun s _ ↦ s + 1)
      (fun _ hs ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ _ _ _ ↦ by omega)
      (fun t ht ↦ ⟨t - 1, Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at ht; omega),
        by simp only [Finset.mem_Icc] at ht; omega⟩) (fun _ _ ↦ rfl)
    have hle_s : ∑ s ∈ Finset.range j, α (d - j + s) ≤
        c * ∑ t ∈ Finset.Icc 1 j, (Real.sqrt (t : ℝ))⁻¹ := by
      rw [Finset.mul_sum, ← hbij_s]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [hα _ (by omega), div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : s + 1 ≤ d - j + s)))) hc.le
    have hα_j : ∑ s ∈ Finset.range j, α (d - j + s) ≤ 2 * c * Real.sqrt d := by
      nlinarith [(sum_Icc_inv_sqrt_le (a := 1) (T := j) le_rfl (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hj'.le)) zero_le_two)]
    exact h1.trans ((by nlinarith [sq_nonneg G] :
      G ^ 2 * ∑ s ∈ Finset.range j, α (d - j + s) ≤ Real.sqrt d * (2 * c * G ^ 2)).trans
      (mul_le_mul_of_nonneg_left (by linarith [div_nonneg (sq_nonneg D) hc.le]) (by positivity)))
end Helpers

/-- Suboptimality bound for uniform tail-averaging FWA (`ρ j = 1` for `j ∈ Finset.Icc 1 k`) along a
projected SGD trajectory on nonempty closed convex `W` of diameter `≤ D` (`1 < T`, `1 ≤ k ≤ T / 2`,
`α t = c / Real.sqrt t`, `0 < c`, `wStar ∈ W`). -/
theorem fwa_projectedSgd_convergence_tail (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) (hF_conv : ConvexOn ℝ W F) (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v)
    (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {c : ℝ}
    (hc : 0 < c) (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {T k : ℕ} (hT : 1 < T)
    (hk1 : 1 ≤ k) (hkT : k ≤ T / 2) {ρ : ℕ → ℝ} (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1)
    {wStar : E} (hwStar : wStar ∈ W) : ∫ ω, (F (fwaIterate (fun t ↦ w t ω) ρ T k) - F wStar) ∂μ ≤
      ((2 + Real.log ((T : ℝ) / (2 * (k : ℝ)))) / Real.sqrt (T : ℝ)) *
        (D ^ 2 / c + 2 * c * G ^ 2) := by
  rw [show (fun ω ↦ F (fwaIterate (fun t ↦ w t ω) ρ T k) - F wStar) =
      fun ω ↦ F (fwaIterate (fun t ↦ w t ω) (fun _ ↦ 1) T k) - F wStar from
    funext fun ω ↦ by rw [fwaIterate_congr_rho _ hρ]]
  have hj := fwa_jensen_integral_le hW_ne hW_closed hW_conv hF_conv hF_cont hgrad htraj hk1
    (by omega : k ≤ T) (ρ := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (by simp) hwStar
    (integrable_sq_sub_of_bounded hW_ne hW_closed hW_conv hD htraj le_rfl
      stronglyMeasurable_const (fun _ ↦ hwStar))
  simp only [mul_one, ← Finset.mul_sum] at hj
  exact hj.trans (tail_avg_val_projectedSgd_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα
    hT hk1 hkT hwStar)

/-- Last-iterate suboptimality bound for projected SGD on nonempty closed convex `W` of diameter
`≤ D`, with decaying step sizes `α t = c / Real.sqrt t` (`0 < c`), `1 < T`, and `wStar ∈ W`. -/
theorem sgd_projected_last_iterate_convergence (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) (hF_conv : ConvexOn ℝ W F) (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v)
    (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {c : ℝ}
    (hc : 0 < c) (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {T : ℕ} (hT : 1 < T)
    {wStar : E} (hwStar : wStar ∈ W) : ∫ ω, (F (w T ω) - F wStar) ∂μ ≤
      ((2 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) * (D ^ 2 / c + 2 * c * G ^ 2) := by
  have htail := fwa_projectedSgd_convergence_tail hW_ne hW_closed hW_conv hF_conv hF_cont hgrad hD
    htraj hc hα hT le_rfl (by omega : 1 ≤ T / 2) (ρ := fun _ ↦ 1) (fun _ _ ↦ rfl) hwStar
  rw [show (fun ω ↦ F (w T ω) - F wStar) =
      fun ω ↦ F (fwaIterate (fun t ↦ w t ω) (fun _ ↦ 1) T 1) - F wStar from
    funext fun ω ↦ by rw [fwaIterate_one _ rfl (by omega : 1 ≤ T)]]
  have hlog : Real.log ((T : ℝ) / (2 * ((1 : ℕ) : ℝ))) ≤ Real.log (T : ℝ) := Real.log_le_log
    (by positivity) (by simp [div_le_self (Nat.cast_nonneg T) one_le_two])
  exact htail.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (by positivity))

/-- Suboptimality bound for Latest Weight Averaging (LAWA) along a projected SGD trajectory on
nonempty closed convex `W` of diameter `≤ D`, over `E_epochs` epochs of length `d` (`1 < E_epochs`,
`1 < d`) with `α t = c / Real.sqrt t` (`0 < c`), for all `1 ≤ k ≤ E_epochs` and `wStar ∈ W`. -/
theorem lawa_projectedSgd_convergence (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) (hF_conv : ConvexOn ℝ W F) (hF_cont : ContinuousOn F W)
    (hgrad : ∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v)
    (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (htraj : IsProjSgdTraj W μ ℱ α w ghat gradF G) {c : ℝ}
    (hc : 0 < c) (hα : ∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) {E_epochs d k : ℕ}
    (hE : 1 < E_epochs) (hd : 1 < d) (hk1 : 1 ≤ k) (hkE : k ≤ E_epochs) {wStar : E}
    (hwStar : wStar ∈ W) : ∫ ω, (F (lawaIterate (fun t ↦ w t ω) E_epochs d k) - F wStar) ∂μ ≤
      ((2 * (d : ℝ) + (d : ℝ) * Real.log (((E_epochs * d : ℕ) : ℝ) / (2 * (k : ℝ) * (d : ℝ)))) /
        Real.sqrt ((E_epochs * d : ℕ) : ℝ)) * (D ^ 2 / c + 2 * c * G ^ 2) := by
  set T : ℕ := E_epochs * d with hT_def; set A : ℝ := D ^ 2 / c + 2 * c * G ^ 2
  let g : ℕ → ℝ := fun t ↦ ∫ ω, (F (w t ω) - F wStar) ∂μ
  have hT : 1 < T := (by rw [hT_def]; nlinarith); have hA_nn : 0 ≤ A := by positivity
  have hd_pos : (0 : ℝ) < d := (by positivity); have hk_pos : (0 : ℝ) < k := by positivity
  have hE_pos : (0 : ℝ) < E_epochs := by positivity
  have hT_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlawa_decomp : (k : ℝ)⁻¹ * ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, g (e * d) =
      ((k * d : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - k * d + 1) T, g t +
        ((k * d : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs,
          ∑ j ∈ Finset.range d, (g (e * d) - g (e * d - j)) := by
    rw [show ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, ∑ j ∈ Finset.range d,
        (g (e * d) - g (e * d - j)) = (d : ℝ) *
        (∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, g (e * d)) -
        ∑ t ∈ Finset.Icc (T - k * d + 1) T, g t by
      rw [hT_def, lawa_block_sum_eq g hkE, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul],
      Nat.cast_mul]; field_simp [hk_pos.ne', hd_pos.ne']; ring
  refine (lawa_jensen_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hF_conv
    (by omega) hk1 hkE hwStar).trans ?_
  change (k : ℝ)⁻¹ * ∑ e ∈ Finset.Icc (E_epochs - k + 1) E_epochs, g (e * d) ≤
    ((2 * (d : ℝ) + (d : ℝ) * Real.log ((T : ℝ) / (2 * (k : ℝ) * (d : ℝ)))) / Real.sqrt T) * A
  rw [hlawa_decomp]; have hlog_lb : -Real.log 2 ≤ Real.log ((T : ℝ) / (2 * k * d)) := by
    rw [← Real.log_inv]; refine Real.log_le_log (by norm_num) ?_
    rw [hT_def, Nat.cast_mul, mul_div_mul_right _ _ hd_pos.ne', inv_eq_one_div,
      div_le_div_iff₀ zero_lt_two (by positivity)]
    linarith [show (k : ℝ) ≤ E_epochs by exact_mod_cast hkE]
  rcases lt_or_eq_of_le hkE with hk_lt | hk_eq
  · have hdrift := lawa_drift_lt_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα hE hd
      hk1 hk_lt hwStar; rw [← hT_def] at hdrift
    by_cases hk_half : k ≤ E_epochs / 2
    · have hkd_le : k * d ≤ T / 2 := by
        have := Nat.mul_le_mul_right d (show 2 * k ≤ E_epochs by omega)
        rw [show (2 * k) * d = 2 * (k * d) by ring] at this; omega
      have htail_kd := tail_avg_val_projectedSgd_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj
        hc hα hT (k := k * d) (by nlinarith) hkd_le hwStar
      have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hlog_nn : 0 ≤ Real.log ((T : ℝ) / (2 * k * d)) := by
        apply Real.log_nonneg; rw [one_le_div (by positivity)]; simpa [Nat.cast_mul, mul_assoc]
          using (show (2 * (k * d) : ℝ) ≤ T by exact_mod_cast (by omega))
      rw [show (2 : ℝ) * ((k * d : ℕ) : ℝ) = 2 * k * d by push_cast; ring] at htail_kd
      refine (add_le_add htail_kd hdrift).trans ?_
      rw [show ((2 + Real.log ((T : ℝ) / (2 * k * d))) / Real.sqrt T) * A +
          (((d : ℝ) - 1) / Real.sqrt T) * A =
          (((2 + Real.log ((T : ℝ) / (2 * k * d))) + ((d : ℝ) - 1)) / Real.sqrt T) * A by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) hT_pos.le) hA_nn
    · have hkd1 : 1 ≤ k * d := Nat.mul_pos (by omega) (by omega)
      have hkd_le_T : k * d ≤ T := by rw [hT_def]; exact Nat.mul_le_mul_right d hkE
      have hsum_t := sum_Icc_F_sub_wStar_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα
        (a := T - k * d + 1) (T := T) (by omega) (by omega) hwStar
      have h2kd : (T : ℝ) ≤ 2 * ((k * d : ℕ) : ℝ) := by
        rw [hT_def]; exact_mod_cast (show E_epochs * d ≤ 2 * (k * d) by
          nlinarith [Nat.mul_le_mul_right d (show E_epochs ≤ 2 * k by omega)])
      have hfrac : ((k * d : ℕ) : ℝ)⁻¹ * (Real.sqrt T / 2) ≤ 1 / Real.sqrt T := by
        have : (0 : ℝ) < ((k * d : ℕ) : ℝ) := Nat.cast_pos.mpr hkd1
        rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hT_pos]
        nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg T)]
      have hterm1 : ((k * d : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - k * d + 1) T, g t ≤
          (1 / Real.sqrt T) * A := (mul_le_mul_of_nonneg_left hsum_t (by positivity)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hfrac hA_nn)
      refine (add_le_add hterm1 hdrift).trans ?_
      rw [show (1 / Real.sqrt T) * A + (((d : ℝ) - 1) / Real.sqrt T) * A =
          ((d : ℝ) / Real.sqrt T) * A by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) hT_pos.le) hA_nn
  · subst k; have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.le
    have hterm1 : ((E_epochs * d : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (T - E_epochs * d + 1) T, g t ≤
        (1 / (2 * Real.sqrt T)) * A := by
      rw [show T - E_epochs * d + 1 = 1 by omega, ← hT_def]
      have hid : (T : ℝ)⁻¹ * (Real.sqrt T / 2) = 1 / (2 * Real.sqrt T) := by
        rw [inv_mul_eq_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
        nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg T)]
      exact (mul_le_mul_of_nonneg_left (sum_Icc_F_sub_wStar_le hW_ne hW_closed hW_conv hF_cont
        hgrad hD htraj hc hα (a := 1) (T := T) le_rfl (by omega) hwStar)
        (by positivity)).trans_eq (by rw [← mul_assoc, hid])
    have he1_drift :=
      epoch_one_drift_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα hwStar d
    have hrest_raw := epoch_sum_drift_ge2_le hW_ne hW_closed hW_conv hF_cont hgrad hD htraj hc hα
      hwStar 2 E_epochs d le_rfl (by omega) hd
    have hrest : ∑ e ∈ Finset.Icc 2 E_epochs, ∑ j ∈ Finset.range d, (g (e * d) - g (e * d - j)) ≤
        ((E_epochs : ℝ) * d * ((d : ℝ) - 1) / (2 * Real.sqrt T)) * A := by
      have hsq_le : 2 * (Real.sqrt ((E_epochs - 1 : ℕ) : ℝ) - Real.sqrt ((2 - 2 : ℕ) : ℝ)) ≤
          2 * Real.sqrt E_epochs := by
        simp only [Nat.sub_self, Nat.cast_zero, Real.sqrt_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le E_epochs 1)) zero_le_two
      have hid : (((d : ℝ) * ((d : ℝ) - 1) / 2) * (c * G ^ 2 / Real.sqrt d)) *
          (2 * Real.sqrt E_epochs) =
          ((E_epochs : ℝ) * d * ((d : ℝ) - 1) / (2 * Real.sqrt T)) * (2 * c * G ^ 2) := by
        rw [hT_def, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg E_epochs)]
        field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hE_pos).ne']
        rw [Real.sq_sqrt (Nat.cast_nonneg E_epochs)]
      refine (hrest_raw.trans (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg
        (div_nonneg (mul_nonneg hd_pos.le (by linarith)) zero_le_two) (by positivity)))).trans ?_
      rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith [div_nonneg (sq_nonneg D) hc.le])
        (div_nonneg (mul_nonneg (mul_nonneg hE_pos.le hd_pos.le) (by linarith)) (by positivity))
    have hE_ge2 : (2 : ℝ) ≤ E_epochs := by exact_mod_cast hE
    have hsqrtE_le : Real.sqrt E_epochs ≤ (3 / 4) * E_epochs := by
      have : Real.sqrt (E_epochs : ℝ) ^ 2 ≤ ((3 / 4) * E_epochs) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg E_epochs)]; nlinarith
      nlinarith [Real.sqrt_nonneg (E_epochs : ℝ)]
    have he1_frac : (T : ℝ)⁻¹ * ((d : ℝ) * Real.sqrt d) ≤ (3 / 4) * d / Real.sqrt T := by
      rw [show (T : ℝ)⁻¹ * (d * Real.sqrt d) = Real.sqrt d / E_epochs by
        rw [hT_def, Nat.cast_mul]; field_simp [hE_pos.ne', hd_pos.ne'],
        div_le_div_iff₀ hE_pos hT_pos, show Real.sqrt T = Real.sqrt E_epochs * Real.sqrt d by
          rw [hT_def, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]]
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have hrest_eq : (T : ℝ)⁻¹ * ((E_epochs : ℝ) * d * ((d : ℝ) - 1) / (2 * Real.sqrt T)) =
        ((d : ℝ) - 1) / (2 * Real.sqrt T) := by
      rw [show (T : ℝ) = E_epochs * d by rw [hT_def, Nat.cast_mul]]
      field_simp [hE_pos.ne', hd_pos.ne', hT_pos.ne']
    have hterm2 : ((E_epochs * d : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.Icc (E_epochs - E_epochs + 1) E_epochs,
        ∑ j ∈ Finset.range d, (g (e * d) - g (e * d - j)) ≤
        ((3 / 4) * d / Real.sqrt T + ((d : ℝ) - 1) / (2 * Real.sqrt T)) * A := by
      rw [Nat.sub_self, zero_add, show Finset.Icc 1 E_epochs = insert 1 (Finset.Icc 2 E_epochs) by
        ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp [Finset.mem_Icc]), ← hT_def]
      refine (mul_le_mul_of_nonneg_left (add_le_add he1_drift hrest) (by positivity)).trans ?_
      rw [show (T : ℝ)⁻¹ * ((d : ℝ) * Real.sqrt d * A +
            ((E_epochs : ℝ) * d * ((d : ℝ) - 1) / (2 * Real.sqrt T)) * A) =
          ((T : ℝ)⁻¹ * ((d : ℝ) * Real.sqrt d) + (T : ℝ)⁻¹ *
            ((E_epochs : ℝ) * d * ((d : ℝ) - 1) / (2 * Real.sqrt T))) * A by ring, hrest_eq]
      exact mul_le_mul_of_nonneg_right (add_le_add he1_frac le_rfl) hA_nn
    refine (add_le_add hterm1 hterm2).trans ?_
    rw [show (1 / (2 * Real.sqrt T)) * A +
        ((3 / 4) * d / Real.sqrt T + ((d : ℝ) - 1) / (2 * Real.sqrt T)) * A =
        (((5 / 4) * (d : ℝ)) / Real.sqrt T) * A by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) hT_pos.le) hA_nn
end ConvergenceBounds

section NonVacuityWitness
private noncomputable def witnessE0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
private noncomputable def witnessV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
private noncomputable def witnessGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else (‖x‖)⁻¹ • x
private noncomputable def witnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t ≤ 1 then ⊥ else inferInstance
  mono' _ _ _ := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' _ := by split_ifs <;> [exact bot_le; exact le_rfl]
private noncomputable def witnessPair (W : Set (EuclideanSpace ℝ (Fin 2))) (α : ℕ → ℝ) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (witnessE0, 0)
  | 1, b => (witnessE0, witnessGrad witnessE0 + if b then witnessV else -witnessV)
  | t + 2, b => let p := witnessPair W α (t + 1) b
      let u := Optimization.metricProj W (p.1 - α (t + 1) • p.2); (u, witnessGrad u)
private lemma witnessE0_norm : ‖witnessE0‖ = 1 / 2 := by
  nlinarith [norm_nonneg witnessE0, show ‖witnessE0‖ ^ 2 = (1 / 2) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, witnessE0]]
private lemma witnessV_norm : ‖witnessV‖ = 1 / 2 := by
  nlinarith [norm_nonneg witnessV, show ‖witnessV‖ ^ 2 = (1 / 2) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, witnessV]]
private lemma witnessE0_ne_zero : witnessE0 ≠ 0 := fun h ↦ by
  have := witnessE0_norm; rw [h, norm_zero] at this; norm_num at this
private lemma witnessGrad_subgrad (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ + ⟪witnessGrad u, v - u⟫_ℝ ≤ ‖v‖ := by
  dsimp [witnessGrad]; split_ifs with hu
  · subst hu; simp [norm_nonneg]
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [mul_le_mul_of_nonneg_left (show ⟪u, v⟫_ℝ - ‖u‖ ^ 2 ≤ ‖u‖ * ‖v‖ - ‖u‖ ^ 2 by
        linarith [real_inner_le_norm u v]) (inv_nonneg.mpr hun.le),
      show (‖u‖)⁻¹ * (‖u‖ * ‖v‖ - ‖u‖ ^ 2) = ‖v‖ - ‖u‖ by field_simp [hun.ne']]
private lemma witnessGrad_norm_le (x : EuclideanSpace ℝ (Fin 2)) : ‖witnessGrad x‖ ≤ 1 := by
  dsimp [witnessGrad]; split_ifs with hx
  · simp
  · have hxn := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']

/-- Concrete 2D non-smooth convex non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with
`W = Metric.closedBall 0 1`, `F w = ‖w‖` (`¬ DifferentiableAt ℝ F 0`), unbiased stochastic
subgradients `ghat` over `ProbabilityTheory.uniformOn Set.univ` (`ghat 1 true ≠ ghat 1 false`,
`w 2 true ≠ w 2 false`), and `E_epochs = 2`, `d = 2`, `k = 1` jointly inhabiting all hypotheses. -/
theorem exists_nontrivial_projectedSgd_lawa :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (μ : Measure Bool)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (α : ℕ → ℝ)
      (w ghat : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (D G c : ℝ) (E_epochs d k : ℕ)
      (wStar : EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure μ ∧ ¬ DifferentiableAt ℝ F 0 ∧
      ghat 1 true ≠ ghat 1 false ∧ w 2 true ≠ w 2 false ∧ W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧
      ConvexOn ℝ W F ∧ ContinuousOn F W ∧ (∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) ∧
      (∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) ∧ 0 < G ∧ IsProjSgdTraj W μ ℱ α w ghat gradF G ∧
      0 < c ∧ (∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) ∧ 1 < E_epochs ∧ 1 < d ∧
      1 ≤ k ∧ k ≤ E_epochs / 2 ∧ k ≤ E_epochs ∧ 1 ≤ k * d ∧ k * d ≤ (E_epochs * d) / 2 ∧
      wStar ∈ W := by
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
  let α : ℕ → ℝ := fun t ↦ (1 / 4 : ℝ) / Real.sqrt (t : ℝ)
  let w := fun t b ↦ (witnessPair W α t b).1; let ghat := fun t b ↦ (witnessPair W α t b).2
  let μ0 : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have hμ0 : IsProbabilityMeasure μ0 := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  refine ⟨W, F, witnessGrad, μ0, witnessFiltration, α, w, ghat, 2, 2, 1 / 4, 2, 2, 1, 0, hμ0, ?_⟩
  have h0W : (0 : EuclideanSpace ℝ (Fin 2)) ∈ W := by simp [W]
  have hW_conv : Convex ℝ W := convex_closedBall 0 1
  have hghat_norm : ∀ t, 1 ≤ t → ∀ b, ‖ghat t b‖ ≤ 2 := by
    intro t ht b; rcases eq_or_lt_of_le ht with rfl | hgt
    · change ‖witnessGrad witnessE0 + if b then witnessV else -witnessV‖ ≤ 2
      have hv : ‖if b then witnessV else -witnessV‖ ≤ 1 / 2 := by split_ifs <;> simp [witnessV_norm]
      exact (norm_add_le _ _).trans (by linarith [witnessGrad_norm_le witnessE0])
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
      exact (witnessGrad_norm_le _).trans (by norm_num)
  have hghat1_ne : ghat 1 true ≠ ghat 1 false := fun heq ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
    simp [ghat, witnessPair, witnessE0, witnessV, Fin.isValue] at h1; norm_num at h1
  refine ⟨?_, hghat1_ne, ?_, ⟨0, h0W⟩, Metric.isClosed_closedBall, hW_conv, convexOn_norm hW_conv,
    continuous_norm.continuousOn, fun u _ v _ ↦ witnessGrad_subgrad u v, ?_, by norm_num, ?_,
    by norm_num, fun _ _ ↦ rfl, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, h0W⟩
  · intro hdiff; have hline : HasDerivAt (fun t : ℝ ↦ t • witnessE0) witnessE0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const witnessE0
    have hcomp : DifferentiableAt ℝ (F ∘ fun t : ℝ ↦ t • witnessE0) 0 :=
      DifferentiableAt.comp 0 (by simpa using hdiff) hline.differentiableAt
    rw [show (F ∘ fun t : ℝ ↦ t • witnessE0) = fun t : ℝ ↦ (1 / 2 : ℝ) * |t| from funext fun t ↦ by
      simp [F, norm_smul, witnessE0_norm]; ring] at hcomp
    exact not_differentiableAt_abs_zero (by simpa using hcomp.const_mul (2 : ℝ))
  · intro heq; have hstep_b : ∀ b : Bool, w 2 b = witnessE0 - (1 / 4 : ℝ) • ghat 1 b := fun b ↦ by
      have hmem : witnessE0 - (1 / 4 : ℝ) • ghat 1 b ∈ W := by
        simp only [W, Metric.mem_closedBall, dist_zero_right]; refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), witnessE0_norm]
        linarith [hghat_norm 1 le_rfl b]
      change Optimization.metricProj W (witnessE0 - α 1 • ghat 1 b) = _
      rw [show α 1 = 1 / 4 by simp [α], Optimization.metricProj_eq_self hmem]
    rw [hstep_b true, hstep_b false, sub_right_inj] at heq
    exact hghat1_ne (smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) heq)
  · intro u hu v hv; simp only [W, Metric.mem_closedBall, dist_zero_right] at hu hv
    linarith [norm_sub_le u v]
  · rw [isProjSgdTraj_iff]
    refine ⟨?_, fun t ht _ ↦ by obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩; rfl,
      ?_, fun _ _ ↦ (Measurable.of_discrete).aestronglyMeasurable,
      fun _ _ ↦ Integrable.of_finite, ?_, ?_⟩
    · intro _; simp only [w, witnessPair, W, Metric.mem_closedBall, dist_zero_right, witnessE0_norm]
      norm_num
    · intro t ht; rcases eq_or_lt_of_le ht with rfl | hgt
      · exact (stronglyMeasurable_const : StronglyMeasurable[witnessFiltration 1] fun _ ↦ witnessE0)
      · rw [show witnessFiltration t = (inferInstance : MeasurableSpace Bool) from
          ite_eq_right_iff.mpr (by omega)]; exact (Measurable.of_discrete).stronglyMeasurable
    · intro t ht; rcases eq_or_lt_of_le ht with rfl | hgt
      · rw [show witnessFiltration 1 = ⊥ from rfl, condExp_bot]
        refine Eventually.of_forall fun _ ↦ ?_
        have hmeas_b : ∀ x : Bool, μ0.real {x} = 1 / 2 := fun x ↦ by
          dsimp [μ0]; rw [measureReal_def, ProbabilityTheory.uniformOn_univ]; simp
        rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hmeas_b true, hmeas_b false,
          ← smul_add]; dsimp [w, ghat, witnessPair]; ext i
        fin_cases i <;>
          simp [witnessGrad, witnessV, witnessE0_ne_zero, witnessE0_norm, Fin.isValue] <;> ring
      · rw [show witnessFiltration t = (inferInstance : MeasurableSpace Bool) from
          ite_eq_right_iff.mpr (by omega), condExp_of_stronglyMeasurable
          (le_rfl : (inferInstance : MeasurableSpace Bool) ≤ _)
          (Measurable.of_discrete).stronglyMeasurable Integrable.of_finite]
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        exact Eventually.of_forall fun _ ↦ rfl
    · intro t ht; refine (integral_mono Integrable.of_finite (integrable_const ((2 : ℝ) ^ 2))
        fun b ↦ pow_le_pow_left₀ (norm_nonneg _) (hghat_norm t ht b) 2).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
end NonVacuityWitness

section PaperRangeCounterexample
private noncomputable def lawaCounterPair (α : ℕ → ℝ) : ℕ → Bool → ℝ × ℝ
  | 0, _ => (0, 0)
  | 1, b => (0, if b then 1 else -1)
  | t + 2, b =>
      let wNext := Optimization.metricProj (Set.Icc (-1 : ℝ) 1)
        ((lawaCounterPair α (t + 1) b).1 - α (t + 1) • (lawaCounterPair α (t + 1) b).2)
      (wNext, 2 * wNext)

/-- Non-degenerate stochastic counterexample showing that the printed epoch bound `1 ≤ k ≤ E d / 2`
in LAWA convergence admits `E_epochs = 2`, `d = 10`, `k = 10` (`E_epochs < k`, so the averaging
window `[E - k + 1, E]` includes non-positive epochs `i ≤ 0`) where the printed right-hand side is
strictly negative while the expected suboptimality relative to minimizer `wStar = 0` is
non-negative. -/
theorem not_lawa_projectedSgd_convergence_paper_range :
    ∃ (W : Set ℝ) (F gradF : ℝ → ℝ) (μ : Measure Bool)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (α : ℕ → ℝ)
      (w ghat : ℕ → Bool → ℝ) (D G c : ℝ) (E_epochs d k : ℕ) (wStar : ℝ),
      IsProbabilityMeasure μ ∧ ghat 1 true ≠ ghat 1 false ∧ w 2 true ≠ w 2 false ∧
      W.Nonempty ∧ IsClosed W ∧ Convex ℝ W ∧ ConvexOn ℝ W F ∧ ContinuousOn F W ∧
      (∀ u ∈ W, ∀ v ∈ W, F u + ⟪gradF u, v - u⟫_ℝ ≤ F v) ∧
      (∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) ∧ 0 < D ∧ 0 < G ∧ IsProjSgdTraj W μ ℱ α w ghat gradF G ∧
      0 < c ∧ (∀ t, 1 ≤ t → α t = c / Real.sqrt (t : ℝ)) ∧ 1 < E_epochs ∧ 1 < d ∧
      1 ≤ k ∧ k ≤ (E_epochs * d) / 2 ∧ E_epochs < k ∧ wStar ∈ W ∧ (∀ x, F wStar ≤ F x) ∧
      ((2 * (d : ℝ) + (d : ℝ) * Real.log (((E_epochs * d : ℕ) : ℝ) / (2 * (k : ℝ) * (d : ℝ)))) /
          Real.sqrt ((E_epochs * d : ℕ) : ℝ)) * (D ^ 2 / c + 2 * c * G ^ 2) <
        ∫ ω, (F (lawaIterate (fun t ↦ w t ω) E_epochs d k) - F wStar) ∂μ := by
  let W : Set ℝ := Set.Icc (-1 : ℝ) 1; let F : ℝ → ℝ := fun x ↦ x ^ 2
  let gradF : ℝ → ℝ := fun x ↦ 2 * x; let α : ℕ → ℝ := fun t ↦ 1 / Real.sqrt (t : ℝ)
  let μ0 : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have hμ0 : IsProbabilityMeasure μ0 := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let w : ℕ → Bool → ℝ := fun t b ↦ (lawaCounterPair α t b).1
  let ghat : ℕ → Bool → ℝ := fun t b ↦ (lawaCounterPair α t b).2
  have h0W : (0 : ℝ) ∈ W := ⟨by norm_num, by norm_num⟩
  have hW_ne : W.Nonempty := ⟨0, h0W⟩; have hW_conv : Convex ℝ W := convex_Icc (-1) 1
  have htraj : IsProjSgdTraj W μ0 witnessFiltration α w ghat gradF 2 := by
    rw [isProjSgdTraj_iff]
    refine ⟨fun _ ↦ h0W, fun t ht _ ↦ by
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩; rfl,
      ?_, fun _ _ ↦ (Measurable.of_discrete).aestronglyMeasurable,
      fun _ _ ↦ Integrable.of_finite, ?_, ?_⟩
    · intro t ht; rcases eq_or_lt_of_le ht with rfl | hgt
      · exact stronglyMeasurable_const
      · rw [show witnessFiltration t = (inferInstance : MeasurableSpace Bool) from
          ite_eq_right_iff.mpr (by omega)]; exact (Measurable.of_discrete).stronglyMeasurable
    · intro t ht; rcases eq_or_lt_of_le ht with rfl | hgt
      · rw [show witnessFiltration 1 = ⊥ from rfl, condExp_bot]
        refine Eventually.of_forall fun _ ↦ ?_
        have hmeas_b : ∀ x : Bool, μ0.real {x} = 1 / 2 := fun x ↦ by
          dsimp [μ0]; rw [measureReal_def, ProbabilityTheory.uniformOn_univ]; simp
        rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hmeas_b true, hmeas_b false]
        dsimp [w, ghat, gradF, lawaCounterPair]; norm_num
      · rw [show witnessFiltration t = (inferInstance : MeasurableSpace Bool) from
          ite_eq_right_iff.mpr (by omega), condExp_of_stronglyMeasurable
          (le_rfl : (inferInstance : MeasurableSpace Bool) ≤ _)
          (Measurable.of_discrete).stronglyMeasurable Integrable.of_finite]
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        exact Eventually.of_forall fun _ ↦ rfl
    · intro t ht
      refine (integral_mono Integrable.of_finite (integrable_const ((2 : ℝ) ^ 2))
        fun b ↦ ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
      rcases eq_or_lt_of_le ht with rfl | hgt
      · cases b <;> simp [ghat, lawaCounterPair]
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        have hm : w (s + 2) b ∈ W := Optimization.metricProj_mem hW_ne isClosed_Icc hW_conv _
        have habs : |2 * w (s + 2) b| ≤ 2 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
        change ‖2 * w (s + 2) b‖ ^ 2 ≤ 2 ^ 2
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (2 * w (s + 2) b)]
  refine ⟨W, F, gradF, μ0, witnessFiltration, α, w, ghat, 2, 2, 1, 2, 10, 10, 0, hμ0,
    by dsimp [ghat, lawaCounterPair]; norm_num, ?_, hW_ne, isClosed_Icc, hW_conv,
    even_two.convexOn_pow.subset (Set.subset_univ _) hW_conv,
    (continuous_pow 2).continuousOn,
    fun u _ v _ ↦ by dsimp [F, gradF]; simp only [conj_trivial]; nlinarith [sq_nonneg (v - u)],
    fun u hu v hv ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2],
    by norm_num, by norm_num, htraj, zero_lt_one, fun _ _ ↦ rfl, by omega, by omega, by omega,
    by omega, by omega, h0W, fun x ↦ by dsimp [F]; simpa using sq_nonneg x, ?_⟩
  · have hw2 : ∀ b : Bool, w 2 b = -(ghat 1 b) := fun b ↦ by
      change Optimization.metricProj W (0 - α 1 • ghat 1 b) = _
      rw [show α 1 = 1 by simp [α], one_smul, zero_sub]
      exact Optimization.metricProj_eq_self
        (by cases b <;> simp [W, ghat, lawaCounterPair])
    rw [hw2 true, hw2 false]; dsimp [ghat, lawaCounterPair]; norm_num
  · have hexp2 : Real.exp 2 < 10 := by
      have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hlog10 : 2 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
    have hnum_neg : 2 * (10 : ℝ) + (10 : ℝ) * Real.log
        (((2 * 10 : ℕ) : ℝ) / (2 * (10 : ℝ) * (10 : ℝ))) < 0 := by
      rw [show ((2 * 10 : ℕ) : ℝ) / (2 * (10 : ℝ) * (10 : ℝ)) = 10⁻¹ by norm_num, Real.log_inv]
      linarith
    have hrhs_neg : ((2 * (10 : ℝ) + (10 : ℝ) * Real.log
        (((2 * 10 : ℕ) : ℝ) / (2 * (10 : ℝ) * (10 : ℝ)))) / Real.sqrt ((2 * 10 : ℕ) : ℝ)) *
        ((2 : ℝ) ^ 2 / 1 + 2 * 1 * (2 : ℝ) ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg (Real.sqrt_pos.mpr (by norm_num)))
        (by norm_num)
    exact hrhs_neg.trans_le (integral_nonneg fun ω ↦ by dsimp [F]; simpa using sq_nonneg _)
end PaperRangeCounterexample
end Papers.arxiv_2411_13169

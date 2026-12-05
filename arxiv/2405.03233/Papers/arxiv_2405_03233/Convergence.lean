module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03233.Lyapunov

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Potential Lower Bounds, Energy Summability, and Iterate Boundedness

Formalizes Sections 4.3 and 4.5 (and Appendix D.8–D.11, D.14) of `arXiv:2405.03233`: tail-series
summability (`\label{lemma:beta:mu}(a)`), uniform lower boundedness of the Lyapunov potential via
the tail-augmented potential (`\label{lemma:Theta:LB}`), step-energy summability
(`\label{lemma:beta:mu}(b)`), sublinear growth and step-summability of dual multipliers
(`\label{lemma:boundedness:z}`), boundedness and square-step summability of rescaled multipliers
(`\label{lemma:bound:u}`), and boundedness of primal and proximal iterates
(`\label{lemma:boundedness}`).

## Main declarations

- `Papers.arxiv_2405_03233.uBar`, `Papers.arxiv_2405_03233.IpdsAdmmRun.tsum_uTail_succ_le`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.tsum_uTail_succ_le_three`: tail-series bounds.
- `Papers.arxiv_2405_03233.LyapunovPotential.thetaHat`,
  `Papers.arxiv_2405_03233.LyapunovPotential.theta_bddBelow`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.thetaSU_bddBelow`,
  `Papers.arxiv_2405_03233.IpdsAdmmRun.thetaBI_bddBelow`: potential lower bounds.
- `Papers.arxiv_2405_03233.LyapunovPotential.eBar`, `Papers.arxiv_2405_03233.zBoundConst`,
  `Papers.arxiv_2405_03233.zDiffConst`, `Papers.arxiv_2405_03233.IpdsAdmmRun.scaledDual`,
  `Papers.arxiv_2405_03233.dual_and_scaledDual_bounded_SU`,
  `Papers.arxiv_2405_03233.dual_and_scaledDual_bounded_BI`,
  `Papers.arxiv_2405_03233.primal_bounded_SU`,
  `Papers.arxiv_2405_03233.primal_bounded_BI`: energy, multiplier, and primal iterate bounds.

## Source correspondence

Formalizes Sections 4.3 and 4.5 (and Appendix D.8–D.11, D.14) of `arXiv:2405.03233`
(`arxiv.tex`):
- Potential lower bound `\label{lemma:Theta:LB}` (lines 1028–1030, 2432–2482):
  `LyapunovPotential.thetaHat`, `LyapunovPotential.theta_bddBelow`,
  `IpdsAdmmRun.thetaSU_bddBelow`, `IpdsAdmmRun.thetaBI_bddBelow`.
- Tail and step-energy summability `\label{lemma:beta:mu}` (lines 1034–1045, 2484–2567): `uBar`,
  `IpdsAdmmRun.tsum_uTail_succ_le`, `IpdsAdmmRun.tsum_uTail_succ_le_three`,
  `LyapunovPotential.tsum_stepEnergy_succ_le`.
- Multiplier growth and rescaled multiplier convergence `\label{lemma:boundedness:z}` and
  `\label{lemma:bound:u}` (lines 1051–1053, 1266–1271, 2569–2633, 2880–2920): `zBoundConst`,
  `zDiffConst`, `IpdsAdmmRun.scaledDual`, `dual_and_scaledDual_bounded_SU`,
  `dual_and_scaledDual_bounded_BI`.
- Primal iterate boundedness `\label{lemma:boundedness}` (lines 1055–1057, 2635–2690):
  `primal_bounded_SU`, `primal_bounded_BI`.

## Formalization notes

Under `ConditionBI`, `thetaBI_bddBelow`, `dual_and_scaledDual_bounded_BI`, and `primal_bounded_BI`
include the explicit condition `1 - θ₂ ≤ qPaper` from `README.md#formalization-notes` Item 2; `uBar`
uses the general
factor `ξ ^ 2 + 2` valid for all `ξ > 0` (specializing to `3` when `ξ ≤ 1`).
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

private lemma coe_sum_real_conv {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma sum_Icc_one_sub {f : ℕ → ℝ} (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (f t - f (t - 1)) = f T - f 0 := by
  induction T with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · simp
    · have hsp : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega),
        Nat.add_sub_cancel]; ring

private lemma sum_Icc_one_sub_succ {f : ℕ → ℝ} (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (f t - f (t + 1)) = f 1 - f (T + 1) := by
  have h := sum_Icc_one_sub (f := fun k ↦ -f (k + 1)) T hT
  have heq : ∑ t ∈ Finset.Icc 1 T, (-f (t + 1) - -f (t - 1 + 1)) =
      ∑ t ∈ Finset.Icc 1 T, (f t - f (t + 1)) := Finset.sum_congr rfl fun t ht ↦ by
    rw [show t - 1 + 1 = t from by have := (Finset.mem_Icc.mp ht).1; omega]; ring
  linarith

private lemma three_sq_le_conv (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 := by positivity
  linarith

private lemma two_norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_gradient_moreauEnv_le (P : Problem) {μ : ℝ≥0} (hμ : 0 < μ)
    (u : EuclideanSpace ℝ (Fin (P.d P.lastIdx))) :
    ‖gradient (moreauEnv P.hLast μ) u‖ ≤ P.C_h := by
  have hprop := moreauEnv_properties P.hLast_convex P.hLast_lip hμ
  have hlip : ∀ᶠ x in 𝓝 u,
      ‖moreauEnv P.hLast μ x - moreauEnv P.hLast μ u‖ ≤ (P.C_h : ℝ) * ‖x - u‖ :=
    Filter.Eventually.of_forall fun x ↦ by simpa [dist_eq_norm] using hprop.1.dist_le_mul x u
  simpa only [innerSL_apply_norm ℝ] using
    (hprop.2.1.1.hasFDerivAt u).le_of_lip' (NNReal.coe_nonneg P.C_h) hlip

/-- Upper bound constant `uBar = (ξ ^ 2 + 2) * C_h ^ 2 * b / β₀` for `∑_{t ≥ 1} U^t`. -/
noncomputable def uBar (P : Problem) (params : StepRule) (run : IpdsAdmmRun P params) (b : ℝ) : ℝ :=
  (params.ξ ^ 2 + 2) * (P.C_h : ℝ) ^ 2 * b / run.β₀

theorem uBar_def (P : Problem) (params : StepRule) (run : IpdsAdmmRun P params) (b : ℝ) :
    uBar P params run b = (params.ξ ^ 2 + 2) * (P.C_h : ℝ) ^ 2 * b / run.β₀ := Eq.symm rfl
theorem uBar_nonneg {P : Problem} {params : StepRule} (run : IpdsAdmmRun P params) {b : ℝ}
    (hb : 0 ≤ b) : 0 ≤ uBar P params run b := by rw [uBar_def]; have := run.β₀_pos; positivity

/-- Dual sublinear growth constant `Z` such that `‖z^t‖ ^ 2 ≤ Z * β^t` for all `t ≥ 0`. -/
noncomputable def zBoundConst (P : Problem) (params : StepRule) (run : IpdsAdmmRun P params)
    (ε₂ eBar : ℝ) : ℝ :=
  max ((1 / run.β 0) * ‖run.z 0‖ ^ 2) ((3 / P.lamDown) * ((1 / run.β₀) * P.lamUp * ‖run.z 1‖ ^ 2 +
    2 * sigma3 params.σ ^ 2 * (1 / run.β₀) * ((P.C_h : ℝ) ^ 2 + (P.C_f : ℝ) ^ 2) +
    sigma3 params.σ ^ 2 * qSharp P params ^ 2 * P.lamUp * (eBar / ε₂)))

/-- Dual step-energy summability constant `Z_ddot = eBar / eps3 params`. -/
noncomputable def zDiffConst (params : StepRule) (eBar : ℝ) : ℝ := eBar / eps3 params

theorem zBoundConst_def (P : Problem) (params : StepRule) (run : IpdsAdmmRun P params)
    (ε₂ eBar : ℝ) :
    zBoundConst P params run ε₂ eBar = max ((1 / run.β 0) * ‖run.z 0‖ ^ 2)
      ((3 / P.lamDown) * ((1 / run.β₀) * P.lamUp * ‖run.z 1‖ ^ 2 +
        2 * sigma3 params.σ ^ 2 * (1 / run.β₀) * ((P.C_h : ℝ) ^ 2 + (P.C_f : ℝ) ^ 2) +
        sigma3 params.σ ^ 2 * qSharp P params ^ 2 * P.lamUp * (eBar / ε₂))) := Eq.symm rfl
theorem zDiffConst_def (params : StepRule) (eBar : ℝ) :
    zDiffConst params eBar = eBar / eps3 params := Eq.symm rfl

namespace IpdsAdmmRun

variable {P : Problem} {params : StepRule} (run : IpdsAdmmRun P params)

/-- Rescaled dual multiplier `hat_z^t = (1 / √(β^t)) • z^t`. -/
noncomputable def scaledDual (t : ℕ) : EuclideanSpace ℝ (Fin P.m) :=
  (1 / Real.sqrt (run.β t)) • run.z t

theorem scaledDual_def (t : ℕ) :
    run.scaledDual t = (1 / Real.sqrt (run.β t)) • run.z t := Eq.symm rfl
theorem uTail_nonneg (hp : params.IsAdmissible) {b : ℝ} (hb : 0 ≤ b) (t : ℕ) :
    0 ≤ run.uTail b t := by rw [run.uTail_def]; have := run.β_pos hp t; positivity

private lemma uTail_succ_le_ratio (hp : params.IsAdmissible) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    run.uTail b (k + 1) ≤ ((P.C_h : ℝ) ^ 2 * (b / run.β₀)) *
      (penaltySeq run.β₀ params.ξ params.p (k + 1) /
        penaltySeq run.β₀ params.ξ params.p k - 1) ^ 2 := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, hδ, _⟩
  rw [run.uTail_def, Nat.add_sub_cancel, run.μ_def, run.μ_def,
    smoothingSeq_div_eq_penaltySeq_div P.lamUp_pos hδ run.β₀_pos hξ.le params.p k (k + 1),
    run.β_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hb run.β₀_pos (penaltySeq_ge_initial run.β₀_pos.le hξ.le (k + 1)))
    (sq_nonneg (P.C_h : ℝ))) (sq_nonneg _)

/-- Summability of `k ↦ run.uTail b (k + 1)` for valid parameters and `0 ≤ b`. -/
theorem summable_uTail_succ (hp : params.IsAdmissible) {b : ℝ} (hb : 0 ≤ b) :
    Summable (fun k : ℕ ↦ run.uTail b (k + 1)) := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _⟩
  exact Summable.of_nonneg_of_le (fun k ↦ run.uTail_nonneg hp hb (k + 1))
    (fun k ↦ run.uTail_succ_le_ratio hp hb k)
    ((summable_penaltySeq_ratio_sub_one_sq run.β₀_pos hξ hp_mem).mul_left _)

/-- Infinite-series upper bound `∑' k, run.uTail b (k + 1) ≤ uBar P params run b`. -/
theorem tsum_uTail_succ_le (hp : params.IsAdmissible) {b : ℝ} (hb : 0 ≤ b) :
    ∑' k : ℕ, run.uTail b (k + 1) ≤ uBar P params run b := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _⟩
  have hsum_pen := summable_penaltySeq_ratio_sub_one_sq run.β₀_pos hξ hp_mem
  calc ∑' k : ℕ, run.uTail b (k + 1)
      ≤ ((P.C_h : ℝ) ^ 2 * (b / run.β₀)) * ∑' k : ℕ,
          (penaltySeq run.β₀ params.ξ params.p (k + 1) /
            penaltySeq run.β₀ params.ξ params.p k - 1) ^ 2 :=
        ((run.summable_uTail_succ hp hb).tsum_le_tsum
          (fun k ↦ run.uTail_succ_le_ratio hp hb k) (hsum_pen.mul_left _)).trans_eq tsum_mul_left
    _ ≤ ((P.C_h : ℝ) ^ 2 * (b / run.β₀)) * (params.ξ ^ 2 + 2) :=
        mul_le_mul_of_nonneg_left (tsum_penaltySeq_ratio_sub_one_sq_le run.β₀_pos hξ hp_mem)
          (mul_nonneg (sq_nonneg _) (div_nonneg hb run.β₀_pos.le))
    _ = uBar P params run b := by rw [uBar_def]; ring

/-- Specialization `∑' k, run.uTail b (k + 1) ≤ 3 * C_h ^ 2 * b / β₀` when `ξ ≤ 1`. -/
theorem tsum_uTail_succ_le_three (hp : params.IsAdmissible) (hξ1 : params.ξ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) :
    ∑' k : ℕ, run.uTail b (k + 1) ≤ 3 * (P.C_h : ℝ) ^ 2 * b / run.β₀ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _⟩
  refine (run.tsum_uTail_succ_le hp hb).trans ?_; rw [uBar_def]
  have hξ_sq : params.ξ ^ 2 + 2 ≤ 3 := by nlinarith
  have hfac : 0 ≤ (P.C_h : ℝ) ^ 2 * b / run.β₀ :=
    div_nonneg (mul_nonneg (sq_nonneg _) hb) run.β₀_pos.le
  exact (show (params.ξ ^ 2 + 2) * (P.C_h : ℝ) ^ 2 * b / run.β₀ =
      (params.ξ ^ 2 + 2) * ((P.C_h : ℝ) ^ 2 * b / run.β₀) by ring).trans_le
    ((mul_le_mul_of_nonneg_right hξ_sq hfac).trans_eq (by ring))

theorem stepEnergy_parts_le (hp : params.IsAdmissible) {ε₂ : ℝ} (hε₁ : 0 ≤ eps1 params)
    (hε₂ : 0 ≤ ε₂) (t : ℕ) :
    0 ≤ run.stepEnergy ε₂ t ∧
      ε₂ * P.blockLip (run.β t) P.lastIdx *
          ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 ≤
        run.stepEnergy ε₂ t ∧
      (eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 ≤ run.stepEnergy ε₂ t := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _⟩
  rw [run.stepEnergy_def]; have hβ := (run.β_pos hp t).le
  have h1 : 0 ≤ eps1 params * ∑ i ∈ initBlocks P.n,
      P.blockLip (run.β t) i * ‖(run.x (t + 1)).ofLp i - (run.x t).ofLp i‖ ^ 2 :=
    mul_nonneg hε₁ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.blockLip_nonneg hβ i) (sq_nonneg _))
  have h2 : 0 ≤ ε₂ * P.blockLip (run.β t) P.lastIdx *
      ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 :=
    mul_assoc ε₂ _ _ ▸ mul_nonneg hε₂ (mul_nonneg (P.blockLip_nonneg hβ P.lastIdx) (sq_nonneg _))
  have h3 : 0 ≤ (eps3 params / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 := by
    rw [eps3_def]; have := run.β_pos hp t; positivity
  exact ⟨by linarith, by linarith, by linarith⟩

theorem stepEnergy_nonneg (hp : params.IsAdmissible) {ε₂ : ℝ} (hε₁ : 0 ≤ eps1 params)
    (hε₂ : 0 ≤ ε₂) (t : ℕ) : 0 ≤ run.stepEnergy ε₂ t :=
  (run.stepEnergy_parts_le hp hε₁ hε₂ t).1

private lemma real_obj_eq_ereal_sum {t : ℕ} (ht : 1 ≤ t) :
    (((P.hLast ((run.x t).ofLp P.lastIdx) +
        (∑ i ∈ initBlocks P.n, (P.h i ((run.x t).ofLp i)).toReal) +
        ∑ i : Fin P.n, P.f i ((run.x t).ofLp i) : ℝ)) : EReal) =
      ∑ i : Fin P.n, ((P.f i ((run.x t).ofLp i) : EReal) + P.h i ((run.x t).ofLp i)) := by
  have hfin : ∀ i : Fin P.n, (P.f i ((run.x t).ofLp i) : EReal) + P.h i ((run.x t).ofLp i) =
      ((P.f i ((run.x t).ofLp i) + (P.h i ((run.x t).ofLp i)).toReal : ℝ) : EReal) := fun i ↦ by
    rw [EReal.coe_add, EReal.coe_toReal (run.h_ne_top_of_one_le ht i) (P.h_ne_bot i _)]
  simp_rw [hfin, ← coe_sum_real_conv]; congr 1
  rw [Finset.sum_add_distrib, add_comm (∑ i : Fin P.n, P.f i ((run.x t).ofLp i)), initBlocks_def,
    ← Finset.add_sum_erase _ (fun i ↦ (P.h i ((run.x t).ofLp i)).toReal)
      (Finset.mem_univ P.lastIdx), P.h_last, EReal.toReal_coe]

private lemma thetaLag_ge_real_obj_add_quad (hp : params.IsAdmissible) (t : ℕ) :
    P.hLast ((run.x t).ofLp P.lastIdx) +
        (∑ i ∈ initBlocks P.n, (P.h i ((run.x t).ofLp i)).toReal) +
        (∑ i : Fin P.n, P.f i ((run.x t).ofLp i)) + ⟪P.linResidual (run.x t), run.z t⟫_ℝ +
        (run.β t / 2) * ‖P.linResidual (run.x t)‖ ^ 2 ≤ run.thetaLag t := by
  rw [run.thetaLag_def, P.augLagReal_def, P.augSmooth_def]
  have hmor := ((moreauEnv_properties P.hLast_convex P.hLast_lip
    (run.μNN_pos hp t)).2.2 ((run.x t).ofLp P.lastIdx)).2
  rw [run.coe_μNN hp t] at hmor; linarith

end IpdsAdmmRun

namespace LyapunovPotential

variable {P : Problem} {params : StepRule} {run : IpdsAdmmRun P params}
  (L : LyapunovPotential P params run)

/-- Tail-augmented Lyapunov potential `ΘHat t = Θ t + ∑' k, run.uTail b (t + k)`. -/
noncomputable def thetaHat (t : ℕ) : ℝ := L.Θ t + ∑' k : ℕ, run.uTail L.b (t + k)
/-- Step-energy upper bound constant `eBar = Θ 1 - θUnder + uBar P params run b`. -/
noncomputable def eBar (θUnder : ℝ) : ℝ := L.Θ 1 - θUnder + uBar P params run L.b
theorem thetaHat_def (t : ℕ) :
    L.thetaHat t = L.Θ t + ∑' k : ℕ, run.uTail L.b (t + k) := Eq.symm rfl
theorem eBar_def (θUnder : ℝ) :
    L.eBar θUnder = L.Θ 1 - θUnder + uBar P params run L.b := Eq.symm rfl

private lemma summable_uTail_shift (hp : params.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) :
    Summable (fun k : ℕ ↦ run.uTail L.b (t + k)) := by
  have heq : (fun k : ℕ ↦ run.uTail L.b (t + k)) =
      fun k : ℕ ↦ run.uTail L.b ((k + (t - 1)) + 1) := funext fun k ↦ by congr 1; omega
  rw [heq]; exact (summable_nat_add_iff (t - 1)).mpr (run.summable_uTail_succ hp L.b_nonneg)

private lemma tsum_uTail_shift_le_uBar (hp : params.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) :
    ∑' k : ℕ, run.uTail L.b (t + k) ≤ uBar P params run L.b := by
  have hf := run.summable_uTail_succ hp L.b_nonneg
  have hsplit := hf.sum_add_tsum_nat_add (t - 1)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (t - 1), run.uTail L.b (i + 1) :=
    Finset.sum_nonneg fun i _ ↦ run.uTail_nonneg hp L.b_nonneg (i + 1)
  have hshift_eq : (∑' i : ℕ, run.uTail L.b (i + (t - 1) + 1)) =
      ∑' k : ℕ, run.uTail L.b (t + k) := tsum_congr fun k ↦ by congr 1; omega
  exact (by linarith : ∑' k : ℕ, run.uTail L.b (t + k) ≤
    ∑' i : ℕ, run.uTail L.b (i + 1)).trans (run.tsum_uTail_succ_le hp L.b_nonneg)

theorem theta_le_thetaHat (hp : params.IsAdmissible) (t : ℕ) : L.Θ t ≤ L.thetaHat t := by
  rw [L.thetaHat_def]
  exact le_add_of_nonneg_right (tsum_nonneg fun k ↦ run.uTail_nonneg hp L.b_nonneg (t + k))
theorem thetaHat_one_le (hp : params.IsAdmissible) :
    L.thetaHat 1 ≤ L.Θ 1 + uBar P params run L.b := by
  rw [L.thetaHat_def]; linarith [L.tsum_uTail_shift_le_uBar hp le_rfl]

/-- One-step sufficient decrease `thetaHat (t + 1) - thetaHat t ≤ -stepEnergy ε₂ t ≤ 0`. -/
theorem thetaHat_succ_sub_le (hp : params.IsAdmissible) {t : ℕ} (ht : 1 ≤ t) :
    L.thetaHat (t + 1) - L.thetaHat t ≤ -run.stepEnergy L.ε₂ t ∧
      -run.stepEnergy L.ε₂ t ≤ 0 := by
  have htsum_split : ∑' k : ℕ, run.uTail L.b (t + k) =
      run.uTail L.b t + ∑' k : ℕ, run.uTail L.b (t + 1 + k) := by
    rw [(L.summable_uTail_shift hp ht).tsum_eq_zero_add, Nat.add_zero]
    exact congrArg (run.uTail L.b t + ·) (tsum_congr fun k ↦ by congr 1; omega)
  rw [L.thetaHat_def, L.thetaHat_def, htsum_split]
  exact ⟨by linarith [L.descent t ht],
    by linarith [run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le t]⟩

/-- Antitonicity of `thetaHat` on `{t | 1 ≤ t}`: `thetaHat t ≤ thetaHat s` for `1 ≤ s ≤ t`. -/
theorem thetaHat_antitoneOn (hp : params.IsAdmissible) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    L.thetaHat t ≤ L.thetaHat s := by
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hsm : s = m + 1
    · subst hsm; exact le_rfl
    · have h := L.thetaHat_succ_sub_le hp (t := m) (by omega)
      linarith [ih (by omega), h.1, h.2]

/-- For any lower bound `θInf` on `∑_i (f_i + h_i)`, `θInf - (1 / 2) * μ^0 * C_h ^ 2 ≤ thetaHat t`
for all `t ≥ 1`. -/
theorem thetaHat_ge_of_obj_ge (hp : params.IsAdmissible) {θInf : ℝ}
    (hθInf : ∀ x : PrimalSpace P.n P.d,
      (θInf : EReal) ≤ ∑ i : Fin P.n, ((P.f i (x.ofLp i) : EReal) + P.h i (x.ofLp i)))
    {t : ℕ} (ht : 1 ≤ t) :
    θInf - (1 / 2 : ℝ) * run.μ 0 * (P.C_h : ℝ) ^ 2 ≤ L.thetaHat t := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _, hσ, _⟩
  have hσ_pos : 0 < params.σ := hσ.1
  set c : ℝ := θInf - (1 / 2 : ℝ) * run.μ 0 * (P.C_h : ℝ) ^ 2
  have hsingle : ∀ k ≥ 1, (1 / (2 * params.σ)) *
      ((1 / run.β k) * ‖run.z k‖ ^ 2 - (1 / run.β (k - 1)) * ‖run.z (k - 1)‖ ^ 2) ≤
      L.thetaHat k - c := fun k hk ↦ by
    have hobj := hθInf (run.x k)
    rw [← run.real_obj_eq_ereal_sum hk, EReal.coe_le_coe_iff] at hobj
    have hμ0_nn : 0 ≤ (1 / 2 : ℝ) * run.μ 0 * (P.C_h : ℝ) ^ 2 := by
      have := run.μ_pos hp 0; positivity
    have hquad_nn : 0 ≤ (run.β k / 2) * ‖P.linResidual (run.x k)‖ ^ 2 := by
      have := run.β_pos hp k; positivity
    have hinner_ge : ⟪P.linResidual (run.x k), run.z k⟫_ℝ ≤ L.thetaHat k - c := by
      dsimp only [c]; linarith [run.thetaLag_ge_real_obj_add_quad hp k, L.thetaLag_le k hk,
        L.theta_le_thetaHat hp k]
    have hres : P.linResidual (run.x k) =
        (1 / (params.σ * run.β (k - 1))) • (run.z k - run.z (k - 1)) := by
      simpa only [show k - 1 + 1 = k by omega] using run.linResidual_succ_eq hp (k - 1)
    have hpyth := pythagoras_two (run.z (k - 1)) (run.z k)
    have hflip : ⟪run.z (k - 1) - run.z k, run.z k⟫_ℝ = -⟪run.z k - run.z (k - 1), run.z k⟫_ℝ := by
      rw [show run.z (k - 1) - run.z k = -(run.z k - run.z (k - 1)) by abel, inner_neg_left]
    have hβ_km1 := run.β_pos hp (k - 1)
    have hinv_le : 1 / run.β k ≤ 1 / run.β (k - 1) := one_div_le_one_div_of_le hβ_km1 (by
      rw [run.β_def, run.β_def]; exact penaltySeq_mono run.β₀_pos.le hξ.le hp_mem.1.le (by omega))
    have hres_in : ⟪P.linResidual (run.x k), run.z k⟫_ℝ = (1 / (2 * params.σ)) *
        ((1 / run.β (k - 1)) * ‖run.z k‖ ^ 2 - (1 / run.β (k - 1)) * ‖run.z (k - 1)‖ ^ 2 +
          (1 / run.β (k - 1)) * ‖run.z k - run.z (k - 1)‖ ^ 2) := by
      rw [hres, real_inner_smul_left, show ⟪run.z k - run.z (k - 1), run.z k⟫_ℝ =
        (1 / 2 : ℝ) * ‖run.z k‖ ^ 2 - (1 / 2 : ℝ) * ‖run.z (k - 1)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖run.z k - run.z (k - 1)‖ ^ 2 by linarith]
      field_simp [hσ_pos.ne', hβ_km1.ne']
    have h1 := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖run.z k‖)
    have h2 : 0 ≤ (1 / run.β (k - 1)) * ‖run.z k - run.z (k - 1)‖ ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hres_in ▸ hinner_ge)
  have htele : ∀ T ≥ 1, -(1 / (2 * params.σ * run.β 0)) * ‖run.z 0‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 T, (L.thetaHat k - c) := fun T hT ↦ by
    have hsum_ge := Finset.sum_le_sum (s := Finset.Icc 1 T)
      fun k hk ↦ hsingle k (Finset.mem_Icc.mp hk).1
    rw [← Finset.mul_sum, sum_Icc_one_sub (f := fun m ↦ (1 / run.β m) * ‖run.z m‖ ^ 2) T hT]
      at hsum_ge
    have hβT := run.β_pos hp T; have hβ0 := run.β_pos hp 0
    have hnnT : 0 ≤ (1 / (2 * params.σ)) * ((1 / run.β T) * ‖run.z T‖ ^ 2) := by positivity
    have heq0 : (1 / (2 * params.σ)) * ((1 / run.β 0) * ‖run.z 0‖ ^ 2) =
        (1 / (2 * params.σ * run.β 0)) * ‖run.z 0‖ ^ 2 := by field_simp [hσ_pos.ne', hβ0.ne']
    linarith
  by_contra hlt_neg; set δ₀ : ℝ := c - L.thetaHat t
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr (not_le.mp hlt_neg)
  set S₀ : ℝ := ∑ k ∈ Finset.Icc 1 (t - 1), (L.thetaHat k - c)
  obtain ⟨N, hN⟩ := exists_nat_gt ((S₀ + (1 / (2 * params.σ * run.β 0)) * ‖run.z 0‖ ^ 2) / δ₀)
  have hsplit : Finset.Icc 1 (t + N) = Finset.Icc 1 (t - 1) ∪ Finset.Icc t (t + N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (t - 1)) (Finset.Icc t (t + N)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have htail : ∑ k ∈ Finset.Icc t (t + N), (L.thetaHat k - c) ≤ -(((N : ℝ) + 1) * δ₀) :=
    calc ∑ k ∈ Finset.Icc t (t + N), (L.thetaHat k - c)
        ≤ ∑ _k ∈ Finset.Icc t (t + N), (-δ₀) := Finset.sum_le_sum fun k hk ↦ by
          have := L.thetaHat_antitoneOn hp ht (Finset.mem_Icc.mp hk).1; dsimp only [δ₀]; linarith
      _ = -(((N : ℝ) + 1) * δ₀) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show t + N + 1 - t = N + 1 by omega]
          push_cast; ring
  have htot := htele (t + N) (by omega); rw [hsplit, Finset.sum_union hdisj] at htot
  linarith [(div_lt_iff₀ hδ₀_pos).mp hN]
/-- Explicit lower bound `θInf - (1 / 2) * μ^0 * C_h ^ 2 - uBar ≤ Θ t` for all `t ≥ 1`. -/
theorem theta_ge_of_obj_ge (hp : params.IsAdmissible) {θInf : ℝ}
    (hθInf : ∀ x : PrimalSpace P.n P.d,
      (θInf : EReal) ≤ ∑ i : Fin P.n, ((P.f i (x.ofLp i) : EReal) + P.h i (x.ofLp i)))
    {t : ℕ} (ht : 1 ≤ t) :
    θInf - (1 / 2 : ℝ) * run.μ 0 * (P.C_h : ℝ) ^ 2 - uBar P params run L.b ≤ L.Θ t := by
  have hhat := L.thetaHat_ge_of_obj_ge hp hθInf ht
  rw [L.thetaHat_def] at hhat; linarith [L.tsum_uTail_shift_le_uBar hp ht]
/-- Unconditional uniform lower boundedness of the Lyapunov potential `Θ t` for `t ≥ 1`. -/
theorem theta_bddBelow (hp : params.IsAdmissible) : ∃ θUnder : ℝ, ∀ t ≥ 1, θUnder ≤ L.Θ t := by
  obtain ⟨θInf, hθInf_raw⟩ := P.penalized_bddBelow 0 le_rfl
  refine ⟨θInf - (1 / 2 : ℝ) * run.μ 0 * (P.C_h : ℝ) ^ 2 - uBar P params run L.b,
    fun t ht ↦ L.theta_ge_of_obj_ge hp (fun x ↦ ?_) ht⟩
  simpa only [zero_div, zero_mul, EReal.coe_zero, add_zero] using hθInf_raw x
/-- Partial-sum upper bound `∑_{t=1}^T stepEnergy ε₂ t ≤ eBar θUnder` for all `T ≥ 1`. -/
theorem sum_stepEnergy_le (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, run.stepEnergy L.ε₂ t ≤ L.eBar θUnder := by
  have hstep : ∀ t ∈ Finset.Icc 1 T, run.stepEnergy L.ε₂ t ≤ L.thetaHat t - L.thetaHat (t + 1) :=
    fun t ht ↦ by linarith [(L.thetaHat_succ_sub_le hp (Finset.mem_Icc.mp ht).1).1]
  have hsum_le := (Finset.sum_le_sum hstep).trans_eq (sum_Icc_one_sub_succ (f := L.thetaHat) T hT)
  have hT1 := (hθ (T + 1) (by omega)).trans (L.theta_le_thetaHat hp (T + 1))
  rw [L.eBar_def]; linarith [L.thetaHat_one_le hp]
/-- Nonnegativity `0 ≤ eBar θUnder` whenever `θUnder` lower-bounds `Θ t` for `t ≥ 1`. -/
theorem eBar_nonneg (hp : params.IsAdmissible) {θUnder : ℝ} (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) :
    0 ≤ L.eBar θUnder := by
  have h1 := L.sum_stepEnergy_le hp hθ (T := 1) le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton] at h1
  exact (run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le 1).trans h1
private lemma sum_range_stepEnergy_le (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) (n : ℕ) :
    ∑ k ∈ Finset.range n, run.stepEnergy L.ε₂ (k + 1) ≤ L.eBar θUnder := by
  rw [sum_range_shift_eq_Icc]; rcases eq_or_ne n 0 with rfl | hn
  · simp [L.eBar_nonneg hp hθ]
  · exact L.sum_stepEnergy_le hp hθ (by omega)
/-- Summability of `k ↦ run.stepEnergy L.ε₂ (k + 1)`. -/
theorem summable_stepEnergy_succ (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) :
    Summable (fun k : ℕ ↦ run.stepEnergy L.ε₂ (k + 1)) :=
  summable_of_sum_range_le (fun k ↦ run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le (k + 1))
    (L.sum_range_stepEnergy_le hp hθ)
/-- Infinite-series upper bound `∑' k, run.stepEnergy L.ε₂ (k + 1) ≤ eBar θUnder`. -/
theorem tsum_stepEnergy_succ_le (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) :
    ∑' k : ℕ, run.stepEnergy L.ε₂ (k + 1) ≤ L.eBar θUnder :=
  Real.tsum_le_of_sum_range_le
    (fun k ↦ run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le (k + 1))
    (L.sum_range_stepEnergy_le hp hθ)
theorem zBoundConst_nonneg (hp : params.IsAdmissible) (eBar : ℝ) :
    0 ≤ zBoundConst P params run L.ε₂ eBar := by
  rw [zBoundConst_def]; have := run.β_pos hp 0; exact le_trans (by positivity) (le_max_left _ _)

/-- Sublinear dual multiplier bound `‖z^t‖ ^ 2 ≤ zBoundConst * β^t` for all `t : ℕ`. -/
theorem norm_z_sq_le_mul_β (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) (t : ℕ) :
    ‖run.z t‖ ^ 2 ≤ zBoundConst P params run L.ε₂ (L.eBar θUnder) * run.β t := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _, hσ, _⟩
  have hβt_pos := run.β_pos hp t; have hβ₀_pos := run.β₀_pos
  have hβ₀_le_t : run.β₀ ≤ run.β t := run.β_def t ▸ penaltySeq_ge_initial hβ₀_pos.le hξ.le t
  have hlam_pos := P.lamDown_pos; have hlamUp_pos := P.lamUp_pos
  have heBar_nn := L.eBar_nonneg hp hθ; have hε₂_pos := L.eps2_pos
  set Z₁ : ℝ := (3 / P.lamDown) * ((1 / run.β₀) * P.lamUp * ‖run.z 1‖ ^ 2 +
    2 * sigma3 params.σ ^ 2 * (1 / run.β₀) * ((P.C_h : ℝ) ^ 2 + (P.C_f : ℝ) ^ 2) +
    sigma3 params.σ ^ 2 * qSharp P params ^ 2 * P.lamUp * (L.eBar θUnder / L.ε₂))
  have hZ₁_le : Z₁ ≤ zBoundConst P params run L.ε₂ (L.eBar θUnder) := by
    rw [zBoundConst_def]; exact le_max_right _ _
  rcases eq_or_ne t 0 with rfl | ht0
  · have h0_le : (1 / run.β 0) * ‖run.z 0‖ ^ 2 ≤ zBoundConst P params run L.ε₂ (L.eBar θUnder) := by
      rw [zBoundConst_def]; exact le_max_left _ _
    exact (show ‖run.z 0‖ ^ 2 = ((1 / run.β 0) * ‖run.z 0‖ ^ 2) * run.β 0 by
      field_simp [hβt_pos.ne']).trans_le (mul_le_mul_of_nonneg_right h0_le hβt_pos.le)
  · rcases eq_or_ne t 1 with rfl | ht1
    · have hlam_ge : 1 ≤ (3 / P.lamDown) * P.lamUp := by
        rw [div_mul_eq_mul_div, one_le_div hlam_pos]; linarith [P.lamDown_le_lamUp]
      have hβ_ge : 1 ≤ (1 / run.β₀) * run.β 1 := by
        rw [one_div_mul_eq_div, one_le_div hβ₀_pos]; exact hβ₀_le_t
      have hbase := (one_mul (‖run.z 1‖ ^ 2)).symm.trans_le
        ((mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hlam_ge hβ_ge)
          (sq_nonneg _)).trans_eq (show
            (3 / P.lamDown) * P.lamUp * ((1 / run.β₀) * run.β 1) * ‖run.z 1‖ ^ 2 =
              (3 / P.lamDown) * ((1 / run.β₀) * P.lamUp * ‖run.z 1‖ ^ 2) * run.β 1 by ring))
      have hZ₁_1 : ‖run.z 1‖ ^ 2 ≤ Z₁ * run.β 1 := by
        dsimp only [Z₁]; rw [add_assoc, mul_add, add_mul]
        exact hbase.trans (le_add_of_nonneg_right (by positivity))
      exact hZ₁_1.trans (mul_le_mul_of_nonneg_right hZ₁_le hβt_pos.le)
    · have ht2 : 2 ≤ t := by omega
      set eSeq : ℕ → ℝ := fun k ↦ ‖matCLM ((P.A P.lastIdx)ᵀ) (run.z k)‖
      set pSeq : ℕ → ℝ := fun k ↦ ‖run.wLastSucc k‖ + ‖run.uLastSucc k‖
      have hrec : ∀ k ≥ 1, eSeq (k + 1) - |1 - params.σ| * eSeq k ≤ params.σ * pSeq k :=
        fun k _ ↦ by
          have hfo := run.first_order_last hp k
          have hrew : matCLM ((P.A P.lastIdx)ᵀ) (run.z (k + 1)) =
              (1 - params.σ) • matCLM ((P.A P.lastIdx)ᵀ) (run.z k) -
                params.σ • (run.wLastSucc k + run.uLastSucc k) := by
            rw [map_sub] at hfo; rw [sub_smul, one_smul, smul_add]
            exact eq_of_sub_eq_zero (by rw [← hfo]; abel)
          dsimp only [eSeq, pSeq]
          have htri1 := hrew ▸ norm_sub_le ((1 - params.σ) • matCLM ((P.A P.lastIdx)ᵀ) (run.z k))
            (params.σ • (run.wLastSucc k + run.uLastSucc k))
          rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hσ.1.le] at htri1
          linarith [mul_le_mul_of_nonneg_left (norm_add_le (run.wLastSucc k) (run.uLastSucc k))
            hσ.1.le]
      have hsup := contraction_recurrence_sup_le hσ (e := eSeq) (p := pSeq)
        (norm_nonneg _) (fun _ _ ↦ by dsimp only [pSeq]; positivity) hrec ht2
      have hs_ne : (Finset.Icc 1 (t - 1)).Nonempty := by simp; omega
      obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs_ne pSeq
      rw [hi₀_eq] at hsup; have hi₀_bounds := Finset.mem_Icc.mp hi₀_mem
      have hthree := three_sq_le_conv (eSeq 1) (sigma3 params.σ * ‖run.wLastSucc i₀‖)
        (sigma3 params.σ * ‖run.uLastSucc i₀‖)
      rw [mul_pow, mul_pow] at hthree
      have het_le : eSeq t ≤ eSeq 1 + sigma3 params.σ * ‖run.wLastSucc i₀‖ +
          sigma3 params.σ * ‖run.uLastSucc i₀‖ := by dsimp only [pSeq] at hsup; linarith
      have het_sq := (pow_le_pow_left₀ (norm_nonneg (matCLM ((P.A P.lastIdx)ᵀ) (run.z t)))
        het_le 2).trans hthree
      have hdiv_β : 1 ≤ run.β t / run.β₀ := (one_le_div hβ₀_pos).mpr hβ₀_le_t
      have he1_sq : eSeq 1 ^ 2 ≤ ((1 / run.β₀) * P.lamUp * ‖run.z 1‖ ^ 2) * run.β t :=
        (P.norm_transpose_last_sq_le_lamUp_mul (run.z 1)).trans ((mul_one _).symm.trans_le
          ((mul_le_mul_of_nonneg_left hdiv_β (by positivity)).trans_eq (by ring)))
      have hw_sq : ‖run.wLastSucc i₀‖ ^ 2 ≤
          (2 * (1 / run.β₀) * ((P.C_h : ℝ) ^ 2 + (P.C_f : ℝ) ^ 2)) * run.β t := by
        rw [run.wLastSucc_def]
        have htri := (norm_add_le _ _).trans (add_le_add
          (norm_gradient_moreauEnv_le P (run.μNN_pos hp i₀) ((run.x (i₀ + 1)).ofLp P.lastIdx))
          (P.norm_gradient_fLast_le ((run.x i₀).ofLp P.lastIdx)))
        have hsq1 : ‖gradient (moreauEnv P.hLast (run.μNN i₀)) ((run.x (i₀ + 1)).ofLp P.lastIdx) +
            gradient (P.f P.lastIdx) ((run.x i₀).ofLp P.lastIdx)‖ ^ 2 ≤
            2 * ((P.C_h : ℝ) ^ 2 + (P.C_f : ℝ) ^ 2) := by
          linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg ((P.C_h : ℝ) - P.C_f)]
        exact hsq1.trans ((mul_one _).symm.trans_le
          ((mul_le_mul_of_nonneg_left hdiv_β (by positivity)).trans_eq (by ring)))
      have hu_sq : ‖run.uLastSucc i₀‖ ^ 2 ≤
          (qSharp P params ^ 2 * P.lamUp * (L.eBar θUnder / L.ε₂)) * run.β t := by
        have hβi_pos := run.β_pos hp i₀
        have hβi_le_t : run.β i₀ ≤ run.β t := by
          rw [run.β_def, run.β_def]; exact penaltySeq_mono hβ₀_pos.le hξ.le hp_mem.1.le (by omega)
        have hLip_ge : run.β i₀ * P.lamUp ≤ P.blockLip (run.β i₀) P.lastIdx := by
          rw [P.blockLip_lastIdx]; linarith [P.L_nonneg P.lastIdx]
        have hstep_i₀ := ((run.stepEnergy_parts_le hp L.eps1_pos.le L.eps2_pos.le i₀).2.1).trans
          ((Finset.single_le_sum (fun m _ ↦ run.stepEnergy_nonneg hp L.eps1_pos.le L.eps2_pos.le m)
            (Finset.mem_Icc.mpr ⟨hi₀_bounds.1, le_rfl⟩)).trans
            (L.sum_stepEnergy_le hp hθ hi₀_bounds.1))
        have hblock_le : P.blockLip (run.β i₀) P.lastIdx *
            ‖(run.x (i₀ + 1)).ofLp P.lastIdx - (run.x i₀).ofLp P.lastIdx‖ ^ 2 ≤
            L.eBar θUnder / L.ε₂ := (le_div_iff₀ hε₂_pos).mpr (by linarith)
        exact ((pow_le_pow_left₀ (norm_nonneg _) (run.norm_uLastSucc_le hp i₀) 2).trans_eq
          (show (qSharp P params * P.lamUp * run.β i₀ *
              ‖(run.x (i₀ + 1)).ofLp P.lastIdx - (run.x i₀).ofLp P.lastIdx‖) ^ 2 =
            qSharp P params ^ 2 * P.lamUp * ((run.β i₀ * P.lamUp) *
              ‖(run.x (i₀ + 1)).ofLp P.lastIdx - (run.x i₀).ofLp P.lastIdx‖ ^ 2) * run.β i₀
            by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right hLip_ge (sq_nonneg _)).trans hblock_le)
            (by positivity)) hβi_pos.le).trans (mul_le_mul_of_nonneg_left hβi_le_t (by positivity)))
      have hw_sc := mul_le_mul_of_nonneg_left hw_sq (sq_nonneg (sigma3 params.σ))
      have hu_sc := mul_le_mul_of_nonneg_left hu_sq (sq_nonneg (sigma3 params.σ))
      have het_bound : eSeq t ^ 2 ≤ P.lamDown * (Z₁ * run.β t) := by
        have hZ₁_eq : P.lamDown * (Z₁ * run.β t) =
            3 * (((1 / run.β₀) * P.lamUp * ‖run.z 1‖ ^ 2) * run.β t +
              sigma3 params.σ ^ 2 *
                ((2 * (1 / run.β₀) * ((P.C_h : ℝ) ^ 2 + (P.C_f : ℝ) ^ 2)) * run.β t) +
              sigma3 params.σ ^ 2 *
                ((qSharp P params ^ 2 * P.lamUp * (L.eBar θUnder / L.ε₂)) * run.β t)) := by
          dsimp only [Z₁]; field_simp [hlam_pos.ne']
        rw [hZ₁_eq]; linarith
      exact (le_of_mul_le_mul_left ((P.lamDown_mul_norm_sq_le (run.z t)).trans het_bound)
        hlam_pos).trans (mul_le_mul_of_nonneg_right hZ₁_le hβt_pos.le)

private lemma norm_z_diff_sq_le_stepEnergy (hp : params.IsAdmissible) (k : ℕ) :
    (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2 ≤
      (1 / eps3 params) * run.stepEnergy L.ε₂ (k + 1) := by
  have hβ := run.β_pos hp (k + 1)
  have hε₃ : 0 < eps3 params := by rw [eps3_def]; exact (StepRule.isAdmissible_iff.mp hp).2.1
  have hle := (run.stepEnergy_parts_le hp L.eps1_pos.le L.eps2_pos.le (k + 1)).2.2
  exact (show (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2 =
    (1 / eps3 params) * ((eps3 params / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2) by
      field_simp [hε₃.ne', hβ.ne']).trans_le (mul_le_mul_of_nonneg_left hle (by positivity))

/-- Summability of `k ↦ (1 / β^{k+1}) * ‖z^{k+2} - z^{k+1}‖ ^ 2`. -/
theorem summable_norm_z_diff_sq (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) :
    Summable (fun k : ℕ ↦ (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_div_nonneg.mpr (run.β_pos hp (k + 1)).le) (sq_nonneg _))
    (fun k ↦ L.norm_z_diff_sq_le_stepEnergy hp k)
    ((L.summable_stepEnergy_succ hp hθ).mul_left (1 / eps3 params))

/-- Series bound `∑' k, (1 / β^{k+1}) * ‖z^{k+2} - z^{k+1}‖ ^ 2 ≤ zDiffConst params eBar`. -/
theorem tsum_norm_z_diff_sq_le (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) :
    ∑' k : ℕ, (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2 ≤
      zDiffConst params (L.eBar θUnder) := by
  have hε₃ : 0 < eps3 params := by rw [eps3_def]; exact (StepRule.isAdmissible_iff.mp hp).2.1
  calc ∑' k : ℕ, (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2
      ≤ (1 / eps3 params) * ∑' k : ℕ, run.stepEnergy L.ε₂ (k + 1) :=
        ((L.summable_norm_z_diff_sq hp hθ).tsum_le_tsum
          (fun k ↦ L.norm_z_diff_sq_le_stepEnergy hp k)
          ((L.summable_stepEnergy_succ hp hθ).mul_left _)).trans_eq tsum_mul_left
    _ ≤ (1 / eps3 params) * L.eBar θUnder :=
        mul_le_mul_of_nonneg_left (L.tsum_stepEnergy_succ_le hp hθ) (by positivity)
    _ = zDiffConst params (L.eBar θUnder) := by rw [zDiffConst_def]; ring

/-- Uniform boundedness `‖scaledDual t‖ ^ 2 ≤ Z` of the rescaled multiplier for all `t : ℕ`. -/
theorem norm_scaledDual_sq_le (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) (t : ℕ) :
    ‖run.scaledDual t‖ ^ 2 ≤ zBoundConst P params run L.ε₂ (L.eBar θUnder) := by
  have hβ := run.β_pos hp t
  rw [run.scaledDual_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow,
    Real.sq_sqrt hβ.le, one_div_mul_eq_div, div_le_iff₀ hβ]
  exact L.norm_z_sq_le_mul_β hp hθ t

private lemma norm_scaledDual_diff_sq_le_pointwise (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) (k : ℕ) :
    ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2 ≤
      2 * ((1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2) +
        (2 * zBoundConst P params run L.ε₂ (L.eBar θUnder)) *
          (1 - Real.sqrt (penaltySeq run.β₀ params.ξ params.p (k + 1) /
            penaltySeq run.β₀ params.ξ params.p (k + 2))) ^ 2 := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _⟩; set t := k + 1
  have hβt := run.β_pos hp t; have hβt1 := run.β_pos hp (t + 1)
  have hβ_le : run.β t ≤ run.β (t + 1) := by
    rw [run.β_def, run.β_def]; exact (penaltySeq_le_mul_succ run.β₀_pos hξ hp_mem t).1
  have hsplit : run.scaledDual (t + 1) - run.scaledDual t =
      (1 / Real.sqrt (run.β (t + 1))) • (run.z (t + 1) - run.z t) -
        (1 / Real.sqrt (run.β t) - 1 / Real.sqrt (run.β (t + 1))) • run.z t := by
    rw [run.scaledDual_def, run.scaledDual_def, smul_sub, sub_smul]; abel
  have htwo := hsplit ▸ two_norm_sub_sq_le
    ((1 / Real.sqrt (run.β (t + 1))) • (run.z (t + 1) - run.z t))
    ((1 / Real.sqrt (run.β t) - 1 / Real.sqrt (run.β (t + 1))) • run.z t)
  have hterm1 : ‖(1 / Real.sqrt (run.β (t + 1))) • (run.z (t + 1) - run.z t)‖ ^ 2 ≤
      (1 / run.β t) * ‖run.z (t + 1) - run.z t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow, Real.sq_sqrt hβt1.le]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hβt hβ_le) (sq_nonneg _)
  have hsqrt_diff : 1 / Real.sqrt (run.β t) - 1 / Real.sqrt (run.β (t + 1)) =
      (1 / Real.sqrt (run.β t)) * (1 - Real.sqrt (run.β t / run.β (t + 1))) := by
    rw [Real.sqrt_div hβt.le]
    field_simp [(Real.sqrt_pos.mpr hβt).ne', (Real.sqrt_pos.mpr hβt1).ne']
  have hterm2 : ‖(1 / Real.sqrt (run.β t) - 1 / Real.sqrt (run.β (t + 1))) • run.z t‖ ^ 2 ≤
      zBoundConst P params run L.ε₂ (L.eBar θUnder) *
        (1 - Real.sqrt (penaltySeq run.β₀ params.ξ params.p t /
          penaltySeq run.β₀ params.ξ params.p (t + 1))) ^ 2 := by
    rw [hsqrt_diff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, one_div_pow,
      Real.sq_sqrt hβt.le, mul_right_comm, ← run.β_def t, ← run.β_def (t + 1)]
    have hz := (div_le_iff₀ hβt).mpr (L.norm_z_sq_le_mul_β hp hθ t)
    rw [← one_div_mul_eq_div] at hz; exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  change ‖run.scaledDual (t + 1) - run.scaledDual t‖ ^ 2 ≤ _; linarith

/-- Summability of `k ↦ ‖scaledDual (k + 2) - scaledDual (k + 1)‖ ^ 2`. -/
theorem summable_norm_scaledDual_diff_sq (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) :
    Summable (fun k : ℕ ↦ ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2) := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ L.norm_scaledDual_diff_sq_le_pointwise hp hθ k)
    (((L.summable_norm_z_diff_sq hp hθ).mul_left 2).add
      ((summable_one_sub_sqrt_penaltySeq_ratio_sq run.β₀_pos hξ hp_mem).mul_left _))

/-- Series bound `∑' k, ‖scaledDual (k + 2) - scaledDual (k + 1)‖ ^ 2 ≤ 2 * (Z_ddot + Z)`. -/
theorem tsum_norm_scaledDual_diff_sq_le (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) :
    ∑' k : ℕ, ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2 ≤
      2 * (zDiffConst params (L.eBar θUnder) + zBoundConst P params run L.ε₂ (L.eBar θUnder)) := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, _⟩
  set Z := zBoundConst P params run L.ε₂ (L.eBar θUnder)
  have hZ_nn := L.zBoundConst_nonneg hp (L.eBar θUnder)
  have hs1 := (L.summable_norm_z_diff_sq hp hθ).mul_left 2
  have hs2 := (summable_one_sub_sqrt_penaltySeq_ratio_sq run.β₀_pos hξ hp_mem).mul_left (2 * Z)
  calc ∑' k : ℕ, ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2
      ≤ 2 * (∑' k : ℕ, (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2) +
          (2 * Z) * ∑' k : ℕ, (1 - Real.sqrt (penaltySeq run.β₀ params.ξ params.p (k + 1) /
            penaltySeq run.β₀ params.ξ params.p (k + 2))) ^ 2 :=
        ((L.summable_norm_scaledDual_diff_sq hp hθ).tsum_le_tsum
          (fun k ↦ L.norm_scaledDual_diff_sq_le_pointwise hp hθ k) (hs1.add hs2)).trans_eq
          (by rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left])
    _ ≤ 2 * zDiffConst params (L.eBar θUnder) + (2 * Z) * (1 / 2 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (L.tsum_norm_z_diff_sq_le hp hθ) zero_le_two)
          (mul_le_mul_of_nonneg_left
            (tsum_one_sub_sqrt_penaltySeq_ratio_sq_le run.β₀_pos hξ hp_mem) (by positivity))
    _ ≤ 2 * (zDiffConst params (L.eBar θUnder) + Z) := by linarith

private lemma quad_res_lower (hp : params.IsAdmissible) {θUnder : ℝ}
    (hθ : ∀ t ≥ 1, θUnder ≤ L.Θ t) (t : ℕ) :
    -(1 / 2 : ℝ) * zBoundConst P params run L.ε₂ (L.eBar θUnder) ≤
      ⟪P.linResidual (run.x t), run.z t⟫_ℝ + (run.β t / 2) * ‖P.linResidual (run.x t)‖ ^ 2 := by
  have hβt := run.β_pos hp t; set r := P.linResidual (run.x t)
  have hsq_nn : 0 ≤ (run.β t / 2) * ‖r + (1 / run.β t) • run.z t‖ ^ 2 := by positivity
  have hexp : (run.β t / 2) * ‖r + (1 / run.β t) • run.z t‖ ^ 2 =
      (run.β t / 2) * ‖r‖ ^ 2 + ⟪r, run.z t⟫_ℝ + (1 / (2 * run.β t)) * ‖run.z t‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hβt.ne']
  have hz_div := (div_le_iff₀ hβt).mpr (L.norm_z_sq_le_mul_β hp hθ t)
  have hz_bound := (show (1 / (2 * run.β t)) * ‖run.z t‖ ^ 2 =
    (1 / 2 : ℝ) * (‖run.z t‖ ^ 2 / run.β t) by ring).trans_le
    (mul_le_mul_of_nonneg_left hz_div (by positivity))
  linarith

include L in
/-- Uniform lower boundedness of the base augmented-Lagrangian term `run.thetaLag t` (`t ≥ 1`). -/
theorem thetaLag_bddBelow (hp : params.IsAdmissible) :
    ∃ θUnder : ℝ, ∀ t ≥ 1, θUnder ≤ run.thetaLag t := by
  obtain ⟨θ₀, hθ₀⟩ := L.theta_bddBelow hp
  obtain ⟨θInf, hθInf_raw⟩ := P.penalized_bddBelow 0 le_rfl
  refine ⟨θInf - (1 / 2 : ℝ) * zBoundConst P params run L.ε₂ (L.eBar θ₀), fun t ht ↦ ?_⟩
  have hobj : (θInf : EReal) ≤
      ∑ i : Fin P.n, ((P.f i ((run.x t).ofLp i) : EReal) + P.h i ((run.x t).ofLp i)) := by
    simpa only [zero_div, zero_mul, EReal.coe_zero, add_zero] using hθInf_raw (run.x t)
  rw [← run.real_obj_eq_ereal_sum ht, EReal.coe_le_coe_iff] at hobj
  linarith [run.thetaLag_ge_real_obj_add_quad hp t, L.quad_res_lower hp hθ₀ t]

include L in
/-- Combined existential form of dual and rescaled-multiplier boundedness and step-summability. -/
theorem dual_and_scaledDual_bounded (hp : params.IsAdmissible) :
    ∃ Z Z_ddot : ℝ, 0 ≤ Z ∧ 0 ≤ Z_ddot ∧ (∀ t : ℕ, ‖run.z t‖ ^ 2 ≤ Z * run.β t) ∧
      Summable (fun k : ℕ ↦ (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2 ≤ Z_ddot) ∧
      (∀ t : ℕ, ‖run.scaledDual t‖ ^ 2 ≤ Z) ∧
      Summable (fun k : ℕ ↦ ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2) ∧
      ∑' k : ℕ, ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2 ≤ 2 * (Z_ddot + Z) := by
  obtain ⟨θUnder, hθ⟩ := L.theta_bddBelow hp
  have hε₃ : 0 < eps3 params := by rw [eps3_def]; exact (StepRule.isAdmissible_iff.mp hp).2.1
  exact ⟨zBoundConst P params run L.ε₂ (L.eBar θUnder), zDiffConst params (L.eBar θUnder),
    L.zBoundConst_nonneg hp (L.eBar θUnder),
    by rw [zDiffConst_def]; exact div_nonneg (L.eBar_nonneg hp hθ) hε₃.le,
    L.norm_z_sq_le_mul_β hp hθ, L.summable_norm_z_diff_sq hp hθ,
    L.tsum_norm_z_diff_sq_le hp hθ, L.norm_scaledDual_sq_le hp hθ,
    L.summable_norm_scaledDual_diff_sq hp hθ, L.tsum_norm_scaledDual_diff_sq_le hp hθ⟩

include L in
/-- Uniform boundedness of all primal blocks `x_i^t` (`t ≥ 1`) and auxiliary proximal iterates
`xBreve_n^{t+1}` (`t ≥ 0`). -/
theorem primal_bounded (hp : params.IsAdmissible) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t ≥ 1, ∀ i : Fin P.n, ‖(run.x t).ofLp i‖ ≤ B) ∧
      ∀ t : ℕ, ‖run.xBreve (t + 1)‖ ≤ B + run.μ 0 * P.C_h := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ, hδ, _⟩
  obtain ⟨θUnder, hθ⟩ := L.theta_bddBelow hp
  set M := L.Θ 1 + uBar P params run L.b +
    (1 / 2 : ℝ) * zBoundConst P params run L.ε₂ (L.eBar θUnder)
  obtain ⟨B, hB_nn, hcoer⟩ := P.obj_coercive M
  have hx_bound : ∀ t ≥ 1, ∀ i : Fin P.n, ‖(run.x t).ofLp i‖ ≤ B := fun t ht i ↦ by
    have hhat_le := (L.theta_le_thetaHat hp t).trans
      ((L.thetaHat_antitoneOn hp le_rfl ht).trans (L.thetaHat_one_le hp))
    have hobj_ereal : (∑ j : Fin P.n,
        ((P.f j ((run.x t).ofLp j) : EReal) + P.h j ((run.x t).ofLp j))) ≤ (M : EReal) := by
      rw [← run.real_obj_eq_ereal_sum ht, EReal.coe_le_coe_iff]; dsimp only [M]
      linarith [run.thetaLag_ge_real_obj_add_quad hp t, L.thetaLag_le t ht,
        L.quad_res_lower hp hθ t]
    exact hcoer (run.x t) hobj_ereal i
  refine ⟨B, hB_nn, hx_bound, fun t ↦ ?_⟩
  have hprox := (run.step_last_properties hp t).2.2.2
  have hμ_le : run.μ t ≤ run.μ 0 := by
    rw [run.μ_def, run.μ_def]
    exact smoothingSeq_antitone P.lamUp_pos hδ run.β₀_pos hξ.le hp_mem.1.le (Nat.zero_le t)
  have htri : ‖run.xBreve (t + 1)‖ ≤ ‖(run.x (t + 1)).ofLp P.lastIdx‖ +
      ‖(run.x (t + 1)).ofLp P.lastIdx - run.xBreve (t + 1)‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le ((run.x (t + 1)).ofLp P.lastIdx)
      ((run.x (t + 1)).ofLp P.lastIdx - run.xBreve (t + 1))
  linarith [hx_bound (t + 1) (by omega) P.lastIdx,
    mul_le_mul_of_nonneg_right hμ_le (NNReal.coe_nonneg P.C_h)]

end LyapunovPotential

/-- Uniform lower boundedness of the surjective potential `run.thetaSU` under `choiceSU P`. -/
theorem IpdsAdmmRun.thetaSU_bddBelow {P : Problem} (run : IpdsAdmmRun P (choiceSU P)) :
    ∃ θUnder : ℝ, ∀ t ≥ 1, θUnder ≤ run.thetaSU t := by
  have hp := choiceSU_isAdmissible P; rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, hσ, _⟩
  obtain ⟨θUnder, hθ⟩ := run.lyapunovPotential_choiceSU.thetaLag_bddBelow hp
  refine ⟨θUnder, fun t ht ↦ (hθ t ht).trans ?_⟩
  rw [run.thetaSU_def, run.thetaPlusSU_def, aConstSU_def, bConstSU_def,
    run.aSeqSU_def, run.bSeqSU_def]
  have := omegaConst_pos hξ hσ.1; have := sigma1_pos hσ; have := sigma2_nonneg hσ
  have := P.lamDown_pos; have := run.β_pos hp t; exact le_add_of_nonneg_right (by positivity)

/-- Uniform lower boundedness of the bijective potential `run.thetaBI` under `ConditionBI P` and
`choiceBI P ξ δ σ`. -/
theorem IpdsAdmmRun.thetaBI_bddBelow {P : Problem} (hBI : ConditionBI P) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hq : 1 - (choiceBI P ξ δ σ).θ₂ ≤ qPaper P (choiceBI P ξ δ σ))
    (run : IpdsAdmmRun P (choiceBI P ξ δ σ)) :
    ∃ θUnder : ℝ, ∀ t ≥ 1, θUnder ≤ run.thetaBI t := by
  have hp := choiceBI_isAdmissible hBI hξ hδ hσ; have hlyap := lyapunov_params_BI hBI hξ hδ hσ
  obtain ⟨θUnder, hθ⟩ :=
    (run.lyapunovPotential_BI hp le_rfl hlyap.1 (hlyap.2.2 hq)).thetaLag_bddBelow hp
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ', _, hσ', _⟩
  refine ⟨θUnder, fun t ht ↦ (hθ t ht).trans ?_⟩
  rw [run.thetaBI_def, run.thetaPlusBI_def, aConstBI_def, bConstBI_def,
    run.aSeqBI_def, run.bSeqBI_def]
  have := omegaConst_pos hξ' hσ'.1; have := sigma1_pos hσ'; have := sigma2_nonneg hσ'
  have := P.lamDown_pos; have := run.β_pos hp t; exact le_add_of_nonneg_right (by positivity)

/-- Dual sublinear growth, dual step-summability, and rescaled-multiplier boundedness and
step-summability under `choiceSU P`. -/
theorem dual_and_scaledDual_bounded_SU {P : Problem} (run : IpdsAdmmRun P (choiceSU P)) :
    ∃ Z Z_ddot : ℝ, 0 ≤ Z ∧ 0 ≤ Z_ddot ∧ (∀ t : ℕ, ‖run.z t‖ ^ 2 ≤ Z * run.β t) ∧
      Summable (fun k : ℕ ↦ (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2 ≤ Z_ddot) ∧
      (∀ t : ℕ, ‖run.scaledDual t‖ ^ 2 ≤ Z) ∧
      Summable (fun k : ℕ ↦ ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2) ∧
      ∑' k : ℕ, ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2 ≤ 2 * (Z_ddot + Z) :=
  run.lyapunovPotential_choiceSU.dual_and_scaledDual_bounded (choiceSU_isAdmissible P)

/-- Dual sublinear growth, dual step-summability, and rescaled-multiplier boundedness and
step-summability under `ConditionBI P` and `choiceBI P ξ δ σ`. -/
theorem dual_and_scaledDual_bounded_BI {P : Problem} (hBI : ConditionBI P) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hq : 1 - (choiceBI P ξ δ σ).θ₂ ≤ qPaper P (choiceBI P ξ δ σ))
    (run : IpdsAdmmRun P (choiceBI P ξ δ σ)) :
    ∃ Z Z_ddot : ℝ, 0 ≤ Z ∧ 0 ≤ Z_ddot ∧ (∀ t : ℕ, ‖run.z t‖ ^ 2 ≤ Z * run.β t) ∧
      Summable (fun k : ℕ ↦ (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, (1 / run.β (k + 1)) * ‖run.z (k + 2) - run.z (k + 1)‖ ^ 2 ≤ Z_ddot) ∧
      (∀ t : ℕ, ‖run.scaledDual t‖ ^ 2 ≤ Z) ∧
      Summable (fun k : ℕ ↦ ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2) ∧
      ∑' k : ℕ, ‖run.scaledDual (k + 2) - run.scaledDual (k + 1)‖ ^ 2 ≤ 2 * (Z_ddot + Z) := by
  have hp := choiceBI_isAdmissible hBI hξ hδ hσ; have hlyap := lyapunov_params_BI hBI hξ hδ hσ
  exact (run.lyapunovPotential_BI hp le_rfl hlyap.1 (hlyap.2.2 hq)).dual_and_scaledDual_bounded hp

/-- Boundedness of all primal blocks and auxiliary proximal iterates under `choiceSU P`. -/
theorem primal_bounded_SU {P : Problem} (run : IpdsAdmmRun P (choiceSU P)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t ≥ 1, ∀ i : Fin P.n, ‖(run.x t).ofLp i‖ ≤ B) ∧
      ∀ t : ℕ, ‖run.xBreve (t + 1)‖ ≤ B + run.μ 0 * P.C_h :=
  run.lyapunovPotential_choiceSU.primal_bounded (choiceSU_isAdmissible P)

/-- Boundedness of all primal blocks and auxiliary proximal iterates under `ConditionBI P` and
`choiceBI P ξ δ σ`. -/
theorem primal_bounded_BI {P : Problem} (hBI : ConditionBI P) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2)
    (hq : 1 - (choiceBI P ξ δ σ).θ₂ ≤ qPaper P (choiceBI P ξ δ σ))
    (run : IpdsAdmmRun P (choiceBI P ξ δ σ)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t ≥ 1, ∀ i : Fin P.n, ‖(run.x t).ofLp i‖ ≤ B) ∧
      ∀ t : ℕ, ‖run.xBreve (t + 1)‖ ≤ B + run.μ 0 * P.C_h := by
  have hp := choiceBI_isAdmissible hBI hξ hδ hσ; have hlyap := lyapunov_params_BI hBI hξ hδ hσ
  exact (run.lyapunovPotential_BI hp le_rfl hlyap.1 (hlyap.2.2 hq)).primal_bounded hp

end Papers.arxiv_2405_03233

end

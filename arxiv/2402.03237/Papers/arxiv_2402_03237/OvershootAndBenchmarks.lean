module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wedad Alharbi, Daniel Freeman, Dorsa
   Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony, "Declipping and the recovery of vectors
   from saturated measurements", arXiv:2402.03237 (arXiv:2402.03237v1),
   https://arxiv.org/abs/2402.03237, DOI: https://doi.org/10.1007/s00041-025-10194-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_03237.SaturatedFrameAlgorithm

/-!
# Second-Step Norm Overshoot and Decibel Error Reduction Benchmarks

Analysis of norm overshoot (`‖y 2‖ > ‖u‖`) at the second iteration of the `λ`-saturated frame
algorithm on finite Parseval frames, refutation and repair of the boundary condition in the
source proposition, and properties of the decibel error reduction figure of merit comparing
linear unsaturated and nonlinear saturated iterates, proved under standard Lean axioms.

## Main declarations

- Boundary refutation under `⟪u, x 1⟫_ℝ = lam`: `norm_saturatedFrameAlgSeq_two_lt_of_eq_lam`,
  `exists_parsevalFrame_prop54_literal_norm_two_lt`.
- Repaired second-step overshoot under `lam < ⟪u, x 1⟫_ℝ`:
  `norm_lt_saturatedFrameAlgSeq_two_of_gt_lam`,
  `norm_lt_saturatedFrameAlgSeq_two_of_gt_lam_small`,
  `exists_parsevalFrame_overshoot_norm_two_gt`.
- Decibel error reduction figure of merit: `errorReductionDB`, `errorReductionDB_def`,
  `errorReductionDB_eq_twenty_mul_logb`, `errorReductionDB_self_of_ne`,
  `errorReductionDB_pos_iff`, `errorReductionDB_antisymm`,
  `errorReductionDB_of_sq_eq_two_mul`, `three_lt_ten_mul_logb_ten_two`,
  `errorReductionDB_of_sq_eq_eight_mul`, `errorReductionDB_of_eq_eight_mul`,
  `eighteen_lt_sixty_mul_logb_ten_two`, `exists_pos_errorReductionDB_saturatedFrameAlgSeq`.
- Non-degenerate 2D Euclidean counterexamples and Parseval convergence witness:
  `exists_euclidean_fin2_not_tendsto_linearFrameAlgSeq_lt_half_upperBound`,
  `exists_euclidean_fin2_nonoptimal_bounds_saturatedFrameAlg_worse`,
  `exists_euclidean_fin2_parseval_saturated_stable_convergence`.

## Source correspondence

From `AFGJR_saturation_recovery.tex` (`arXiv:2402.03237v1`):

- `\label{T:FA}`, `\label{T:FA_P}` (Section 5, 2D witnesses):
  `exists_euclidean_fin2_not_tendsto_linearFrameAlgSeq_lt_half_upperBound`,
  `exists_euclidean_fin2_nonoptimal_bounds_saturatedFrameAlg_worse`,
  `exists_euclidean_fin2_parseval_saturated_stable_convergence`.
- `\label{P:badFA}`, `\label{E:y1}` (Section 5):
  `norm_saturatedFrameAlgSeq_two_lt_of_eq_lam`,
  `exists_parsevalFrame_prop54_literal_norm_two_lt`,
  `norm_lt_saturatedFrameAlgSeq_two_of_gt_lam`,
  `norm_lt_saturatedFrameAlgSeq_two_of_gt_lam_small`,
  `exists_parsevalFrame_overshoot_norm_two_gt`.
- `\label{S:exp}` (Section 6, error reduction in dB): `errorReductionDB`,
  `errorReductionDB_eq_twenty_mul_logb`, `errorReductionDB_pos_iff`,
  `errorReductionDB_of_sq_eq_two_mul`, `errorReductionDB_of_eq_eight_mul`,
  `exists_pos_errorReductionDB_saturatedFrameAlgSeq`.

## Formalization Notes

- **Erratum 4 (`\label{P:badFA}`, lines 594–618)**: Condition (b) of `\label{P:badFA}` assumes
  `⟪u, x_2⟫ = λ`, which places index `2` inside `J_λ(u) = {j | |⟪u, x_j⟫| ≤ λ}` rather than
  `J_λ^+(u) = {j | ⟪u, x_j⟫ > λ}`. Consequently, at step 2 the `J_λ(u)` sum in `\label{E:SFA}`
  includes index `2` even when `⟪y_1, x_2⟫ > λ`, yielding
  `y_2 = u - ((⟪u, x_1⟫ - λ) ‖x_1‖^2) x_1` (missing the `- (⟪u, x_1⟫ - λ) ⟪x_1, x_2⟫ x_2` term
  in `\label{E:y1}`) and forcing `‖y_2‖ < ‖u‖` universally whenever (a)–(d) hold
  (`norm_saturatedFrameAlgSeq_two_lt_of_eq_lam`, non-vacuously inhabited by
  `exists_parsevalFrame_prop54_literal_norm_two_lt`). Replacing `⟪u, x_2⟫ = λ` with a small
  strict inequality `⟪u, x_2⟫ > λ` puts index `2` in `J_λ^+(u) \ J_λ^+(u, y_1)` and restores
  `‖y_2‖ > ‖u‖` (`norm_lt_saturatedFrameAlgSeq_two_of_gt_lam`,
  `norm_lt_saturatedFrameAlgSeq_two_of_gt_lam_small`,
  `exists_parsevalFrame_overshoot_norm_two_gt`).
- **Remark on Section 6 prose (line 664)**: Line 664 relates `> 9` dB in `errorReductionDB` to a
  factor-of-8 reduction; since `errorReductionDB` squares the norm ratio, a factor-of-8 reduction
  in squared error `‖y_k - u‖^2` equals `30 * log_10(2) > 9` dB
  (`errorReductionDB_of_sq_eq_eight_mul`), whereas a factor-of-8 reduction in unsquared error
  `‖y_k - u‖` equals `60 * log_10(2) > 18` dB (`errorReductionDB_of_eq_eight_mul`).
-/

public section

namespace Papers.arxiv_2402_03237

open Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal Pointwise

/-! ### Finite Parseval frame reconstruction helpers and second-step overshoot analysis -/

section SecondStepOvershoot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sum_inner_smul_eq_self [CompleteSpace H] {ι : Type*} [Fintype ι] {x : ι → H}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x) (z : H) :
    (∑ i : ι, ⟪z, x i⟫_ℝ • x i) = z := by
  have hfin : FiniteFrame.IsParseval ℝ x := FiniteFrame.isParseval_iff_isParsevalFrame.mpr hx
  have hop : FiniteFrame.frameOp ℝ x = 1 := FiniteFrame.isParseval_iff_frameOp_eq_one.mp hfin
  have hz : FiniteFrame.frameOp ℝ x z = z := by rw [hop]; rfl
  rw [FiniteFrame.frameOp_apply] at hz
  simpa [real_inner_comm] using hz

private lemma norm_sq_sum_inner_sq {ι : Type*} [Fintype ι] {x : ι → H}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x) (z : H) :
    (∑ i : ι, ⟪z, x i⟫_ℝ ^ 2) = ‖z‖ ^ 2 := by
  have hfin : FiniteFrame.IsParseval ℝ x := FiniteFrame.isParseval_iff_isParsevalFrame.mpr hx
  have hz := FiniteFrame.isParseval_iff.mp hfin z
  simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hz

private lemma norm_sq_lt_one_and_inner_neg {N : ℕ} {x : Fin (N + 2) → H}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x) {u : H} {lam : ℝ} (hlam : 0 < lam)
    (ha : lam < ⟪u, x 0⟫_ℝ) (hd : ⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 < -⟪x 0, x 1⟫_ℝ * lam) :
    ⟪x 0, x 1⟫_ℝ < 0 ∧ 0 < ‖x 0‖ ^ 2 ∧ ‖x 0‖ ^ 2 < 1 := by
  have hu0_pos : 0 < ⟪u, x 0⟫_ℝ := hlam.trans ha
  have hprod_pos : 0 < -⟪x 0, x 1⟫_ℝ * lam :=
    (mul_nonneg hu0_pos.le (sq_nonneg ‖x 0‖)).trans_lt hd
  have hneg : ⟪x 0, x 1⟫_ℝ < 0 := by nlinarith
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by simp [h0] at hneg
  have hx0_pos : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0_ne)
  have hparseval := norm_sq_sum_inner_sq hx (x 0)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hparseval
  have hrest_nonneg : 0 ≤ ∑ j : Fin N, ⟪x 0, x j.succ.succ⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hself : ⟪x 0, x 0⟫_ℝ ^ 2 = (‖x 0‖ ^ 2) ^ 2 := by rw [real_inner_self_eq_norm_sq]
  have hcross_pos : 0 < ⟪x 0, x 1⟫_ℝ ^ 2 := sq_pos_of_ne_zero hneg.ne
  have hlt_sq : (‖x 0‖ ^ 2) ^ 2 < ‖x 0‖ ^ 2 := by
    simp only [Fin.succ_zero_eq_one'] at hparseval
    linarith
  exact ⟨hneg, hx0_pos, by nlinarith⟩

private lemma norm_sq_lt_one_pair {N : ℕ} {x : Fin (N + 2) → H}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x) (hneg : ⟪x 0, x 1⟫_ℝ < 0) :
    ‖x 0‖ ^ 2 < 1 ∧ ‖x 1‖ ^ 2 < 1 := by
  have hcross_pos : 0 < ⟪x 0, x 1⟫_ℝ ^ 2 := sq_pos_of_ne_zero hneg.ne
  have h0 := norm_sq_sum_inner_sq hx (x 0)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
  simp only [Fin.succ_zero_eq_one', real_inner_self_eq_norm_sq] at h0
  have hr0 : 0 ≤ ∑ j : Fin N, ⟪x 0, x j.succ.succ⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := norm_sq_sum_inner_sq hx (x 1)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
  simp only [Fin.succ_zero_eq_one', real_inner_self_eq_norm_sq, real_inner_comm (x 0) (x 1)] at h1
  have hr1 : 0 ≤ ∑ j : Fin N, ⟪x 1, x j.succ.succ⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨by nlinarith [sq_nonneg ‖x 0‖], by nlinarith [sq_nonneg ‖x 1‖]⟩

variable [CompleteSpace H]

/-- Universal refutation of second-step norm overshoot under the literal boundary equality
`⟪u, x 1⟫_ℝ = lam`: for EVERY finite Parseval frame `x : Fin (N + 2) → H`, target `u : H`, and
`0 < lam` satisfying (a)–(d), the unit-step `λ`-saturated frame algorithm satisfies
`y 1 = u - (⟪u, x 0⟫_ℝ - lam) • x 0`, `y 2 = u - ((⟪u, x 0⟫_ℝ - lam) * ‖x 0‖ ^ 2) • x 0`, and
strictly contracts `‖y 2‖ < ‖u‖`. -/
theorem norm_saturatedFrameAlgSeq_two_lt_of_eq_lam {N : ℕ} {x : Fin (N + 2) → H} {B : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {u : H} {lam : ℝ} (hlam : 0 < lam)
    (ha : lam < ⟪u, x 0⟫_ℝ) (hb : ⟪u, x 1⟫_ℝ = lam)
    (hc : ∀ j : Fin N,
      |⟪u, x j.succ.succ⟫_ℝ| + |⟪u, x 0⟫_ℝ - lam| * |⟪x 0, x j.succ.succ⟫_ℝ| ≤ lam)
    (hd : ⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 < -⟪x 0, x 1⟫_ℝ * lam) :
    let y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
    y 1 = u - (⟪u, x 0⟫_ℝ - lam) • x 0 ∧
      y 2 = u - ((⟪u, x 0⟫_ℝ - lam) * ‖x 0‖ ^ 2) • x 0 ∧
      ‖y 2‖ < ‖u‖ := by
  classical
  dsimp only
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
  obtain ⟨hneg, hx0_pos, hx0_lt_one⟩ := norm_sq_lt_one_and_inner_neg hx hlam ha hd
  have hc_u : ∀ j : Fin N, |⟪u, x j.succ.succ⟫_ℝ| ≤ lam := fun j ↦
    le_trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (hc j)
  have hunsat : unsatSet x lam u = {0}ᶜ := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [(ha.trans_le (le_abs_self ⟪u, x 0⟫_ℝ)).not_ge]
    · refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [hb, abs_of_pos hlam]
      · simp [hc_u j, Fin.succ_ne_zero]
  have hy1 : y 1 = u - (⟪u, x 0⟫_ℝ - lam) • x 0 := by
    let c₀ := ⟪u, x 0⟫_ℝ - lam
    have h1 := saturatedFrameAlgSeq_one_eq_synthesisCLM_saturatedMeasurement hv hlam
      (α := fun _ ↦ 1) (β := fun _ ↦ 1) rfl rfl u
    have hsyn := (hv.hasSum_synthesisCLM (saturatedMeasurement x lam u)).unique (hasSum_fintype _)
    change saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u 1 = u - c₀ • x 0
    rw [h1, hsyn]
    conv_rhs => rw [← sum_inner_smul_eq_self hx u]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i ↦ ⟪u, x i⟫_ℝ • x i)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one', saturatedMeasurement_apply hv hlam.le,
      saturate_of_ge hlam.le ha.le, hb, saturate_of_abs_le (by rw [abs_of_pos hlam])]
    have htail : (∑ j : Fin N, saturate lam ⟪u, x j.succ.succ⟫_ℝ • x j.succ.succ) =
        ∑ j : Fin N, ⟪u, x j.succ.succ⟫_ℝ • x j.succ.succ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [saturate_of_abs_le (hc_u j)]
    rw [htail]
    dsimp only [c₀]
    module
  have hy1_x0 : lam < ⟪y 1, x 0⟫_ℝ := by
    rw [hy1, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    nlinarith
  have hpos_act : activePosSatSet x lam u (y 1) = ∅ := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [hy1_x0.not_gt]
    · have hk : k.succ ∈ unsatSet x lam u := by rw [hunsat]; simp [Fin.succ_ne_zero]
      simp [(le_abs_self _).trans (mem_unsatSet_iff.mp hk) |>.not_gt]
  have hneg_act : activeNegSatSet x lam u (y 1) = ∅ := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [(by linarith : ¬ ⟪u, x 0⟫_ℝ < -lam)]
    · have hk : k.succ ∈ unsatSet x lam u := by rw [hunsat]; simp [Fin.succ_ne_zero]
      have hge : -lam ≤ ⟪u, x k.succ⟫_ℝ := (abs_le.mp (mem_unsatSet_iff.mp hk)).1
      simp [hge.not_gt]
  have hy2 : y 2 = u - ((⟪u, x 0⟫_ℝ - lam) * ‖x 0‖ ^ 2) • x 0 := by
    have hstep := saturatedFrameAlgSeq_succ_finite hv lam (fun _ ↦ 1) (fun _ ↦ 1) u 1
    dsimp only at hstep
    have hfs_pos : (Set.toFinite (activePosSatSet x lam u (y 1))).toFinset = ∅ := by
      ext i; simp [hpos_act]
    have hfs_neg : (Set.toFinite (activeNegSatSet x lam u (y 1))).toFinset = ∅ := by
      ext i; simp [hneg_act]
    have hfs_un : (Set.toFinite (unsatSet x lam u)).toFinset = Finset.univ.erase 0 := by
      ext i; simp [hunsat]
    rw [show saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u = y from rfl,
      hfs_un, hfs_pos, hfs_neg, Finset.sum_empty, Finset.sum_empty, one_smul, smul_zero,
      add_zero, add_zero] at hstep
    have herase : (∑ j ∈ Finset.univ.erase (0 : Fin (N + 2)),
        (⟪u, x j⟫_ℝ - ⟪y 1, x j⟫_ℝ) • x j) =
        (u - y 1) - ⟪u - y 1, x 0⟫_ℝ • x 0 := by
      have htot := sum_inner_smul_eq_self hx (u - y 1)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 2)))] at htot
      have hcongr : (∑ j ∈ Finset.univ.erase (0 : Fin (N + 2)),
          (⟪u, x j⟫_ℝ - ⟪y 1, x j⟫_ℝ) • x j) =
          ∑ j ∈ Finset.univ.erase (0 : Fin (N + 2)), ⟪u - y 1, x j⟫_ℝ • x j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [inner_sub_left]
      rw [hcongr]
      exact eq_sub_of_add_eq' htot
    rw [hstep, herase, hy1]
    have hsub : u - (u - (⟪u, x 0⟫_ℝ - lam) • x 0) = (⟪u, x 0⟫_ℝ - lam) • x 0 :=
      sub_sub_cancel _ _
    rw [hsub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    abel
  have hnorm_lt : ‖y 2‖ < ‖u‖ := by
    set c₀ := ⟪u, x 0⟫_ℝ - lam
    set t := c₀ * ‖x 0‖ ^ 2
    have hc₀_pos : 0 < c₀ := sub_pos.mpr ha
    have ht_pos : 0 < t := mul_pos hc₀_pos hx0_pos
    have hexp : ‖y 2‖ ^ 2 = ‖u‖ ^ 2 - t * (2 * ⟪u, x 0⟫_ℝ - c₀ * (‖x 0‖ ^ 2) ^ 2) := by
      rw [hy2, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        inner_smul_right]
      ring
    have hfactor_pos : 0 < 2 * ⟪u, x 0⟫_ℝ - c₀ * (‖x 0‖ ^ 2) ^ 2 := by
      have hsq4 : (‖x 0‖ ^ 2) ^ 2 < 1 := by nlinarith
      have hc₀_lt : c₀ < ⟪u, x 0⟫_ℝ := sub_lt_self _ hlam
      nlinarith
    have hsq_lt : ‖y 2‖ ^ 2 < ‖u‖ ^ 2 := by linarith [mul_pos ht_pos hfactor_pos]
    nlinarith [norm_nonneg (y 2), norm_nonneg u]
  exact ⟨hy1, hy2, hnorm_lt⟩

/-- Repaired second-step norm overshoot theorem: if BOTH `lam < ⟪u, x 0⟫_ℝ` and
`lam < ⟪u, x 1⟫_ℝ` hold strictly, `|⟪u, x j.succ.succ⟫_ℝ| ≤ lam`, `⟪x 0, x 1⟫_ℝ < 0`, and
`⟪u, w⟫_ℝ < ‖w‖ ^ 2 / 2` where `v = (⟪u, x 0⟫_ℝ - lam) • x 0 + (⟪u, x 1⟫_ℝ - lam) • x 1` and
`w = ⟪v, x 0⟫_ℝ • x 0 + ⟪v, x 1⟫_ℝ • x 1`, then `y 1 = u - v`, `y 2 = u - w`, and
`‖u‖ < ‖y 2‖`. -/
theorem norm_lt_saturatedFrameAlgSeq_two_of_gt_lam {N : ℕ} {x : Fin (N + 2) → H} {B : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {u : H} {lam : ℝ} (hlam : 0 < lam)
    (ha : lam < ⟪u, x 0⟫_ℝ) (hb : lam < ⟪u, x 1⟫_ℝ)
    (hc : ∀ j : Fin N, |⟪u, x j.succ.succ⟫_ℝ| ≤ lam) (hneg : ⟪x 0, x 1⟫_ℝ < 0)
    (hw_lt :
      let v := (⟪u, x 0⟫_ℝ - lam) • x 0 + (⟪u, x 1⟫_ℝ - lam) • x 1
      let w := ⟪v, x 0⟫_ℝ • x 0 + ⟪v, x 1⟫_ℝ • x 1
      ⟪u, w⟫_ℝ < ‖w‖ ^ 2 / 2) :
    let y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
    let v := (⟪u, x 0⟫_ℝ - lam) • x 0 + (⟪u, x 1⟫_ℝ - lam) • x 1
    let w := ⟪v, x 0⟫_ℝ • x 0 + ⟪v, x 1⟫_ℝ • x 1
    y 1 = u - v ∧ y 2 = u - w ∧ ‖u‖ < ‖y 2‖ := by
  classical
  dsimp only at hw_lt ⊢
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u
  set c₀ := ⟪u, x 0⟫_ℝ - lam
  set c₁ := ⟪u, x 1⟫_ℝ - lam
  set v := c₀ • x 0 + c₁ • x 1
  set w := ⟪v, x 0⟫_ℝ • x 0 + ⟪v, x 1⟫_ℝ • x 1
  obtain ⟨hx0_lt, hx1_lt⟩ := norm_sq_lt_one_pair hx hneg
  have hc₀_pos : 0 < c₀ := sub_pos.mpr ha
  have hc₁_pos : 0 < c₁ := sub_pos.mpr hb
  have hunsat : unsatSet x lam u = ({0, 1} : Set (Fin (N + 2)))ᶜ := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [(ha.trans_le (le_abs_self ⟪u, x 0⟫_ℝ)).not_ge]
    · refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [(hb.trans_le (le_abs_self ⟪u, x 1⟫_ℝ)).not_ge]
      · have hj1 : j.succ.succ ≠ 1 := fun h ↦ Fin.succ_ne_zero j (Fin.succ_inj.mp h)
        simp [hc j, Fin.succ_ne_zero, hj1]
  have hy1 : y 1 = u - v := by
    have h1 := saturatedFrameAlgSeq_one_eq_synthesisCLM_saturatedMeasurement hv hlam
      (α := fun _ ↦ 1) (β := fun _ ↦ 1) rfl rfl u
    have hsyn := (hv.hasSum_synthesisCLM (saturatedMeasurement x lam u)).unique (hasSum_fintype _)
    change saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u 1 = u - v
    rw [h1, hsyn]
    conv_rhs => rw [← sum_inner_smul_eq_self hx u]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i ↦ ⟪u, x i⟫_ℝ • x i)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one', saturatedMeasurement_apply hv hlam.le,
      saturate_of_ge hlam.le ha.le, saturate_of_ge hlam.le hb.le]
    have htail : (∑ j : Fin N, saturate lam ⟪u, x j.succ.succ⟫_ℝ • x j.succ.succ) =
        ∑ j : Fin N, ⟪u, x j.succ.succ⟫_ℝ • x j.succ.succ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [saturate_of_abs_le (hc j)]
    rw [htail]
    dsimp only [v, c₀, c₁]
    module
  have hy1_x0 : lam < ⟪y 1, x 0⟫_ℝ := by
    rw [hy1]
    dsimp only [v]
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (x 0) (x 1)]
    nlinarith
  have hy1_x1 : lam < ⟪y 1, x 1⟫_ℝ := by
    rw [hy1]
    dsimp only [v]
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    nlinarith
  have hpos_act : activePosSatSet x lam u (y 1) = ∅ := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [hy1_x0.not_gt]
    · refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [hy1_x1.not_gt]
      · simp [(le_abs_self _).trans (hc j) |>.not_gt]
  have hneg_act : activeNegSatSet x lam u (y 1) = ∅ := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [(by linarith : ¬ ⟪u, x 0⟫_ℝ < -lam)]
    · refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [(by linarith : ¬ ⟪u, x 1⟫_ℝ < -lam)]
      · simp [(abs_le.mp (hc j)).1.not_gt]
  have hy2 : y 2 = u - w := by
    have hstep := saturatedFrameAlgSeq_succ_finite hv lam (fun _ ↦ 1) (fun _ ↦ 1) u 1
    dsimp only at hstep
    have hfs_pos : (Set.toFinite (activePosSatSet x lam u (y 1))).toFinset = ∅ := by
      ext i; simp [hpos_act]
    have hfs_neg : (Set.toFinite (activeNegSatSet x lam u (y 1))).toFinset = ∅ := by
      ext i; simp [hneg_act]
    have hfs_un : (Set.toFinite (unsatSet x lam u)).toFinset =
        (Finset.univ.erase 1).erase 0 := by
      ext i; simp [hunsat, and_comm]
    rw [show saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u = y from rfl,
      hfs_un, hfs_pos, hfs_neg, Finset.sum_empty, Finset.sum_empty, one_smul, smul_zero,
      add_zero, add_zero] at hstep
    have hdiff : u - y 1 = v := by rw [hy1, sub_sub_cancel]
    have herase : (∑ j ∈ (Finset.univ.erase (1 : Fin (N + 2))).erase 0,
        (⟪u, x j⟫_ℝ - ⟪y 1, x j⟫_ℝ) • x j) = v - w := by
      have htot := sum_inner_smul_eq_self hx v
      have h0_mem : (0 : Fin (N + 2)) ∈ Finset.univ.erase (1 : Fin (N + 2)) := by simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin (N + 2))),
        ← Finset.add_sum_erase _ _ h0_mem] at htot
      have hcongr : (∑ j ∈ (Finset.univ.erase (1 : Fin (N + 2))).erase 0,
          (⟪u, x j⟫_ℝ - ⟪y 1, x j⟫_ℝ) • x j) =
          ∑ j ∈ (Finset.univ.erase (1 : Fin (N + 2))).erase 0, ⟪v, x j⟫_ℝ • x j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← inner_sub_left, hdiff]
      rw [hcongr]
      dsimp only [w]
      calc (∑ j ∈ (Finset.univ.erase (1 : Fin (N + 2))).erase 0, ⟪v, x j⟫_ℝ • x j)
          = ⟪v, x 1⟫_ℝ • x 1 + (⟪v, x 0⟫_ℝ • x 0 +
              ∑ j ∈ (Finset.univ.erase (1 : Fin (N + 2))).erase 0, ⟪v, x j⟫_ℝ • x j) -
              (⟪v, x 0⟫_ℝ • x 0 + ⟪v, x 1⟫_ℝ • x 1) := by abel
        _ = v - (⟪v, x 0⟫_ℝ • x 0 + ⟪v, x 1⟫_ℝ • x 1) := by rw [htot]
    rw [hstep, herase, hy1]
    abel
  have hnorm_gt : ‖u‖ < ‖y 2‖ := by
    have hexp : ‖y 2‖ ^ 2 = ‖u‖ ^ 2 + (‖w‖ ^ 2 - 2 * ⟪u, w⟫_ℝ) := by
      rw [hy2, norm_sub_sq_real]; ring
    have hsq_gt : ‖u‖ ^ 2 < ‖y 2‖ ^ 2 := by linarith
    nlinarith [norm_nonneg u, norm_nonneg (y 2)]
  exact ⟨hy1, hy2, hnorm_gt⟩

/-- Quantitative small-overshoot corollary: if `lam < ⟪u, x 0⟫_ℝ`, `lam < ⟪u, x 1⟫_ℝ`,
`∀ j, |⟪u, x j.succ.succ⟫_ℝ| ≤ lam`, `⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 < -⟪x 0, x 1⟫_ℝ * lam`, and the
excess `⟪u, x 1⟫_ℝ - lam > 0` satisfies
`(⟪u, x 1⟫_ℝ - lam) * ‖x 1‖ ^ 2 * ⟪u, x 1⟫_ℝ ≤
  (⟪u, x 0⟫_ℝ - lam) * (-⟪x 0, x 1⟫_ℝ * lam - ⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2)`,
then `‖u‖ < ‖y 2‖`. -/
theorem norm_lt_saturatedFrameAlgSeq_two_of_gt_lam_small {N : ℕ} {x : Fin (N + 2) → H} {B : ℝ}
    (hx : InnerProductSpace.IsParsevalFrame ℝ x)
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {u : H} {lam : ℝ} (hlam : 0 < lam)
    (ha : lam < ⟪u, x 0⟫_ℝ) (hb : lam < ⟪u, x 1⟫_ℝ)
    (hc : ∀ j : Fin N, |⟪u, x j.succ.succ⟫_ℝ| ≤ lam)
    (hd : ⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 < -⟪x 0, x 1⟫_ℝ * lam)
    (hsmall : (⟪u, x 1⟫_ℝ - lam) * ‖x 1‖ ^ 2 * ⟪u, x 1⟫_ℝ ≤
      (⟪u, x 0⟫_ℝ - lam) * (-⟪x 0, x 1⟫_ℝ * lam - ⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2)) :
    ‖u‖ < ‖saturatedFrameAlgSeq hv lam (fun _ ↦ 1) (fun _ ↦ 1) u 2‖ := by
  obtain ⟨hneg, _, _⟩ := norm_sq_lt_one_and_inner_neg hx hlam ha hd
  refine (norm_lt_saturatedFrameAlgSeq_two_of_gt_lam hx hv hlam ha hb hc hneg ?_).2.2
  dsimp only
  set c₀ := ⟪u, x 0⟫_ℝ - lam
  set c₁ := ⟪u, x 1⟫_ℝ - lam
  set v := c₀ • x 0 + c₁ • x 1
  set w := ⟪v, x 0⟫_ℝ • x 0 + ⟪v, x 1⟫_ℝ • x 1
  have hc₀_pos : 0 < c₀ := sub_pos.mpr ha
  have hc₁_pos : 0 < c₁ := sub_pos.mpr hb
  have hu0_pos : 0 < ⟪u, x 0⟫_ℝ := hlam.trans ha
  have huw_eq : ⟪u, w⟫_ℝ =
      c₀ * (⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 + ⟪x 0, x 1⟫_ℝ * ⟪u, x 1⟫_ℝ) +
        c₁ * ⟪x 0, x 1⟫_ℝ * ⟪u, x 0⟫_ℝ + c₁ * ‖x 1‖ ^ 2 * ⟪u, x 1⟫_ℝ := by
    dsimp only [w, v]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (x 1) (x 0)]
    ring
  have hterm1 : c₀ * (⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 + ⟪x 0, x 1⟫_ℝ * ⟪u, x 1⟫_ℝ) <
      c₀ * (⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 + ⟪x 0, x 1⟫_ℝ * lam) :=
    mul_lt_mul_of_pos_left (by nlinarith) hc₀_pos
  have hterm2 : c₁ * ⟪x 0, x 1⟫_ℝ * ⟪u, x 0⟫_ℝ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc₁_pos hneg) hu0_pos
  have huw_neg : ⟪u, w⟫_ℝ < 0 := by linarith
  linarith [sq_nonneg ‖w‖]

end SecondStepOvershoot

/-! ### Explicit rational Parseval frame witnesses in `EuclideanSpace ℝ (Fin 3)` -/

section ConcreteRationalWitnesses

private noncomputable def quatCol0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-6 / 11, -2 / 11, 0]

private noncomputable def quatCol1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![9 / 11, 0, 2 / 11]

private noncomputable def quatCol2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 9 / 11, -6 / 11]

private noncomputable def quatCol3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-2 / 11, 6 / 11, 9 / 11]

private noncomputable def rationalQuatFrame : Fin (200 + 2) → EuclideanSpace ℝ (Fin 3) :=
  Fin.cases quatCol0 <| Fin.cases quatCol1 fun k : Fin (100 + 100) ↦
    match (finSumFinEquiv (m := 100) (n := 100)).symm k with
    | Sum.inl _ => (1 / 10 : ℝ) • quatCol2
    | Sum.inr _ => (1 / 10 : ℝ) • quatCol3

private lemma rationalQuatFrame_succ_succ (j : Fin (100 + 100)) :
    rationalQuatFrame j.succ.succ = (1 / 10 : ℝ) • quatCol2 ∨
      rationalQuatFrame j.succ.succ = (1 / 10 : ℝ) • quatCol3 := by
  simp only [rationalQuatFrame, Fin.cases_succ]
  cases (finSumFinEquiv (m := 100) (n := 100)).symm j with
  | inl _ => exact Or.inl rfl
  | inr _ => exact Or.inr rfl

private lemma inner_toLp3 (a b c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 ![a, b, c], z⟫_ℝ = a * z 0 + b * z 1 + c * z 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, RCLike.inner_apply, conj_trivial]
  ring

private lemma isParsevalFrame_rationalQuatFrame :
    InnerProductSpace.IsParsevalFrame ℝ rationalQuatFrame := by
  rw [← FiniteFrame.isParseval_iff_isParsevalFrame, FiniteFrame.isParseval_iff]
  intro z
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [rationalQuatFrame, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
  have hsplit : (∑ k : Fin (100 + 100),
      ⟪match (finSumFinEquiv (m := 100) (n := 100)).symm k with
        | Sum.inl _ => (1 / 10 : ℝ) • quatCol2
        | Sum.inr _ => (1 / 10 : ℝ) • quatCol3, z⟫_ℝ ^ 2) =
      ⟪quatCol2, z⟫_ℝ ^ 2 + ⟪quatCol3, z⟫_ℝ ^ 2 := by
    rw [← (finSumFinEquiv (m := 100) (n := 100)).sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [hsplit]
  simp only [quatCol0, quatCol1, quatCol2, quatCol3, inner_toLp3]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Concrete rational `202`-element Parseval frame in `EuclideanSpace ℝ (Fin 3)` and explicit
target vector `u = ![-1, -3, 10]` at `lam = 1` jointly satisfying all hypotheses (a)–(d) with
`⟪u, x 1⟫_ℝ = lam` and confirming `‖y 2‖ < ‖u‖`. -/
theorem exists_parsevalFrame_prop54_literal_norm_two_lt :
    ∃ (N : ℕ) (x : Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
      (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
      (hx : InnerProductSpace.IsParsevalFrame ℝ x),
      0 < lam ∧ lam < ⟪u, x 0⟫_ℝ ∧ ⟪u, x 1⟫_ℝ = lam ∧
        (∀ j : Fin N,
          |⟪u, x j.succ.succ⟫_ℝ| + |⟪u, x 0⟫_ℝ - lam| * |⟪x 0, x j.succ.succ⟫_ℝ| ≤ lam) ∧
        ⟪u, x 0⟫_ℝ * ‖x 0‖ ^ 2 < -⟪x 0, x 1⟫_ℝ * lam ∧
        ‖saturatedFrameAlgSeq (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily lam
          (fun _ ↦ 1) (fun _ ↦ 1) u 2‖ < ‖u‖ := by
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -3, 10]
  have hx := isParsevalFrame_rationalQuatFrame
  have hx0_eq : rationalQuatFrame 0 = quatCol0 := rfl
  have hx1_eq : rationalQuatFrame 1 = quatCol1 := rfl
  have hu0 : ⟪u, rationalQuatFrame 0⟫_ℝ = 12 / 11 := by
    rw [hx0_eq, real_inner_comm, quatCol0, inner_toLp3]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hu1 : ⟪u, rationalQuatFrame 1⟫_ℝ = 1 := by
    rw [hx1_eq, real_inner_comm, quatCol1, inner_toLp3]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hx0_sq : ‖rationalQuatFrame 0‖ ^ 2 = 40 / 121 := by
    rw [hx0_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [quatCol0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    norm_num
  have hx01 : ⟪rationalQuatFrame 0, rationalQuatFrame 1⟫_ℝ = -54 / 121 := by
    rw [hx0_eq, hx1_eq, quatCol0, inner_toLp3]
    simp only [quatCol1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have ha : (1 : ℝ) < ⟪u, rationalQuatFrame 0⟫_ℝ := by rw [hu0]; norm_num
  have hd : ⟪u, rationalQuatFrame 0⟫_ℝ * ‖rationalQuatFrame 0‖ ^ 2 <
      -⟪rationalQuatFrame 0, rationalQuatFrame 1⟫_ℝ * 1 := by
    rw [hu0, hx0_sq, hx01]; norm_num
  have hc : ∀ j : Fin 200,
      |⟪u, rationalQuatFrame j.succ.succ⟫_ℝ| +
        |⟪u, rationalQuatFrame 0⟫_ℝ - 1| *
          |⟪rationalQuatFrame 0, rationalQuatFrame j.succ.succ⟫_ℝ| ≤ 1 := by
    intro j
    rw [hu0, hx0_eq]
    rcases rationalQuatFrame_succ_succ j with hj | hj <;> rw [hj]
    · rw [inner_smul_right, inner_smul_right, real_inner_comm quatCol2 u, quatCol2,
        inner_toLp3, quatCol0, inner_toLp3]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
    · rw [inner_smul_right, inner_smul_right, real_inner_comm quatCol3 u, quatCol3,
        inner_toLp3, quatCol0, inner_toLp3]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
  refine ⟨200, rationalQuatFrame, u, 1, hx, zero_lt_one, ha, hu1, hc, hd, ?_⟩
  exact (norm_saturatedFrameAlgSeq_two_lt_of_eq_lam hx
    (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily zero_lt_one ha hu1 hc hd).2.2

/-- Concrete rational `202`-element Parseval frame in `EuclideanSpace ℝ (Fin 3)` and perturbed
target vector `u = ![-1, -3, 1001 / 100]` at `lam = 1` exhibiting genuine second-step norm
overshoot `‖u‖ < ‖y 2‖`. -/
theorem exists_parsevalFrame_overshoot_norm_two_gt :
    ∃ (N : ℕ) (x : Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
      (u : EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
      (hx : InnerProductSpace.IsParsevalFrame ℝ x),
      0 < lam ∧
        ‖u‖ < ‖saturatedFrameAlgSeq (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily
          lam (fun _ ↦ 1) (fun _ ↦ 1) u 2‖ := by
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -3, 1001 / 100]
  have hx := isParsevalFrame_rationalQuatFrame
  have hx0_eq : rationalQuatFrame 0 = quatCol0 := rfl
  have hx1_eq : rationalQuatFrame 1 = quatCol1 := rfl
  have hu0 : ⟪u, rationalQuatFrame 0⟫_ℝ = 12 / 11 := by
    rw [hx0_eq, real_inner_comm, quatCol0, inner_toLp3]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hu1 : ⟪u, rationalQuatFrame 1⟫_ℝ = 551 / 550 := by
    rw [hx1_eq, real_inner_comm, quatCol1, inner_toLp3]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hx0_sq : ‖rationalQuatFrame 0‖ ^ 2 = 40 / 121 := by
    rw [hx0_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [quatCol0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    norm_num
  have hx1_sq : ‖rationalQuatFrame 1‖ ^ 2 = 85 / 121 := by
    rw [hx1_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [quatCol1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    norm_num
  have hx01 : ⟪rationalQuatFrame 0, rationalQuatFrame 1⟫_ℝ = -54 / 121 := by
    rw [hx0_eq, hx1_eq, quatCol0, inner_toLp3]
    simp only [quatCol1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hc : ∀ j : Fin 200, |⟪u, rationalQuatFrame j.succ.succ⟫_ℝ| ≤ 1 := by
    intro j
    rcases rationalQuatFrame_succ_succ j with hj | hj <;> rw [hj]
    · rw [inner_smul_right, real_inner_comm quatCol2 u, quatCol2, inner_toLp3]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
    · rw [inner_smul_right, real_inner_comm quatCol3 u, quatCol3, inner_toLp3]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
  refine ⟨200, rationalQuatFrame, u, 1, hx, zero_lt_one, ?_⟩
  refine norm_lt_saturatedFrameAlgSeq_two_of_gt_lam_small hx
    (InnerProductSpace.isParsevalFrame_iff.mp hx).isBesselFamily zero_lt_one
    (by rw [hu0]; norm_num) (by rw [hu1]; norm_num) hc
    (by rw [hu0, hx0_sq, hx01]; norm_num) ?_
  rw [hu0, hu1, hx0_sq, hx1_sq, hx01]
  norm_num

end ConcreteRationalWitnesses

/-! ### Decibel error reduction figure of merit -/

section ErrorReductionDB

/-- Decibel error reduction `10 * log_10 ((‖yLinear - u‖ / ‖yNonlinear - u‖) ^ 2)` comparing a
linear approximation `yLinear` and a nonlinear approximation `yNonlinear` of target `u`. -/
noncomputable def errorReductionDB {H : Type*} [SeminormedAddCommGroup H]
    (u yLinear yNonlinear : H) : ℝ :=
  10 * Real.logb 10 ((‖yLinear - u‖ / ‖yNonlinear - u‖) ^ 2)

/-- Definitional unfolding of `errorReductionDB`. -/
theorem errorReductionDB_def {H : Type*} [SeminormedAddCommGroup H]
    (u yLinear yNonlinear : H) :
    errorReductionDB u yLinear yNonlinear =
      10 * Real.logb 10 ((‖yLinear - u‖ / ‖yNonlinear - u‖) ^ 2) := by rfl

/-- Amplitude-ratio representation `20 * log_10 (‖yLinear - u‖ / ‖yNonlinear - u‖)` when both
residuals are nonzero. -/
theorem errorReductionDB_eq_twenty_mul_logb {H : Type*} [SeminormedAddCommGroup H]
    {u yLinear yNonlinear : H} (hlin : 0 < ‖yLinear - u‖) (hnonlin : 0 < ‖yNonlinear - u‖) :
    errorReductionDB u yLinear yNonlinear =
      20 * Real.logb 10 (‖yLinear - u‖ / ‖yNonlinear - u‖) := by
  have hne : ‖yLinear - u‖ / ‖yNonlinear - u‖ ≠ 0 := (div_pos hlin hnonlin).ne'
  rw [errorReductionDB_def, sq, Real.logb_mul hne hne]
  ring

/-- Zero error reduction when comparing any approximation `y ≠ u` against itself. -/
theorem errorReductionDB_self_of_ne {H : Type*} [NormedAddCommGroup H] {u y : H} (hy : y ≠ u) :
    errorReductionDB u y y = 0 := by
  have hpos : ‖y - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  rw [errorReductionDB_def, div_self hpos, one_pow, Real.logb_one, mul_zero]

/-- Strict positivity characterization when both residuals are nonzero: `0 < errorReductionDB`
holds if and only if `‖yNonlinear - u‖ < ‖yLinear - u‖`. -/
theorem errorReductionDB_pos_iff {H : Type*} [SeminormedAddCommGroup H]
    {u yLinear yNonlinear : H} (hlin : 0 < ‖yLinear - u‖) (hnonlin : 0 < ‖yNonlinear - u‖) :
    0 < errorReductionDB u yLinear yNonlinear ↔ ‖yNonlinear - u‖ < ‖yLinear - u‖ := by
  have hdiv_pos : 0 < ‖yLinear - u‖ / ‖yNonlinear - u‖ := div_pos hlin hnonlin
  have h20 : (0 : ℝ) < 20 := by norm_num
  rw [errorReductionDB_eq_twenty_mul_logb hlin hnonlin, mul_pos_iff_of_pos_left h20,
    Real.logb_pos_iff (by norm_num) hdiv_pos, one_lt_div hnonlin]

/-- Antisymmetry of `errorReductionDB` when both residuals are nonzero. -/
theorem errorReductionDB_antisymm {H : Type*} [SeminormedAddCommGroup H]
    {u yLinear yNonlinear : H} (hlin : 0 < ‖yLinear - u‖) (hnonlin : 0 < ‖yNonlinear - u‖) :
    errorReductionDB u yNonlinear yLinear = -errorReductionDB u yLinear yNonlinear := by
  rw [errorReductionDB_eq_twenty_mul_logb hnonlin hlin,
    errorReductionDB_eq_twenty_mul_logb hlin hnonlin,
    Real.logb_div hnonlin.ne' hlin.ne', Real.logb_div hlin.ne' hnonlin.ne']
  ring

/-- Numerical lower bound `3 < 10 * Real.logb 10 2` (`2 ^ 10 = 1024 > 1000 = 10 ^ 3`). -/
theorem three_lt_ten_mul_logb_ten_two : 3 < 10 * Real.logb 10 2 := by
  have hpow : (10 : ℝ) * Real.logb 10 2 = Real.logb 10 (2 ^ 10 : ℝ) := by
    rw [Real.logb_pow]; norm_num
  have h3 : (3 : ℝ) = Real.logb 10 (10 ^ 3 : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [hpow, h3]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Halving the squared error (`‖yLinear - u‖ ^ 2 = 2 * ‖yNonlinear - u‖ ^ 2`) yields
`10 * Real.logb 10 2 > 3` dB error reduction. -/
theorem errorReductionDB_of_sq_eq_two_mul {H : Type*} [SeminormedAddCommGroup H]
    {u yLinear yNonlinear : H} (hnonlin : 0 < ‖yNonlinear - u‖)
    (hsq : ‖yLinear - u‖ ^ 2 = 2 * ‖yNonlinear - u‖ ^ 2) :
    errorReductionDB u yLinear yNonlinear = 10 * Real.logb 10 2 ∧
      3 < errorReductionDB u yLinear yNonlinear := by
  have hval : errorReductionDB u yLinear yNonlinear = 10 * Real.logb 10 2 := by
    rw [errorReductionDB_def, div_pow, hsq, mul_div_cancel_right₀ 2 (sq_pos_of_pos hnonlin).ne']
  exact ⟨hval, hval ▸ three_lt_ten_mul_logb_ten_two⟩

/-- Reducing the squared error by a factor of `8` (`‖yLinear - u‖ ^ 2 = 8 * ‖yNonlinear - u‖ ^ 2`)
yields `30 * Real.logb 10 2 > 9` dB error reduction. -/
theorem errorReductionDB_of_sq_eq_eight_mul {H : Type*} [SeminormedAddCommGroup H]
    {u yLinear yNonlinear : H} (hnonlin : 0 < ‖yNonlinear - u‖)
    (hsq : ‖yLinear - u‖ ^ 2 = 8 * ‖yNonlinear - u‖ ^ 2) :
    errorReductionDB u yLinear yNonlinear = 30 * Real.logb 10 2 ∧
      9 < errorReductionDB u yLinear yNonlinear := by
  have hval : errorReductionDB u yLinear yNonlinear = 30 * Real.logb 10 2 := by
    rw [errorReductionDB_def, div_pow, hsq, mul_div_cancel_right₀ 8 (sq_pos_of_pos hnonlin).ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow]
    norm_num
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  linarith [three_lt_ten_mul_logb_ten_two]

/-- Numerical lower bound `18 < 60 * Real.logb 10 2`. -/
theorem eighteen_lt_sixty_mul_logb_ten_two : 18 < 60 * Real.logb 10 2 := by
  linarith [three_lt_ten_mul_logb_ten_two]

/-- Reducing the norm error by a factor of `8` (`‖yLinear - u‖ = 8 * ‖yNonlinear - u‖`) yields
`60 * Real.logb 10 2 > 18` dB error reduction. -/
theorem errorReductionDB_of_eq_eight_mul {H : Type*} [SeminormedAddCommGroup H]
    {u yLinear yNonlinear : H} (hnonlin : 0 < ‖yNonlinear - u‖)
    (heq : ‖yLinear - u‖ = 8 * ‖yNonlinear - u‖) :
    errorReductionDB u yLinear yNonlinear = 60 * Real.logb 10 2 ∧
      18 < errorReductionDB u yLinear yNonlinear := by
  have hlin : 0 < ‖yLinear - u‖ := by rw [heq]; positivity
  have hval : errorReductionDB u yLinear yNonlinear = 60 * Real.logb 10 2 := by
    rw [errorReductionDB_eq_twenty_mul_logb hlin hnonlin, heq,
      mul_div_cancel_right₀ 8 hnonlin.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow]
    norm_num
    ring
  exact ⟨hval, hval ▸ eighteen_lt_sixty_mul_logb_ten_two⟩

/-- Concrete non-degenerate benchmark witness comparing the nonlinear `λ`-saturated frame
algorithm (`α = β = 2 / (A + B)`) against the unsaturated linear frame algorithm
(`α = 2 / (A + B)`, `β = 0`), achieving strictly positive decibel error reduction
`errorReductionDB = 20 * Real.logb 10 2 > 6 > 0` at `k = 1`. -/
theorem exists_pos_errorReductionDB_saturatedFrameAlgSeq :
    ∃ (x : Fin 2 → ℝ) (A B lam u : ℝ) (hx : InnerProductSpace.IsHilbertFrame ℝ x A B),
      A = InnerProductSpace.optimalLowerBound ℝ x ∧
      B = InnerProductSpace.optimalUpperBound ℝ x ∧
      0 < lam ∧
      (let α₀ := 2 / (A + B)
      let yLin := saturatedFrameAlgSeq hx.isBesselFamily lam (fun _ ↦ α₀) (fun _ ↦ 0) u
      let ySat := saturatedFrameAlgSeq hx.isBesselFamily lam (fun _ ↦ α₀) (fun _ ↦ α₀) u
      0 < ‖ySat 1 - u‖ ∧
        errorReductionDB u (yLin 1) (ySat 1) = 20 * Real.logb 10 2 ∧
        0 < errorReductionDB u (yLin 1) (ySat 1)) := by
  classical
  let x : Fin 2 → ℝ := ![2, 1]
  have hx : InnerProductSpace.IsHilbertFrame ℝ x 5 5 := by
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun z ↦ ?_⟩
    have hsum : (∑' j : Fin 2, ‖⟪x j, z⟫_ℝ‖ ^ 2) = 5 * ‖z‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      ring
    exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩
  have hA_opt : (5 : ℝ) = InnerProductSpace.optimalLowerBound ℝ x := by
    have hle := hx.le_optimalLowerBound
    have hge : InnerProductSpace.optimalLowerBound ℝ x ≤ 5 := by
      rw [InnerProductSpace.optimalLowerBound_def]
      refine csInf_le (InnerProductSpace.bddBelow_image_sphere_tsum ℝ x) ⟨1, by simp, ?_⟩
      dsimp only
      rw [tsum_fintype, Fin.sum_univ_two]
      simp [x, RCLike.inner_apply]
      norm_num
    linarith
  have hB_opt : (5 : ℝ) = InnerProductSpace.optimalUpperBound ℝ x := by
    have hge := hx.isBesselFamily.optimalUpperBound_le
    have hle : 5 ≤ InnerProductSpace.optimalUpperBound ℝ x :=
      hA_opt.le.trans hx.isBesselFamily.optimalLowerBound_le_optimalUpperBound
    linarith
  refine ⟨x, 5, 5, 1, 1, hx, hA_opt, hB_opt, zero_lt_one, ?_⟩
  dsimp only
  set hv := hx.isBesselFamily
  set α₀ : ℝ := 2 / (5 + 5)
  have hunsat : unsatSet x 1 1 = {(1 : Fin 2)} := by
    ext j; fin_cases j <;> simp [x, RCLike.inner_apply]
  have hpos_act : activePosSatSet x 1 1 0 = {(0 : Fin 2)} := by
    ext j; fin_cases j <;> simp [x, RCLike.inner_apply]
  have hneg_act : activeNegSatSet x 1 1 0 = ∅ := by
    ext j; fin_cases j <;> simp [x, RCLike.inner_apply]; norm_num
  have hfs_un : (Set.toFinite (unsatSet x 1 1)).toFinset = {1} := by ext j; simp [hunsat]
  have hfs_pos : (Set.toFinite (activePosSatSet x 1 1 0)).toFinset = {0} := by
    ext j; simp [hpos_act]
  have hfs_neg : (Set.toFinite (activeNegSatSet x 1 1 0)).toFinset = ∅ := by
    ext j; simp [hneg_act]
  have hyLin : saturatedFrameAlgSeq hv 1 (fun _ ↦ α₀) (fun _ ↦ 0) 1 1 = 1 / 5 := by
    have hstep := saturatedFrameAlgSeq_succ_finite hv 1 (fun _ ↦ α₀) (fun _ ↦ 0) 1 0
    dsimp only at hstep
    rw [saturatedFrameAlgSeq_zero, hfs_un, hfs_pos, hfs_neg, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty] at hstep
    simp only [x, α₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial, smul_eq_mul] at hstep
    linarith
  have hySat : saturatedFrameAlgSeq hv 1 (fun _ ↦ α₀) (fun _ ↦ α₀) 1 1 = 3 / 5 := by
    have hstep := saturatedFrameAlgSeq_succ_finite hv 1 (fun _ ↦ α₀) (fun _ ↦ α₀) 1 0
    dsimp only at hstep
    rw [saturatedFrameAlgSeq_zero, hfs_un, hfs_pos, hfs_neg, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_empty] at hstep
    simp only [x, α₀, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial, smul_eq_mul] at hstep
    linarith
  rw [hyLin, hySat]
  have hlin_pos : (0 : ℝ) < ‖(1 / 5 : ℝ) - 1‖ := by rw [Real.norm_eq_abs]; norm_num
  have hpos : (0 : ℝ) < ‖(3 / 5 : ℝ) - 1‖ := by rw [Real.norm_eq_abs]; norm_num
  have hdb : errorReductionDB (1 : ℝ) (1 / 5) (3 / 5) = 20 * Real.logb 10 2 := by
    rw [errorReductionDB_eq_twenty_mul_logb hlin_pos hpos, Real.norm_eq_abs, Real.norm_eq_abs]
    congr 2
    norm_num
  refine ⟨hpos, hdb, ?_⟩
  rw [hdb]
  linarith [three_lt_ten_mul_logb_ten_two]

end ErrorReductionDB

/-! ### Non-degenerate `EuclideanSpace ℝ (Fin 2)` counterexamples and convergence witness -/

section EuclideanFinTwoWitnesses

private lemma inner_toLp2 (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![a, b], z⟫_ℝ = a * z 0 + b * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
private lemma inner_toLp2_right (z : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪z, WithLp.toLp 2 ![a, b]⟫_ℝ = a * z 0 + b * z 1 := by rw [real_inner_comm, inner_toLp2]
private lemma norm_sq_eq_fin2 (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma optimalBounds_of_tsum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] [Finite ι] {v : ι → H} {c : ℝ} (hc : 0 < c)
    (h : ∀ z : H, (∑' j : ι, ‖⟪v j, z⟫_ℝ‖ ^ 2) = c * ‖z‖ ^ 2) :
    InnerProductSpace.IsHilbertFrame ℝ v c c ∧ InnerProductSpace.optimalLowerBound ℝ v = c ∧
      InnerProductSpace.optimalUpperBound ℝ v = c := by
  have hf : InnerProductSpace.IsHilbertFrame ℝ v c c := InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨hc, le_rfl, fun z ↦ ⟨Summable.of_finite, (h z).ge, (h z).le⟩⟩
  have hle := hf.isBesselFamily.optimalLowerBound_le_optimalUpperBound
  exact ⟨hf, by linarith [hf.le_optimalLowerBound, hf.isBesselFamily.optimalUpperBound_le],
    by linarith [hf.le_optimalLowerBound, hf.isBesselFamily.optimalUpperBound_le]⟩

/-- Two-dimensional counterexample refuting `0 < α < B / 2`: on `EuclideanSpace ℝ (Fin 2)` with
the `6`-tight frame `0 ↦ √6 • e₀`, `1 ↦ √6 • e₁` (`A = B = 6`), `α = 1 / 2` satisfies
`0 < α < B / 2 = 3`, yet `linearFrameAlgSeq` diverges for `u = e₀ ≠ 0`. -/
theorem exists_euclidean_fin2_not_tendsto_linearFrameAlgSeq_lt_half_upperBound :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (A B α : ℝ) (u : EuclideanSpace ℝ (Fin 2))
      (hx : InnerProductSpace.IsHilbertFrame ℝ x A B),
      A = 6 ∧ B = 6 ∧ α = 1 / 2 ∧ 0 < α ∧ α < B / 2 ∧ u ≠ 0 ∧
        ¬ Tendsto (linearFrameAlgSeq hx.isBesselFamily α u) atTop (nhds u) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![√6, 0], WithLp.toLp 2 ![0, √6]]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have hx : InnerProductSpace.IsHilbertFrame ℝ x 6 6 := (optimalBounds_of_tsum (by norm_num)
    fun z ↦ by rw [tsum_fintype, Fin.sum_univ_two]; simp only [x, Matrix.cons_val_zero,
      Matrix.cons_val_one, inner_toLp2, Real.norm_eq_abs, sq_abs, norm_sq_eq_fin2]
               linear_combination (z 0 ^ 2 + z 1 ^ 2) * h6).1
  have hu0 : u ≠ 0 := fun h ↦ by simpa [u] using congr_arg (· 0) h
  refine ⟨x, 6, 6, 1 / 2, u, hx, rfl, rfl, rfl, by norm_num, by norm_num, hu0, ?_⟩
  set hv := hx.isBesselFamily
  have hres0 : ∀ k : ℕ, (u - linearFrameAlgSeq hv (1 / 2) u k) 0 = (-2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [linearFrameAlgSeq_succ_fintype, Fin.sum_univ_two, sub_add_eq_sub_sub, PiLp.sub_apply]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, inner_toLp2_right, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, ih, pow_succ']
      linear_combination -((1 / 2 : ℝ) * (-2 : ℝ) ^ k) * h6
  intro htend
  refine absurd (ge_of_tendsto (f := fun k ↦ ‖u - linearFrameAlgSeq hv (1 / 2) u k‖)
    (by simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp htend)
    (Eventually.of_forall fun k ↦ ?_)) (by norm_num : ¬ (1 : ℝ) ≤ 0)
  set rk := u - linearFrameAlgSeq hv (1 / 2) u k
  have hpow : (1 : ℝ) ≤ rk 0 ^ 2 := by
    rw [hres0 k, ← sq_abs, abs_pow, show |(-2 : ℝ)| = 2 by norm_num, ← pow_mul]
    exact one_le_pow₀ (by norm_num)
  nlinarith [norm_sq_eq_fin2 rk, sq_nonneg (rk 1), norm_nonneg rk]

/-- Two-dimensional counterexample showing that for a valid non-optimal lower frame bound
`A < optimalLowerBound ℝ x`, step size `2 / (A + B)` in `saturatedFrameAlgSeq` can underperform
`linearFrameAlgRate A' B' (2 / (A + B))` despite `A' < optimalLowerBound` on `activeUsedSet`. -/
theorem exists_euclidean_fin2_nonoptimal_bounds_saturatedFrameAlg_worse :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 2)) (A B lam : ℝ) (u : EuclideanSpace ℝ (Fin 2))
      (hx : InnerProductSpace.IsHilbertFrame ℝ x A B),
      0 < lam ∧ A < InnerProductSpace.optimalLowerBound ℝ x ∧
      (let y := saturatedFrameAlgSeq hx.isBesselFamily lam
        (fun _ ↦ 2 / (A + B)) (fun _ ↦ 2 / (A + B)) u
      let A' := InnerProductSpace.optimalLowerBound ℝ (fun j : unsatSet x lam u ↦ x j)
      let B' := InnerProductSpace.optimalUpperBound ℝ (fun j : unsatSet x lam u ↦ x j)
      unsatSet x lam u = {2, 3} ∧ activeUsedSet x lam u (y 0) = Set.univ ∧
        A' < InnerProductSpace.optimalLowerBound ℝ (fun j : activeUsedSet x lam u (y 0) ↦ x j) ∧
        linearFrameAlgRate A' B' (2 / (A + B)) * ‖u - y 0‖ < ‖u - y 1‖ ∧
        ¬ ∃ ε > 0, ‖u - y 1‖ ≤ (1 - ε) * linearFrameAlgRate A' B' (2 / (A + B)) * ‖u - y 0‖) := by
  classical
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![10, 0], WithLp.toLp 2 ![0, 10],
    WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hsum_x (z : EuclideanSpace ℝ (Fin 2)) :
      (∑ j : Fin 4, ‖⟪x j, z⟫_ℝ‖ ^ 2) = 101 * ‖z‖ ^ 2 := by
    rw [Fin.sum_univ_four]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, inner_toLp2,
      Real.norm_eq_abs, sq_abs, norm_sq_eq_fin2]; ring
  have hx : InnerProductSpace.IsHilbertFrame ℝ x (1 / 10) 101 :=
    InnerProductSpace.isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun z ↦
      ⟨Summable.of_finite, by rw [tsum_fintype, hsum_x]; nlinarith [sq_nonneg ‖z‖],
        by rw [tsum_fintype, hsum_x]⟩⟩
  refine ⟨x, 1 / 10, 101, 999 / 100, u, hx, by norm_num, by
    rw [(optimalBounds_of_tsum (v := x) (by norm_num : (0 : ℝ) < 101) fun z ↦ by
      rw [tsum_fintype, hsum_x]).2.1]; norm_num, ?_⟩
  dsimp only
  set hv := hx.isBesselFamily; set lam : ℝ := 999 / 100; set α₀ : ℝ := 2 / (1 / 10 + 101)
  set y := saturatedFrameAlgSeq hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) u
  have hy0 : y 0 = 0 := saturatedFrameAlgSeq_zero hv lam _ _ u
  have hunsat : unsatSet x lam u = {2, 3} := by
    ext j; fin_cases j <;> simp [x, u, lam, inner_toLp2_right] <;> norm_num
  have hused : activeUsedSet x lam u (y 0) = Set.univ :=
    hy0 ▸ activeUsedSet_zero_right x (by norm_num : (0 : ℝ) < 999 / 100) u
  have hopt_un := optimalBounds_of_tsum (v := fun j : unsatSet x lam u ↦ x j) zero_lt_one
    fun z ↦ by
      rw [tsum_subtype _ (fun j ↦ ‖⟪x j, z⟫_ℝ‖ ^ 2), hunsat, tsum_fintype, Fin.sum_univ_four]
      simp [x, inner_toLp2, Real.norm_eq_abs, sq_abs, norm_sq_eq_fin2]
  have hopt_used := optimalBounds_of_tsum (v := fun j : activeUsedSet x lam u (y 0) ↦ x j)
    (by norm_num : (0 : ℝ) < 101) fun z ↦ by
      rw [tsum_subtype _ (fun j ↦ ‖⟪x j, z⟫_ℝ‖ ^ 2), hused, Set.indicator_univ, tsum_fintype,
        hsum_x]
  have hy1 : y 1 = (2018 / 1011 : ℝ) • u := by
    have hstep := saturatedFrameAlgSeq_succ_fintype hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) u 0
    dsimp only at hstep; rw [show saturatedFrameAlgSeq hv lam (fun _ ↦ α₀) (fun _ ↦ α₀) u = y
      from rfl, hy0] at hstep
    rw [hstep]; ext i; rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      (simp [Set.indicator_apply, x, u, α₀, lam, inner_toLp2_right]; norm_num)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ by simpa [u] using congr_arg (· 0) h
  have hnorm1 : ‖u - y 1‖ = (1007 / 1011 : ℝ) * ‖u‖ := by
    rw [hy1, show u - (2018 / 1011 : ℝ) • u = (-1007 / 1011 : ℝ) • u by module, norm_smul,
      Real.norm_eq_abs]; norm_num
  rw [hopt_un.2.1, hopt_un.2.2, hopt_used.2.1, show linearFrameAlgRate 1 1 α₀ = 991 / 1011 by
    rw [linearFrameAlgRate_eq_max]; norm_num [α₀], show ‖u - y 0‖ = ‖u‖ by rw [hy0, sub_zero],
    hnorm1]
  refine ⟨hunsat, hused, by norm_num, by linarith, fun ⟨ε, hε, hle⟩ ↦ by nlinarith⟩

private noncomputable def parsevalSatFrame : Fin ((9 + 25) + 1) → EuclideanSpace ℝ (Fin 2) :=
  Fin.cases (WithLp.toLp 2 ![4 / 5, 0]) fun k ↦ Sum.elim (fun _ ↦ WithLp.toLp 2 ![1 / 5, 0])
    (fun _ ↦ WithLp.toLp 2 ![0, 1 / 5]) ((finSumFinEquiv (m := 9) (n := 25)).symm k)

private lemma sum_parsevalSatFrame (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∑ j : Fin ((9 + 25) + 1), f (parsevalSatFrame j)) =
      f (WithLp.toLp 2 ![4 / 5, 0]) + 9 * f (WithLp.toLp 2 ![1 / 5, 0]) +
        25 * f (WithLp.toLp 2 ![0, 1 / 5]) := by
  rw [Fin.sum_univ_succ]; simp only [parsevalSatFrame, Fin.cases_zero, Fin.cases_succ,
    ← (finSumFinEquiv (m := 9) (n := 25)).sum_comp, Fintype.sum_sum_type, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Concrete `35`-vector rational Parseval frame in `EuclideanSpace ℝ (Fin 2)` with a saturated
coordinate at `lam = 7 / 10` and `u = e₀` performing `(5 / 3)`-stable `(7 / 10)`-saturation
recovery on `(2 * ‖u‖) • closedBall 0 1`, yielding `(4 / 5) ^ k * ‖u‖` decay and `y_k → u`. -/
theorem exists_euclidean_fin2_parseval_saturated_stable_convergence :
    ∃ (p : Fin 35 → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))
      (hp : InnerProductSpace.IsParsevalFrame ℝ p),
      u ≠ 0 ∧ (0 : Fin 35) ∈ posSatSet p (7 / 10) u ∧
      DoesStableSaturationRecovery p (5 / 3) (7 / 10)
        ((2 * ‖u‖) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (let y := saturatedFrameAlgSeq (InnerProductSpace.isParsevalFrame_iff.mp hp).isBesselFamily
        (7 / 10) (fun _ ↦ 1) (fun _ ↦ 1) u
      (∀ k : ℕ, ‖u - y k‖ ≤ (4 / 5 : ℝ) ^ k * ‖u‖) ∧ Tendsto y atTop (nhds u)) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp : InnerProductSpace.IsParsevalFrame ℝ parsevalSatFrame := by
    rw [← FiniteFrame.isParseval_iff_isParsevalFrame, FiniteFrame.isParseval_iff]
    intro z; simp only [Real.norm_eq_abs, sq_abs, sum_parsevalSatFrame (fun v ↦ ⟪v, z⟫_ℝ ^ 2),
      inner_toLp2, norm_sq_eq_fin2]; ring
  have hu : ‖u‖ = 1 := by nlinarith [show ‖u‖ ^ 2 = 1 by simp [u, norm_sq_eq_fin2], norm_nonneg u]
  have hstab : DoesStableSaturationRecovery parsevalSatFrame (5 / 3) (7 / 10)
      ((2 * ‖u‖) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [hu, mul_one, smul_closedBall_zero_one (by norm_num),
      doesStableSaturationRecovery_iff_sum_sq (by norm_num)]
    refine ⟨by norm_num, fun z hz w hw ↦ ?_⟩
    have hball {v} (hv_b : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
        |⟪v, WithLp.toLp 2 ![1 / 5, 0]⟫_ℝ| ≤ 7 / 10 ∧
        |⟪v, WithLp.toLp 2 ![0, 1 / 5]⟫_ℝ| ≤ 7 / 10 := by
      have hv2 : v 0 ^ 2 + v 1 ^ 2 ≤ 4 := by
        nlinarith [mem_closedBall_zero_iff.mp hv_b, norm_sq_eq_fin2 v, norm_nonneg v]
      rw [inner_toLp2_right, inner_toLp2_right, abs_le, abs_le]
      exact ⟨⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩,
        ⟨by nlinarith [sq_nonneg (v 0)], by nlinarith [sq_nonneg (v 0)]⟩⟩
    rw [sum_parsevalSatFrame
      (fun v ↦ |saturate (7 / 10) ⟪z, v⟫_ℝ - saturate (7 / 10) ⟪w, v⟫_ℝ| ^ 2),
      saturate_of_abs_le (hball hz).1, saturate_of_abs_le (hball hw).1,
      saturate_of_abs_le (hball hz).2, saturate_of_abs_le (hball hw).2, norm_sq_eq_fin2]
    simp only [sq_abs, inner_toLp2_right, PiLp.sub_apply]
    nlinarith [sq_nonneg (saturate (7 / 10) (4 / 5 * z 0 + 0 * z 1) -
      saturate (7 / 10) (4 / 5 * w 0 + 0 * w 1)), sq_nonneg (z 1 - w 1)]
  set hv := (InnerProductSpace.isParsevalFrame_iff.mp hp).isBesselFamily
  refine ⟨parsevalSatFrame, u, hp, fun h0 ↦ by simp [h0] at hu, by
    rw [mem_posSatSet_iff]; simp only [parsevalSatFrame, Fin.cases_zero, u, inner_toLp2_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num,
    hstab, fun k ↦ (norm_sub_saturatedFrameAlgSeq_le hp hv (by norm_num) u hstab k).trans_eq ?_,
    tendsto_saturatedFrameAlgSeq hp hv (by norm_num) u hstab⟩
  rw [show (1 - (5 / 3 : ℝ)⁻¹ ^ 2) = (4 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num), show (2 : ℝ) * ((k : ℝ) / 2) = k by ring, Real.rpow_natCast]

end EuclideanFinTwoWitnesses

end Papers.arxiv_2402_03237

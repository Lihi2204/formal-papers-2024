module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Yu, Yair Censor, Guojie Luo,
   "Floorplanning with I/O assignment via feasibility-seeking and superiorization methods",
   arXiv:2406.03165 (v1), https://arxiv.org/abs/2406.03165, DOI:
   https://doi.org/10.1109/TCAD.2024.3408106.. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.ParacontractingSequence
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2406_03165.Formulation

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Perturbed Resettable Method of Alternating Projection (Per-RMAP)

Formalizes Section V of `arXiv:2406.03165v1` under standard Lean axioms: RMAP with softmax weights
and count-based preference resets, zero-temperature MAP recovery, superiorization perturbations for
HPWL reduction, step-size summability analysis, the Per-RMAP iteration, Relative Overlapping Area
(ROA) feasibility characterization, and post-processing decay reset.

## Main declarations

`closestPointPref`, `resettingPrefStep`, `rmapExpTerm`, `rmapWeight`, `rmapPairStep`, `rmapSweep`,
`rmapPairStep_mem_pairBoundarySet`, `resettingPrefStep_count_le`, `closestPieceFinset`,
`tendsto_rmapWeight_zero_temp`, `tendsto_rmapPairStep_zero_temp`, `pertStepSize`, `pertCandidate`,
`norm_pertCandidate_sub`, `pertInnerLoop`, `IsValidDecayReset`, `superiorizationIter`,
`hpwl_pertInnerLoop_le`, `hpwl_superiorizationIter_le`, `not_summable_pertStepSize_of_pos_lamMin`,
`not_summable_pertStepSize_paper_default`, `summable_pertStepSize_zero_lamMin`,
`tsum_pertStepSize_zero_lamMin_le`, `projStepSize`, `relativeOverlappingArea`,
`relativeOverlappingArea_eq_zero_iff`, `perRmapStep`, and `postProcDecayReset`.

## Source correspondence

Anchored to `tcad.tex` (`arXiv:2406.03165v1`):
`\label{alg:RMAP}`,
and `\label{subsec:algo-post-proc}`.

## Formalization Notes

In `arXiv:2406.03165v1` Sec. V-B-2 (`tcad.tex`, lines 638--642), Property 1 claims summability of
`λ_{pert}^{k,n} = max(λ_{min}, λ_{init} · Λ^{l_k})`, whereas Property 2
sets `λ_{min} = 0.1 > 0`, making every term `≥ λ_{min}` so the series diverges when `Num ≥ 1`
(`not_summable_pertStepSize_of_pos_lamMin`, `not_summable_pertStepSize_paper_default`). Setting
`λ_{min} = 0` with `0 ≤ λ_{init}` and `Λ ∈ (0, 1)` restores summability whenever `k ≤ l_{k,n}`
(`summable_pertStepSize_zero_lamMin`, `tsum_pertStepSize_zero_lamMin_le`).
-/

namespace Papers.arxiv_2406_03165
open Filter FixedPoint Metric Set Topology

public section

/-! ### Section V-B-1: RMAP and the Resetting Strategy -/
section RMAPWeights
/-- Unnormalized softmax exponential weight `exp(η / ε)` on `WithBot ℝ`, sending `⊥` to `0`. -/
noncomputable def rmapExpTerm (ε : ℝ) : WithBot ℝ → ℝ | ⊥ => 0 | (x : ℝ) => Real.exp (x / ε)
theorem rmapExpTerm_def (ε : ℝ) (x : WithBot ℝ) :
    rmapExpTerm ε x = match x with | ⊥ => 0 | (r : ℝ) => Real.exp (r / ε) := by cases x <;> rfl
@[simp] theorem rmapExpTerm_bot (ε : ℝ) : rmapExpTerm ε ⊥ = 0 := by rfl
@[simp] theorem rmapExpTerm_coe (ε x : ℝ) : rmapExpTerm ε (x : WithBot ℝ) = Real.exp (x / ε) := by
  rfl
/-- Every unnormalized RMAP exponential term is nonnegative. -/
theorem rmapExpTerm_nonneg (ε : ℝ) (x : WithBot ℝ) : 0 ≤ rmapExpTerm ε x := by
  cases x with | bot => exact le_rfl | coe r => exact (Real.exp_pos _).le
@[simp] theorem rmapExpTerm_eq_zero_iff {ε : ℝ} {x : WithBot ℝ} :
    rmapExpTerm ε x = 0 ↔ x = ⊥ := by cases x <;> simp [(Real.exp_pos _).ne']
@[simp] theorem rmapExpTerm_pos_iff {ε : ℝ} {x : WithBot ℝ} :
    0 < rmapExpTerm ε x ↔ x ≠ ⊥ := by cases x <;> simp [Real.exp_pos]

/-- Normalized softmax weight `w_t = exp(η_t / ε) / ∑_k exp(η_k / ε)`. -/
noncomputable def rmapWeight (ε : ℝ) (η : RelPos → WithBot ℝ) (t : RelPos) : ℝ :=
  rmapExpTerm ε (η t) / ∑ k : RelPos, rmapExpTerm ε (η k)
theorem rmapWeight_def (ε : ℝ) (η : RelPos → WithBot ℝ) (t : RelPos) :
    rmapWeight ε η t = rmapExpTerm ε (η t) / ∑ k : RelPos, rmapExpTerm ε (η k) := by rfl
@[simp] theorem rmapWeight_of_eq_bot {ε : ℝ} {η : RelPos → WithBot ℝ} {t : RelPos}
    (ht : η t = ⊥) : rmapWeight ε η t = 0 := by rw [rmapWeight_def, ht, rmapExpTerm_bot, zero_div]
/-- Every RMAP softmax weight is nonnegative. -/
theorem rmapWeight_nonneg (ε : ℝ) (η : RelPos → WithBot ℝ) (t : RelPos) : 0 ≤ rmapWeight ε η t :=
  div_nonneg (rmapExpTerm_nonneg ε (η t)) (Finset.sum_nonneg fun k _ ↦ rmapExpTerm_nonneg ε (η k))
private theorem sum_rmapExpTerm_pos {ε : ℝ} {η : RelPos → WithBot ℝ} (hne : ∃ k, η k ≠ ⊥) :
    0 < ∑ k : RelPos, rmapExpTerm ε (η k) :=
  let ⟨k₀, hk₀⟩ := hne; (rmapExpTerm_pos_iff.mpr hk₀).trans_le
    (Finset.single_le_sum (fun k _ ↦ rmapExpTerm_nonneg ε (η k)) (Finset.mem_univ k₀))
/-- Whenever at least one direction has `η_k ≠ ⊥`, the RMAP softmax weights sum to `1`. -/
theorem sum_rmapWeight_eq_one {ε : ℝ} {η : RelPos → WithBot ℝ} (hne : ∃ k, η k ≠ ⊥) :
    ∑ t : RelPos, rmapWeight ε η t = 1 := by
  simp only [rmapWeight_def, ← Finset.sum_div]; exact div_self (sum_rmapExpTerm_pos hne).ne'
end RMAPWeights

section RMAPExplicit
variable (fp : Floorplan)
/-- Closest-point preference `η_k ∈ [-∞, +∞)` (`WithBot ℝ`): `-‖z - P_{C_{i,j,k}}(z)‖` if nonempty,
else `⊥`. -/
noncomputable def closestPointPref (i j : Fin fp.numModules) (z : CoordSpace fp.totalDim)
    (k : RelPos) : WithBot ℝ := by
  classical exact if (pairConstraintPiece fp i j k).Nonempty then
    ↑(-‖z - convexProjection (pairConstraintPiece fp i j k) z‖) else ⊥
theorem closestPointPref_def (i j : Fin fp.numModules) (z : CoordSpace fp.totalDim) (k : RelPos) :
    closestPointPref fp i j z k = by classical exact if (pairConstraintPiece fp i j k).Nonempty then
      ↑(-‖z - convexProjection (pairConstraintPiece fp i j k) z‖) else ⊥ := by rfl

/-- Preference and count update under the RMAP resetting strategy.
-/
noncomputable def resettingPrefStep (i j : Fin fp.numModules) (S : ℕ) (z : CoordSpace fp.totalDim)
    (counts : RelPos → ℕ) : (RelPos → WithBot ℝ) × (RelPos → ℕ) := by
  classical exact (fun k ↦ if S < counts k then ⊥ else closestPointPref fp i j z k,
    fun k ↦ if S < counts k then 0 else
      if (pairConstraintPiece fp i j k).Nonempty then counts k + 1 else 0)
theorem resettingPrefStep_def (i j : Fin fp.numModules) (S : ℕ) (z : CoordSpace fp.totalDim)
    (counts : RelPos → ℕ) : resettingPrefStep fp i j S z counts = by
      classical exact (fun k ↦ if S < counts k then ⊥ else closestPointPref fp i j z k,
        fun k ↦ if S < counts k then 0 else
          if (pairConstraintPiece fp i j k).Nonempty then counts k + 1 else 0) := by rfl
@[simp] theorem resettingPrefStep_fst_apply (i j : Fin fp.numModules) (S : ℕ)
    (z : CoordSpace fp.totalDim) (counts : RelPos → ℕ) (k : RelPos) :
    (resettingPrefStep fp i j S z counts).1 k =
      if S < counts k then ⊥ else closestPointPref fp i j z k := by rfl
@[simp] theorem resettingPrefStep_snd_apply (i j : Fin fp.numModules) (S : ℕ)
    (z : CoordSpace fp.totalDim) (counts : RelPos → ℕ) (k : RelPos) :
    (resettingPrefStep fp i j S z counts).2 k = by
      classical exact if S < counts k then 0 else
        if (pairConstraintPiece fp i j k).Nonempty then counts k + 1 else 0 := by rfl

/-- Count bound and reset trigger for `resettingPrefStep`. -/
theorem resettingPrefStep_count_le (i j : Fin fp.numModules) (S : ℕ) (ε : ℝ)
    (z : CoordSpace fp.totalDim) (counts : RelPos → ℕ) :
    (∀ k, (resettingPrefStep fp i j S z counts).2 k ≤ S + 1) ∧
      ∀ k, counts k = S + 1 → (resettingPrefStep fp i j S z counts).1 k = ⊥ ∧
        rmapWeight ε (resettingPrefStep fp i j S z counts).1 k = 0 ∧
        (resettingPrefStep fp i j S z counts).2 k = 0 := by
  classical
  refine ⟨fun k ↦ by simp only [resettingPrefStep_snd_apply]; split_ifs <;> omega, fun k hk ↦ ?_⟩
  have hlt : S < counts k := by omega
  have hbot : (resettingPrefStep fp i j S z counts).1 k = ⊥ := by simp [hlt]
  exact ⟨hbot, rmapWeight_of_eq_bot hbot, by simp [hlt]⟩

/-- Single-pair RMAP convex-combination step (`\label{alg:RMAP}`, line 4), guarded at `∑ = 0`. -/
noncomputable def rmapPairStep (i j : Fin fp.numModules) (ε : ℝ) (η : RelPos → WithBot ℝ)
    (z : CoordSpace fp.totalDim) : CoordSpace fp.totalDim := by
  classical exact if ∑ k : RelPos, rmapExpTerm ε (η k) = 0 then z
    else ∑ t : RelPos, rmapWeight ε η t • convexProjection (pairConstraintPiece fp i j t) z
theorem rmapPairStep_def (i j : Fin fp.numModules) (ε : ℝ) (η : RelPos → WithBot ℝ)
    (z : CoordSpace fp.totalDim) : rmapPairStep fp i j ε η z = by
      classical exact if ∑ k : RelPos, rmapExpTerm ε (η k) = 0 then z
        else ∑ t : RelPos, rmapWeight ε η t • convexProjection (pairConstraintPiece fp i j t) z :=
  by rfl
/-- When `∃ k, η k ≠ ⊥`, `rmapPairStep` equals the softmax-weighted sum of piece projections. -/
theorem rmapPairStep_of_exists_ne_bot (i j : Fin fp.numModules) (ε : ℝ) {η : RelPos → WithBot ℝ}
    (hne : ∃ k, η k ≠ ⊥) (z : CoordSpace fp.totalDim) : rmapPairStep fp i j ε η z =
      ∑ t : RelPos, rmapWeight ε η t • convexProjection (pairConstraintPiece fp i j t) z := by
  classical rw [rmapPairStep_def, ite_eq_right (sum_rmapExpTerm_pos hne).ne']

section Sweep
variable (ε : ℝ) (pref : PairIdx fp.numModules → CoordSpace fp.totalDim → RelPos → WithBot ℝ)
/-- Full RMAP sweep folding `rmapPairStep` over a list of module pairs. -/
noncomputable def rmapSweep (order : List (PairIdx fp.numModules)) (z : CoordSpace fp.totalDim) :
    CoordSpace fp.totalDim :=
  order.foldl (fun z_acc idx ↦ rmapPairStep fp idx.1.1 idx.1.2 ε (pref idx z_acc) z_acc) z
theorem rmapSweep_def (order : List (PairIdx fp.numModules)) (z : CoordSpace fp.totalDim) :
    rmapSweep fp ε pref order z =
      order.foldl (fun z_acc idx ↦ rmapPairStep fp idx.1.1 idx.1.2 ε (pref idx z_acc) z_acc) z :=
  by rfl
@[simp] theorem rmapSweep_nil (z : CoordSpace fp.totalDim) : rmapSweep fp ε pref [] z = z := by rfl
@[simp] theorem rmapSweep_cons (idx : PairIdx fp.numModules) (rest : List (PairIdx fp.numModules))
    (z : CoordSpace fp.totalDim) : rmapSweep fp ε pref (idx :: rest) z =
      rmapSweep fp ε pref rest (rmapPairStep fp idx.1.1 idx.1.2 ε (pref idx z) z) := by rfl
end Sweep

/-- Directional indices `k : RelPos` whose piece `C_{i,j,k}` is nonempty and attains
`infDist z (pairConstraintSet fp i j)`. -/
noncomputable def closestPieceFinset (i j : Fin fp.numModules) (z : CoordSpace fp.totalDim) :
    Finset RelPos := by
  classical exact Finset.univ.filter fun k : RelPos ↦ (pairConstraintPiece fp i j k).Nonempty ∧
    ‖z - convexProjection (pairConstraintPiece fp i j k) z‖ = infDist z (pairConstraintSet fp i j)
theorem closestPieceFinset_def (i j : Fin fp.numModules) (z : CoordSpace fp.totalDim) :
    closestPieceFinset fp i j z = by
      classical exact Finset.univ.filter fun k : RelPos ↦ (pairConstraintPiece fp i j k).Nonempty ∧
        ‖z - convexProjection (pairConstraintPiece fp i j k) z‖ =
          infDist z (pairConstraintSet fp i j) := by rfl
end RMAPExplicit

section RMAPTheorems
variable {fp : Floorplan} {i j : Fin fp.numModules}
@[simp] theorem closestPointPref_of_nonempty (z : CoordSpace fp.totalDim) {k : RelPos}
    (hne : (pairConstraintPiece fp i j k).Nonempty) : closestPointPref fp i j z k =
      ↑(-‖z - convexProjection (pairConstraintPiece fp i j k) z‖) := by
  classical rw [closestPointPref_def, ite_eq_left hne]
@[simp] theorem closestPointPref_of_not_nonempty (z : CoordSpace fp.totalDim) {k : RelPos}
    (hemp : ¬ (pairConstraintPiece fp i j k).Nonempty) : closestPointPref fp i j z k = ⊥ := by
  classical rw [closestPointPref_def, ite_eq_right hemp]
@[simp] theorem closestPointPref_ne_bot_iff {z : CoordSpace fp.totalDim} {k : RelPos} :
    closestPointPref fp i j z k ≠ ⊥ ↔ (pairConstraintPiece fp i j k).Nonempty := by
  classical by_cases hne : (pairConstraintPiece fp i j k).Nonempty <;> simp [hne]
@[simp] theorem mem_closestPieceFinset_iff {z : CoordSpace fp.totalDim} {k : RelPos} :
    k ∈ closestPieceFinset fp i j z ↔ (pairConstraintPiece fp i j k).Nonempty ∧
      ‖z - convexProjection (pairConstraintPiece fp i j k) z‖ =
        infDist z (pairConstraintSet fp i j) := by classical simp [closestPieceFinset_def]

/-- Die-boundary preservation of `rmapPairStep`: whenever `∃ k, η k ≠ ⊥` and every direction with
`η k ≠ ⊥` has nonempty piece `C_{i,j,k}`, `rmapPairStep` lies in `pairBoundarySet fp i j`. -/
theorem rmapPairStep_mem_pairBoundarySet (ε : ℝ) {η : RelPos → WithBot ℝ} (hne : ∃ k, η k ≠ ⊥)
    (hpiece : ∀ k, η k ≠ ⊥ → (pairConstraintPiece fp i j k).Nonempty)
    (z : CoordSpace fp.totalDim) : rmapPairStep fp i j ε η z ∈ pairBoundarySet fp i j := by
  classical
  rw [rmapPairStep_of_exists_ne_bot fp i j ε hne z]
  let S : Finset RelPos := Finset.univ.filter fun t ↦ η t ≠ ⊥
  have hbot : ∀ t ∉ S, η t = ⊥ := fun t ht ↦ by simpa [S] using ht
  rw [(Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ by simp [hbot t ht]).symm]
  refine (convex_pairBoundarySet fp i j).sum_mem (fun t _ ↦ rmapWeight_nonneg ε η t) ?_ fun t ht ↦
    (mem_pairConstraintPiece_iff.mp (convexProjection_mem (hpiece t (Finset.mem_filter.mp ht).2)
      (isClosed_pairConstraintPiece fp i j t) (convex_pairConstraintPiece fp i j t) z)).2
  rw [← sum_rmapWeight_eq_one hne]
  exact Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ by simp [hbot t ht]

private theorem norm_sub_convexProjection_pairConstraintPiece {k : RelPos}
    (hne : (pairConstraintPiece fp i j k).Nonempty) (z : CoordSpace fp.totalDim) :
    ‖z - convexProjection (pairConstraintPiece fp i j k) z‖ =
      infDist z (pairConstraintPiece fp i j k) := by
  have hcl := isClosed_pairConstraintPiece fp i j k
  have hcv := convex_pairConstraintPiece fp i j k
  rw [convexProjection_eq_chebyshevProj hne hcl hcv (isChebyshev_of_convex hne hcl hcv) z,
    NormedSpace.norm_sub_chebyshevProj_eq_infDist]

private theorem infDist_pairConstraintSet_le_piece {k : RelPos}
    (hne : (pairConstraintPiece fp i j k).Nonempty) (z : CoordSpace fp.totalDim) :
    infDist z (pairConstraintSet fp i j) ≤
      ‖z - convexProjection (pairConstraintPiece fp i j k) z‖ := by
  simpa only [dist_eq_norm] using infDist_le_dist_of_mem (mem_pairConstraintSet_iff.mpr
    ⟨k, convexProjection_mem hne (isClosed_pairConstraintPiece fp i j k)
      (convex_pairConstraintPiece fp i j k) z⟩)

/-- Whenever `pairConstraintSet fp i j` is nonempty, `closestPieceFinset fp i j z` is nonempty. -/
theorem nonempty_closestPieceFinset (hne : (pairConstraintSet fp i j).Nonempty)
    (z : CoordSpace fp.totalDim) : (closestPieceFinset fp i j z).Nonempty := by
  obtain ⟨w, hw, hdist⟩ := (isClosed_pairConstraintSet fp i j).exists_infDist_eq_dist hne z
  obtain ⟨k, hwk⟩ := mem_pairConstraintSet_iff.mp hw
  refine ⟨k, mem_closestPieceFinset_iff.mpr ⟨⟨w, hwk⟩, le_antisymm ?_
    (infDist_pairConstraintSet_le_piece ⟨w, hwk⟩ z)⟩⟩
  rw [norm_sub_convexProjection_pairConstraintPiece ⟨w, hwk⟩ z, hdist]
  exact infDist_le_dist_of_mem hwk

/-- Zero-temperature limit of RMAP softmax weights: as `ε → 0⁺`, `rmapWeight ε η t` with
`η = closestPointPref fp i j z` converges to `(M.card)⁻¹` on `M = closestPieceFinset fp i j z`
and `0` off `M`. -/
theorem tendsto_rmapWeight_zero_temp (hne : (pairConstraintSet fp i j).Nonempty)
    (z : CoordSpace fp.totalDim) (t : RelPos) :
    Tendsto (fun ε ↦ rmapWeight ε (closestPointPref fp i j z) t) (𝓝[>] 0)
      (𝓝 (if t ∈ closestPieceFinset fp i j z then
        ((closestPieceFinset fp i j z).card : ℝ)⁻¹ else 0)) := by
  classical
  let d : ℝ := infDist z (pairConstraintSet fp i j)
  let M : Finset RelPos := closestPieceFinset fp i j z
  let g : ℝ → RelPos → ℝ := fun ε k ↦ Real.exp (d / ε) * rmapExpTerm ε (closestPointPref fp i j z k)
  have hM_ne : M.Nonempty := nonempty_closestPieceFinset hne z
  have hg_lim : ∀ k : RelPos,
      Tendsto (fun ε ↦ g ε k) (𝓝[>] 0) (𝓝 (if k ∈ M then (1 : ℝ) else 0)) := fun k ↦ by
    by_cases hkM : k ∈ M
    · rw [ite_eq_left hkM]; obtain ⟨hne_k, hnorm⟩ := mem_closestPieceFinset_iff.mp hkM
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
      simp only [g, closestPointPref_of_nonempty z hne_k, rmapExpTerm_coe, hnorm]
      rw [← Real.exp_add, show d / ε + -d / ε = 0 by ring, Real.exp_zero]
    · rw [ite_eq_right hkM]
      by_cases hne_k : (pairConstraintPiece fp i j k).Nonempty
      · have hlt : d < ‖z - convexProjection (pairConstraintPiece fp i j k) z‖ :=
          lt_of_le_of_ne (infDist_pairConstraintSet_le_piece hne_k z) fun heq ↦
            hkM (mem_closestPieceFinset_iff.mpr ⟨hne_k, heq.symm⟩)
        have hexp : Tendsto (fun ε : ℝ ↦ Real.exp
            ((d - ‖z - convexProjection (pairConstraintPiece fp i j k) z‖) * ε⁻¹))
            (𝓝[>] 0) (𝓝 0) := Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hlt) tendsto_inv_nhdsGT_zero)
        refine hexp.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
        simp only [g, closestPointPref_of_nonempty z hne_k, rmapExpTerm_coe]
        rw [← Real.exp_add, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, sub_eq_add_neg]
      · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ by
          simp [g, closestPointPref_of_not_nonempty z hne_k])
  have hsum_lim : Tendsto (fun ε ↦ ∑ k : RelPos, g ε k) (𝓝[>] 0) (𝓝 (M.card : ℝ)) := by
    have hcard : (∑ k : RelPos, if k ∈ M then (1 : ℝ) else 0) = (M.card : ℝ) := by simp
    rw [← hcard]; exact tendsto_finsetSum Finset.univ fun k _ ↦ hg_lim k
  have hdiv := (hg_lim t).div hsum_lim (Nat.cast_ne_zero.mpr hM_ne.card_ne_zero)
  have hval : (if t ∈ M then (1 : ℝ) else 0) / (M.card : ℝ) =
      if t ∈ M then (M.card : ℝ)⁻¹ else 0 := by split_ifs <;> simp [one_div]
  rw [hval] at hdiv
  refine hdiv.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  simp only [g, rmapWeight_def, ← Finset.mul_sum]; exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Zero-temperature MAP recovery for `rmapPairStep`: as `ε → 0⁺`, `rmapPairStep` with
`closestPointPref` converges to the uniform average of the closest piece projections over `M`. -/
theorem tendsto_rmapPairStep_zero_temp (hne : (pairConstraintSet fp i j).Nonempty)
    (z : CoordSpace fp.totalDim) :
    Tendsto (fun ε ↦ rmapPairStep fp i j ε (closestPointPref fp i j z) z) (𝓝[>] 0)
      (𝓝 (((closestPieceFinset fp i j z).card : ℝ)⁻¹ •
        ∑ t ∈ closestPieceFinset fp i j z,
          convexProjection (pairConstraintPiece fp i j t) z)) := by
  classical
  let M : Finset RelPos := closestPieceFinset fp i j z
  obtain ⟨k₀, hk₀⟩ := nonempty_closestPieceFinset hne z
  have hne_bot : ∃ k, closestPointPref fp i j z k ≠ ⊥ :=
    ⟨k₀, closestPointPref_ne_bot_iff.mpr (mem_closestPieceFinset_iff.mp hk₀).1⟩
  have hsum := tendsto_finsetSum Finset.univ fun t _ ↦
    (tendsto_rmapWeight_zero_temp hne z t).smul_const
      (convexProjection (pairConstraintPiece fp i j t) z)
  have heq : (∑ t : RelPos, (if t ∈ M then (M.card : ℝ)⁻¹ else 0) •
      convexProjection (pairConstraintPiece fp i j t) z) =
      (M.card : ℝ)⁻¹ • ∑ t ∈ M, convexProjection (pairConstraintPiece fp i j t) z := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum]
  change Tendsto _ _ (𝓝 ((M.card : ℝ)⁻¹ • ∑ t ∈ M, _))
  rw [← heq]; exact hsum.congr fun ε ↦ (rmapPairStep_of_exists_ne_bot fp i j ε hne_bot z).symm

/-- When a unique piece `k` attains `infDist z (pairConstraintSet fp i j)`, `rmapPairStep` recovers
`convexProjection (pairConstraintPiece fp i j k) z` as `ε → 0⁺`. -/
theorem tendsto_rmapPairStep_zero_temp_singleton (hne : (pairConstraintSet fp i j).Nonempty)
    {z : CoordSpace fp.totalDim} {k : RelPos} (huniq : closestPieceFinset fp i j z = {k}) :
    Tendsto (fun ε ↦ rmapPairStep fp i j ε (closestPointPref fp i j z) z) (𝓝[>] 0)
      (𝓝 (convexProjection (pairConstraintPiece fp i j k) z)) := by
  simpa [huniq] using tendsto_rmapPairStep_zero_temp hne z
end RMAPTheorems

/-! ### Section V-B-2: Superiorization Perturbations and Step-Size Summability -/
section SuperiorizationStep
/-- Perturbation step size `λ_{pert} = max(λ_{min}, λ_{init} · Λ^l)`. -/
def pertStepSize (lamMin lamInit Lam : ℝ) (l : ℕ) : ℝ := max lamMin (lamInit * Lam ^ l)
theorem pertStepSize_def (lamMin lamInit Lam : ℝ) (l : ℕ) :
    pertStepSize lamMin lamInit Lam l = max lamMin (lamInit * Lam ^ l) := by rfl
/-- The floor `lamMin` bounds `pertStepSize lamMin lamInit Lam l` from below. -/
theorem le_pertStepSize_left (lamMin lamInit Lam : ℝ) (l : ℕ) :
    lamMin ≤ pertStepSize lamMin lamInit Lam l := by rw [pertStepSize_def]; exact le_max_left _ _
@[simp] theorem pertStepSize_zero_lamMin {lamInit Lam : ℝ} (hInit : 0 ≤ lamInit) (hLam : 0 ≤ Lam)
    (l : ℕ) : pertStepSize 0 lamInit Lam l = lamInit * Lam ^ l := by
  rw [pertStepSize_def]; exact max_eq_right (mul_nonneg hInit (pow_nonneg hLam l))

/-- Normalized negative-direction perturbation candidate `z' = z - (λ / ‖v‖) • v`, guarded to
return `z` when `‖v‖ = 0`. -/
noncomputable def pertCandidate {N : ℕ} (z : CoordSpace N) (lam : ℝ) (v : CoordSpace N) :
    CoordSpace N := by classical exact if ‖v‖ = 0 then z else z - (lam / ‖v‖) • v
theorem pertCandidate_def {N : ℕ} (z : CoordSpace N) (lam : ℝ) (v : CoordSpace N) :
    pertCandidate z lam v = by classical exact if ‖v‖ = 0 then z else z - (lam / ‖v‖) • v := by rfl
@[simp] theorem pertCandidate_zero {N : ℕ} (z : CoordSpace N) (lam : ℝ) :
    pertCandidate z lam 0 = z := by classical simp [pertCandidate_def]
/-- When `v = 0`, `pertCandidate z lam v` leaves `z` unchanged. -/
theorem pertCandidate_of_eq_zero {N : ℕ} (z : CoordSpace N) (lam : ℝ) {v : CoordSpace N}
    (hv : v = 0) : pertCandidate z lam v = z := hv ▸ pertCandidate_zero z lam
/-- Exact step length of a nonzero perturbation: when `v ≠ 0` and
`0 ≤ lam`, `‖pertCandidate z lam v - z‖ = lam`. -/
theorem norm_pertCandidate_sub {N : ℕ} (z : CoordSpace N) {lam : ℝ} (hlam : 0 ≤ lam)
    {v : CoordSpace N} (hv : v ≠ 0) : ‖pertCandidate z lam v - z‖ = lam := by
  classical
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [pertCandidate_def, ite_eq_right hnorm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlam (norm_nonneg v)), div_mul_cancel₀ _ hnorm]

/-- Decay-index selection predicate matching lines 2--6 of Algorithm 2. -/
def IsValidDecayReset (k l_prev l_start : ℕ) : Prop :=
  if k < l_prev then k ≤ l_start ∧ l_start ≤ l_prev else l_start = k
theorem isValidDecayReset_def (k l_prev l_start : ℕ) : IsValidDecayReset k l_prev l_start =
    (if k < l_prev then k ≤ l_start ∧ l_start ≤ l_prev else l_start = k) := by rfl
/-- Any valid decay-index reset in iteration `k` produces a starting index `l_start ≥ k`. -/
theorem le_decayIndex_of_isValidDecayReset {k l_prev l_start : ℕ}
    (h : IsValidDecayReset k l_prev l_start) : k ≤ l_start := by
  rw [isValidDecayReset_def] at h; split_ifs at h with hlt; exacts [h.1, by omega]
end SuperiorizationStep

section SuperiorizationLoop
variable (fp : Floorplan) (nets : List (Finset (PinRef fp.numModules fp.numIO)))

section InnerLoop
variable (lamMin lamInit Lam : ℝ) (gradDir : CoordSpace fp.totalDim → CoordSpace fp.totalDim)
/-- Inner trial loop of Algorithm 2 (`\label{alg:superiorization}`, lines 7--16; `fuel = 10`). -/
noncomputable def pertInnerLoop : ℕ → CoordSpace fp.totalDim → ℕ → CoordSpace fp.totalDim × ℕ
  | 0, z, l => (z, l)
  | fuel + 1, z, l => by
    classical
    let z' := pertCandidate z (pertStepSize lamMin lamInit Lam l) (gradDir z)
    exact if hpwl fp nets z' < hpwl fp nets z then (z', l) else pertInnerLoop fuel z (l + 1)
@[simp] theorem pertInnerLoop_zero (z : CoordSpace fp.totalDim) (l : ℕ) :
    pertInnerLoop fp nets lamMin lamInit Lam gradDir 0 z l = (z, l) := by rfl
theorem pertInnerLoop_succ (fuel : ℕ) (z : CoordSpace fp.totalDim) (l : ℕ) :
    pertInnerLoop fp nets lamMin lamInit Lam gradDir (fuel + 1) z l = by
      classical
      let z' := pertCandidate z (pertStepSize lamMin lamInit Lam l) (gradDir z)
      exact if hpwl fp nets z' < hpwl fp nets z then (z', l)
        else pertInnerLoop fp nets lamMin lamInit Lam gradDir fuel z (l + 1) := by rfl

/-- The inner perturbation trial loop never increases HPWL. -/
theorem hpwl_pertInnerLoop_le (fuel : ℕ) (z : CoordSpace fp.totalDim) (l : ℕ) :
    hpwl fp nets (pertInnerLoop fp nets lamMin lamInit Lam gradDir fuel z l).1 ≤
      hpwl fp nets z := by
  classical
  induction fuel generalizing l with
  | zero => rw [pertInnerLoop_zero]
  | succ fuel ih => rw [pertInnerLoop_succ]; dsimp only; split_ifs with h; exacts [h.le, ih (l + 1)]

/-- Strict HPWL descent characterization for `pertInnerLoop`. -/
theorem hpwl_pertInnerLoop_lt_iff_ne (fuel : ℕ) (z : CoordSpace fp.totalDim) (l : ℕ) :
    hpwl fp nets (pertInnerLoop fp nets lamMin lamInit Lam gradDir fuel z l).1 < hpwl fp nets z ↔
      (pertInnerLoop fp nets lamMin lamInit Lam gradDir fuel z l).1 ≠ z := by
  classical
  induction fuel generalizing l with
  | zero => simp
  | succ fuel ih =>
    rw [pertInnerLoop_succ]; dsimp only; split_ifs with h
    · refine ⟨fun _ heq ↦ ?_, fun _ ↦ h⟩; dsimp only at heq; rw [heq] at h; exact lt_irrefl _ h
    · exact ih (l + 1)

/-- The inner trial loop returns a decay index in `[l, l + fuel]`. -/
theorem le_pertInnerLoop_snd (fuel : ℕ) (z : CoordSpace fp.totalDim) (l : ℕ) :
    l ≤ (pertInnerLoop fp nets lamMin lamInit Lam gradDir fuel z l).2 ∧
      (pertInnerLoop fp nets lamMin lamInit Lam gradDir fuel z l).2 ≤ l + fuel := by
  classical
  induction fuel generalizing l with
  | zero => rw [pertInnerLoop_zero]; exact ⟨le_rfl, le_rfl⟩
  | succ fuel ih =>
    rw [pertInnerLoop_succ]; dsimp only; split_ifs with h
    · exact ⟨le_rfl, Nat.le_add_right _ _⟩
    · obtain ⟨h1, h2⟩ := ih (l + 1); exact ⟨by omega, by omega⟩
end InnerLoop

section OuterLoop
variable (Num : ℕ) (lamMin lamInit Lam : ℝ)
  (gradDir : CoordSpace fp.totalDim → CoordSpace fp.totalDim) (decayReset : Fin Num → ℕ → ℕ)
/-- Outer `Num`-perturbation step of Algorithm 2 (`\label{alg:superiorization}`, lines 1--18). -/
noncomputable def superiorizationIter (z : CoordSpace fp.totalDim) (l_prev : ℕ) :
    CoordSpace fp.totalDim × ℕ :=
  (List.finRange Num).foldl
    (fun zl n ↦ pertInnerLoop fp nets lamMin lamInit Lam gradDir 10 zl.1 (decayReset n zl.2))
    (z, l_prev)
theorem superiorizationIter_def (z : CoordSpace fp.totalDim) (l_prev : ℕ) :
    superiorizationIter fp nets Num lamMin lamInit Lam gradDir decayReset z l_prev =
      (List.finRange Num).foldl
        (fun zl n ↦ pertInnerLoop fp nets lamMin lamInit Lam gradDir 10 zl.1 (decayReset n zl.2))
        (z, l_prev) := by rfl

private theorem hpwl_foldl_pertInnerLoop :
    ∀ (ns : List (Fin Num)) (zl : CoordSpace fp.totalDim × ℕ),
      hpwl fp nets (ns.foldl (fun acc n ↦ pertInnerLoop fp nets lamMin lamInit Lam gradDir 10
        acc.1 (decayReset n acc.2)) zl).1 ≤ hpwl fp nets zl.1 ∧
      (hpwl fp nets (ns.foldl (fun acc n ↦ pertInnerLoop fp nets lamMin lamInit Lam gradDir 10
        acc.1 (decayReset n acc.2)) zl).1 < hpwl fp nets zl.1 ↔
        (ns.foldl (fun acc n ↦ pertInnerLoop fp nets lamMin lamInit Lam gradDir 10
          acc.1 (decayReset n acc.2)) zl).1 ≠ zl.1)
  | [], _ => ⟨le_rfl, by simp⟩
  | n :: ns, zl => by
    let zl₁ := pertInnerLoop fp nets lamMin lamInit Lam gradDir 10 zl.1 (decayReset n zl.2)
    have h₁_le := hpwl_pertInnerLoop_le fp nets lamMin lamInit Lam gradDir 10 zl.1
      (decayReset n zl.2)
    have h₁_iff := hpwl_pertInnerLoop_lt_iff_ne fp nets lamMin lamInit Lam gradDir 10 zl.1
      (decayReset n zl.2)
    obtain ⟨h_tail_le, h_tail_iff⟩ := hpwl_foldl_pertInnerLoop ns zl₁
    refine ⟨h_tail_le.trans h₁_le, ⟨fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt, ?_⟩⟩
    intro hne; by_cases h₁_eq : zl₁.1 = zl.1
    · rw [← h₁_eq] at hne ⊢; exact h_tail_iff.mpr hne
    · exact h_tail_le.trans_lt (h₁_iff.mpr h₁_eq)

/-- `superiorizationIter` never increases HPWL. -/
theorem hpwl_superiorizationIter_le (z : CoordSpace fp.totalDim) (l_prev : ℕ) :
    hpwl fp nets
        (superiorizationIter fp nets Num lamMin lamInit Lam gradDir decayReset z l_prev).1 ≤
      hpwl fp nets z := by
  rw [superiorizationIter_def]
  exact (hpwl_foldl_pertInnerLoop fp nets Num lamMin lamInit Lam gradDir decayReset
    (List.finRange Num) (z, l_prev)).1

/-- Strict HPWL descent characterization for `superiorizationIter`. -/
theorem hpwl_superiorizationIter_lt_iff_ne (z : CoordSpace fp.totalDim) (l_prev : ℕ) :
    hpwl fp nets
        (superiorizationIter fp nets Num lamMin lamInit Lam gradDir decayReset z l_prev).1 <
      hpwl fp nets z ↔
    (superiorizationIter fp nets Num lamMin lamInit Lam gradDir decayReset z l_prev).1 ≠ z := by
  rw [superiorizationIter_def]
  exact (hpwl_foldl_pertInnerLoop fp nets Num lamMin lamInit Lam gradDir decayReset
    (List.finRange Num) (z, l_prev)).2
end OuterLoop
end SuperiorizationLoop

section SuperiorizationSummability
/-- Non-summability of Algorithm 2's step sizes for any positive floor `lamMin > 0`. -/
theorem not_summable_pertStepSize_of_pos_lamMin {Num : ℕ} (hNum : 1 ≤ Num) {lamMin : ℝ}
    (hMin : 0 < lamMin) (lamInit Lam : ℝ) (l : ℕ → Fin Num → ℕ) :
    ¬ Summable (fun k : ℕ ↦ ∑ n : Fin Num, pertStepSize lamMin lamInit Lam (l k n)) := by
  intro hs; let n₀ : Fin Num := ⟨0, hNum⟩
  have hle : ∀ k : ℕ, lamMin ≤ ∑ n : Fin Num, pertStepSize lamMin lamInit Lam (l k n) := fun k ↦
    (le_pertStepSize_left lamMin lamInit Lam (l k n₀)).trans (Finset.single_le_sum
      (fun n _ ↦ hMin.le.trans (le_pertStepSize_left lamMin lamInit Lam (l k n)))
      (Finset.mem_univ n₀))
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hs.tendsto_atTop_zero hle]

/-- Non-summability on `ℕ × Fin Num` whenever `1 ≤ Num` and `0 < lamMin`. -/
theorem not_summable_pertStepSize_prod_of_pos_lamMin {Num : ℕ} (hNum : 1 ≤ Num) {lamMin : ℝ}
    (hMin : 0 < lamMin) (lamInit Lam : ℝ) (l : ℕ → Fin Num → ℕ) :
    ¬ Summable (fun kn : ℕ × Fin Num ↦ pertStepSize lamMin lamInit Lam (l kn.1 kn.2)) := by
  intro hs
  have hnn : 0 ≤ fun kn : ℕ × Fin Num ↦ pertStepSize lamMin lamInit Lam (l kn.1 kn.2) :=
    fun kn ↦ hMin.le.trans (le_pertStepSize_left lamMin lamInit Lam (l kn.1 kn.2))
  have houter := ((summable_prod_of_nonneg hnn).mp hs).2; simp only [tsum_fintype] at houter
  exact not_summable_pertStepSize_of_pos_lamMin hNum hMin lamInit Lam l houter

/-- Specialization of step-size non-summability to the paper's default `λ_{min} = 1 / 10`
(`tcad.tex`, line 642), refuting simultaneous satisfaction of Properties 1 and 2 when `Num ≥ 1`. -/
theorem not_summable_pertStepSize_paper_default {Num : ℕ} (hNum : 1 ≤ Num) (lamInit Lam : ℝ)
    (l : ℕ → Fin Num → ℕ) :
    ¬ Summable (fun k : ℕ ↦ ∑ n : Fin Num, pertStepSize (1 / 10) lamInit Lam (l k n)) ∧
      ¬ Summable (fun kn : ℕ × Fin Num ↦ pertStepSize (1 / 10) lamInit Lam (l kn.1 kn.2)) :=
  ⟨not_summable_pertStepSize_of_pos_lamMin hNum (by norm_num) lamInit Lam l,
   not_summable_pertStepSize_prod_of_pos_lamMin hNum (by norm_num) lamInit Lam l⟩

private theorem sum_pertStepSize_zero_lamMin_le (Num : ℕ) {lamInit Lam : ℝ} (hInit : 0 ≤ lamInit)
    (hLam : Lam ∈ Set.Ioo (0 : ℝ) 1) {l : ℕ → Fin Num → ℕ} (hl : ∀ k n, k ≤ l k n) (k : ℕ) :
    (∑ n : Fin Num, pertStepSize 0 lamInit Lam (l k n)) ≤ ((Num : ℝ) * lamInit) * Lam ^ k := by
  calc ∑ n : Fin Num, pertStepSize 0 lamInit Lam (l k n)
      ≤ ∑ _n : Fin Num, lamInit * Lam ^ k := Finset.sum_le_sum fun n _ ↦ by
        rw [pertStepSize_zero_lamMin hInit hLam.1.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hLam.1.le hLam.2.le (hl k n)) hInit
    _ = ((Num : ℝ) * lamInit) * Lam ^ k := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Repaired summability theorem (`lamMin = 0`): for `0 ≤ lamInit`, `Lam ∈ (0, 1)`, and any
decay-index table `l` satisfying `k ≤ l k n`, the step sizes are summable on `ℕ × Fin Num` and `ℕ`.
-/
theorem summable_pertStepSize_zero_lamMin (Num : ℕ) {lamInit Lam : ℝ} (hInit : 0 ≤ lamInit)
    (hLam : Lam ∈ Set.Ioo (0 : ℝ) 1) {l : ℕ → Fin Num → ℕ} (hl : ∀ k n, k ≤ l k n) :
    Summable (fun kn : ℕ × Fin Num ↦ pertStepSize 0 lamInit Lam (l kn.1 kn.2)) ∧
      Summable (fun k : ℕ ↦ ∑ n : Fin Num, pertStepSize 0 lamInit Lam (l k n)) := by
  have hgeom : Summable (fun k : ℕ ↦ ((Num : ℝ) * lamInit) * Lam ^ k) :=
    (summable_geometric_of_lt_one hLam.1.le hLam.2).mul_left ((Num : ℝ) * lamInit)
  have hterm_nn : ∀ k n, 0 ≤ pertStepSize 0 lamInit Lam (l k n) := fun k n ↦ by
    rw [pertStepSize_zero_lamMin hInit hLam.1.le]; exact mul_nonneg hInit (pow_nonneg hLam.1.le _)
  have houter : Summable (fun k : ℕ ↦ ∑ n : Fin Num, pertStepSize 0 lamInit Lam (l k n)) :=
    Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun n _ ↦ hterm_nn k n)
      (sum_pertStepSize_zero_lamMin_le Num hInit hLam hl) hgeom
  exact ⟨(summable_prod_of_nonneg fun kn ↦ hterm_nn kn.1 kn.2).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using houter⟩, houter⟩

/-- Explicit upper bound `Num · lamInit / (1 - Lam)` on the total sum of repaired (`lamMin = 0`)
perturbation step sizes under `k ≤ l k n`. -/
theorem tsum_pertStepSize_zero_lamMin_le (Num : ℕ) {lamInit Lam : ℝ} (hInit : 0 ≤ lamInit)
    (hLam : Lam ∈ Set.Ioo (0 : ℝ) 1) {l : ℕ → Fin Num → ℕ} (hl : ∀ k n, k ≤ l k n) :
    (∑' k : ℕ, ∑ n : Fin Num, pertStepSize 0 lamInit Lam (l k n)) ≤
      (Num : ℝ) * lamInit / (1 - Lam) := by
  have houter := (summable_pertStepSize_zero_lamMin Num hInit hLam hl).2
  have hgeom := (summable_geometric_of_lt_one hLam.1.le hLam.2).mul_left ((Num : ℝ) * lamInit)
  calc (∑' k : ℕ, ∑ n : Fin Num, pertStepSize 0 lamInit Lam (l k n))
      ≤ ∑' k : ℕ, ((Num : ℝ) * lamInit) * Lam ^ k :=
        houter.tsum_le_tsum (sum_pertStepSize_zero_lamMin_le Num hInit hLam hl) hgeom
    _ = (Num : ℝ) * lamInit / (1 - Lam) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hLam.1.le hLam.2, div_eq_mul_inv]

/-- Cumulative perturbation displacement bound along any trajectory whose substeps move by at most
`pertStepSize 0 lamInit Lam (l k n)` with `k ≤ l k n`. -/
theorem tsum_pertDisplacement_zero_lamMin_le {E : Type*} [SeminormedAddCommGroup E] (Num : ℕ)
    {lamInit Lam : ℝ} (hInit : 0 ≤ lamInit) (hLam : Lam ∈ Set.Ioo (0 : ℝ) 1)
    {l : ℕ → Fin Num → ℕ} (hl : ∀ k n, k ≤ l k n) {z_in z_out : ℕ → Fin Num → E}
    (hdisp : ∀ k n, ‖z_out k n - z_in k n‖ ≤ pertStepSize 0 lamInit Lam (l k n)) :
    Summable (fun k : ℕ ↦ ∑ n : Fin Num, ‖z_out k n - z_in k n‖) ∧
      (∑' k : ℕ, ∑ n : Fin Num, ‖z_out k n - z_in k n‖) ≤ (Num : ℝ) * lamInit / (1 - Lam) := by
  have hstep := (summable_pertStepSize_zero_lamMin Num hInit hLam hl).2
  have hle : ∀ k, (∑ n : Fin Num, ‖z_out k n - z_in k n‖) ≤
      ∑ n : Fin Num, pertStepSize 0 lamInit Lam (l k n) := fun k ↦ Finset.sum_le_sum fun n _ ↦
    hdisp k n
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    hle hstep
  exact ⟨hsum, (hsum.tsum_le_tsum hle hstep).trans (tsum_pertStepSize_zero_lamMin_le Num hInit hLam
    hl)⟩
end SuperiorizationSummability

/-! ### Section V-B-3 & V-C: Per-RMAP, ROA Termination, and Post-Processing -/
section PerRMAPSchedules
/-- Projection relaxation schedule `γ_{proj} = min(1, γ_{init} · Γ^k)`.
-/
def projStepSize (gammaInit Gamma : ℝ) (k : ℕ) : ℝ := min 1 (gammaInit * Gamma ^ k)
theorem projStepSize_def (gammaInit Gamma : ℝ) (k : ℕ) :
    projStepSize gammaInit Gamma k = min 1 (gammaInit * Gamma ^ k) := by rfl
/-- For `gammaInit ∈ (0, 1)` and `1 < Gamma`, `projStepSize gammaInit Gamma k ∈ (0, 1]`. -/
theorem projStepSize_mem_Ioc {gammaInit Gamma : ℝ} (hgamma : gammaInit ∈ Set.Ioo (0 : ℝ) 1)
    (hGamma : 1 < Gamma) (k : ℕ) : projStepSize gammaInit Gamma k ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [projStepSize_def]; exact ⟨lt_min zero_lt_one (mul_pos hgamma.1
    (pow_pos (zero_lt_one.trans hGamma) k)), min_le_left _ _⟩
/-- For `gammaInit ∈ (0, 1)` and `1 < Gamma`, `projStepSize gammaInit Gamma` is monotone in `k`. -/
theorem monotone_projStepSize {gammaInit Gamma : ℝ} (hgamma : gammaInit ∈ Set.Ioo (0 : ℝ) 1)
    (hGamma : 1 < Gamma) : Monotone (projStepSize gammaInit Gamma) := fun _ _ hk ↦ by
  rw [projStepSize_def, projStepSize_def]
  exact min_le_min_left 1 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hGamma.le hk) hgamma.1.le)
/-- For `gammaInit ∈ (0, 1)` and `1 < Gamma`, `projStepSize gammaInit Gamma k = 1` eventually. -/
theorem exists_projStepSize_eq_one {gammaInit Gamma : ℝ} (hgamma : gammaInit ∈ Set.Ioo (0 : ℝ) 1)
    (hGamma : 1 < Gamma) : ∃ K : ℕ, ∀ k ≥ K, projStepSize gammaInit Gamma k = 1 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hGamma).eventually (eventually_ge_atTop gammaInit⁻¹))
  refine ⟨K, fun k hk ↦ ?_⟩; rw [projStepSize_def]
  exact min_eq_left ((mul_inv_cancel₀ hgamma.1.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (hK k hk) hgamma.1.le))

/-- One-dimensional interval overlap length of `[a₁, a₁ + len₁]` and `[a₂, a₂ + len₂]`. -/
noncomputable def intervalOverlap (a₁ len₁ a₂ len₂ : ℝ) : ℝ :=
  max 0 (min (a₁ + len₁) (a₂ + len₂) - max a₁ a₂)
theorem intervalOverlap_def (a₁ len₁ a₂ len₂ : ℝ) :
    intervalOverlap a₁ len₁ a₂ len₂ = max 0 (min (a₁ + len₁) (a₂ + len₂) - max a₁ a₂) := by rfl
/-- `intervalOverlap` is nonnegative. -/
theorem intervalOverlap_nonneg (a₁ len₁ a₂ len₂ : ℝ) : 0 ≤ intervalOverlap a₁ len₁ a₂ len₂ := by
  rw [intervalOverlap_def]; exact le_max_left _ _
private theorem intervalOverlap_eq_zero_iff {a₁ len₁ a₂ len₂ : ℝ} (h₁ : 0 < len₁) (h₂ : 0 < len₂) :
    intervalOverlap a₁ len₁ a₂ len₂ = 0 ↔ a₁ + len₁ ≤ a₂ ∨ a₂ + len₂ ≤ a₁ := by
  rw [intervalOverlap_def, max_eq_left_iff, sub_nonpos]; refine ⟨fun hle ↦ ?_, ?_⟩
  · rcases le_total (a₁ + len₁) (a₂ + len₂) with hmin | hmin
    · rw [min_eq_left hmin] at hle
      rcases le_max_iff.mp hle with ha | ha; exacts [by linarith, Or.inl ha]
    · rw [min_eq_right hmin] at hle
      rcases le_max_iff.mp hle with ha | ha; exacts [Or.inr ha, by linarith]
  · rintro (h | h); exacts [(min_le_left _ _).trans (h.trans (le_max_right _ _)),
      (min_le_right _ _).trans (h.trans (le_max_left _ _))]

/-- Post-processing decay-index reset `⌊k · θ⌋₊`. -/
noncomputable def postProcDecayReset (k : ℕ) (θ : ℝ) : ℕ := Nat.floor ((k : ℝ) * θ)
theorem postProcDecayReset_def (k : ℕ) (θ : ℝ) :
    postProcDecayReset k θ = Nat.floor ((k : ℝ) * θ) := by rfl
/-- For `θ ∈ (0, 1)`, `postProcDecayReset k θ ≤ k`. -/
theorem postProcDecayReset_le (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    postProcDecayReset k θ ≤ k := by
  rw [postProcDecayReset_def]
  exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg k) hθ.2.le)
end PerRMAPSchedules

section ROADefs
variable (fp : Floorplan)
/-- Pairwise rectangular overlapping area between modules `i` and `j` at configuration `z`. -/
noncomputable def pairOverlapArea (i j : Fin fp.numModules) (z : CoordSpace fp.totalDim) : ℝ :=
  intervalOverlap (xMod fp z i) (fp.width i) (xMod fp z j) (fp.width j) *
    intervalOverlap (yMod fp z i) (fp.height i) (yMod fp z j) (fp.height j)
theorem pairOverlapArea_def (i j : Fin fp.numModules) (z : CoordSpace fp.totalDim) :
    pairOverlapArea fp i j z =
      intervalOverlap (xMod fp z i) (fp.width i) (xMod fp z j) (fp.width j) *
        intervalOverlap (yMod fp z i) (fp.height i) (yMod fp z j) (fp.height j) := by rfl
/-- Total overlapping area across all distinct module pairs `i < j`. -/
noncomputable def totalOverlapArea (z : CoordSpace fp.totalDim) : ℝ :=
  ∑ idx : PairIdx fp.numModules, pairOverlapArea fp idx.1.1 idx.1.2 z
theorem totalOverlapArea_def (z : CoordSpace fp.totalDim) :
    totalOverlapArea fp z = ∑ idx : PairIdx fp.numModules, pairOverlapArea fp idx.1.1 idx.1.2 z :=
  by rfl
/-- Relative Overlapping Area (`ROA`) normalizing `totalOverlapArea` by `W · H`
(`\label{alg:PerRMAP}`, `tcad.tex`, lines 676 and 687). -/
noncomputable def relativeOverlappingArea (z : CoordSpace fp.totalDim) : ℝ :=
  totalOverlapArea fp z / (fp.dieWidth * fp.dieHeight)
theorem relativeOverlappingArea_def (z : CoordSpace fp.totalDim) :
    relativeOverlappingArea fp z = totalOverlapArea fp z / (fp.dieWidth * fp.dieHeight) := by rfl
/-- Pairwise overlapping area is nonnegative. -/
theorem pairOverlapArea_nonneg (i j : Fin fp.numModules) (z : CoordSpace fp.totalDim) :
    0 ≤ pairOverlapArea fp i j z := by
  rw [pairOverlapArea_def]; exact mul_nonneg (intervalOverlap_nonneg ..) (intervalOverlap_nonneg ..)
/-- Total overlapping area is nonnegative. -/
theorem totalOverlapArea_nonneg (z : CoordSpace fp.totalDim) : 0 ≤ totalOverlapArea fp z := by
  rw [totalOverlapArea_def]
  exact Finset.sum_nonneg fun idx _ ↦ pairOverlapArea_nonneg fp idx.1.1 idx.1.2 z

/-- Relaxed RMAP step `z_pert + γ_{proj} • (RMAP(z_pert, order) - z_pert)`.
-/
noncomputable def perRmapStep (ε gammaInit Gamma : ℝ)
    (pref : PairIdx fp.numModules → CoordSpace fp.totalDim → RelPos → WithBot ℝ)
    (order : List (PairIdx fp.numModules)) (k : ℕ) (z_pert : CoordSpace fp.totalDim) :
    CoordSpace fp.totalDim :=
  z_pert + projStepSize gammaInit Gamma k • (rmapSweep fp ε pref order z_pert - z_pert)
theorem perRmapStep_def (ε gammaInit Gamma : ℝ)
    (pref : PairIdx fp.numModules → CoordSpace fp.totalDim → RelPos → WithBot ℝ)
    (order : List (PairIdx fp.numModules)) (k : ℕ) (z_pert : CoordSpace fp.totalDim) :
    perRmapStep fp ε gammaInit Gamma pref order k z_pert =
      z_pert + projStepSize gammaInit Gamma k • (rmapSweep fp ε pref order z_pert - z_pert) := by
  rfl
end ROADefs

section ROATheorems
/-- Relative Overlapping Area is nonnegative when `0 ≤ dieWidth` and `0 ≤ dieHeight`. -/
theorem relativeOverlappingArea_nonneg {fp : Floorplan} (hW : 0 ≤ fp.dieWidth)
    (hH : 0 ≤ fp.dieHeight) (z : CoordSpace fp.totalDim) : 0 ≤ relativeOverlappingArea fp z := by
  rw [relativeOverlappingArea_def]
  exact div_nonneg (totalOverlapArea_nonneg fp z) (mul_nonneg hW hH)

/-- For modules of positive width and height, `pairOverlapArea fp i j z = 0` holds if and only if
`z ∈ nonOverlapSet fp i j`. -/
theorem pairOverlapArea_eq_zero_iff {fp : Floorplan} {i j : Fin fp.numModules}
    (hwi : 0 < fp.width i) (hwj : 0 < fp.width j) (hhi : 0 < fp.height i)
    (hhj : 0 < fp.height j) {z : CoordSpace fp.totalDim} :
    pairOverlapArea fp i j z = 0 ↔ z ∈ nonOverlapSet fp i j := by
  rw [pairOverlapArea_def, mul_eq_zero, intervalOverlap_eq_zero_iff hwi hwj,
    intervalOverlap_eq_zero_iff hhi hhj, mem_nonOverlapSet_iff_or]; tauto

/-- Exact geometric characterization of the Per-RMAP ROA termination test: for a positive floorplan
with `2 ≤ numModules` and any `z` satisfying the die-boundary constraints, `ROA(z) = 0` holds if
and only if `z ∈ basicFeasibleSet fp`. -/
theorem relativeOverlappingArea_eq_zero_iff {fp : Floorplan} (hfp : fp.IsPositive)
    (hN : 2 ≤ fp.numModules) {z : CoordSpace fp.totalDim}
    (hb : ∀ i : Fin fp.numModules, z ∈ boundaryXSet fp i ∧ z ∈ boundaryYSet fp i) :
    relativeOverlappingArea fp z = 0 ↔ z ∈ basicFeasibleSet fp := by
  obtain ⟨hW, hH, hw, hh⟩ := fp.isPositive_def.mp hfp
  rw [relativeOverlappingArea_def, div_eq_zero_iff, or_iff_left (mul_ne_zero hW.ne' hH.ne'),
    totalOverlapArea_def, Finset.sum_eq_zero_iff_of_nonneg fun idx _ ↦
      pairOverlapArea_nonneg fp idx.1.1 idx.1.2 z,
    basicFeasibleSet_eq_nonOverlap_inter_boundary hN, mem_inter_iff, mem_iInter, mem_iInter]
  have hb_mem : ∀ i : Fin fp.numModules, z ∈ boundaryXSet fp i ∩ boundaryYSet fp i := hb
  rw [and_iff_left hb_mem]
  exact ⟨fun h idx ↦ (pairOverlapArea_eq_zero_iff (hw idx.1.1) (hw idx.1.2)
      (hh idx.1.1) (hh idx.1.2)).mp (h idx (Finset.mem_univ idx)),
    fun h idx _ ↦ (pairOverlapArea_eq_zero_iff (hw idx.1.1) (hw idx.1.2)
      (hh idx.1.1) (hh idx.1.2)).mpr (h idx)⟩

/-- Die-boundary preservation of `perRmapStep` when `gammaInit ∈ (0, 1)` and `1 < Gamma`. -/
theorem perRmapStep_mem_pairBoundarySet {fp : Floorplan} {i j : Fin fp.numModules}
    {ε gammaInit Gamma : ℝ} (hgamma : gammaInit ∈ Set.Ioo (0 : ℝ) 1) (hGamma : 1 < Gamma)
    (pref : PairIdx fp.numModules → CoordSpace fp.totalDim → RelPos → WithBot ℝ)
    (order : List (PairIdx fp.numModules)) (k : ℕ) {z_pert : CoordSpace fp.totalDim}
    (hz : z_pert ∈ pairBoundarySet fp i j)
    (hrmap : rmapSweep fp ε pref order z_pert ∈ pairBoundarySet fp i j) :
    perRmapStep fp ε gammaInit Gamma pref order k z_pert ∈ pairBoundarySet fp i j := by
  obtain ⟨hpos, hle1⟩ := projStepSize_mem_Ioc hgamma hGamma k
  have hconv : perRmapStep fp ε gammaInit Gamma pref order k z_pert =
      (1 - projStepSize gammaInit Gamma k) • z_pert +
        projStepSize gammaInit Gamma k • rmapSweep fp ε pref order z_pert := by
    rw [perRmapStep_def]; module
  rw [hconv]
  exact convex_pairBoundarySet fp i j hz hrmap (sub_nonneg.mpr hle1) hpos.le (sub_add_cancel _ _)

/-- Concrete well-posed two-module, one-I/O floorplan witness verifying both positive ROA on an
overlapping interior configuration and zero ROA on a legal separated configuration. -/
theorem relativeOverlappingArea_twoModule_benchmark :
    ∃ (fp : Floorplan) (z_ov z_ok : CoordSpace fp.totalDim),
      fp.numModules = 2 ∧ fp.numIO = 1 ∧ fp.IsWellPosed ∧
      (∀ i, z_ov ∈ boundaryXSet fp i ∧ z_ov ∈ boundaryYSet fp i) ∧
      0 < relativeOverlappingArea fp z_ov ∧ z_ov ∉ basicFeasibleSet fp ∧
      z_ok ∈ basicFeasibleSet fp ∧ relativeOverlappingArea fp z_ok = 0 := by
  let fp : Floorplan := Floorplan.mk 2 1 4 4 (fun _ ↦ 1) (fun _ ↦ 1)
  let z_ov : CoordSpace fp.totalDim := mkCoord (fun _ ↦ 0) (fun _ ↦ 0)
  let z_ok : CoordSpace fp.totalDim := mkCoord (fun k ↦ if k.1 = 1 then 2 else 0) (fun _ ↦ 0)
  have hwp : fp.IsWellPosed := by simp [fp]
  have hpos : fp.IsPositive := (fp.isWellPosed_def.mp hwp).1
  have hb_ov : ∀ i : Fin fp.numModules, z_ov ∈ boundaryXSet fp i ∧ z_ov ∈ boundaryYSet fp i := by
    intro i; simp [z_ov, fp]
  have hb_ok : ∀ i : Fin fp.numModules, z_ok ∈ boundaryXSet fp i ∧ z_ok ∈ boundaryYSet fp i := by
    intro i; fin_cases i <;> simp [z_ok, fp]; norm_num
  have hfeas_ok : z_ok ∈ basicFeasibleSet fp := by
    rw [mem_basicFeasibleSet_iff]; intro i j hij
    have hi0 : i = ⟨0, by decide⟩ := by fin_cases i <;> fin_cases j <;> simp_all
    have hj1 : j = ⟨1, by decide⟩ := by fin_cases i <;> fin_cases j <;> simp_all
    subst hi0 hj1
    refine mem_pairConstraintSet_iff.mpr ⟨.L, mem_pairConstraintPiece_iff.mpr ⟨by simp [z_ok, fp],
      mem_pairBoundarySet_iff.mpr ⟨(hb_ok _).1, (hb_ok _).2, (hb_ok _).1, (hb_ok _).2⟩⟩⟩
  have hnfeas_ov : z_ov ∉ basicFeasibleSet fp := by
    rw [mem_basicFeasibleSet_iff]; push Not
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_⟩
    rw [pairConstraintSet_eq_nonOverlapSet_inter_pairBoundarySet, mem_inter_iff,
      mem_nonOverlapSet_iff_or]; simp [z_ov, fp]
  have hroa_ne : relativeOverlappingArea fp z_ov ≠ 0 := fun h0 ↦
    hnfeas_ov ((relativeOverlappingArea_eq_zero_iff hpos (by decide) hb_ov).mp h0)
  exact ⟨fp, z_ov, z_ok, rfl, rfl, hwp, hb_ov,
    lt_of_le_of_ne (relativeOverlappingArea_nonneg (by norm_num) (by norm_num) z_ov) hroa_ne.symm,
    hnfeas_ov, hfeas_ok, (relativeOverlappingArea_eq_zero_iff hpos (by decide) hb_ok).mpr hfeas_ok⟩
end ROATheorems

end
end Papers.arxiv_2406_03165

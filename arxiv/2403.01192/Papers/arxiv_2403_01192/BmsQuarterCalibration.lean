module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.BmsBoxCalibration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 1–3 Quarter Calibration for 16-D BMS Benchmarks (`arXiv:2403.01192v2`)

Analytical calibration of the multiplicatively separable quarter `Q2` (`bmsS2Star = {0, 5, 10, 11}`)
and compositely separable quarter `Q3` (`bmsS3Star = {4, 9, 14, 15}`) on `bmsBox = [1, 39/32]¹⁶`
under `(m = 2, P = bmsPerm, o = bmsShift, ε₁ = ε₂ = ε = 1/10000, δ = 1/500)`:

1. **`Q2` (`basisProdSq`, `basisProdRastrigin`)**: `1/10000 < csgBeta1` and exact `msvdBeta2 = 0`
   on every coordinate `i ∈ bmsS2Star` (`bmsQ2_prodSq_stage12`, `bmsQ2_prodRast_stage12`).
2. **`Q3` (`basisLogAbs`, `basisCone`)**: `1/10000 < csgBeta1`, `1/10000 < msvdBeta2`, global slice
   unimodality at `bmsShift i`, and Stage 3 `gsvdPred = true` (`bmsQ3_logAbs_stage123`,
   `bmsQ3_cone_stage123`).

## Main declarations

- `Papers.arxiv_2403_01192.bmsQ2_prodSq_stage12`
- `Papers.arxiv_2403_01192.bmsQ2_prodRast_stage12`
- `Papers.arxiv_2403_01192.bmsQ3_logAbs_stage123`
- `Papers.arxiv_2403_01192.bmsQ3_cone_stage123`

## Source correspondence

Supports end-to-end verification of `csgRun` Stages 1–3 (Algorithms 1–3, `TAI_template.tex`, lines
502–679) on `bmsF12`–`bmsF15Shifted` (Table II `\label{tab BMS}`, lines 887–964).

## Formalization Notes

None (uses `bmsF15Shifted` per `BenchmarkSuite.lean`).
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Shared Quarter Lookup and Product/Logarithmic Helpers -/

section QuarterHelpers

private lemma quarter_slice_lookup {off : ℕ} (hoff : off + 4 ≤ 16) {i : Fin 16}
    (hi : i ∈ bmsSliceSet bmsPerm off 4 hoff) :
    ∃ k : Fin 4, bmsSliceIdx bmsPerm off 4 hoff k = i ∧
      ∀ j : Fin 4, j ≠ k → bmsSliceIdx bmsPerm off 4 hoff j ≠ i := by
  have hiB := (mem_bmsSliceSet_iff bmsPerm off 4 hoff i).mp hi
  refine ⟨⟨(bmsPerm.symm i).1 - off, by omega⟩, ?_, fun j hj heq ↦ ?_⟩
  · apply bmsPerm.symm.injective
    simp only [bmsSliceIdx_apply, Equiv.symm_apply_apply]
    exact Fin.ext (by dsimp; omega)
  · exact hj (bmsSliceIdx_injective bmsPerm off 4 hoff (heq.trans (by
      apply bmsPerm.symm.injective; simp only [bmsSliceIdx_apply, Equiv.symm_apply_apply]
      exact Fin.ext (by dsimp; omega))))

private lemma one_le_prod_and_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (hab : ∀ j ∈ s, 1 ≤ a j ∧ a j ≤ b j) :
    1 ≤ ∏ j ∈ s, a j ∧ ∏ j ∈ s, a j ≤ ∏ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx' := hab x (Finset.mem_insert_self x s)
    have ih' := ih fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    exact ⟨by nlinarith, mul_le_mul hx'.2 ih'.2 (by linarith) (by linarith)⟩

private lemma prod_sub_prod_ge_of_one_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (hab : ∀ j ∈ s, 1 ≤ a j ∧ a j ≤ b j) {k' : ι} (hk' : k' ∈ s) :
    b k' - a k' ≤ (∏ j ∈ s, b j) - (∏ j ∈ s, a j) := by
  classical
  rw [← Finset.mul_prod_erase s b hk', ← Finset.mul_prod_erase s a hk']
  have hSub : ∀ j ∈ s.erase k', 1 ≤ a j ∧ a j ≤ b j :=
    fun j hj ↦ hab j (Finset.mem_of_mem_erase hj)
  have hP := one_le_prod_and_prod_le (s.erase k') hSub
  have hbk' : 0 ≤ b k' := by have := hab k' hk'; linarith
  have h1 : b k' * (∏ j ∈ s.erase k', a j) ≤ b k' * (∏ j ∈ s.erase k', b j) :=
    mul_le_mul_of_nonneg_left hP.2 hbk'
  have h2 : b k' - a k' ≤ (b k' - a k') * (∏ j ∈ s.erase k', a j) := by
    have := (hab k' hk').2; nlinarith [hP.1]
  linarith

private lemma bmsShift_sub_bounds (i : Fin 16) :
    (1 - bmsShift i = -1 / 16 ∨ 1 - bmsShift i = -5 / 64) ∧
      (39 / 32 - bmsShift i = 5 / 32 ∨ 39 / 32 - bmsShift i = 9 / 64) := by
  rw [bmsShift_apply]
  split_ifs
  · exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
  · exact ⟨Or.inr (by norm_num), Or.inr (by norm_num)⟩

private lemma bmsShift_inBounds_delta (i : Fin 16) {x : ℝ} (hx : |x - bmsShift i| ≤ 1 / 20000) :
    bmsLb i ≤ x - 1 / 500 ∧ x + 1 / 500 ≤ bmsUb i := by
  have hx' := abs_le.mp hx
  rw [bmsLb_apply, bmsUb_apply]
  rw [bmsShift_apply] at hx'
  split_ifs at hx' <;> constructor <;> linarith

private lemma msvdBeta2_log_ratio_gt {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hr : (10002 / 10000 : ℝ) < (|a| * |d|) / (|b| * |c|) ∨
      (10002 / 10000 : ℝ) < (|b| * |c|) / (|a| * |d|)) :
    (1 / 10000 : ℝ) < |(Real.log |a| - Real.log |b|) - (Real.log |c| - Real.log |d|)| := by
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hb' : 0 < |b| := abs_pos.mpr hb
  have hc' : 0 < |c| := abs_pos.mpr hc
  have hd' : 0 < |d| := abs_pos.mpr hd
  have hDiff : (Real.log |a| - Real.log |b|) - (Real.log |c| - Real.log |d|) =
      Real.log ((|a| * |d|) / (|b| * |c|)) := by
    rw [Real.log_div (mul_pos ha' hd').ne' (mul_pos hb' hc').ne',
      Real.log_mul ha'.ne' hd'.ne', Real.log_mul hb'.ne' hc'.ne']; ring
  rw [hDiff]
  rcases hr with h1 | h2
  · have hPos : 0 < Real.log ((|a| * |d|) / (|b| * |c|)) :=
      Real.log_pos (lt_trans (by norm_num) h1)
    rw [abs_of_pos hPos, ← Real.log_exp (1 / 10000 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (exp_ten_thousandth_lt.trans h1)
  · have hInv : (|a| * |d|) / (|b| * |c|) = ((|b| * |c|) / (|a| * |d|))⁻¹ := by
      field_simp [hb'.ne', hc'.ne', ha'.ne', hd'.ne']
    have hNeg : Real.log ((|a| * |d|) / (|b| * |c|)) < 0 := by
      rw [hInv, Real.log_inv]; exact neg_neg_of_pos (Real.log_pos (lt_trans (by norm_num) h2))
    rw [abs_of_neg hNeg, hInv, Real.log_inv, neg_neg, ← Real.log_exp (1 / 10000 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (exp_ten_thousandth_lt.trans h2)

end QuarterHelpers

/-! ### 2. `Q2` Calibration (`basisProdSq`, `basisProdRastrigin`) -/

section Quarter2Calibration

private lemma q2_prod_stage1_and_stage2
    {factor : Fin 16 → ℝ → ℝ} (hPos : ∀ j t, 1 ≤ factor j t)
    (hGap : ∀ j, (7 / 512 : ℝ) ≤ factor j (39 / 32) - factor j 1)
    (hHalfL : ∀ j, factor j 1 ≠ factor j (1 / 2))
    (hHalfU : ∀ j, factor j (39 / 32) ≠ factor j (39 / 64))
    (f : (Fin 16 → ℝ) → ℝ)
    (hf : ∀ x, f x = ∏ j : Fin 4, factor (bmsSliceIdx bmsPerm 8 4 (by decide) j)
      (x (bmsSliceIdx bmsPerm 8 4 (by decide) j))) :
    ∀ i ∈ bmsS2Star, (1 / 10000 : ℝ) < csgBeta1 f bmsLb bmsUb i ∧
      msvdBeta2 f bmsLb bmsUb i = 0 := by
  intro i hi
  have hiS : i ∈ bmsSliceSet bmsPerm 8 4 (by decide) := (mem_bmsSliceSet_quarter_iff i).2.1.mpr hi
  obtain ⟨k, hkIdx, hkInj⟩ := quarter_slice_lookup (by decide) hiS
  let g := factor i
  let R : (Fin 16 → ℝ) → ℝ := fun x ↦ ∏ j ∈ Finset.univ.erase k,
    factor (bmsSliceIdx bmsPerm 8 4 (by decide) j) (x (bmsSliceIdx bmsPerm 8 4 (by decide) j))
  have hfEq : ∀ x, f x = g (x i) * R x := fun x ↦ by
    rw [hf x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hkIdx]
  have hRdep : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R := dependsOnlyOn_iff.mpr fun x y hxy ↦
    Finset.prod_congr rfl fun j hj ↦ by rw [hxy _ (hkInj j (Finset.ne_of_mem_erase hj))]
  have hRne : ∀ x, R x ≠ 0 := fun x ↦ ne_of_gt (Finset.prod_pos fun j _ ↦ by
    linarith [hPos (bmsSliceIdx bmsPerm 8 4 (by decide) j)
      (x (bmsSliceIdx bmsPerm 8 4 (by decide) j))])
  have hBeta2 : msvdBeta2 f bmsLb bmsUb i = 0 :=
    msvdBeta2_eq_zero (fun x ↦ by rw [hfEq x, add_zero]) hRdep
      (dependsOnlyOn_iff.mpr fun _ _ _ ↦ rfl)
      (by rw [bmsLb_apply]; exact hHalfL i)
      (by rw [bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]; exact hHalfU i)
      (hRne _) (hRne _)
  have hEvalBeta : csgBeta1 f bmsLb bmsUb i =
      |(factor i (39 / 32) - factor i 1) * (R bmsUb - R bmsLb)| := by
    rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hfEq bmsLb, hfEq bmsUb,
      hfEq (csgProbeUL bmsLb bmsUb i), hfEq (csgProbeLU bmsLb bmsUb i)]
    have hR1 : R (csgProbeUL bmsLb bmsUb i) = R bmsLb :=
      dependsOnlyOn_iff.mp hRdep fun j hj ↦ by simp [csgProbeUL_apply, show j ≠ i from hj]
    have hR2 : R (csgProbeLU bmsLb bmsUb i) = R bmsUb :=
      dependsOnlyOn_iff.mp hRdep fun j hj ↦ by simp [csgProbeLU_apply, show j ≠ i from hj]
    rw [hR1, hR2]
    simp only [csgProbeUL_apply, csgProbeLU_apply, bmsLb_apply, bmsUb_apply, ↓reduceIte]
    have hAlg : (g (39 / 32) * R bmsLb - g 1 * R bmsLb) -
        (g (39 / 32) * R bmsUb - g 1 * R bmsUb) =
        -((g (39 / 32) - g 1) * (R bmsUb - R bmsLb)) := by ring
    rw [hAlg, abs_neg]
  let k' : Fin 4 := ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  have hk'ne : k' ≠ k := fun h ↦ by
    have := congrArg Fin.val h; dsimp [k'] at this; omega
  have hProdGap : (7 / 512 : ℝ) ≤ R bmsUb - R bmsLb := by
    have hSub := prod_sub_prod_ge_of_one_le (Finset.univ.erase k)
      (a := fun j ↦ factor (bmsSliceIdx bmsPerm 8 4 (by decide) j) 1)
      (b := fun j ↦ factor (bmsSliceIdx bmsPerm 8 4 (by decide) j) (39 / 32))
      (fun j _ ↦ ⟨hPos _ _, by linarith [hGap (bmsSliceIdx bmsPerm 8 4 (by decide) j)]⟩)
      (Finset.mem_erase.mpr ⟨hk'ne, Finset.mem_univ k'⟩)
    simp only [R, bmsUb_apply, bmsLb_apply]
    exact (hGap _).trans hSub
  have hProdPos : (7 / 512 : ℝ) * (7 / 512) ≤
      (factor i (39 / 32) - factor i 1) * (R bmsUb - R bmsLb) :=
    mul_le_mul (hGap i) hProdGap (by norm_num) (by linarith [hGap i])
  refine ⟨?_, hBeta2⟩
  rw [hEvalBeta, abs_of_pos (by linarith [hProdPos])]
  linarith [hProdPos]

/-- Stage 1–2 calibration for `Q2` (`basisProdSq`): for every `i ∈ bmsS2Star`,
`1 / 10000 < csgBeta1` and `msvdBeta2 = 0`. -/
theorem bmsQ2_prodSq_stage12 :
    let q2 : (Fin 16 → ℝ) → ℝ :=
      fun x ↦ basisProdSq (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide))
    ∀ i ∈ bmsS2Star, (1 / 10000 : ℝ) < csgBeta1 q2 bmsLb bmsUb i ∧
      msvdBeta2 q2 bmsLb bmsUb i = 0 := by
  intro q2
  refine q2_prod_stage1_and_stage2 (factor := fun i t ↦ (t - bmsShift i) ^ 2 + 1)
    (fun i t ↦ le_add_of_nonneg_left (sq_nonneg _))
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) q2 (fun x ↦ by
      dsimp only [q2]; rw [basisProdSq_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [vecSlice_apply, shiftedPermVec_apply, bmsSliceIdx_apply])
  · rcases (bmsShift_sub_bounds i).1 with hL | hL <;>
      rcases (bmsShift_sub_bounds i).2 with hU | hU <;>
      · rw [hL, hU]; norm_num
  · rw [bmsShift_apply]; split_ifs <;> norm_num
  · rw [bmsShift_apply]; split_ifs <;> norm_num

/-- Stage 1–2 calibration for `Q2` (`basisProdRastrigin`): for every `i ∈ bmsS2Star`,
`1 / 10000 < csgBeta1` and `msvdBeta2 = 0`. -/
theorem bmsQ2_prodRast_stage12 :
    let q2 : (Fin 16 → ℝ) → ℝ :=
      fun x ↦ basisProdRastrigin (vecSlice (shiftedPermVec bmsPerm bmsShift x) 8 4 (by decide))
    ∀ i ∈ bmsS2Star, (1 / 10000 : ℝ) < csgBeta1 q2 bmsLb bmsUb i ∧
      msvdBeta2 q2 bmsLb bmsUb i = 0 := by
  intro q2
  have hPiSq : (1 + 20 * Real.pi ^ 2 : ℝ) ≤ 199 := by
    have hPi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
    nlinarith [Real.pi_pos]
  have hRast_half_ge : ∀ t : ℝ, |t + 1 / 2| ≤ 5 / 64 → 10 ≤ rastriginTerm t := fun t ht ↦ by
    have hPi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
    have hAbs : |2 * Real.pi * (t + 1 / 2)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos])]
      nlinarith [Real.pi_pos, abs_le.mp ht]
    have hCos : 0 ≤ Real.cos (2 * Real.pi * (t + 1 / 2)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hAbs).1], (abs_le.mp hAbs).2⟩
    rw [rastriginTerm_def, cos_two_pi_add_half]
    linarith [sq_nonneg t]
  have hRast_small : ∀ t : ℝ, |t| ≤ 5 / 32 → rastriginTerm t < 5 := fun t ht ↦ by
    have hHi := (rastriginTerm_sq_sandwich (by linarith [abs_nonneg t] : |t| ≤ 1 / 2)).2
    have hSq : t ^ 2 ≤ (5 / 32 : ℝ) ^ 2 := by nlinarith [abs_le.mp ht]
    nlinarith [hHi, hPiSq, sq_nonneg t]
  refine q2_prod_stage1_and_stage2 (factor := fun i t ↦ rastriginTerm (t - bmsShift i) + 1)
    (fun i t ↦ le_add_of_nonneg_left (rastriginTerm_nonneg _))
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) q2 (fun x ↦ by
      dsimp only [q2]; rw [basisProdRastrigin_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [vecSlice_apply, shiftedPermVec_apply, bmsSliceIdx_apply])
  · have hLo : rastriginTerm (1 - bmsShift i) ≤ 199 * (5 / 64 : ℝ) ^ 2 := by
      rcases (bmsShift_sub_bounds i).1 with h1 | h1 <;>
        · have hS := (rastriginTerm_sq_sandwich (by rw [h1]; norm_num : |1 - bmsShift i| ≤ 1 / 2)).2
          rw [h1] at hS ⊢; norm_num at hS ⊢; nlinarith
    have hHi : 81 * (9 / 64 : ℝ) ^ 2 ≤ rastriginTerm (39 / 32 - bmsShift i) := by
      rcases (bmsShift_sub_bounds i).2 with h2 | h2 <;>
        · have hS := (rastriginTerm_sq_sandwich
            (by rw [h2]; norm_num : |39 / 32 - bmsShift i| ≤ 1 / 2)).1
          rw [h2] at hS ⊢; norm_num at hS ⊢; linarith
    linarith
  · intro heq
    have hL : rastriginTerm (1 - bmsShift i) < 5 :=
      hRast_small _ (by rw [bmsShift_apply]; split_ifs <;> norm_num)
    have hR : 10 ≤ rastriginTerm (1 / 2 - bmsShift i) :=
      hRast_half_ge _ (by rw [bmsShift_apply]; split_ifs <;> norm_num)
    linarith
  · intro heq
    have hL : rastriginTerm (39 / 32 - bmsShift i) < 5 :=
      hRast_small _ (by rw [bmsShift_apply]; split_ifs <;> norm_num)
    have hR : 10 ≤ rastriginTerm (39 / 64 - bmsShift i) :=
      hRast_half_ge _ (by rw [bmsShift_apply]; split_ifs <;> norm_num)
    linarith

end Quarter2Calibration

/-! ### 3. `Q3` Calibration (`basisLogAbs`, `basisCone`) -/

section Quarter3Calibration

private lemma q3_vecSlice_eq (x : Fin 16 → ℝ) :
    vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide) =
      ![x 15 - 69 / 64, x 4 - 17 / 16, x 9 - 69 / 64, x 14 - 17 / 16] := by
  ext j; fin_cases j <;> simp [vecSlice_apply, shiftedPermVec_apply, bmsPerm_apply, bmsShift_apply]

private lemma q3_absSum_evals {i : Fin 16} (hi : i ∈ bmsS3Star) :
    let S (x : Fin 16 → ℝ) : ℝ :=
      basisAbsSum (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))
    S bmsLb = 9 / 32 ∧ S bmsUb = 19 / 32 ∧
      S (coordReplace bmsLb i (1 / 2)) = 25 / 32 ∧
      (if i.1 % 2 = 0 then
        S (csgProbeUL bmsLb bmsUb i) = 3 / 8 ∧ S (csgProbeLU bmsLb bmsUb i) = 1 / 2 ∧
          S (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) = 43 / 64 ∧
          S (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) = 1 ∧
          S (coordReplace bmsUb i (39 / 64)) = 57 / 64
      else
        S (csgProbeUL bmsLb bmsUb i) = 11 / 32 ∧ S (csgProbeLU bmsLb bmsUb i) = 17 / 32 ∧
          S (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) = 43 / 64 ∧
          S (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) = 33 / 32 ∧
          S (coordReplace bmsUb i (39 / 64)) = 59 / 64) := by
  intro S
  have hS : ∀ x : Fin 16 → ℝ, S x =
      |x 15 - 69 / 64| + |x 4 - 17 / 16| + |x 9 - 69 / 64| + |x 14 - 17 / 16| := fun x ↦ by
    dsimp only [S]; rw [basisAbsSum_def, q3_vecSlice_eq, Fin.sum_univ_four]; rfl
  have hCases : i = 4 ∨ i = 9 ∨ i = 14 ∨ i = 15 := by
    rw [bmsS3Star_def] at hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  rcases hCases with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num [hS], by norm_num [hS], by norm_num [hS], ?_⟩
    norm_num [hS, csgProbeUL_apply, csgProbeLU_apply]

private lemma q3_sphere_evals {i : Fin 16} (hi : i ∈ bmsS3Star) :
    let S (x : Fin 16 → ℝ) : ℝ :=
      basisSphere (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))
    S bmsLb = 41 / 2048 ∧ S bmsUb = 181 / 2048 ∧
      (if i.1 % 2 = 0 then
        S (csgProbeUL bmsLb bmsUb i) = 83 / 2048 ∧ S (csgProbeLU bmsLb bmsUb i) = 139 / 2048 ∧
          S (coordReplace bmsLb i (1 / 2)) = 681 / 2048 ∧
          S (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) = 907 / 4096 ∧
          S (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) = 779 / 2048 ∧
          S (coordReplace bmsUb i (39 / 64)) = 1103 / 4096
      else
        S (csgProbeUL bmsLb bmsUb i) = 69 / 2048 ∧ S (csgProbeLU bmsLb bmsUb i) = 153 / 2048 ∧
          S (coordReplace bmsLb i (1 / 2)) = 713 / 2048 ∧
          S (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) = 957 / 4096 ∧
          S (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) = 825 / 2048 ∧
          S (coordReplace bmsUb i (39 / 64)) = 1181 / 4096) := by
  intro S
  have hS : ∀ x : Fin 16 → ℝ, S x =
      (x 15 - 69 / 64) ^ 2 + (x 4 - 17 / 16) ^ 2 +
        (x 9 - 69 / 64) ^ 2 + (x 14 - 17 / 16) ^ 2 := fun x ↦ by
    dsimp only [S]; rw [basisSphere_def, q3_vecSlice_eq, Fin.sum_univ_four]; rfl
  have hCases : i = 4 ∨ i = 9 ∨ i = 14 ∨ i = 15 := by
    rw [bmsS3Star_def] at hi
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  rcases hCases with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num [hS], by norm_num [hS], ?_⟩
    norm_num [hS, csgProbeUL_apply, csgProbeLU_apply]

private lemma exp6_eval {x : ℝ} :
    ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial, Nat.cast_one, div_one, pow_zero, pow_one]
  ring

private lemma log_interval_bounds {r a b : ℝ} (hr : 0 < r) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hLo : 1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120 +
      |a| ^ 6 * (7 / 4320) < r)
    (hHi : r < 1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24 + b ^ 5 / 120 -
      |b| ^ 6 * (7 / 4320)) :
    a < Real.log r ∧ Real.log r < b :=
  ⟨lt_log_of_exp_sum_lt ha (by rw [exp6_eval]; exact hLo),
    log_lt_of_lt_exp_sum hr hb (by rw [exp6_eval]; exact hHi)⟩

private lemma log_gt_exp_of_gt {r : ℝ} (hr : (10002 / 10000 : ℝ) < r) :
    (1 / 10000 : ℝ) < Real.log r := by
  rw [← Real.log_exp (1 / 10000 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) (exp_ten_thousandth_lt.trans hr)

private lemma isStrictlyUnimodalOn_neg_log_one_add_abs {a b m C : ℝ} (hm : m ∈ Set.Icc a b)
    (hC : 0 ≤ C) :
    GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -Real.log (1 + C + |t - m|)) a b m := by
  refine ⟨hm, fun x _ y hy hxy ↦ ?_, fun x hx y _ hxy ↦ ?_⟩
  · have hAbs : |y - m| < |x - m| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr (hxy.le.trans hy.2))]
      linarith
    have hLg := Real.log_lt_log (x := 1 + C + |y - m|) (y := 1 + C + |x - m|)
      (by linarith [abs_nonneg (y - m)]) (by linarith)
    dsimp only; linarith
  · have hAbs : |x - m| < |y - m| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr (hx.1.trans hxy.le))]
      linarith
    have hLg := Real.log_lt_log (x := 1 + C + |x - m|) (y := 1 + C + |y - m|)
      (by linarith [abs_nonneg (x - m)]) (by linarith)
    dsimp only; linarith

private lemma q3_gsvd_true_of_diff {f : (Fin 16 → ℝ) → ℝ} {cArc : Fin 16 → Fin 16 → ℝ}
    {i : Fin 16} (hArc : |cArc i i - bmsShift i| ≤ 1 / 20000) (S : Finset (Fin 16))
    (hDiff : ∀ d : ℝ, |d| = 1 / 500 →
      let base := coordSplice ((S.erase i : Finset (Fin 16)) : Set (Fin 16)) (cArc i) bmsUb
      0 < f (coordReplace base i (base i + d)) - f base) :
    let base := coordSplice ((S.erase i : Finset (Fin 16)) : Set (Fin 16)) (cArc i) bmsUb
    bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i ∧
      0 < f (coordReplace base i (base i - 1 / 500)) - f base ∧
      0 < f (coordReplace base i (base i + 1 / 500)) - f base ∧
      gsvdPred f bmsLb bmsUb cArc (1 / 500) S i = true := by
  intro base
  obtain ⟨hL, hR⟩ := bmsShift_inBounds_delta i hArc
  have hdl := hDiff (-1 / 500) (by norm_num)
  have hdr := hDiff (1 / 500) (by norm_num)
  dsimp only at hdl hdr
  rw [show base i + (-1 / 500) = base i - 1 / 500 by ring] at hdl
  refine ⟨hL, hR, hdl, hdr, ?_⟩
  rw [gsvdPred_eq_decide_of_inBounds hL hR hdl.ne' hdr.ne']
  exact decide_eq_true ⟨hdl, hdr⟩

private lemma sqrt_rat_bounds {r a b : ℝ} (ha0 : 0 ≤ a) (ha : a ^ 2 < r) (hbPos : 0 < b)
    (hb : r < b ^ 2) : a < Real.sqrt r ∧ Real.sqrt r < b :=
  ⟨(Real.lt_sqrt ha0).mpr ha, (Real.sqrt_lt' hbPos).mpr hb⟩

private lemma bmsShift_mem_bmsIcc (i : Fin 16) : bmsShift i ∈ Set.Icc (bmsLb i) (bmsUb i) :=
  ⟨by rw [bmsLb_apply]; exact (mem_bmsBox_iff.mp bmsShift_mem_bmsBox i).1,
   by rw [bmsUb_apply]; exact (mem_bmsBox_iff.mp bmsShift_mem_bmsBox i).2⟩

/-- Stage 1–3 calibration for `Q3` (`basisLogAbs`): for every `i ∈ bmsS3Star`, both `csgBeta1` and
`msvdBeta2` exceed `1 / 10000`, coordinate slices are strictly unimodal at `bmsShift i`, and Stage 3
`gsvdPred` returns `true` for any archive row satisfying `|cArc i i - bmsShift i| ≤ 1 / 20000`. -/
theorem bmsQ3_logAbs_stage123 :
    let q3 : (Fin 16 → ℝ) → ℝ :=
      fun x ↦ basisLogAbs (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))
    ∀ i ∈ bmsS3Star,
      (1 / 10000 : ℝ) < csgBeta1 q3 bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 q3 bmsLb bmsUb i ∧
      (∀ cv, GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ q3 (coordReplace cv i t)) (bmsLb i) (bmsUb i) (bmsShift i)) ∧
      (∀ (cArc : Fin 16 → Fin 16 → ℝ), |cArc i i - bmsShift i| ≤ 1 / 20000 →
        ∀ S : Finset (Fin 16),
          let base := coordSplice ((S.erase i : Finset (Fin 16)) : Set (Fin 16)) (cArc i) bmsUb
          bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i ∧
          0 < q3 (coordReplace base i (base i - 1 / 500)) - q3 base ∧
          0 < q3 (coordReplace base i (base i + 1 / 500)) - q3 base ∧
          gsvdPred q3 bmsLb bmsUb cArc (1 / 500) S i = true) := by
  intro q3 i hi
  have hiS : i ∈ bmsSliceSet bmsPerm 12 4 (by decide) :=
    (mem_bmsSliceSet_quarter_iff i).2.2.1.mpr hi
  obtain ⟨k, hkIdx, hkInj⟩ := quarter_slice_lookup (by decide) hiS
  have hE := q3_absSum_evals hi
  dsimp only at hE
  obtain ⟨hS_lb, hS_ub, hS_lbh, hPar⟩ := hE
  have hSplit : ∀ x : Fin 16 → ℝ,
      ∃ R : (Fin 16 → ℝ) → ℝ, DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R ∧ (∀ y, 0 ≤ R y) ∧
        ∀ y, q3 y = Real.log (1 + R y + |y i - bmsShift i|) := fun _ ↦ by
    let R : (Fin 16 → ℝ) → ℝ := fun y ↦ ∑ j ∈ Finset.univ.erase k,
      |vecSlice (shiftedPermVec bmsPerm bmsShift y) 12 4 (by decide) j|
    refine ⟨R, dependsOnlyOn_iff.mpr fun a b hab ↦ Finset.sum_congr rfl fun j hj ↦ ?_,
      fun y ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _, fun y ↦ ?_⟩
    · simp only [vecSlice_apply, shiftedPermVec_apply]
      rw [← bmsSliceIdx_apply bmsPerm 12 4 (by decide) j,
        hab _ (hkInj j (Finset.ne_of_mem_erase hj))]
    · dsimp only [q3, R]
      rw [basisLogAbs_def, basisAbsSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      have hkEq : vecSlice (shiftedPermVec bmsPerm bmsShift y) 12 4 (by decide) k =
          y i - bmsShift i := by
        simp only [vecSlice_apply, shiftedPermVec_apply]
        rw [← bmsSliceIdx_apply bmsPerm 12 4 (by decide) k, hkIdx]
      rw [hkEq]; ring
  have hBeta1 : (1 / 10000 : ℝ) < csgBeta1 q3 bmsLb bmsUb i := by
    rw [csgBeta1_def, csgDelta1_def, csgDelta2_def]
    simp only [q3, basisLogAbs_def]
    rw [hS_lb, hS_ub]
    split_ifs at hPar with hEv
    · obtain ⟨hUL, hLU, _⟩ := hPar
      rw [hUL, hLU]
      have hEq : (Real.log (1 + 3 / 8) - Real.log (1 + 9 / 32)) -
          (Real.log (1 + 19 / 32) - Real.log (1 + 1 / 2)) = Real.log (704 / 697) := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      rw [hEq, abs_of_pos (Real.log_pos (by norm_num))]
      exact log_gt_exp_of_gt (by norm_num)
    · obtain ⟨hUL, hLU, _⟩ := hPar
      rw [hUL, hLU]
      have hEq : (Real.log (1 + 11 / 32) - Real.log (1 + 9 / 32)) -
          (Real.log (1 + 19 / 32) - Real.log (1 + 17 / 32)) = Real.log (2107 / 2091) := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      rw [hEq, abs_of_pos (Real.log_pos (by norm_num))]
      exact log_gt_exp_of_gt (by norm_num)
  have hBeta2 : (1 / 10000 : ℝ) < msvdBeta2 q3 bmsLb bmsUb i := by
    rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
    have hF_ll : prop1Extract q3 i bmsLb = -Real.log (57 / 41) := by
      rw [prop1Extract_def]; simp only [q3, basisLogAbs_def, bmsLb_apply]
      rw [hS_lb, hS_lbh, ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
    have hLL_bounds := log_interval_bounds (r := (57 / 41 : ℝ)) (a := 32945 / 100000)
      (b := 32949 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    split_ifs at hPar with hEv
    · obtain ⟨hUL, hLU, hULh, hLUh, hUUh⟩ := hPar
      have hF_ul : prop1Extract q3 i (csgProbeUL bmsLb bmsUb i) = -Real.log (107 / 88) := by
        rw [prop1Extract_def]
        simp only [q3, basisLogAbs_def, csgProbeUL_apply, bmsUb_apply, ↓reduceIte]
        rw [hUL, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hULh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hF_lu : prop1Extract q3 i (csgProbeLU bmsLb bmsUb i) = -Real.log (4 / 3) := by
        rw [prop1Extract_def]
        simp only [q3, basisLogAbs_def, csgProbeLU_apply, bmsLb_apply, ↓reduceIte]
        rw [hLU, hLUh, ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hF_uu : prop1Extract q3 i bmsUb = -Real.log (121 / 102) := by
        rw [prop1Extract_def]; simp only [q3, basisLogAbs_def, bmsUb_apply]
        rw [hS_ub, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hUUh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hUL_b := log_interval_bounds (r := (107 / 88 : ℝ)) (a := 1954 / 10000)
        (b := 391 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hLU_b := log_interval_bounds (r := (4 / 3 : ℝ)) (a := 2876 / 10000)
        (b := 28769 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hUU_b := log_interval_bounds (r := (121 / 102 : ℝ)) (a := 17081 / 100000)
        (b := 1709 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hF_ll, hF_ul, hF_lu, hF_uu]
      refine msvdBeta2_log_ratio_gt (by norm_num [Real.log_eq_zero])
        (by norm_num [Real.log_eq_zero]) (by norm_num [Real.log_eq_zero])
        (by norm_num [Real.log_eq_zero]) (Or.inl ?_)
      simp only [abs_neg, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 57 / 41)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 107 / 88)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 121 / 102))]
      rw [lt_div_iff₀ (mul_pos (by linarith [hUL_b.1]) (by linarith [hLU_b.1]))]
      nlinarith [hLL_bounds.1, hUU_b.1, hUL_b.2, hLU_b.2]
    · obtain ⟨hUL, hLU, hULh, hLUh, hUUh⟩ := hPar
      have hF_ul : prop1Extract q3 i (csgProbeUL bmsLb bmsUb i) = -Real.log (107 / 86) := by
        rw [prop1Extract_def]
        simp only [q3, basisLogAbs_def, csgProbeUL_apply, bmsUb_apply, ↓reduceIte]
        rw [hUL, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hULh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hF_lu : prop1Extract q3 i (csgProbeLU bmsLb bmsUb i) = -Real.log (65 / 49) := by
        rw [prop1Extract_def]
        simp only [q3, basisLogAbs_def, csgProbeLU_apply, bmsLb_apply, ↓reduceIte]
        rw [hLU, hLUh, ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hF_uu : prop1Extract q3 i bmsUb = -Real.log (41 / 34) := by
        rw [prop1Extract_def]; simp only [q3, basisLogAbs_def, bmsUb_apply]
        rw [hS_ub, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hUUh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hUL_b := log_interval_bounds (r := (107 / 86 : ℝ)) (a := 2731 / 12500)
        (b := 2186 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hLU_b := log_interval_bounds (r := (65 / 49 : ℝ)) (a := 883 / 3125)
        (b := 2826 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hUU_b := log_interval_bounds (r := (41 / 34 : ℝ)) (a := 187 / 1000)
        (b := 9361 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hF_ll, hF_ul, hF_lu, hF_uu]
      refine msvdBeta2_log_ratio_gt (by norm_num [Real.log_eq_zero])
        (by norm_num [Real.log_eq_zero]) (by norm_num [Real.log_eq_zero])
        (by norm_num [Real.log_eq_zero]) (Or.inr ?_)
      simp only [abs_neg, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 57 / 41)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 107 / 86)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 65 / 49)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 41 / 34))]
      rw [lt_div_iff₀ (mul_pos (by linarith [hLL_bounds.1]) (by linarith [hUU_b.1]))]
      nlinarith [hUL_b.1, hLU_b.1, hLL_bounds.2, hUU_b.2]
  refine ⟨hBeta1, hBeta2, fun cv ↦ ?_, fun cArc hArc S ↦ q3_gsvd_true_of_diff hArc S fun d hd ↦ ?_⟩
  · obtain ⟨R, hRdep, hRnn, hRq⟩ := hSplit cv
    have hFun : (-fun t ↦ q3 (coordReplace cv i t)) =
        fun t ↦ -Real.log (1 + R cv + |t - bmsShift i|) := by
      ext t; simp only [Pi.neg_apply, hRq, coordReplace_same]
      rw [dependsOnlyOn_iff.mp hRdep fun j hj ↦ coordReplace_ne cv _ hj]
    rw [hFun]
    exact isStrictlyUnimodalOn_neg_log_one_add_abs (bmsShift_mem_bmsIcc i) (hRnn cv)
  · intro base
    have hBaseI : base i = cArc i i := by simp [base]
    obtain ⟨R, hRdep, hRnn, hRq⟩ := hSplit base
    have hReq : R (coordReplace base i (base i + d)) = R base :=
      dependsOnlyOn_iff.mp hRdep fun j hj ↦ coordReplace_ne base _ hj
    rw [hRq, hRq, hReq, coordReplace_same]
    have hB := abs_le.mp (hBaseI ▸ hArc)
    have hInc : |base i - bmsShift i| < |base i + d - bmsShift i| := by
      rcases eq_or_eq_neg_of_abs_eq hd with rfl | rfl
      · calc |base i - bmsShift i| ≤ 1 / 20000 := hBaseI ▸ hArc
          _ < base i + 1 / 500 - bmsShift i := by linarith
          _ ≤ |base i + 1 / 500 - bmsShift i| := le_abs_self _
      · calc |base i - bmsShift i| ≤ 1 / 20000 := hBaseI ▸ hArc
          _ < -(base i + -(1 / 500) - bmsShift i) := by linarith
          _ ≤ |base i + -(1 / 500) - bmsShift i| := neg_le_abs _
    exact sub_pos.mpr (Real.log_lt_log (by linarith [hRnn base, abs_nonneg (base i - bmsShift i)])
      (by linarith))

/-- Stage 1–3 calibration for `Q3` (`basisCone`): for every `i ∈ bmsS3Star`, both `csgBeta1` and
`msvdBeta2` exceed `1 / 10000`, coordinate slices are strictly unimodal at `bmsShift i`, and Stage 3
`gsvdPred` returns `true` for any archive row satisfying `|cArc i i - bmsShift i| ≤ 1 / 20000`. -/
theorem bmsQ3_cone_stage123 :
    let q3 : (Fin 16 → ℝ) → ℝ :=
      fun x ↦ basisCone (vecSlice (shiftedPermVec bmsPerm bmsShift x) 12 4 (by decide))
    ∀ i ∈ bmsS3Star,
      (1 / 10000 : ℝ) < csgBeta1 q3 bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 q3 bmsLb bmsUb i ∧
      (∀ cv, GoldenSection.IsStrictlyUnimodalOn
        (-fun t ↦ q3 (coordReplace cv i t)) (bmsLb i) (bmsUb i) (bmsShift i)) ∧
      (∀ (cArc : Fin 16 → Fin 16 → ℝ), |cArc i i - bmsShift i| ≤ 1 / 20000 →
        ∀ S : Finset (Fin 16),
          let base := coordSplice ((S.erase i : Finset (Fin 16)) : Set (Fin 16)) (cArc i) bmsUb
          bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i ∧
          0 < q3 (coordReplace base i (base i - 1 / 500)) - q3 base ∧
          0 < q3 (coordReplace base i (base i + 1 / 500)) - q3 base ∧
          gsvdPred q3 bmsLb bmsUb cArc (1 / 500) S i = true) := by
  intro q3 i hi
  have hiS : i ∈ bmsSliceSet bmsPerm 12 4 (by decide) :=
    (mem_bmsSliceSet_quarter_iff i).2.2.1.mpr hi
  obtain ⟨k, hkIdx, hkInj⟩ := quarter_slice_lookup (by decide) hiS
  have hE := q3_sphere_evals hi
  dsimp only at hE
  obtain ⟨hS_lb, hS_ub, hPar⟩ := hE
  have hSplit : ∀ x : Fin 16 → ℝ,
      ∃ R : (Fin 16 → ℝ) → ℝ, DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R ∧ (∀ y, 0 ≤ R y) ∧
        ∀ y, q3 y = Real.sqrt (R y + (y i - bmsShift i) ^ 2) := fun _ ↦ by
    let R : (Fin 16 → ℝ) → ℝ := fun y ↦ ∑ j ∈ Finset.univ.erase k,
      (vecSlice (shiftedPermVec bmsPerm bmsShift y) 12 4 (by decide) j) ^ 2
    refine ⟨R, dependsOnlyOn_iff.mpr fun a b hab ↦ Finset.sum_congr rfl fun j hj ↦ ?_,
      fun y ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _, fun y ↦ ?_⟩
    · simp only [vecSlice_apply, shiftedPermVec_apply]
      rw [← bmsSliceIdx_apply bmsPerm 12 4 (by decide) j,
        hab _ (hkInj j (Finset.ne_of_mem_erase hj))]
    · dsimp only [q3, R]
      rw [basisCone_def, basisSphere_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      have hkEq : vecSlice (shiftedPermVec bmsPerm bmsShift y) 12 4 (by decide) k =
          y i - bmsShift i := by
        simp only [vecSlice_apply, shiftedPermVec_apply]
        rw [← bmsSliceIdx_apply bmsPerm 12 4 (by decide) k, hkIdx]
      rw [hkEq]; ring
  have h41_b := sqrt_rat_bounds (r := (41 / 2048 : ℝ)) (a := 14149 / 100000) (by norm_num)
    (by norm_num) (b := 14150 / 100000) (by norm_num) (by norm_num)
  have h181_b := sqrt_rat_bounds (r := (181 / 2048 : ℝ)) (a := 29728 / 100000) (by norm_num)
    (by norm_num) (b := 29729 / 100000) (by norm_num) (by norm_num)
  have hBeta1 : (1 / 10000 : ℝ) < csgBeta1 q3 bmsLb bmsUb i := by
    rw [csgBeta1_def, csgDelta1_def, csgDelta2_def]
    simp only [q3, basisCone_def]
    rw [hS_lb, hS_ub]
    split_ifs at hPar with hEv
    · obtain ⟨hUL, hLU, _⟩ := hPar; rw [hUL, hLU]
      have h83_b := sqrt_rat_bounds (r := (83 / 2048 : ℝ)) (a := 20131 / 100000) (by norm_num)
        (by norm_num) (b := 20132 / 100000) (by norm_num) (by norm_num)
      have h139_b := sqrt_rat_bounds (r := (139 / 2048 : ℝ)) (a := 26052 / 100000) (by norm_num)
        (by norm_num) (b := 26053 / 100000) (by norm_num) (by norm_num)
      rw [abs_of_pos (by linarith)]; linarith
    · obtain ⟨hUL, hLU, _⟩ := hPar; rw [hUL, hLU]
      have h69_b := sqrt_rat_bounds (r := (69 / 2048 : ℝ)) (a := 18355 / 100000) (by norm_num)
        (by norm_num) (b := 18356 / 100000) (by norm_num) (by norm_num)
      have h153_b := sqrt_rat_bounds (r := (153 / 2048 : ℝ)) (a := 27332 / 100000) (by norm_num)
        (by norm_num) (b := 27333 / 100000) (by norm_num) (by norm_num)
      rw [abs_of_pos (by linarith)]; linarith
  have hBeta2 : (1 / 10000 : ℝ) < msvdBeta2 q3 bmsLb bmsUb i := by
    rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
    split_ifs at hPar with hEv
    · obtain ⟨hUL, hLU, hLlh, hULh, hLUh, hUUh⟩ := hPar
      have hF_ll : prop1Extract q3 i bmsLb = Real.sqrt (41 / 2048) - Real.sqrt (681 / 2048) := by
        rw [prop1Extract_def]; simp only [q3, basisCone_def, bmsLb_apply]; rw [hS_lb, hLlh]
      have hF_ul : prop1Extract q3 i (csgProbeUL bmsLb bmsUb i) =
          Real.sqrt (83 / 2048) - Real.sqrt (907 / 4096) := by
        rw [prop1Extract_def]
        simp only [q3, basisCone_def, csgProbeUL_apply, bmsUb_apply, ↓reduceIte]
        rw [hUL, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hULh]
      have hF_lu : prop1Extract q3 i (csgProbeLU bmsLb bmsUb i) =
          Real.sqrt (139 / 2048) - Real.sqrt (779 / 2048) := by
        rw [prop1Extract_def]
        simp only [q3, basisCone_def, csgProbeLU_apply, bmsLb_apply, ↓reduceIte]
        rw [hLU, hLUh]
      have hF_uu : prop1Extract q3 i bmsUb =
          Real.sqrt (181 / 2048) - Real.sqrt (1103 / 4096) := by
        rw [prop1Extract_def]; simp only [q3, basisCone_def, bmsUb_apply]
        rw [hS_ub, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hUUh]
      have hN1 : prop1Extract q3 i bmsLb < 0 := by
        rw [hF_ll]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      have hN2 : prop1Extract q3 i (csgProbeUL bmsLb bmsUb i) < 0 := by
        rw [hF_ul]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      have hN3 : prop1Extract q3 i (csgProbeLU bmsLb bmsUb i) < 0 := by
        rw [hF_lu]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      have hN4 : prop1Extract q3 i bmsUb < 0 := by
        rw [hF_uu]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      refine msvdBeta2_log_ratio_gt hN1.ne hN2.ne hN3.ne hN4.ne (Or.inl ?_)
      rw [abs_of_neg hN1, abs_of_neg hN2, abs_of_neg hN3, abs_of_neg hN4,
        hF_ll, hF_ul, hF_lu, hF_uu]
      have h83_b := sqrt_rat_bounds (r := (83 / 2048 : ℝ)) (a := 20131 / 100000) (by norm_num)
        (by norm_num) (b := 20132 / 100000) (by norm_num) (by norm_num)
      have h139_b := sqrt_rat_bounds (r := (139 / 2048 : ℝ)) (a := 26052 / 100000) (by norm_num)
        (by norm_num) (b := 26053 / 100000) (by norm_num) (by norm_num)
      have h681_b := sqrt_rat_bounds (r := (681 / 2048 : ℝ)) (a := 57664 / 100000) (by norm_num)
        (by norm_num) (b := 57665 / 100000) (by norm_num) (by norm_num)
      have h907_b := sqrt_rat_bounds (r := (907 / 4096 : ℝ)) (a := 47056 / 100000) (by norm_num)
        (by norm_num) (b := 47057 / 100000) (by norm_num) (by norm_num)
      have h779_b := sqrt_rat_bounds (r := (779 / 2048 : ℝ)) (a := 61674 / 100000) (by norm_num)
        (by norm_num) (b := 61675 / 100000) (by norm_num) (by norm_num)
      have h1103_b := sqrt_rat_bounds (r := (1103 / 4096 : ℝ)) (a := 51892 / 100000) (by norm_num)
        (by norm_num) (b := 51893 / 100000) (by norm_num) (by norm_num)
      rw [lt_div_iff₀ (mul_pos (by linarith) (by linarith))]
      nlinarith
    · obtain ⟨hUL, hLU, hLlh, hULh, hLUh, hUUh⟩ := hPar
      have hF_ll : prop1Extract q3 i bmsLb = Real.sqrt (41 / 2048) - Real.sqrt (713 / 2048) := by
        rw [prop1Extract_def]; simp only [q3, basisCone_def, bmsLb_apply]; rw [hS_lb, hLlh]
      have hF_ul : prop1Extract q3 i (csgProbeUL bmsLb bmsUb i) =
          Real.sqrt (69 / 2048) - Real.sqrt (957 / 4096) := by
        rw [prop1Extract_def]
        simp only [q3, basisCone_def, csgProbeUL_apply, bmsUb_apply, ↓reduceIte]
        rw [hUL, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hULh]
      have hF_lu : prop1Extract q3 i (csgProbeLU bmsLb bmsUb i) =
          Real.sqrt (153 / 2048) - Real.sqrt (825 / 2048) := by
        rw [prop1Extract_def]
        simp only [q3, basisCone_def, csgProbeLU_apply, bmsLb_apply, ↓reduceIte]
        rw [hLU, hLUh]
      have hF_uu : prop1Extract q3 i bmsUb =
          Real.sqrt (181 / 2048) - Real.sqrt (1181 / 4096) := by
        rw [prop1Extract_def]; simp only [q3, basisCone_def, bmsUb_apply]
        rw [hS_ub, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hUUh]
      have hN1 : prop1Extract q3 i bmsLb < 0 := by
        rw [hF_ll]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      have hN2 : prop1Extract q3 i (csgProbeUL bmsLb bmsUb i) < 0 := by
        rw [hF_ul]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      have hN3 : prop1Extract q3 i (csgProbeLU bmsLb bmsUb i) < 0 := by
        rw [hF_lu]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      have hN4 : prop1Extract q3 i bmsUb < 0 := by
        rw [hF_uu]; exact sub_neg.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      refine msvdBeta2_log_ratio_gt hN1.ne hN2.ne hN3.ne hN4.ne (Or.inr ?_)
      rw [abs_of_neg hN1, abs_of_neg hN2, abs_of_neg hN3, abs_of_neg hN4,
        hF_ll, hF_ul, hF_lu, hF_uu]
      have h69_b := sqrt_rat_bounds (r := (69 / 2048 : ℝ)) (a := 18355 / 100000) (by norm_num)
        (by norm_num) (b := 18356 / 100000) (by norm_num) (by norm_num)
      have h153_b := sqrt_rat_bounds (r := (153 / 2048 : ℝ)) (a := 27332 / 100000) (by norm_num)
        (by norm_num) (b := 27333 / 100000) (by norm_num) (by norm_num)
      have h713_b := sqrt_rat_bounds (r := (713 / 2048 : ℝ)) (a := 59003 / 100000) (by norm_num)
        (by norm_num) (b := 59004 / 100000) (by norm_num) (by norm_num)
      have h957_b := sqrt_rat_bounds (r := (957 / 4096 : ℝ)) (a := 48336 / 100000) (by norm_num)
        (by norm_num) (b := 48337 / 100000) (by norm_num) (by norm_num)
      have h825_b := sqrt_rat_bounds (r := (825 / 2048 : ℝ)) (a := 63469 / 100000) (by norm_num)
        (by norm_num) (b := 63470 / 100000) (by norm_num) (by norm_num)
      have h1181_b := sqrt_rat_bounds (r := (1181 / 4096 : ℝ)) (a := 53696 / 100000) (by norm_num)
        (by norm_num) (b := 53697 / 100000) (by norm_num) (by norm_num)
      rw [lt_div_iff₀ (mul_pos (by linarith) (by linarith))]
      nlinarith
  refine ⟨hBeta1, hBeta2, fun cv ↦ ?_, fun cArc hArc S ↦ q3_gsvd_true_of_diff hArc S fun d hd ↦ ?_⟩
  · obtain ⟨R, hRdep, hRnn, hRq⟩ := hSplit cv
    have hFun : (-fun t ↦ q3 (coordReplace cv i t)) =
        fun t ↦ -(0 + Real.sqrt (R cv + (t - bmsShift i) ^ 2)) := by
      ext t; simp only [Pi.neg_apply, hRq, coordReplace_same, zero_add]
      rw [dependsOnlyOn_iff.mp hRdep fun j hj ↦ coordReplace_ne cv _ hj]
    rw [hFun]
    exact isStrictlyUnimodalOn_neg_const_add_sqrt (bmsShift_mem_bmsIcc i) (hRnn cv)
  · intro base
    have hBaseI : base i = cArc i i := by simp [base]
    obtain ⟨R, hRdep, hRnn, hRq⟩ := hSplit base
    have hReq : R (coordReplace base i (base i + d)) = R base :=
      dependsOnlyOn_iff.mp hRdep fun j hj ↦ coordReplace_ne base _ hj
    rw [hRq, hRq, hReq, coordReplace_same]
    have hSq : (base i - bmsShift i) ^ 2 < (base i + d - bmsShift i) ^ 2 := by
      have hB := abs_le.mp (hBaseI ▸ hArc)
      rcases eq_or_eq_neg_of_abs_eq hd with rfl | rfl <;> nlinarith
    exact sub_pos.mpr (Real.sqrt_lt_sqrt (add_nonneg (hRnn base) (sq_nonneg _)) (by linarith))

end Quarter3Calibration

end Papers.arxiv_2403_01192

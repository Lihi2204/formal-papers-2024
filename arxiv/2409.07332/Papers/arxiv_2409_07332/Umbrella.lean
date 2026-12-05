module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07332.Defs
public import Papers.arxiv_2409_07332.BlockEncoding
public import Papers.arxiv_2409_07332.FejerRiesz
public import Papers.arxiv_2409_07332.QSP
public import Papers.arxiv_2409_07332.PiecewiseQSVT
public import Papers.arxiv_2409_07332.ChebyshevApprox
public import Papers.arxiv_2409_07332.NearlyAnalytic
public import Papers.arxiv_2409_07332.BSplineWindow
public import Papers.arxiv_2409_07332.BSplineQPE
public import Papers.arxiv_2409_07332.OptimalAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum State Preparation via Piecewise QSVT (`arXiv:2409.07332`)

Umbrella module re-exporting the complete Lean 4 formalization of Oliver O'Brien and
Christoph Sünderhauf, "Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main modules

* `Papers.arxiv_2409_07332.Defs`:
  dyadic partitions (Conditions 2–3), piecewise polynomials (Condition 1), target state (Eq. 1).
* `Papers.arxiv_2409_07332.BlockEncoding`:
  Fig. 3 ripple-carry `Cslib.Quantum.Circuit`, Fig. 1 Hermitian linear block encoding, `[0, 1)`
  variant (Footnotes 1 & 3), and Section 2.1 / 4.1 block-encoding Toffoli costs.
* `Papers.arxiv_2409_07332.FejerRiesz` and `Papers.arxiv_2409_07332.QSP`:
  unconditional Real Fejér–Riesz theorem and indefinite-parity QSP phase-factor existence.
* `Papers.arxiv_2409_07332.PiecewiseQSVT`:
  Fig. 5 circuit, Eq. (2) block encoding, Eq. (3) uniform application, §4.2 priors, 2D amplitude
  amplification & Eq. (4), and Eqs. (5)–(6) Toffoli & qubit costs.
* `Papers.arxiv_2409_07332.ChebyshevApprox` and `Papers.arxiv_2409_07332.NearlyAnalytic`:
  unconditional proof of Trefethen Theorems 8.1–8.2 (Eq. 7) and Section 3.1 piecewise
  approximations of `x^α` (Eqs. 8–10) and `log x` (Eqs. 11–17) with Case-1 repairs.
* `Papers.arxiv_2409_07332.BSplineWindow` and `Papers.arxiv_2409_07332.BSplineQPE`:
  Section 3.2 B-spline self-convolution, closed form, Fourier transform (Eqs. 18–21), Table 1
  row 3 Toffoli scaling, Appendix A Lemmas 1.1–1.2, and Theorem 1.
* `Papers.arxiv_2409_07332.OptimalAlgorithm`:
  Section 3.3 Algorithm 1 exact segment-count optimality and query potential bounds.
-/

public section

namespace Papers.arxiv_2409_07332

open Polynomial

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

/-- Concrete non-degenerate `n = 3` (`N = 8`) piecewise polynomial on the `S = 4` dyadic cascade
partition `DyadicPartition.dyadicCascade 3` (segments `[0,1)`, `[1,2)`, `[2,4)`, `[4,8)` of lengths
`1, 1, 2, 4`) with distinct degree-`≤ 2` polynomials satisfying Condition (1). -/
public noncomputable def witnessCascadePiecewisePoly : PiecewisePoly 3 where
  partition := DyadicPartition.dyadicCascade 3
  deg := 2
  poly := fun i ↦
    match i.val with
    | 0 => C (1 / 2 : ℝ)
    | 1 => C (1 / 2 : ℝ) + C (1 / 4 : ℝ) * X
    | 2 => C (1 / 2 : ℝ) + C (1 / 4 : ℝ) * X ^ 2
    | _ => C (1 / 3 : ℝ) + C (1 / 4 : ℝ) * X
  natDegree_le := fun i ↦ by
    rcases hi : i.val with _ | (_ | (_ | _))
    · simp
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le (1 / 4 : ℝ) X) (by simp)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le (1 / 4 : ℝ) (X ^ 2)) (by simp)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le (1 / 4 : ℝ) X) (by simp)
  abs_eval_le_one := fun i t ht ↦ by
    have ht1 : -1 ≤ t := ht.1
    have ht2 : t ≤ 1 := ht.2
    have htsq : t ^ 2 ≤ 1 := by nlinarith
    rcases hi : i.val with _ | (_ | (_ | _)) <;>
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
    · rw [abs_le]; constructor <;> linarith

/-- Joint non-vacuity witness for the core piecewise-QSVT pipeline
(`exists_piecewiseQSVT_blockEncoding`, `piecewiseQSVT_apply_uniform`, and
`amplitudeAmplification_steps_bound`) on the non-degenerate `n = 3`, `S = 4`, degree-`2`
specification `witnessCascadePiecewisePoly` with `0 < ‖desiredState‖`. -/
public theorem piecewiseQSVT_nontrivial_witness :
    let F := witnessCascadePiecewisePoly
    0 < ‖desiredState F‖ ∧
      ∃ Φ : Fin F.partition.numSegments → Fin (2 * F.deg + 1) → ℝ,
        (∀ y x : Fin 3 → Bool,
          (piecewiseQSVT F.partition F.deg Φ :
              Matrix (QSVTBasis F.partition.maxLogLen 3)
                (QSVTBasis F.partition.maxLogLen 3) ℂ)
            (qsvtZeroFlag y) (qsvtZeroFlag x) =
            if y = x then (F.evalAt (bitsToNatEquiv 3 x) : ℂ) else 0) ∧
        (∃ k : ℕ, (k : ℝ) ≤ Real.pi / 4 *
              Real.sqrt ((2 ^ 3 : ℝ) / ∑ x : Fin (2 ^ 3), (F.evalAt x) ^ 2) ∧
            1 - ‖desiredState F‖ ^ 2 ≤
              (Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.arcsin ‖desiredState F‖)) ^ 2) := by
  intro F
  have hnorm_pos : 0 < ‖desiredState F‖ := by
    have hsq_pos : 0 < ‖desiredState F‖ ^ 2 := by
      rw [norm_sq_desiredState]
      refine mul_pos (by positivity) ?_
      have h0 : (0 : Fin (2 ^ 3)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (f := fun x : Fin (2 ^ 3) ↦ (F.evalAt x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) h0
      have hval : 0 < F.evalAt 0 := by
        rw [PiecewisePoly.evalAt_eq]
        have ht := F.partition.samplePoint_mem_Icc 0
        have ht1 : -1 ≤ F.partition.samplePoint 0 := ht.1
        have ht2 : F.partition.samplePoint 0 ≤ 1 := ht.2
        change 0 < (witnessCascadePiecewisePoly.poly (F.partition.segOf 0)).eval
          (F.partition.samplePoint 0)
        dsimp only [witnessCascadePiecewisePoly]
        rcases hi : (F.partition.segOf 0).val with _ | (_ | (_ | _)) <;>
          simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
        · linarith
        · linarith
        · nlinarith [sq_nonneg (F.partition.samplePoint 0)]
        · linarith
      have hval_sq : 0 < (F.evalAt 0) ^ 2 := sq_pos_of_pos hval
      linarith
    nlinarith [norm_nonneg (desiredState F)]
  obtain ⟨Φ, hΦ⟩ := exists_piecewiseQSVT_blockEncoding F
  obtain ⟨hk1, hk2⟩ := amplitudeAmplification_steps_bound F hnorm_pos
  exact ⟨hnorm_pos, Φ, hΦ, amplitudeAmplificationSteps ‖desiredState F‖, hk1, hk2⟩

/-- Joint non-vacuity witness for Section 3.1 (`rpow_piecewise_error_le_of_ge_three`,
`log_piecewise_error_le_of_ge_seven`), Section 3.2 & Appendix A (`bspline_qpe_ancilla_bound`),
and Section 3.3 (`optimalDyadicPartition_optimal`) on concrete non-degenerate parameters. -/
public theorem applications_nontrivial_witness :
    (|rpowTarget 3 (1 / 2 : ℝ) (3 / 8 : ℝ) -
        (rpowSegmentPoly 3 (1 / 2 : ℝ) 1 2).eval ((2 : ℝ) ^ (1 + 2) * (3 / 8 : ℝ) - 3)| ≤
      (2 / (2 + Real.sqrt 8)) * (3 + Real.sqrt 8) ^ (-(2 : ℤ))) ∧
    (|Real.log (3 / 8 : ℝ) / logNorm 7 -
        (logTaylorPoly 2 ((2 : ℝ) ^ (-(1 : ℤ) - 1))).eval (3 / 8 : ℝ) / logNorm 7| ≤
      (1 / ((7 : ℝ) * ((2 + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-((2 + 2 : ℕ) : ℤ))) ∧
    (∃ r l : ℕ, 1 ≤ l ∧
      2 * ((2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ l ≤ (1 / 16 : ℝ) ∧
      ∀ E ∈ Set.Icc (-((2 ^ (l - 1) : ℕ) : ℝ) + 1) ((2 ^ (l - 1) : ℕ) : ℝ),
        bsplineTailProb l (2 ^ r) E ≤ (1 / 100 : ℝ)) ∧
    (∀ P : DyadicPartition 3,
      (∀ i : Fin P.numSegments, decide ((P.seg i).logLen ≤ 1) = true) →
      (optimalDyadicPartition (fun s ↦ decide (s.logLen ≤ 1)) (fun _ ↦ by simp) 3).numSegments ≤
        P.numSegments) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rpow_piecewise_error_le_of_ge_three (n := 3) le_rfl
      ⟨by norm_num, by norm_num⟩ 1 2 ⟨by norm_num, by norm_num⟩
  · have h := log_piecewise_error_le_of_ge_seven (n := 7) le_rfl 1 2
      (x := (3 / 8 : ℝ)) ⟨by norm_num, by norm_num⟩
    have hcond : (3 / 8 : ℝ) ≤ 3 * (2 : ℝ) ^ (-(1 : ℤ) - 2) := by norm_num
    change |Real.log (3 / 8 : ℝ) / logNorm 7 -
        (logTaylorPoly 2 (if (3 / 8 : ℝ) ≤ 3 * (2 : ℝ) ^ (-(1 : ℤ) - 2)
          then (2 : ℝ) ^ (-(1 : ℤ) - 1) else (2 : ℝ) ^ (-(1 : ℤ)))).eval (3 / 8 : ℝ) /
          logNorm 7| ≤
      (1 / ((7 : ℝ) * ((2 + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-((2 + 2 : ℕ) : ℤ)) at h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim)] at h
    exact h
  · obtain ⟨r, l, hl, _, hwidth, htail, _⟩ :=
      bspline_qpe_ancilla_bound (ε := 1 / 16) (δ := 1 / 100)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    exact ⟨r, l, hl, hwidth, htail⟩
  · intro P hP
    exact optimalDyadicPartition_optimal (fun s ↦ decide (s.logLen ≤ 1)) (fun _ ↦ by simp) P hP

end Papers.arxiv_2409_07332

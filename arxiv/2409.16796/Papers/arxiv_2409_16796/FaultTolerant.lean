module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Claire Carson, Jakub Hercík, "The
   Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods",
   arXiv:2409.16796, https://arxiv.org/abs/2409.16796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16796.ExactArithmetic
public import Papers.arxiv_2409_16796.NuMuGapBounds
public import Papers.arxiv_2409_16796.VectorRounding
public import Papers.arxiv_2409_16796.WGapBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fault-Tolerant and Adaptive Pipe-PR-CG Detection, Classification, and Rollback Recovery

This module formalizes Sections 4.3, 5, and 6 of Carson and Hercík (`arXiv:2409.16796`):

1. **Relative `μ`-gap/bound difference**: `relMuDiff`, normalization `relMuDiff_le_one_of_le`
   when no bound violation occurs, and `one_lt_relMuDiff_iff` characterizing exceedance above `1`.
2. **Four-criterion detection set**: `DetectionAlarm` combining the `ν`-gap, delayed `w`-gap,
   `μ`-gap, and relative `μ`-gap/bound difference criteria, together with
   `detectionAlarm_iff_relMuDiff_of_le` showing that false positives arise solely from the relative
   difference criterion.
3. **Six-way run outcome classification**: `RunOutcome` (`tp`, `sp`, `fp`, `tn`, `sn`, `fn`) and
   `classifyRun` with characterizations for untainted runs, early false positives, timely
   detections, and missed flips.
4. **Rollback `Recover` and `FT-Pipe-PR-CG`**: `UnprecondState`, `HistoryWindow`, `recoverWindow`,
   `xRedundancyStep` for double modular redundancy on `x_k`, `FTState`, `ftEvaluateAndRecover`,
   and `ftAdvance`, proving clean-state restoration and non-repetition on marked iterations.
5. **Adaptive `AFT-Pipe-PR-CG`**: `AFTState`, `aftEvaluateAndRecover`, `aftAdvance`, geometric
   threshold decay `exists_pow_mul_lt_of_lt_one` and `exists_pow_mul_le_of_lt_one`, and finite
   termination of false-positive adaptive recoveries `aft_false_positive_terminates`.
6. **End-to-end joint witness**: `exists_endToEnd_pipePRCG_witness_fin_two` uniting exact
   arithmetic, vector rounding, `ν`-, `w`-, and `μ`-gap bounds, untainted normalization,
   silent-error alarm and rollback recovery, and adaptive threshold termination on a concrete
   non-diagonal `2 × 2` SPD system with non-identity SPD preconditioner.

## Main declarations

- `Papers.arxiv_2409_16796.relMuDiff`, `Papers.arxiv_2409_16796.relMuDiff_le_one_of_le`,
  `Papers.arxiv_2409_16796.one_lt_relMuDiff_iff`,
  `Papers.arxiv_2409_16796.one_lt_relMuDiff_of_two_mul_lt`.
- `Papers.arxiv_2409_16796.DetectionAlarm`,
  `Papers.arxiv_2409_16796.detectionAlarm_iff_relMuDiff_of_le`,
  `Papers.arxiv_2409_16796.detectionAlarm_of_nuGap_gt`,
  `Papers.arxiv_2409_16796.detectionAlarm_of_wGap_gt`,
  `Papers.arxiv_2409_16796.detectionAlarm_of_muGap_gt`.
- `Papers.arxiv_2409_16796.RunOutcome`, `Papers.arxiv_2409_16796.classifyRun`,
  `Papers.arxiv_2409_16796.classifyRun_untainted_tn`,
  `Papers.arxiv_2409_16796.classifyRun_untainted_fp`,
  `Papers.arxiv_2409_16796.classifyRun_tainted_early_fp`,
  `Papers.arxiv_2409_16796.classifyRun_tainted_detected`,
  `Papers.arxiv_2409_16796.classifyRun_tainted_missed`,
  `Papers.arxiv_2409_16796.classifyRun_fp_iff`,
  `Papers.arxiv_2409_16796.classifyRun_positive_iff`.
- `Papers.arxiv_2409_16796.UnprecondState`, `Papers.arxiv_2409_16796.HistoryWindow`,
  `Papers.arxiv_2409_16796.recoverWindow`, `Papers.arxiv_2409_16796.xRedundancyStep`,
  `Papers.arxiv_2409_16796.FTState`, `Papers.arxiv_2409_16796.ftEvaluateAndRecover`,
  `Papers.arxiv_2409_16796.ftEvaluateAndRecover_restores_clean_state`,
  `Papers.arxiv_2409_16796.ftEvaluateAndRecover_no_repeat_of_mem`.
- `Papers.arxiv_2409_16796.AFTState`, `Papers.arxiv_2409_16796.aftEvaluateAndRecover`,
  `Papers.arxiv_2409_16796.exists_pow_mul_lt_of_lt_one`,
  `Papers.arxiv_2409_16796.exists_pow_mul_le_of_lt_one`,
  `Papers.arxiv_2409_16796.aft_false_positive_terminates`,
  `Papers.arxiv_2409_16796.aftEvaluateAndRecover_iter_stabilizes`.
- `Papers.arxiv_2409_16796.exists_endToEnd_pipePRCG_witness_fin_two`.

## Source correspondence

- Carson & Hercík (`arXiv:2409.16796`), Section 4.3: `relMuDiff`, `relMuDiff_le_one_of_le`,
  `one_lt_relMuDiff_iff`, `one_lt_relMuDiff_of_two_mul_lt`.
- Section 5, Algorithms `\ref{Recover}` and `\ref{FT-Pipe-PRCG}`:
  `DetectionAlarm`, `RunOutcome`, `classifyRun`, `UnprecondState`, `HistoryWindow`, `recoverWindow`,
  `xRedundancyStep`, `FTState`, `ftEvaluateAndRecover`, `ftAdvance`.
- Section 6, Algorithm `\ref{AFT-Pipe-PRCG}`:
  `AFTState`, `aftEvaluateAndRecover`, `aftAdvance`, `exists_pow_mul_le_of_lt_one`,
  `aft_false_positive_terminates`, `aftEvaluateAndRecover_iter_stabilizes`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2409_16796

/-! ### Relative μ-gap/bound difference -/

section RelMuDiff

/-- Relative difference `|B - Δ| / B` between the `μ`-gap bound `B` and the `μ`-gap `Δ`,
guarded to `0` when `B ≤ 0`. -/
noncomputable def relMuDiff (Δ B : ℝ) : ℝ :=
  if 0 < B then |B - Δ| / B else 0

/-- Definitional expansion of `relMuDiff`. -/
theorem relMuDiff_def (Δ B : ℝ) :
    relMuDiff Δ B = if 0 < B then |B - Δ| / B else 0 := rfl

/-- Simplification of `relMuDiff` when the bound `B` is strictly positive. -/
@[simp] theorem relMuDiff_of_pos (Δ : ℝ) {B : ℝ} (hB : 0 < B) :
    relMuDiff Δ B = |B - Δ| / B := by
  rw [relMuDiff_def]
  split_ifs
  rfl

/-- Simplification of `relMuDiff` when the bound `B` is nonpositive. -/
@[simp] theorem relMuDiff_of_nonpos (Δ : ℝ) {B : ℝ} (hB : B ≤ 0) :
    relMuDiff Δ B = 0 := by
  rw [relMuDiff_def]
  split_ifs with h
  · exact absurd h (not_lt.mpr hB)
  · rfl

/-- Nonnegativity of `relMuDiff`. -/
theorem relMuDiff_nonneg (Δ B : ℝ) : 0 ≤ relMuDiff Δ B := by
  rw [relMuDiff_def]
  split_ifs with h
  · exact div_nonneg (abs_nonneg _) h.le
  · exact le_rfl

/-- Strict positivity characterization of `relMuDiff` for `0 < B`:
`0 < relMuDiff Δ B ↔ Δ ≠ B`. -/
theorem relMuDiff_pos_iff {Δ B : ℝ} (hB : 0 < B) :
    0 < relMuDiff Δ B ↔ Δ ≠ B := by
  rw [relMuDiff_of_pos Δ hB, div_pos_iff_of_pos_right hB, abs_pos, sub_ne_zero, ne_comm]

/-- Strict positivity of `relMuDiff` whenever `0 < B` and `Δ ≠ B`. -/
theorem relMuDiff_pos_of_ne {Δ B : ℝ} (hB : 0 < B) (hne : Δ ≠ B) :
    0 < relMuDiff Δ B :=
  (relMuDiff_pos_iff hB).mpr hne

/-- Normalization property: when `0 < B`, `0 ≤ Δ`, and `Δ ≤ B`, the relative difference
`relMuDiff Δ B` is bounded above by `1`. -/
theorem relMuDiff_le_one_of_le {Δ B : ℝ} (hB : 0 < B) (hΔ0 : 0 ≤ Δ) (hΔB : Δ ≤ B) :
    relMuDiff Δ B ≤ 1 := by
  rw [relMuDiff_of_pos Δ hB, abs_of_nonneg (sub_nonneg.mpr hΔB), div_le_one hB]
  linarith

/-- Characterization of exceedance above `1`: when `0 < B` and `0 ≤ Δ`,
`1 < relMuDiff Δ B ↔ 2 * B < Δ`. -/
theorem one_lt_relMuDiff_iff {Δ B : ℝ} (hB : 0 < B) (hΔ0 : 0 ≤ Δ) :
    1 < relMuDiff Δ B ↔ 2 * B < Δ := by
  rw [relMuDiff_of_pos Δ hB, one_lt_div hB, lt_abs]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h
    right
    linarith

/-- Whenever `0 < B` and `2 * B < Δ`, the relative difference strictly exceeds `1`. -/
theorem one_lt_relMuDiff_of_two_mul_lt {Δ B : ℝ} (hB : 0 < B) (hΔ : 2 * B < Δ) :
    1 < relMuDiff Δ B :=
  (one_lt_relMuDiff_iff hB (by linarith)).mpr hΔ

end RelMuDiff

/-! ### Four-criterion silent-error detection set -/

section DetectionSet

/-- Four-criterion detection alarm combining the `ν`-gap bound violation, delayed `w`-gap bound
violation, `μ`-gap bound violation, and relative `μ`-gap/bound difference threshold check. -/
def DetectionAlarm (Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ) : Prop :=
  Bν < Δν ∨ BwPrev < ΔwPrev ∨ Bμ < Δμ ∨ relMuDiff Δμ Bμ < T

/-- Definitional expansion of `DetectionAlarm`. -/
theorem detectionAlarm_def (Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ) :
    DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T =
      (Bν < Δν ∨ BwPrev < ΔwPrev ∨ Bμ < Δμ ∨ relMuDiff Δμ Bμ < T) := rfl

/-- Characterization of `DetectionAlarm`. -/
theorem detectionAlarm_iff (Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ) :
    DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T ↔
      Bν < Δν ∨ BwPrev < ΔwPrev ∨ Bμ < Δμ ∨ relMuDiff Δμ Bμ < T := Iff.rfl

/-- An alarm is raised whenever the `ν`-gap strictly exceeds its bound. -/
theorem detectionAlarm_of_nuGap_gt {Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ} (h : Bν < Δν) :
    DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T :=
  Or.inl h

/-- An alarm is raised whenever the delayed `w`-gap strictly exceeds its bound. -/
theorem detectionAlarm_of_wGap_gt {Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ} (h : BwPrev < ΔwPrev) :
    DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T :=
  Or.inr (Or.inl h)

/-- An alarm is raised whenever the `μ`-gap strictly exceeds its bound. -/
theorem detectionAlarm_of_muGap_gt {Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ} (h : Bμ < Δμ) :
    DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T :=
  Or.inr (Or.inr (Or.inl h))

/-- An alarm is raised whenever the relative `μ`-gap/bound difference lies below `T`. -/
theorem detectionAlarm_of_relMuDiff_lt {Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ}
    (h : relMuDiff Δμ Bμ < T) :
    DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T :=
  Or.inr (Or.inr (Or.inr h))

/-- When none of the three gap bounds are violated (`Δν ≤ Bν`, `ΔwPrev ≤ BwPrev`, `Δμ ≤ Bμ`),
the four-criterion alarm reduces to the relative `μ`-gap/bound difference threshold check. -/
theorem detectionAlarm_iff_relMuDiff_of_le {Δν Bν ΔwPrev BwPrev Δμ Bμ T : ℝ}
    (hν : Δν ≤ Bν) (hw : ΔwPrev ≤ BwPrev) (hμ : Δμ ≤ Bμ) :
    DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T ↔ relMuDiff Δμ Bμ < T := by
  rw [detectionAlarm_iff]
  constructor
  · rintro (h | h | h | h)
    · exact absurd h (not_lt.mpr hν)
    · exact absurd h (not_lt.mpr hw)
    · exact absurd h (not_lt.mpr hμ)
    · exact h
  · exact fun h ↦ Or.inr (Or.inr (Or.inr h))

end DetectionSet

/-! ### Six-way run outcome classification -/

section RunClassification

/-- Six-way classification of silent-error detection runs. -/
inductive RunOutcome
  /-- Flip occurred, prevented convergence, and alarm was raised within one step. -/
  | tp
  /-- Flip occurred, did not prevent convergence, and alarm was raised within one step. -/
  | sp
  /-- Alarm was raised before any flip occurred (or in an untainted run). -/
  | fp
  /-- No flip occurred and no alarm was raised. -/
  | tn
  /-- Flip occurred, did not prevent convergence, and no timely alarm was raised. -/
  | sn
  /-- Flip occurred, prevented convergence, and no timely alarm was raised. -/
  | fn
  deriving DecidableEq, Repr

/-- Classify a run given optional flip iteration `flipIter`, optional first alarm iteration
`alarmIter`, and convergence flag `converged`. -/
def classifyRun (flipIter alarmIter : Option ℕ) (converged : Bool) : RunOutcome :=
  match flipIter, alarmIter with
  | none, none => .tn
  | none, some _ => .fp
  | some _, none => if converged then .sn else .fn
  | some τ, some ρ =>
    if ρ < τ then .fp
    else if ρ ≤ τ + 1 then (if converged then .sp else .tp)
    else if converged then .sn else .fn

/-- Definitional expansion of `classifyRun`. -/
theorem classifyRun_def (flipIter alarmIter : Option ℕ) (converged : Bool) :
    classifyRun flipIter alarmIter converged =
      match flipIter, alarmIter with
      | none, none => .tn
      | none, some _ => .fp
      | some _, none => if converged then .sn else .fn
      | some τ, some ρ =>
        if ρ < τ then .fp
        else if ρ ≤ τ + 1 then (if converged then .sp else .tp)
        else if converged then .sn else .fn := rfl

/-- An untainted run with no alarm is classified as true negative (`tn`). -/
@[simp] theorem classifyRun_untainted_tn (converged : Bool) :
    classifyRun none none converged = .tn := rfl

/-- An untainted run with an alarm is classified as false positive (`fp`). -/
@[simp] theorem classifyRun_untainted_fp (ρ : ℕ) (converged : Bool) :
    classifyRun none (some ρ) converged = .fp := rfl

/-- A tainted run whose first alarm precedes the flip (`ρ < τ`) is classified as false positive
(`fp`). -/
theorem classifyRun_tainted_early_fp {τ ρ : ℕ} (h : ρ < τ) (converged : Bool) :
    classifyRun (some τ) (some ρ) converged = .fp := by
  simp [classifyRun_def, h]

/-- A tainted run whose first alarm occurs at `τ` or `τ + 1` is classified as `sp` if it
converged and `tp` otherwise. -/
theorem classifyRun_tainted_detected {τ ρ : ℕ} (h1 : τ ≤ ρ) (h2 : ρ ≤ τ + 1)
    (converged : Bool) :
    classifyRun (some τ) (some ρ) converged = if converged then .sp else .tp := by
  have hnotlt : ¬ ρ < τ := not_lt.mpr h1
  simp [classifyRun_def, hnotlt, h2]

/-- A tainted run with no alarm is classified as `sn` if it converged and `fn` otherwise. -/
@[simp] theorem classifyRun_tainted_no_alarm (τ : ℕ) (converged : Bool) :
    classifyRun (some τ) none converged = if converged then .sn else .fn := rfl

/-- A tainted run with an alarm strictly after `τ + 1` is classified as `sn` if it converged
and `fn` otherwise. -/
theorem classifyRun_tainted_missed_of_lt {τ ρ : ℕ} (h : τ + 1 < ρ) (converged : Bool) :
    classifyRun (some τ) (some ρ) converged = if converged then .sn else .fn := by
  have hnotlt : ¬ ρ < τ := by omega
  have hnotle : ¬ ρ ≤ τ + 1 := not_le.mpr h
  simp [classifyRun_def, hnotlt, hnotle]

/-- A tainted run whose alarm is absent or strictly after `τ + 1` is classified as `sn` if it
converged and `fn` otherwise. -/
theorem classifyRun_tainted_missed {τ : ℕ} {alarmIter : Option ℕ}
    (h : ∀ ρ, alarmIter = some ρ → τ + 1 < ρ) (converged : Bool) :
    classifyRun (some τ) alarmIter converged = if converged then .sn else .fn := by
  cases alarmIter with
  | none => rfl
  | some ρ => exact classifyRun_tainted_missed_of_lt (h ρ rfl) converged

/-- Exact characterization of false-positive outcomes: `classifyRun` returns `.fp` if and only
if an alarm occurred before any flip (or in an untainted run). -/
theorem classifyRun_fp_iff (flipIter alarmIter : Option ℕ) (converged : Bool) :
    classifyRun flipIter alarmIter converged = .fp ↔
      ∃ ρ, alarmIter = some ρ ∧ ∀ τ, flipIter = some τ → ρ < τ := by
  cases flipIter with
  | none =>
    cases alarmIter with
    | none => simp [classifyRun_def]
    | some ρ => simp [classifyRun_def]
  | some τ =>
    cases alarmIter with
    | none =>
      cases converged <;> simp [classifyRun_def]
    | some ρ =>
      by_cases h1 : ρ < τ
      · rw [classifyRun_tainted_early_fp h1]
        simp [h1]
      · by_cases h2 : ρ ≤ τ + 1
        · rw [classifyRun_tainted_detected (not_lt.mp h1) h2]
          cases converged <;> simp [h1]
        · rw [classifyRun_tainted_missed_of_lt (not_le.mp h2)]
          cases converged <;> simp [h1]

/-- Exact characterization of positive detection outcomes (`tp` or `sp`): a flip occurred at `τ`
and the first alarm occurred at `ρ` with `τ ≤ ρ ≤ τ + 1`. -/
theorem classifyRun_positive_iff (flipIter alarmIter : Option ℕ) (converged : Bool) :
    (classifyRun flipIter alarmIter converged = .tp ∨
        classifyRun flipIter alarmIter converged = .sp) ↔
      ∃ τ ρ, flipIter = some τ ∧ alarmIter = some ρ ∧ τ ≤ ρ ∧ ρ ≤ τ + 1 := by
  cases flipIter with
  | none =>
    cases alarmIter with
    | none => simp [classifyRun_def]
    | some ρ => simp [classifyRun_def]
  | some τ =>
    cases alarmIter with
    | none =>
      cases converged <;> simp [classifyRun_def]
    | some ρ =>
      by_cases h1 : ρ < τ
      · rw [classifyRun_tainted_early_fp h1]
        simp only [reduceCtorEq, or_self, Option.some.injEq, false_iff, not_exists, not_and]
        intro τ' ρ' hτ' hρ' hle
        subst hτ' hρ'
        omega
      · have hle : τ ≤ ρ := not_lt.mp h1
        by_cases h2 : ρ ≤ τ + 1
        · rw [classifyRun_tainted_detected hle h2]
          cases converged <;> simp [hle, h2]
        · rw [classifyRun_tainted_missed_of_lt (not_le.mp h2)]
          cases converged <;> simp [h2]

end RunClassification

/-! ### Rollback Recover and FT-Pipe-PR-CG -/

section FaultTolerantRecovery

/-- The 14 state variables of unpreconditioned `Pipe-PR-CG`. -/
@[ext]
structure UnprecondState (n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current residual `r_k`. -/
  r : EuclideanSpace ℝ (Fin n)
  /-- Predicted `w'_k`. -/
  wPrime : EuclideanSpace ℝ (Fin n)
  /-- Current search direction `p_k`. -/
  p : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary direction `s_k`. -/
  s : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary vector `u_k`. -/
  u : EuclideanSpace ℝ (Fin n)
  /-- Recomputed vector `w_k`. -/
  w : EuclideanSpace ℝ (Fin n)
  /-- Predicted scalar `ν'_k`. -/
  nuPrime : ℝ
  /-- Direction update scalar `β_k`. -/
  beta : ℝ
  /-- Scalar `μ_k`. -/
  mu : ℝ
  /-- Scalar `σ_k`. -/
  sigma : ℝ
  /-- Scalar `γ_k`. -/
  gamma : ℝ
  /-- Recomputed scalar `ν_k`. -/
  nu : ℝ
  /-- Step size `α_k`. -/
  alpha : ℝ

/-- Projection of a preconditioned `PipePRCGState n` onto the 14 unpreconditioned variables. -/
def UnprecondState.ofPipePRCG {n : ℕ} (st : PipePRCGState n) : UnprecondState n where
  x := st.x
  r := st.r
  wPrime := st.wPrime
  p := st.p
  s := st.s
  u := st.u
  w := st.w
  nuPrime := st.nuPrime
  beta := st.beta
  mu := st.mu
  sigma := st.sigma
  gamma := st.gamma
  nu := st.nu
  alpha := st.alpha

/-- Definitional expansion of `UnprecondState.ofPipePRCG`. -/
theorem UnprecondState.ofPipePRCG_def {n : ℕ} (st : PipePRCGState n) :
    UnprecondState.ofPipePRCG st =
      { x := st.x, r := st.r, wPrime := st.wPrime, p := st.p, s := st.s, u := st.u, w := st.w,
        nuPrime := st.nuPrime, beta := st.beta, mu := st.mu, sigma := st.sigma, gamma := st.gamma,
        nu := st.nu, alpha := st.alpha } := rfl

/-- `x` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_x {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).x = st.x := rfl
/-- `r` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_r {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).r = st.r := rfl
/-- `wPrime` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_wPrime {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).wPrime = st.wPrime := rfl
/-- `p` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_p {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).p = st.p := rfl
/-- `s` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_s {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).s = st.s := rfl
/-- `u` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_u {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).u = st.u := rfl
/-- `w` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_w {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).w = st.w := rfl
/-- `nuPrime` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_nuPrime {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).nuPrime = st.nuPrime := rfl
/-- `beta` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_beta {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).beta = st.beta := rfl
/-- `mu` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_mu {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).mu = st.mu := rfl
/-- `sigma` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_sigma {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).sigma = st.sigma := rfl
/-- `gamma` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_gamma {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).gamma = st.gamma := rfl
/-- `nu` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_nu {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).nu = st.nu := rfl
/-- `alpha` field of `UnprecondState.ofPipePRCG`. -/
@[simp] theorem UnprecondState.ofPipePRCG_alpha {n : ℕ} (st : PipePRCGState n) :
    (UnprecondState.ofPipePRCG st).alpha = st.alpha := rfl

/-- Rolling five-iteration state window holding iterations `k, k-1, k-2, k-3, k-4`. -/
@[ext]
structure HistoryWindow (n : ℕ) where
  /-- State at iteration `k`. -/
  curr : UnprecondState n
  /-- State at iteration `k - 1`. -/
  prev1 : UnprecondState n
  /-- State at iteration `k - 2`. -/
  prev2 : UnprecondState n
  /-- State at iteration `k - 3`. -/
  prev3 : UnprecondState n
  /-- State at iteration `k - 4`. -/
  prev4 : UnprecondState n

/-- Shift a `HistoryWindow` forward by one step with new state `next`. -/
def HistoryWindow.push {n : ℕ} (h : HistoryWindow n) (next : UnprecondState n) :
    HistoryWindow n where
  curr := next
  prev1 := h.curr
  prev2 := h.prev1
  prev3 := h.prev2
  prev4 := h.prev3

/-- Definitional expansion of `HistoryWindow.push`. -/
theorem HistoryWindow.push_def {n : ℕ} (h : HistoryWindow n) (next : UnprecondState n) :
    h.push next =
      { curr := next, prev1 := h.curr, prev2 := h.prev1, prev3 := h.prev2, prev4 := h.prev3 } :=
  rfl

/-- `curr` field of `HistoryWindow.push`. -/
@[simp] theorem HistoryWindow.push_curr {n : ℕ} (h : HistoryWindow n) (next : UnprecondState n) :
    (h.push next).curr = next := rfl
/-- `prev1` field of `HistoryWindow.push`. -/
@[simp] theorem HistoryWindow.push_prev1 {n : ℕ} (h : HistoryWindow n)
    (next : UnprecondState n) : (h.push next).prev1 = h.curr := rfl
/-- `prev2` field of `HistoryWindow.push`. -/
@[simp] theorem HistoryWindow.push_prev2 {n : ℕ} (h : HistoryWindow n)
    (next : UnprecondState n) : (h.push next).prev2 = h.prev1 := rfl
/-- `prev3` field of `HistoryWindow.push`. -/
@[simp] theorem HistoryWindow.push_prev3 {n : ℕ} (h : HistoryWindow n)
    (next : UnprecondState n) : (h.push next).prev3 = h.prev2 := rfl
/-- `prev4` field of `HistoryWindow.push`. -/
@[simp] theorem HistoryWindow.push_prev4 {n : ℕ} (h : HistoryWindow n)
    (next : UnprecondState n) : (h.push next).prev4 = h.prev3 := rfl

/-- Rollback procedure `Recover`: restores `curr := h.prev3` and `prev1 := h.prev4` while leaving
`prev2, prev3, prev4` unchanged. -/
def recoverWindow {n : ℕ} (h : HistoryWindow n) : HistoryWindow n where
  curr := h.prev3
  prev1 := h.prev4
  prev2 := h.prev2
  prev3 := h.prev3
  prev4 := h.prev4

/-- Definitional expansion of `recoverWindow`. -/
theorem recoverWindow_def {n : ℕ} (h : HistoryWindow n) :
    recoverWindow h =
      { curr := h.prev3, prev1 := h.prev4, prev2 := h.prev2, prev3 := h.prev3,
        prev4 := h.prev4 } := rfl

/-- `recoverWindow` restores `curr` from `prev3`. -/
@[simp] theorem recoverWindow_curr {n : ℕ} (h : HistoryWindow n) :
    (recoverWindow h).curr = h.prev3 := rfl

/-- `recoverWindow` restores `prev1` from `prev4`. -/
@[simp] theorem recoverWindow_prev1 {n : ℕ} (h : HistoryWindow n) :
    (recoverWindow h).prev1 = h.prev4 := rfl

/-- `recoverWindow` leaves `prev2` unchanged. -/
@[simp] theorem recoverWindow_prev2 {n : ℕ} (h : HistoryWindow n) :
    (recoverWindow h).prev2 = h.prev2 := rfl

/-- `recoverWindow` leaves `prev3` unchanged. -/
@[simp] theorem recoverWindow_prev3 {n : ℕ} (h : HistoryWindow n) :
    (recoverWindow h).prev3 = h.prev3 := rfl

/-- `recoverWindow` leaves `prev4` unchanged. -/
@[simp] theorem recoverWindow_prev4 {n : ℕ} (h : HistoryWindow n) :
    (recoverWindow h).prev4 = h.prev4 := rfl

/-- Double-modular-redundancy update for `x_k`: evaluates two independent floating-point AXPY
computations `x` and `xHat`, returning `x` if they agree and `retry` otherwise. -/
noncomputable def xRedundancyStep {n : ℕ} (xPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (pPrev : EuclideanSpace ℝ (Fin n)) (δx₁ δx₂ δxh₁ δxh₂ : Fin n → ℝ)
    (retry : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  let x := flAxpy xPrev αPrev pPrev δx₁ δx₂
  let xHat := flAxpy xPrev αPrev pPrev δxh₁ δxh₂
  exact if x = xHat then x else retry

/-- Definitional expansion of `xRedundancyStep`. -/
theorem xRedundancyStep_def {n : ℕ} (xPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (pPrev : EuclideanSpace ℝ (Fin n)) (δx₁ δx₂ δxh₁ δxh₂ : Fin n → ℝ)
    (retry : EuclideanSpace ℝ (Fin n)) :
    xRedundancyStep xPrev αPrev pPrev δx₁ δx₂ δxh₁ δxh₂ retry =
      by
        classical
        let x := flAxpy xPrev αPrev pPrev δx₁ δx₂
        let xHat := flAxpy xPrev αPrev pPrev δxh₁ δxh₂
        exact if x = xHat then x else retry := rfl

/-- When the redundant AXPY computations agree (`x = xHat`), `xRedundancyStep` accepts `x`. -/
theorem xRedundancyStep_eq_of_eq {n : ℕ} (xPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (pPrev : EuclideanSpace ℝ (Fin n)) (δx₁ δx₂ δxh₁ δxh₂ : Fin n → ℝ)
    (retry : EuclideanSpace ℝ (Fin n))
    (h : flAxpy xPrev αPrev pPrev δx₁ δx₂ = flAxpy xPrev αPrev pPrev δxh₁ δxh₂) :
    xRedundancyStep xPrev αPrev pPrev δx₁ δx₂ δxh₁ δxh₂ retry =
      flAxpy xPrev αPrev pPrev δx₁ δx₂ := by
  rw [xRedundancyStep_def]
  dsimp only
  split_ifs
  rfl

/-- When a silent error causes the redundant AXPY computations to disagree (`x ≠ xHat`),
`xRedundancyStep` falls back to `retry`. -/
theorem xRedundancyStep_retry_of_ne {n : ℕ} (xPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (pPrev : EuclideanSpace ℝ (Fin n)) (δx₁ δx₂ δxh₁ δxh₂ : Fin n → ℝ)
    (retry : EuclideanSpace ℝ (Fin n))
    (h : flAxpy xPrev αPrev pPrev δx₁ δx₂ ≠ flAxpy xPrev αPrev pPrev δxh₁ δxh₂) :
    xRedundancyStep xPrev αPrev pPrev δx₁ δx₂ δxh₁ δxh₂ retry = retry := by
  rw [xRedundancyStep_def]
  dsimp only
  split_ifs with heq
  · exact absurd heq h
  · rfl

/-- State of `FT-Pipe-PR-CG` tracking iteration index, five-step history window, set of
corrected iterations, and relative `μ`-gap/bound difference threshold. -/
@[ext]
structure FTState (n : ℕ) where
  /-- Current iteration index `k`. -/
  iter : ℕ
  /-- Five-step history window for rollback recovery. -/
  history : HistoryWindow n
  /-- Set of iteration indices already marked as corrected. -/
  correctedIters : Finset ℕ
  /-- Threshold `T` for the relative `μ`-gap/bound difference criterion. -/
  threshold : ℝ

/-- Advance `FTState` by one iteration step with next state `next`. -/
def ftAdvance {n : ℕ} (st : FTState n) (next : UnprecondState n) : FTState n where
  iter := st.iter + 1
  history := st.history.push next
  correctedIters := st.correctedIters
  threshold := st.threshold

/-- Definitional expansion of `ftAdvance`. -/
theorem ftAdvance_def {n : ℕ} (st : FTState n) (next : UnprecondState n) :
    ftAdvance st next =
      { iter := st.iter + 1, history := st.history.push next,
        correctedIters := st.correctedIters, threshold := st.threshold } := rfl

/-- `iter` field of `ftAdvance`. -/
@[simp] theorem ftAdvance_iter {n : ℕ} (st : FTState n) (next : UnprecondState n) :
    (ftAdvance st next).iter = st.iter + 1 := rfl
/-- `history` field of `ftAdvance`. -/
@[simp] theorem ftAdvance_history {n : ℕ} (st : FTState n) (next : UnprecondState n) :
    (ftAdvance st next).history = st.history.push next := rfl
/-- `correctedIters` field of `ftAdvance`. -/
@[simp] theorem ftAdvance_correctedIters {n : ℕ} (st : FTState n) (next : UnprecondState n) :
    (ftAdvance st next).correctedIters = st.correctedIters := rfl
/-- `threshold` field of `ftAdvance`. -/
@[simp] theorem ftAdvance_threshold {n : ℕ} (st : FTState n) (next : UnprecondState n) :
    (ftAdvance st next).threshold = st.threshold := rfl

/-- Detection and rollback evaluation step of `FT-Pipe-PR-CG`: if `DetectionAlarm` holds at an
unmarked iteration `st.iter ∉ st.correctedIters`, restores `recoverWindow st.history`, inserts
`st.iter` into `correctedIters`, and rolls `iter` back to `st.iter - 3`; otherwise returns `st`
unchanged. -/
noncomputable def ftEvaluateAndRecover {n : ℕ} (st : FTState n)
    (Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ) : FTState n := by
  classical
  exact if DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold ∧
      st.iter ∉ st.correctedIters then
    { iter := st.iter - 3
      history := recoverWindow st.history
      correctedIters := insert st.iter st.correctedIters
      threshold := st.threshold }
  else
    st

/-- Definitional expansion of `ftEvaluateAndRecover`. -/
theorem ftEvaluateAndRecover_def {n : ℕ} (st : FTState n)
    (Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ) :
    ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ =
      by
        classical
        exact if DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold ∧
            st.iter ∉ st.correctedIters then
          { iter := st.iter - 3
            history := recoverWindow st.history
            correctedIters := insert st.iter st.correctedIters
            threshold := st.threshold }
        else
          st := rfl

/-- When no detection alarm is raised, `ftEvaluateAndRecover` leaves `st` unchanged. -/
theorem ftEvaluateAndRecover_of_not_alarm {n : ℕ} (st : FTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ}
    (hNo : ¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold) :
    ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ = st := by
  rw [ftEvaluateAndRecover_def]
  split_ifs with h
  · exact absurd h.1 hNo
  · rfl

/-- When an alarm triggers at an unmarked iteration `st.iter ≥ 3`, `ftEvaluateAndRecover`
restores `history.curr = st.history.prev3` and `history.prev1 = st.history.prev4`, resets
`iter = st.iter - 3` (with `iter + 3 = st.iter`), and marks `st.iter` in `correctedIters`. -/
theorem ftEvaluateAndRecover_restores_clean_state {n : ℕ} (st : FTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ}
    (hAlarm : DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold)
    (hUnmarked : st.iter ∉ st.correctedIters) (hIter : 3 ≤ st.iter) :
    let st' := ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ
    st'.history.curr = st.history.prev3 ∧
      st'.history.prev1 = st.history.prev4 ∧
      st'.iter = st.iter - 3 ∧
      st'.iter + 3 = st.iter ∧
      st.iter ∈ st'.correctedIters := by
  rw [ftEvaluateAndRecover_def]
  split_ifs with h
  · exact ⟨rfl, rfl, rfl, Nat.sub_add_cancel hIter, Finset.mem_insert_self _ _⟩
  · exact absurd ⟨hAlarm, hUnmarked⟩ h

/-- If `st.iter ∈ st.correctedIters`, `ftEvaluateAndRecover` leaves `st` (hence both `history`
and `iter`) unchanged, preventing repeated rollback at the same iteration. -/
theorem ftEvaluateAndRecover_no_repeat_of_mem {n : ℕ} (st : FTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ} (hMem : st.iter ∈ st.correctedIters) :
    ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ = st ∧
      (ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ).history = st.history ∧
      (ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ).iter = st.iter := by
  have heq : ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ = st := by
    rw [ftEvaluateAndRecover_def]
    split_ifs with h
    · exact absurd hMem h.2
    · rfl
  exact ⟨heq, congrArg FTState.history heq, congrArg FTState.iter heq⟩

/-- After an alarm triggers rollback at an unmarked iteration `st.iter ≥ 3`, advancing three
steps returns `iter` to `st.iter`, which is now marked in `correctedIters`, so calling
`ftEvaluateAndRecover` again does not repeat the rollback. -/
theorem ftEvaluateAndRecover_after_three_advances_no_repeat {n : ℕ} (st : FTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ}
    (hAlarm : DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold)
    (hUnmarked : st.iter ∉ st.correctedIters) (hIter : 3 ≤ st.iter)
    (s₁ s₂ s₃ : UnprecondState n)
    (Δν' Bν' ΔwPrev' BwPrev' Δμ' Bμ' : ℝ) :
    let st₀ := ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ
    let st₃ := ftAdvance (ftAdvance (ftAdvance st₀ s₁) s₂) s₃
    st₃.iter = st.iter ∧
      ftEvaluateAndRecover st₃ Δν' Bν' ΔwPrev' BwPrev' Δμ' Bμ' = st₃ := by
  have hrec := ftEvaluateAndRecover_restores_clean_state st hAlarm hUnmarked hIter
  dsimp only at hrec ⊢
  have hiter3 : (ftAdvance (ftAdvance (ftAdvance
      (ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ) s₁) s₂) s₃).iter = st.iter := by
    simp only [ftAdvance_iter]
    omega
  have hmem3 : (ftAdvance (ftAdvance (ftAdvance
      (ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ) s₁) s₂) s₃).iter ∈
      (ftAdvance (ftAdvance (ftAdvance
      (ftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ) s₁) s₂) s₃).correctedIters := by
    rw [hiter3, ftAdvance_correctedIters, ftAdvance_correctedIters, ftAdvance_correctedIters]
    exact hrec.2.2.2.2
  exact ⟨hiter3, (ftEvaluateAndRecover_no_repeat_of_mem _ hmem3).1⟩

end FaultTolerantRecovery

/-! ### Adaptive AFT-Pipe-PR-CG and termination of false-positive adaptations -/

section AdaptiveFaultTolerant

/-- State of `AFT-Pipe-PR-CG` tracking iteration index, five-step history window, current
threshold `T`, and multiplicative adaptation factor `a`. -/
@[ext]
structure AFTState (n : ℕ) where
  /-- Current iteration index `k`. -/
  iter : ℕ
  /-- Five-step history window for rollback recovery. -/
  history : HistoryWindow n
  /-- Current relative `μ`-gap/bound difference threshold `T`. -/
  threshold : ℝ
  /-- Multiplicative adaptation factor `a ∈ (0, 1)`. -/
  adaptFactor : ℝ

/-- Advance `AFTState` by one iteration step with next state `next`. -/
def aftAdvance {n : ℕ} (st : AFTState n) (next : UnprecondState n) : AFTState n where
  iter := st.iter + 1
  history := st.history.push next
  threshold := st.threshold
  adaptFactor := st.adaptFactor

/-- Definitional expansion of `aftAdvance`. -/
theorem aftAdvance_def {n : ℕ} (st : AFTState n) (next : UnprecondState n) :
    aftAdvance st next =
      { iter := st.iter + 1, history := st.history.push next,
        threshold := st.threshold, adaptFactor := st.adaptFactor } := rfl

/-- `iter` field of `aftAdvance`. -/
@[simp] theorem aftAdvance_iter {n : ℕ} (st : AFTState n) (next : UnprecondState n) :
    (aftAdvance st next).iter = st.iter + 1 := rfl
/-- `history` field of `aftAdvance`. -/
@[simp] theorem aftAdvance_history {n : ℕ} (st : AFTState n) (next : UnprecondState n) :
    (aftAdvance st next).history = st.history.push next := rfl
/-- `threshold` field of `aftAdvance`. -/
@[simp] theorem aftAdvance_threshold {n : ℕ} (st : AFTState n) (next : UnprecondState n) :
    (aftAdvance st next).threshold = st.threshold := rfl
/-- `adaptFactor` field of `aftAdvance`. -/
@[simp] theorem aftAdvance_adaptFactor {n : ℕ} (st : AFTState n) (next : UnprecondState n) :
    (aftAdvance st next).adaptFactor = st.adaptFactor := rfl

/-- Detection, threshold adaptation, and rollback step of `AFT-Pipe-PR-CG`: when `DetectionAlarm`
holds, scales `threshold` by `adaptFactor` if `relMuDiff Δμ Bμ < st.threshold`, restores
`recoverWindow st.history`, and rolls `iter` back to `st.iter - 3`; otherwise leaves `st`
unchanged. -/
noncomputable def aftEvaluateAndRecover {n : ℕ} (st : AFTState n)
    (Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ) : AFTState n := by
  classical
  exact if DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold then
    { iter := st.iter - 3
      history := recoverWindow st.history
      threshold := if relMuDiff Δμ Bμ < st.threshold
        then st.adaptFactor * st.threshold
        else st.threshold
      adaptFactor := st.adaptFactor }
  else
    st

/-- Definitional expansion of `aftEvaluateAndRecover`. -/
theorem aftEvaluateAndRecover_def {n : ℕ} (st : AFTState n)
    (Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ) :
    aftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ =
      by
        classical
        exact if DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold then
          { iter := st.iter - 3
            history := recoverWindow st.history
            threshold := if relMuDiff Δμ Bμ < st.threshold
              then st.adaptFactor * st.threshold
              else st.threshold
            adaptFactor := st.adaptFactor }
        else
          st := rfl

/-- When no detection alarm is raised, `aftEvaluateAndRecover` leaves `st` unchanged. -/
theorem aftEvaluateAndRecover_of_not_alarm {n : ℕ} (st : AFTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ}
    (hNo : ¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold) :
    aftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ = st := by
  rw [aftEvaluateAndRecover_def]
  split_ifs
  rfl

/-- When an alarm triggers, `aftEvaluateAndRecover` rolls back `history` and `iter` while
preserving `adaptFactor`. -/
theorem aftEvaluateAndRecover_of_alarm {n : ℕ} (st : AFTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ}
    (hAlarm : DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ st.threshold) :
    let st' := aftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ
    st'.history = recoverWindow st.history ∧
      st'.iter = st.iter - 3 ∧
      st'.adaptFactor = st.adaptFactor := by
  rw [aftEvaluateAndRecover_def]
  split_ifs
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- When an alarm is raised and the relative `μ`-gap/bound difference lies below `st.threshold`,
`aftEvaluateAndRecover` multiplies `threshold` by `st.adaptFactor`. -/
theorem aftEvaluateAndRecover_threshold_of_relMuDiff_lt {n : ℕ} (st : AFTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ} (hRel : relMuDiff Δμ Bμ < st.threshold) :
    (aftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ).threshold =
      st.adaptFactor * st.threshold := by
  have hAlarm := detectionAlarm_of_relMuDiff_lt (Δν := Δν) (Bν := Bν)
    (ΔwPrev := ΔwPrev) (BwPrev := BwPrev) hRel
  rw [aftEvaluateAndRecover_def]
  split_ifs
  rfl

/-- When an alarm is raised solely by bound violations (`st.threshold ≤ relMuDiff Δμ Bμ`),
`aftEvaluateAndRecover` leaves `threshold` unchanged. -/
theorem aftEvaluateAndRecover_threshold_of_le_relMuDiff {n : ℕ} (st : AFTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ} (hLe : st.threshold ≤ relMuDiff Δμ Bμ) :
    (aftEvaluateAndRecover st Δν Bν ΔwPrev BwPrev Δμ Bμ).threshold = st.threshold := by
  rw [aftEvaluateAndRecover_def]
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.mpr hLe)
  · rfl
  · rfl

/-- Geometric decay strictly below any positive target: if `0 ≤ a < 1`, `0 < T₀`, and `0 < r`,
there exists `N : ℕ` with `a ^ N * T₀ < r`. -/
theorem exists_pow_mul_lt_of_lt_one {a T₀ r : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hT : 0 < T₀) (hr : 0 < r) :
    ∃ N : ℕ, a ^ N * T₀ < r := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  obtain ⟨N, hN⟩ := (ht.eventually (Iio_mem_nhds (div_pos hr hT))).exists
  exact ⟨N, (lt_div_iff₀ hT).mp hN⟩

/-- Geometric decay below or equal to any positive target: if `0 ≤ a < 1`, `0 < T₀`, and
`0 < r`, there exists `N : ℕ` with `a ^ N * T₀ ≤ r`. -/
theorem exists_pow_mul_le_of_lt_one {a T₀ r : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hT : 0 < T₀) (hr : 0 < r) :
    ∃ N : ℕ, a ^ N * T₀ ≤ r := by
  obtain ⟨N, hN⟩ := exists_pow_mul_lt_of_lt_one ha0 ha1 hT hr
  exact ⟨N, hN.le⟩

/-- Finite termination of false-positive adaptive recoveries: if no bound violation occurs
(`Δν ≤ Bν`, `ΔwPrev ≤ BwPrev`, `Δμ ≤ Bμ`), `0 < Bμ`, `Δμ ≠ Bμ`, `0 ≤ st.adaptFactor < 1`, and
`0 < st.threshold`, then there exists `N : ℕ` such that for
`T_N = st.adaptFactor ^ N * st.threshold`, `¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ T_N`. -/
theorem aft_false_positive_terminates {n : ℕ} (st : AFTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ}
    (hν : Δν ≤ Bν) (hw : ΔwPrev ≤ BwPrev) (hμ : Δμ ≤ Bμ)
    (hBμ : 0 < Bμ) (hne : Δμ ≠ Bμ)
    (ha0 : 0 ≤ st.adaptFactor) (ha1 : st.adaptFactor < 1) (hT : 0 < st.threshold) :
    ∃ N : ℕ, ¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ
      (st.adaptFactor ^ N * st.threshold) := by
  have hrel : 0 < relMuDiff Δμ Bμ := relMuDiff_pos_of_ne hBμ hne
  obtain ⟨N, hN⟩ := exists_pow_mul_lt_of_lt_one ha0 ha1 hT hrel
  refine ⟨N, ?_⟩
  rw [detectionAlarm_iff_relMuDiff_of_le hν hw hμ, not_lt]
  exact hN.le

/-- Operational stabilization under iterated `aftEvaluateAndRecover`: under the hypotheses of
`aft_false_positive_terminates`, iterating `aftEvaluateAndRecover · Δν Bν ΔwPrev BwPrev Δμ Bμ`
reaches a fixed point with no alarm in finitely many steps. -/
theorem aftEvaluateAndRecover_iter_stabilizes {n : ℕ} (st : AFTState n)
    {Δν Bν ΔwPrev BwPrev Δμ Bμ : ℝ}
    (hν : Δν ≤ Bν) (hw : ΔwPrev ≤ BwPrev) (hμ : Δμ ≤ Bμ)
    (hBμ : 0 < Bμ) (hne : Δμ ≠ Bμ)
    (ha0 : 0 ≤ st.adaptFactor) (ha1 : st.adaptFactor < 1) (hT : 0 < st.threshold) :
    let step : AFTState n → AFTState n :=
      fun s ↦ aftEvaluateAndRecover s Δν Bν ΔwPrev BwPrev Δμ Bμ
    ∃ N : ℕ, ¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ (step^[N] st).threshold ∧
      step (step^[N] st) = step^[N] st := by
  intro step
  obtain ⟨N, hN⟩ := aft_false_positive_terminates st hν hw hμ hBμ hne ha0 ha1 hT
  have hinv : ∀ k : ℕ,
      ¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ (step^[k] st).threshold ∨
        ((step^[k] st).threshold = st.adaptFactor ^ k * st.threshold ∧
          (step^[k] st).adaptFactor = st.adaptFactor) := by
    intro k
    induction k with
    | zero =>
      right
      simp
    | succ k ih =>
      rcases ih with hNo | ⟨hth, haf⟩
      · left
        have heq : step (step^[k] st) = step^[k] st :=
          aftEvaluateAndRecover_of_not_alarm _ hNo
        rwa [Function.iterate_succ_apply', heq]
      · by_cases hAlarm : DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ (step^[k] st).threshold
        · right
          have hrel : relMuDiff Δμ Bμ < (step^[k] st).threshold :=
            (detectionAlarm_iff_relMuDiff_of_le hν hw hμ).mp hAlarm
          have hth' : (step^[k + 1] st).threshold =
              (step^[k] st).adaptFactor * (step^[k] st).threshold := by
            rw [Function.iterate_succ_apply']
            exact aftEvaluateAndRecover_threshold_of_relMuDiff_lt (step^[k] st) hrel
          have haf' : (step^[k + 1] st).adaptFactor = (step^[k] st).adaptFactor := by
            rw [Function.iterate_succ_apply']
            exact (aftEvaluateAndRecover_of_alarm (step^[k] st) hAlarm).2.2
          refine ⟨?_, haf'.trans haf⟩
          rw [hth', haf, hth, pow_succ']
          ring
        · left
          have heq : step (step^[k] st) = step^[k] st :=
            aftEvaluateAndRecover_of_not_alarm _ hAlarm
          rwa [Function.iterate_succ_apply', heq]
  have hNNo : ¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ (step^[N] st).threshold := by
    rcases hinv N with hNo | ⟨hth, _⟩
    · exact hNo
    · rwa [hth]
  exact ⟨N, hNNo, aftEvaluateAndRecover_of_not_alarm _ hNNo⟩

end AdaptiveFaultTolerant

/-! ### End-to-end joint intended-domain witness -/

section EndToEndWitness

private lemma flInner_fin_two_ft (x y : EuclideanSpace ℝ (Fin 2)) (δ η : Fin 2 → ℝ) :
    flInner x y δ η =
      (x.ofLp 0 * y.ofLp 0 * (1 + δ 0) + x.ofLp 1 * y.ofLp 1 * (1 + δ 1)) * (1 + η 1) := by
  rw [flInner_def, FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ]
  have hinit : Fin.init (fun i : Fin 2 ↦ x.ofLp i * y.ofLp i * (1 + δ i)) =
      fun _ : Fin 1 ↦ x.ofLp 0 * y.ofLp 0 * (1 + δ 0) := by
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
  rw [hinit, FloatingPoint.flSum_one]; rfl

private lemma witnessA_posDef :
    (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hAsym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hAsym)
    fun v hv ↦ ?_
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  have hcalc : star v ⬝ᵥ (A *ᵥ v) = (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_apply]
    change v 0 * (A 0 0 * v 0 + A 0 1 * v 1) + v 1 * (A 1 0 * v 0 + A 1 1 * v 1) =
      (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2
    rw [show A 0 0 = 2 from rfl, show A 0 1 = 1 from rfl,
      show A 1 0 = 1 from rfl, show A 1 1 = 2 from rfl]
    ring
  rw [hcalc]
  rcases hv' with h0 | h1 <;> positivity

private lemma witnessM_posDef :
    (Matrix.diagonal ![(2 : ℝ), 1]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hMsym : M.IsSymm := Matrix.isSymm_diagonal ![2, 1]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hMsym)
    fun v hv ↦ ?_
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  have hcalc : star v ⬝ᵥ (M *ᵥ v) = 2 * (v 0) ^ 2 + (v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec_apply]
    change v 0 * (M 0 0 * v 0 + M 0 1 * v 1) + v 1 * (M 1 0 * v 0 + M 1 1 * v 1) =
      2 * v 0 ^ 2 + v 1 ^ 2
    rw [show M 0 0 = 2 from rfl, show M 0 1 = 0 from rfl,
      show M 1 0 = 0 from rfl, show M 1 1 = 1 from rfl]
    ring
  rw [hcalc]
  rcases hv' with h0 | h1 <;> positivity

private lemma witnessA_opNorm_ge_two :
    2 ≤ ‖(Matrix.of ![![(2 : ℝ), 1], ![1, 2]])‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv : ‖v‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]
  have hAv_sq : ‖A.toEuclideanLin v‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [A, v, Matrix.toLpLin_apply]; norm_num
  have hAv_ge : 2 ≤ ‖A.toEuclideanLin v‖ :=
    (abs_le_of_sq_le_sq' (by linarith : (2 : ℝ) ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2)
      (norm_nonneg _)).2
  have hle : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
    have h := A.l2_opNorm_mulVec v
    have heq : (EuclideanSpace.equiv (Fin 2) ℝ).symm (A.mulVec v.ofLp) =
        A.toEuclideanLin v := rfl
    rwa [heq] at h
  rw [hv, mul_one] at hle
  exact hAv_ge.trans hle

private lemma norm_sq_toLp_fin_two (x y : ℝ) :
    ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma norm_toLp_fin_two_eq_of_sq {x y c : ℝ} (hc : 0 ≤ c) (hxy : x ^ 2 + y ^ 2 = c ^ 2) :
    ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  have hsq : ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 := by
    rw [norm_sq_toLp_fin_two, hxy]
  nlinarith only [hsq, hc, norm_nonneg (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_toLp_fin_two_lt_quarter (x y : ℝ) (hx : |x| ≤ 1 / 16) (hy : |y| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ < 1 / 4 := by
  have hx2 : x ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 : y ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hsq : ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [norm_sq_toLp_fin_two]; linarith
  nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))]

private lemma witness_flMatVec_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let δw₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 8
    flMatVec A (WithLp.toLp 2 ![0, -(1 / 2)]) δw₂ 0 =
      WithLp.toLp 2 ![-(9 / 16), -(9 / 8)] := by
  intro A δw₂
  have hrow : ∀ i : Fin 2, (flMatVec A (WithLp.toLp 2 ![0, -(1 / 2)]) δw₂ 0).ofLp i =
      A i 1 * (-(1 / 2)) * (9 / 8) := by
    intro i
    have hsupp : rowSupport A i = Finset.univ := by
      ext j; fin_cases i <;> fin_cases j <;> simp [A]
    have hcard : (rowSupport A i).card = 2 := by rw [hsupp, Finset.card_univ, Fintype.card_fin]
    have hlt : ((rowSupport A i).orderEmbOfFin rfl ⟨0, by omega⟩ : Fin 2) <
        ((rowSupport A i).orderEmbOfFin rfl ⟨1, by omega⟩ : Fin 2) :=
      ((rowSupport A i).orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
    have he0 : ((rowSupport A i).orderEmbOfFin rfl ⟨0, by omega⟩ : Fin 2) = 0 := by omega
    have he1 : ((rowSupport A i).orderEmbOfFin rfl ⟨1, by omega⟩ : Fin 2) = 1 := by omega
    have hdot2 : ∀ {c : ℕ} (hc2 : c = 2) (g₁ g₂ g₃ g₄ : Fin c → ℝ) (h0 : 0 < c) (h1 : 1 < c)
        (a₀ a₁ : ℝ), g₁ ⟨0, h0⟩ = a₀ → g₁ ⟨1, h1⟩ = a₁ →
        g₂ ⟨0, h0⟩ = 0 → g₂ ⟨1, h1⟩ = -(1 / 2) → g₃ ⟨1, h1⟩ = 1 / 8 → g₄ ⟨1, h1⟩ = 0 →
        FloatingPoint.flDot g₁ g₂ g₃ g₄ = a₁ * (-(1 / 2)) * (9 / 8) := by
      intro c hc2 g₁ g₂ g₃ g₄ h0 h1 a₀ a₁ ha0 ha1 hb0 hb1 hc1 hd1
      subst hc2
      rw [FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ]
      have hinit : Fin.init (fun k : Fin 2 ↦ g₁ k * g₂ k * (1 + g₃ k)) =
          fun _ : Fin 1 ↦ (0 : ℝ) := by
        ext j; fin_cases j
        change g₁ ⟨0, h0⟩ * g₂ ⟨0, h0⟩ * (1 + g₃ ⟨0, h0⟩) = 0
        rw [hb0]; ring
      rw [hinit, FloatingPoint.flSum_one]
      change ((0 : ℝ) + g₁ ⟨1, h1⟩ * g₂ ⟨1, h1⟩ * (1 + g₃ ⟨1, h1⟩)) *
        (1 + g₄ ⟨1, h1⟩) = a₁ * (-(1 / 2)) * (9 / 8)
      rw [ha1, hb1, hc1, hd1]; ring
    rw [flMatVec_apply]; dsimp only
    exact hdot2 hcard _ _ _ _ (by omega) (by omega) (A i 0) (A i 1)
      (congrArg (A i) he0) (congrArg (A i) he1)
      ((congrArg (WithLp.toLp 2 ![0, -(1 / 2)] : EuclideanSpace ℝ (Fin 2)).ofLp he0).trans rfl)
      ((congrArg (WithLp.toLp 2 ![0, -(1 / 2)] : EuclideanSpace ℝ (Fin 2)).ofLp he1).trans rfl)
      rfl rfl
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> rw [hrow] <;> norm_num [A]

/-- End-to-end joint intended-domain witness on `Fin 2` uniting `ExactArithmetic`,
`VectorRounding`, `NuMuGapBounds`, `WGapBounds`, and `FaultTolerant`:
on `A = ![![2, 1], ![1, 2]]`, `M = diagonal ![2, 1]`, `b = ![1, 0]`, `x₀ = 0`, `ε = 1 / 8`,
`a = 1 / 2`, and `T₀ = 1`, the exact `Pipe-PR-CG` run has `r_1 ≠ 0` and vanishing `ν`/`w`/`μ`
gaps; a concrete finite-precision step satisfies all three gap bounds and untainted
normalization `relMuDiff Δμ Bμ ≤ 1`; injecting a corrupted `ν'` exceeding `Bν` raises
`DetectionAlarm`, triggers `ftEvaluateAndRecover` to restore `prev3`/`prev4` and roll back `iter`,
and `aft_false_positive_terminates` applies to `(a, T₀) = (1 / 2, 1)`. -/
theorem exists_endToEnd_pipePRCG_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let ε : ℝ := 1 / 8
    let a : ℝ := 1 / 2
    let T₀ : ℝ := 1
    A.PosDef ∧ M.PosDef ∧ A 0 1 ≠ 0 ∧ M ≠ 1 ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      (pipePRCGRun A M b x₀ 1).r ≠ 0 ∧
      nuGap (pipePRCGRun A M b x₀ 1).nu (pipePRCGRun A M b x₀ 1).nuPrime = 0 ∧
      wGap (pipePRCGRun A M b x₀ 1).w (pipePRCGRun A M b x₀ 1).wPrime = 0 ∧
      muGap (pipePRCGRun A M b x₀ 1).mu (pipePRCGRun A M b x₀ 1).sigma = 0 ∧
      ∃ (δνC δμ : Fin 2 → ℝ) (δw₂ : Fin 2 → Fin 2 → ℝ) (ν'Corrupt : ℝ)
        (ft : FTState 2) (aft : AFTState 2),
        (∀ i, |δνC i| ≤ ε ∧ |δμ i| ≤ ε) ∧ (∀ i j, |δw₂ i j| ≤ ε) ∧
        let st₀ := pipePRCGRun A M b x₀ 0
        let st₁ := pipePRCGRun A M b x₀ 1
        let rPrev := st₀.r
        let rTildePrev := st₀.rTilde
        let sPrev := st₀.s
        let sTildePrev := st₀.sTilde
        let pPrev := st₀.p
        let αPrev := st₀.alpha
        let βCurr := st₁.beta
        let sCurr := st₁.s
        let rCurr := flAxpySub rPrev αPrev sPrev 0 0
        let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev 0 0
        let νPrevU := flInner rPrev rPrev 0 0
        let σPrevU := flInner rPrev sPrev 0 0
        let γPrevU := flInner sPrev sPrev 0 0
        let νCurrU := flInner rCurr rCurr δνC 0
        let νCurrPrimeU := flNuPrimeUnprecond νPrevU αPrev σPrevU γPrevU 0 0 0 0 0 0
        let Δν := nuGap νCurrU νCurrPrimeU
        let Bν := nuGapBound 2 ε ‖rPrev‖ ‖rCurr‖
        let νPrevP := flInner rTildePrev rPrev 0 0
        let σPrevP := flInner rTildePrev sPrev 0 0
        let φPrevP := flInner sTildePrev rPrev 0 0
        let γPrevP := flInner sTildePrev sPrev 0 0
        let νCurrP := flInner rTildeCurr rCurr δνC 0
        let νCurrPrimeP := flNuPrimePrecond νPrevP αPrev σPrevP φPrevP γPrevP 0 0 0 0 0 0 0
        let wPrev := flMatVec A rTildePrev 0 0
        let uPrev := flMatVec A sTildePrev 0 0
        let wCurr := flMatVec A rTildeCurr δw₂ 0
        let wCurrPrime := flAxpySub wPrev αPrev uPrev 0 0
        let ΔwPrev := wGap wCurr wCurrPrime
        let BwPrev := wGapBound ((2 : ℝ) * Real.sqrt 2) ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr‖
        let pCurr := flAxpy rTildeCurr βCurr pPrev 0 0
        let μCurr := flInner pCurr sCurr δμ 0
        let σCurr := flInner rTildeCurr sCurr 0 0
        let Δμ := muGap μCurr σCurr
        let Bμ := muGapBound 2 ε βCurr ⟪pPrev, sCurr⟫_ℝ ‖rTildeCurr‖ ‖sCurr‖ ‖pPrev‖ ‖pCurr‖
        0 < Δν ∧ Δν ≤ Bν ∧
        Δν ≤ Bν + nuGapUnprecondRemCoeff 2 * (‖rPrev‖ ^ 2 + ‖rCurr‖ ^ 2) * ε ^ 2 ∧
        nuGap νCurrP νCurrPrimeP ≤
          nuGapBoundPrecond 2 ε ‖rPrev‖ ‖rTildePrev‖ ‖rCurr‖ ‖rTildeCurr‖ +
            nuGapPrecondRemCoeff 2 *
              (‖rPrev‖ ^ 2 + ‖rTildePrev‖ ^ 2 + ‖rCurr‖ ^ 2 + ‖rTildeCurr‖ ^ 2) * ε ^ 2 ∧
        0 < ΔwPrev ∧ ΔwPrev ≤ BwPrev ∧
        ΔwPrev ≤ BwPrev + wGapQuadCoeff 2 2 * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 ∧
        0 < Δμ ∧ 0 < Bμ ∧ Δμ ≤ Bμ ∧
        Δμ ≤ Bμ + (|βCurr| * ‖pPrev‖ +
          FloatingPoint.binomQuadCoeff 2 ε * (‖pCurr‖ + ‖rTildeCurr‖)) * ‖sCurr‖ * ε ^ 2 ∧
        relMuDiff Δμ Bμ ≤ 1 ∧
        Bν < nuGap νCurrU ν'Corrupt ∧
        DetectionAlarm (nuGap νCurrU ν'Corrupt) Bν ΔwPrev BwPrev Δμ Bμ T₀ ∧
        ft.iter = 4 ∧ ft.correctedIters = ∅ ∧ ft.threshold = T₀ ∧
        ft.history.prev3 = UnprecondState.ofPipePRCG st₁ ∧
        ft.history.prev4 = UnprecondState.ofPipePRCG st₀ ∧
        (let ft' := ftEvaluateAndRecover ft (nuGap νCurrU ν'Corrupt) Bν ΔwPrev BwPrev Δμ Bμ
        ft'.history.curr = ft.history.prev3 ∧
          ft'.history.prev1 = ft.history.prev4 ∧
          ft'.iter = 1 ∧
          4 ∈ ft'.correctedIters) ∧
        aft.adaptFactor = a ∧ aft.threshold = T₀ ∧
        ∃ N : ℕ, ¬ DetectionAlarm Δν Bν ΔwPrev BwPrev Δμ Bμ
          (aft.adaptFactor ^ N * aft.threshold) := by
  intro A M b x₀ ε a T₀
  have hApos : A.PosDef := witnessA_posDef
  have hMpos : M.PosDef := witnessM_posDef
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hApos.isHermitian
  have hMsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hMpos.isHermitian
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 2, 1] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hr0 : (pipePRCGRun A M b x₀ 0).r = b := by simp [pipePRCGRun_zero, x₀]
  have hrT0 : (pipePRCGRun A M b x₀ 0).rTilde = WithLp.toLp 2 ![1 / 2, 0] := by
    rw [pipePRCGRun_rTilde_eq, hr0, hMinv]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [b, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hp0 : (pipePRCGRun A M b x₀ 0).p = WithLp.toLp 2 ![1 / 2, 0] := by
    simpa [pipePRCGRun_zero, pipePRCGInit_p] using hrT0
  have hs0 : (pipePRCGRun A M b x₀ 0).s = WithLp.toLp 2 ![1, 1 / 2] := by
    rw [pipePRCGRun_s_eq, hp0]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsT0 : (pipePRCGRun A M b x₀ 0).sTilde = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    rw [pipePRCGRun_sTilde_eq, hs0, hMinv]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnu0 : (pipePRCGRun A M b x₀ 0).nu = 1 / 2 := by
    change ⟪(pipePRCGRun A M b x₀ 0).rTilde, (pipePRCGRun A M b x₀ 0).r⟫_ℝ = 1 / 2
    rw [hrT0, hr0, PiLp.inner_apply, Fin.sum_univ_two]; simp [b]
  have hmu0 : (pipePRCGRun A M b x₀ 0).mu = 1 / 2 := by
    change ⟪(pipePRCGRun A M b x₀ 0).p, (pipePRCGRun A M b x₀ 0).s⟫_ℝ = 1 / 2
    rw [hp0, hs0, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have halpha0 : (pipePRCGRun A M b x₀ 0).alpha = 1 := by
    change (pipePRCGRun A M b x₀ 0).nu / (pipePRCGRun A M b x₀ 0).mu = 1
    rw [hnu0, hmu0]; norm_num
  have hr1 : (pipePRCGRun A M b x₀ 1).r = WithLp.toLp 2 ![0, -(1 / 2)] := by
    rw [pipePRCGRun_succ, pipePRCGStep_r, hr0, hs0, halpha0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [b]
  have hrT1 : (pipePRCGRun A M b x₀ 1).rTilde = WithLp.toLp 2 ![0, -(1 / 2)] := by
    rw [pipePRCGRun_rTilde_eq, hr1, hMinv]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnu1 : (pipePRCGRun A M b x₀ 1).nu = 1 / 4 := by
    change ⟪(pipePRCGRun A M b x₀ 1).rTilde, (pipePRCGRun A M b x₀ 1).r⟫_ℝ = 1 / 4
    rw [hrT1, hr1, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hbeta1 : (pipePRCGRun A M b x₀ 1).beta = 1 / 2 := by
    have hnuP1 := pipePRCGRun_nuPrime_eq_nu hMsym A b x₀ 1
    change (pipePRCGRun A M b x₀ 1).nuPrime / (pipePRCGRun A M b x₀ 0).nu = 1 / 2
    rw [hnuP1, hnu1, hnu0]; norm_num
  have hp1 : (pipePRCGRun A M b x₀ 1).p = WithLp.toLp 2 ![1 / 4, -(1 / 2)] := by
    rw [pipePRCGRun_succ, pipePRCGStep_p, ← pipePRCGRun_succ, hrT1, hbeta1, hp0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
  have hs1 : (pipePRCGRun A M b x₀ 1).s = WithLp.toLp 2 ![0, -(3 / 4)] := by
    rw [pipePRCGRun_s_eq, hp1]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnb1 : ∀ j < 1, (pipePRCGRun A M b x₀ j).nu ≠ 0 ∧
      (pipePRCGRun A M b x₀ j).mu ≠ 0 := fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rw [hnu0, hmu0]; exact ⟨by norm_num, by norm_num⟩
  have hMne1 : M ≠ 1 := fun hM1 ↦ by simpa [M] using congr_fun (congr_fun hM1 0) 0
  have hr1_ne : (pipePRCGRun A M b x₀ 1).r ≠ 0 := fun hz ↦ by
    have h1 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) hz) 1; rw [hr1] at h1; norm_num at h1
  have hwGap1 : wGap (pipePRCGRun A M b x₀ 1).w (pipePRCGRun A M b x₀ 1).wPrime = 0 := by
    rw [wGap_comm, pipePRCGRun_wPrime_eq_w, wGap_self]
  refine ⟨hApos, hMpos, by norm_num [A], hMne1, by norm_num, by norm_num, hr1_ne,
    nuGap_pipePRCGRun_eq_zero hMsym A b x₀ 1, hwGap1,
    muGap_pipePRCGRun_eq_zero hAsym hMsym b x₀ (le_refl 1) hnb1, ?_⟩
  let δνC : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let δμ : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let δw₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 8
  let ν'Corrupt : ℝ := 10
  let pSt0 := UnprecondState.ofPipePRCG (pipePRCGRun A M b x₀ 0)
  let pSt1 := UnprecondState.ofPipePRCG (pipePRCGRun A M b x₀ 1)
  let pSt2 := UnprecondState.ofPipePRCG (pipePRCGRun A M b x₀ 2)
  let pSt3 := UnprecondState.ofPipePRCG (pipePRCGRun A M b x₀ 3)
  let pSt4 := UnprecondState.ofPipePRCG (pipePRCGRun A M b x₀ 4)
  let hist : HistoryWindow 2 := ⟨pSt4, pSt3, pSt2, pSt1, pSt0⟩
  let ft : FTState 2 := ⟨4, hist, ∅, T₀⟩
  let aft : AFTState 2 := ⟨4, hist, T₀, a⟩
  refine ⟨δνC, δμ, δw₂, ν'Corrupt, ft, aft,
    fun _ ↦ by norm_num [δνC, δμ, ε], fun _ _ ↦ by norm_num [δw₂, ε], ?_⟩
  intro st₀ st₁ rPrev rTildePrev sPrev sTildePrev pPrev αPrev βCurr sCurr
    rCurr rTildeCurr νPrevU σPrevU γPrevU νCurrU νCurrPrimeU Δν Bν
    νPrevP σPrevP φPrevP γPrevP νCurrP νCurrPrimeP
    wPrev uPrev wCurr wCurrPrime ΔwPrev BwPrev pCurr μCurr σCurr Δμ Bμ
  have hε0 : (0 : ℝ) ≤ ε := by norm_num [ε]
  have hεq : ε ≤ 1 / 4 := by norm_num [ε]
  have hz : ∀ i : Fin 2, |(0 : Fin 2 → ℝ) i| ≤ ε := fun _ ↦ by norm_num [ε]
  have hz2 : ∀ i j : Fin 2, |(0 : Fin 2 → Fin 2 → ℝ) i j| ≤ ε := fun _ _ ↦ by norm_num [ε]
  have hδ1 : ∀ i : Fin 2, |(0 : Fin 2 → ℝ) i| ≤ ε ∧ |(0 : Fin 2 → ℝ) i| ≤ ε :=
    fun i ↦ ⟨hz i, hz i⟩
  have hδνC : ∀ i : Fin 2, |δνC i| ≤ ε ∧ |(0 : Fin 2 → ℝ) i| ≤ ε :=
    fun i ↦ ⟨by norm_num [δνC, ε], hz i⟩
  have hδμ : ∀ i : Fin 2, |δμ i| ≤ ε ∧ |(0 : Fin 2 → ℝ) i| ≤ ε :=
    fun i ↦ ⟨by norm_num [δμ, ε], hz i⟩
  have hδs7 : |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε ∧
      |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε := by norm_num [ε]
  have hδs6 : |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε ∧
      |(0 : ℝ)| ≤ ε ∧ |(0 : ℝ)| ≤ ε := by norm_num [ε]
  have hm : ∀ i, (rowSupport A i).card ≤ 2 :=
    fun i ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hdw2 : ∀ i j : Fin 2, |δw₂ i j| ≤ ε := fun _ _ ↦ by norm_num [δw₂, ε]
  have hnu_unp_rem :
      Δν ≤ Bν + nuGapUnprecondRemCoeff 2 * (‖rPrev‖ ^ 2 + ‖rCurr‖ ^ 2) * ε ^ 2 :=
    nuGap_flUnprecond_le rPrev sPrev αPrev
      0 0 0 0 0 0 0 0 δνC 0 0 0 0 0 0 0 hε0 hεq hδ1 hδ1 hδ1 hδ1 hδνC hδs6
  have hnu_pre_rem :
      nuGap νCurrP νCurrPrimeP ≤
        nuGapBoundPrecond 2 ε ‖rPrev‖ ‖rTildePrev‖ ‖rCurr‖ ‖rTildeCurr‖ +
          nuGapPrecondRemCoeff 2 *
            (‖rPrev‖ ^ 2 + ‖rTildePrev‖ ^ 2 + ‖rCurr‖ ^ 2 + ‖rTildeCurr‖ ^ 2) * ε ^ 2 :=
    nuGap_flPrecond_le rPrev rTildePrev sPrev sTildePrev αPrev
      0 0 0 0 0 0 0 0 0 0 0 0 δνC 0 0 0 0 0 0 0 0 hε0 hεq
      hδ1 hδ1 hδ1 hδ1 hδ1 hδ1 hδνC hδs7
  have hw_rem :
      ΔwPrev ≤ BwPrev + wGapQuadCoeff 2 2 * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 :=
    wGap_flStep_le A hm rTildePrev sTildePrev αPrev
      0 0 0 0 0 0 0 0 δw₂ 0 hε0 hεq hz hz hz hz hz2 hz2 hz2 hz2 hdw2 hz2
  have hmu_rem :
      Δμ ≤ Bμ + (|βCurr| * ‖pPrev‖ +
        FloatingPoint.binomQuadCoeff 2 ε * (‖pCurr‖ + ‖rTildeCurr‖)) * ‖sCurr‖ * ε ^ 2 :=
    muGap_flStep_le rTildeCurr pPrev sCurr βCurr 0 0 δμ 0 0 0 hε0 hδ1 hδμ hδ1
  have hrC_eq : rCurr = WithLp.toLp 2 ![0, -(1 / 2)] := by
    change flAxpySub st₀.r st₀.alpha st₀.s 0 0 = _
    rw [flAxpySub_zero_pert, hr0, hs0, halpha0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [b]
  have hrTC_eq : rTildeCurr = WithLp.toLp 2 ![0, -(1 / 2)] := by
    change flAxpySub st₀.rTilde st₀.alpha st₀.sTilde 0 0 = _
    rw [flAxpySub_zero_pert, hrT0, hsT0, halpha0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
  have hnorm_r0_sq : ‖rPrev‖ ^ 2 = 1 := by
    change ‖st₀.r‖ ^ 2 = 1; rw [hr0]
    change ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1
    rw [norm_sq_toLp_fin_two]; norm_num
  have hnorm_rC_sq : ‖rCurr‖ ^ 2 = 1 / 4 := by rw [hrC_eq, norm_sq_toLp_fin_two]; norm_num
  have hnorm_rT0 : ‖rTildePrev‖ = 1 / 2 := by
    change ‖st₀.rTilde‖ = 1 / 2; rw [hrT0]
    exact norm_toLp_fin_two_eq_of_sq (by norm_num) (by norm_num)
  have hnorm_rTC : ‖rTildeCurr‖ = 1 / 2 := by
    rw [hrTC_eq]; exact norm_toLp_fin_two_eq_of_sq (by norm_num) (by norm_num)
  have hnorm_s1 : ‖sCurr‖ = 3 / 4 := by
    change ‖st₁.s‖ = 3 / 4; rw [hs1]
    exact norm_toLp_fin_two_eq_of_sq (by norm_num) (by norm_num)
  have hnorm_p0 : ‖pPrev‖ = 1 / 2 := by
    change ‖st₀.p‖ = 1 / 2; rw [hp0]
    exact norm_toLp_fin_two_eq_of_sq (by norm_num) (by norm_num)
  have hνCurr_val : νCurrU = 9 / 32 := by
    change flInner rCurr rCurr δνC 0 = 9 / 32
    rw [hrC_eq, flInner_fin_two_ft]; norm_num [δνC]
  have hνPrime_val : νCurrPrimeU = 1 / 4 := by
    change flNuPrimeUnprecond νPrevU αPrev σPrevU γPrevU 0 0 0 0 0 0 = 1 / 4
    rw [flNuPrimeUnprecond_zero_pert]
    dsimp only [νPrevU, σPrevU, γPrevU, rPrev, sPrev, αPrev]
    rw [flInner_zero_pert, flInner_zero_pert, flInner_zero_pert,
      hr0, hs0, halpha0, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hΔν_val : Δν = 1 / 32 := by
    change nuGap νCurrU νCurrPrimeU = 1 / 32; rw [nuGap_def, hνCurr_val, hνPrime_val]; norm_num
  have hBν_val : Bν = 165 / 32 := by
    change nuGapBound 2 ε ‖rPrev‖ ‖rCurr‖ = 165 / 32
    rw [nuGapBound_def, hnorm_r0_sq, hnorm_rC_sq]; norm_num [ε]
  have hwC_vec : wCurr = WithLp.toLp 2 ![-(9 / 16), -(9 / 8)] := by
    change flMatVec A rTildeCurr δw₂ 0 = _; rw [hrTC_eq]; exact witness_flMatVec_fin_two
  have hwCP_vec : wCurrPrime = WithLp.toLp 2 ![-(1 / 2), -1] := by
    change flAxpySub (flMatVec A st₀.rTilde 0 0) st₀.alpha (flMatVec A st₀.sTilde 0 0) 0 0 = _
    rw [flAxpySub_zero_pert, flMatVec_zero_pert, flMatVec_zero_pert, hrT0, hsT0, halpha0]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> norm_num [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hwGap_pos : 0 < ΔwPrev := by
    change 0 < wGap wCurr wCurrPrime; rw [wGap_def, hwC_vec, hwCP_vec]
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hc := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0; norm_num at hc
  have hwGap_le : ΔwPrev ≤ BwPrev := by
    have hw_diff : ΔwPrev < 1 / 4 := by
      change wGap wCurr wCurrPrime < 1 / 4; rw [wGap_def, hwC_vec, hwCP_vec]
      have hdiff_eq : (WithLp.toLp 2 ![-(9 / 16), -(9 / 8)] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![-(1 / 2), -1] = WithLp.toLp 2 ![-(1 / 16), -(1 / 8)] := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
      rw [hdiff_eq]
      exact norm_toLp_fin_two_lt_quarter (-(1 / 16)) (-(1 / 8)) (by norm_num) (by norm_num)
    have hA_ge : 2 ≤ ‖A‖ := witnessA_opNorm_ge_two
    have hBw_ge : 3 / 2 ≤ BwPrev := by
      change 3 / 2 ≤ wGapBound ((2 : ℝ) * Real.sqrt 2) ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr‖
      rw [wGapBound_def, hnorm_rT0, hnorm_rTC]
      have h1 : 3 / 4 ≤ 2 * (2 * Real.sqrt 2 + 3) * (1 / 8 : ℝ) := by
        linarith only [Real.sqrt_nonneg 2]
      have h2 : 2 * (3 / 4 : ℝ) ≤ 2 * (2 * Real.sqrt 2 + 3) * (1 / 8 : ℝ) * ‖A‖ := by
        nlinarith only [h1, hA_ge]
      linarith only [h2]
    linarith only [hw_diff, hBw_ge]
  have hpCurr_eq : pCurr = WithLp.toLp 2 ![1 / 4, -(1 / 2)] := by
    change flAxpy rTildeCurr βCurr pPrev 0 0 = _; rw [flAxpy_zero_pert, hrTC_eq]
    change WithLp.toLp 2 ![0, -(1 / 2)] + st₁.beta • st₀.p = _
    rw [hbeta1, hp0]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
  have hps_inner : ⟪pPrev, sCurr⟫_ℝ = 0 := by
    change ⟪st₀.p, st₁.s⟫_ℝ = 0; rw [hp0, hs1, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hΔμ_val : Δμ = 3 / 64 := by
    change muGap μCurr σCurr = 3 / 64; dsimp only [μCurr, σCurr, sCurr]
    rw [muGap_def, hpCurr_eq, hrTC_eq, flInner_fin_two_ft, flInner_fin_two_ft, hs1]
    norm_num [δμ]
  have hBμ_ge : 3 / 16 ≤ Bμ := by
    change 3 / 16 ≤ muGapBound 2 ε βCurr ⟪pPrev, sCurr⟫_ℝ ‖rTildeCurr‖ ‖sCurr‖ ‖pPrev‖ ‖pCurr‖
    rw [muGapBound_def, hps_inner, hnorm_rTC, hnorm_s1, hnorm_p0]
    have hβ : βCurr = 1 / 2 := hbeta1
    have hε : ε = 1 / 8 := rfl
    rw [hβ, hε]; norm_num; linarith only [norm_nonneg pCurr]
  have hΔν_pos : 0 < Δν := by rw [hΔν_val]; norm_num
  have hΔν_le : Δν ≤ Bν := by rw [hΔν_val, hBν_val]; norm_num
  have hΔμ_pos : 0 < Δμ := by rw [hΔμ_val]; norm_num
  have hBμ_pos : 0 < Bμ := by linarith only [hBμ_ge]
  have hΔμ_le : Δμ ≤ Bμ := by rw [hΔμ_val]; linarith only [hBμ_ge]
  have hΔμ_ne : Δμ ≠ Bμ := by rw [hΔμ_val]; linarith only [hBμ_ge]
  have hrel_le : relMuDiff Δμ Bμ ≤ 1 := relMuDiff_le_one_of_le hBμ_pos hΔμ_pos.le hΔμ_le
  have hcorrupt : Bν < nuGap νCurrU ν'Corrupt := by
    rw [hBν_val, nuGap_def, hνCurr_val]; norm_num [ν'Corrupt]
  have halarm : DetectionAlarm (nuGap νCurrU ν'Corrupt) Bν ΔwPrev BwPrev Δμ Bμ T₀ :=
    detectionAlarm_of_nuGap_gt hcorrupt
  have hrec := ftEvaluateAndRecover_restores_clean_state ft halarm
    (by simp [ft]) (by norm_num [ft])
  have hterm := aft_false_positive_terminates aft hΔν_le hwGap_le hΔμ_le hBμ_pos hΔμ_ne
    (by norm_num [aft, a]) (by norm_num [aft, a]) (by norm_num [aft, T₀])
  refine ⟨hΔν_pos, hΔν_le, hnu_unp_rem, hnu_pre_rem, hwGap_pos, hwGap_le, hw_rem,
    hΔμ_pos, hBμ_pos, hΔμ_le, hmu_rem, hrel_le, hcorrupt, halarm,
    rfl, rfl, rfl, rfl, rfl, ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.2⟩, rfl, rfl, hterm⟩

end EndToEndWitness

end Papers.arxiv_2409_16796

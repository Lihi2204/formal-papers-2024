module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, Krishna Narayanan,
   Hyeji Kim, "LightCode: Light Analytical and Neural Codes for Channels with Feedback",
   arXiv:2403.10751 (v3), https://arxiv.org/abs/2403.10751v3, DOI:
   https://doi.org/10.1109/JSAC.2025.3531411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10751.ChannelModel
public import Papers.arxiv_2403_10751.LightCodeArchitecture

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noisy Passive Feedback Channels and End-to-End LightCode Coding Schemes

Formalization of the causal noisy passive feedback channel model (Section II Eqs. (1)–(5) & Fig. 1)
and the closed-loop instantiation of zero-padded and compact LightCode encoders and decoders as
causal noiseless and noisy feedback codes (Section VI-A–B Eqs. (18)–(19) & Algorithm 3,
Section VII-C, and Appendix B Figs. 12–14) from Ankireddy, Narayanan, and Kim, *LightCode: Light
Analytical and Neural Codes for Channels with Feedback* (`arXiv:2403.10751v3`).

## Main declarations

- **Noisy passive feedback channel coding model**:
  - `noisyAwgnNoiseMeasure`, `noisyAwgnNoiseMeasure_def`,
    `instIsProbabilityMeasureNoisyAwgnNoiseMeasure`: independent product AWGN forward and
    feedback noise measure
    $\mathcal{N}(0, v_{ff})^{\otimes D} \otimes \mathcal{N}(0, v_{fb})^{\otimes D}$.
  - `CausalNoisyFeedbackCode`: causal feedback encoder `encodeRound i m xHist yTildeHist` and
    terminal decoder `decode y`.
  - `CausalNoisyFeedbackCode.runNoisyPrefix`, `CausalNoisyFeedbackCode.runNoisyTx`,
    `CausalNoisyFeedbackCode.runNoisyChannel`, `CausalNoisyFeedbackCode.runNoisyFeedback`,
    fixed-point equations `runNoisyTx_apply`, `runNoisyChannel_apply`, `runNoisyFeedback_apply`,
    and trajectory uniqueness `runNoisyTrajectory_eq_of_eq`.
  - `CausalNoisyFeedbackCode.satisfiesSumPowerConstraint` (with Bochner `Integrable` second-moment
    guard) and `CausalNoisyFeedbackCode.blockErrorProb`.
- **Noiseless-to-noisy feedback embedding**:
  - `CausalNoiselessFeedbackCode.toNoisy`,
    `CausalNoiselessFeedbackCode.toNoisy_runNoisy_zero`,
    `CausalNoiselessFeedbackCode.toNoisy_satisfiesSumPowerConstraint_zero_vfb`,
    `CausalNoiselessFeedbackCode.toNoisy_blockErrorProb_zero_vfb`.
- **LightCode end-to-end neural feedback codes**:
  - `msgBitReal`, `argmaxIndex`, `le_argmaxIndex`, `softmaxProb_le_iff`,
    `argmaxIndex_softmaxProb_eq`.
  - `lightcodeNoiselessCode`, `lightcodeCompactNoiselessCode`, `lightcodeNoisyCode`,
    `lightcodeCompactNoisyCode`, `lightcodeNoisyCode_runNoisyTx_eq`,
    `lightcodeCompactNoisyCode_runNoisyTx_eq`, power conservation theorems
    `lightcodeNoiselessCode_satisfiesSumPowerConstraint` and
    `lightcodeNoisyCode_satisfiesSumPowerConstraint`, and constant-`1` encoder non-vacuity
    witnesses `unitBiasLightcodeNoiseless_satisfiesSumPowerConstraint` and
    `unitBiasLightcodeNoisy_satisfiesSumPowerConstraint`.
  - `canonical_noisy_paramCount`, `padded_figure_noisy_paramCount`,
    `figure_compact_noisy_paramCount`, `figureNoiselessLightcode`,
    `canonicalNoiselessLightcode`, `canonicalNoisyLightcode`, `figureCompactNoisyLightcode`,
    `figureNoiselessLightcode_round0_tx`, `canonicalNoiselessLightcode_round0_tx`,
    `canonicalNoisyLightcode_round0_tx`, and `canonicalLightcode_round0_witnesses`.

## Source correspondence

- Section II Eqs. (1)–(5) & Fig. 1: `noisyAwgnNoiseMeasure`, `CausalNoisyFeedbackCode`,
  `CausalNoisyFeedbackCode.runNoisyTx`, `CausalNoisyFeedbackCode.runNoisyChannel`,
  `CausalNoisyFeedbackCode.runNoisyFeedback`,
  `CausalNoisyFeedbackCode.runNoisyTrajectory_eq_of_eq`,
  `CausalNoisyFeedbackCode.satisfiesSumPowerConstraint`,
  `CausalNoisyFeedbackCode.blockErrorProb`, and `CausalNoiselessFeedbackCode.toNoisy`.
- Section VI-A–B Eqs. (18)–(19) & Algorithm 3, Section VII-C, and Appendix B Figs. 12–14:
  `msgBitReal`, `argmaxIndex`, `lightcodeNoiselessCode`, `lightcodeCompactNoiselessCode`,
  `lightcodeNoisyCode`, `lightcodeCompactNoisyCode`, `lightcodeNoisyCode_runNoisyTx_eq`,
  `lightcodeCompactNoisyCode_runNoisyTx_eq`, `figureNoiselessLightcode`,
  `canonicalNoiselessLightcode`, `canonicalNoisyLightcode`, `figureCompactNoisyLightcode`, and
  `canonicalLightcode_round0_witnesses`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2403_10751

/-! ### Product AWGN forward-and-feedback noise measure -/

/-- Joint product AWGN noise measure
`(awgnNoiseMeasure D ch.vff).prod (awgnNoiseMeasure D ch.vfb)` for forward noise `ωF` and
passive feedback noise `ωB` over `D` channel uses. -/
noncomputable def noisyAwgnNoiseMeasure (D : ℕ) (ch : NoisyAwgnFeedbackChannel) :
    Measure ((Fin D → ℝ) × (Fin D → ℝ)) :=
  (awgnNoiseMeasure D ch.vff).prod (awgnNoiseMeasure D ch.vfb)

/-- Definitional unfolding of `noisyAwgnNoiseMeasure`. -/
@[simp]
theorem noisyAwgnNoiseMeasure_def (D : ℕ) (ch : NoisyAwgnFeedbackChannel) :
    noisyAwgnNoiseMeasure D ch =
      (awgnNoiseMeasure D ch.vff).prod (awgnNoiseMeasure D ch.vfb) := by
  rfl

instance instIsProbabilityMeasureNoisyAwgnNoiseMeasure (D : ℕ) (ch : NoisyAwgnFeedbackChannel) :
    IsProbabilityMeasure (noisyAwgnNoiseMeasure D ch) := by
  rw [noisyAwgnNoiseMeasure_def]
  infer_instance

/-! ### Causal noisy passive feedback codes -/

/-- Causal symbol-by-symbol feedback coding scheme transmitting `K` message bits over `D` rounds
with passive noisy feedback (`x_i = φ(m, x^(i-1), ỹ^(i-1))`). -/
structure CausalNoisyFeedbackCode (K D : ℕ) where
  /-- Per-round encoder mapping `(i, m, xHist, yTildeHist)` to transmitted symbol `x_i`. -/
  encodeRound : Fin D → Fin (2 ^ K) → (Fin D → ℝ) → (Fin D → ℝ) → ℝ
  /-- Causality: round `i` depends only on previous encoder outputs `xHist j` and feedback
  observations `yTildeHist j` with `j.val < i.val`. -/
  causal : ∀ i m xHist xHist' yTildeHist yTildeHist',
    (∀ j : Fin D, j.val < i.val → xHist j = xHist' j) →
    (∀ j : Fin D, j.val < i.val → yTildeHist j = yTildeHist' j) →
    encodeRound i m xHist yTildeHist = encodeRound i m xHist' yTildeHist'
  /-- Terminal decoder mapping the `D` forward channel outputs `(y_1, ..., y_D)` to a decoded
  message index in `Fin (2 ^ K)`. -/
  decode : (Fin D → ℝ) → Fin (2 ^ K)

/-- Inductive `k`-round prefix of the closed-loop noisy-feedback trajectory `(x, y, ỹ)` for
message `m`, forward noise `ωF`, and feedback noise `ωB`. -/
def CausalNoisyFeedbackCode.runNoisyPrefix {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) :
    ℕ → (Fin D → ℝ) × (Fin D → ℝ) × (Fin D → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0)
  | k + 1 =>
    let prev := code.runNoisyPrefix m ωF ωB k
    (fun j ↦ if _h : j.val = k then code.encodeRound j m prev.1 prev.2.2 else prev.1 j,
      fun j ↦
        if _h : j.val = k then forwardRx (code.encodeRound j m prev.1 prev.2.2) (ωF j)
        else prev.2.1 j,
      fun j ↦
        if _h : j.val = k then
          feedbackRx (forwardRx (code.encodeRound j m prev.1 prev.2.2) (ωF j)) (ωB j)
        else prev.2.2 j)

private lemma runNoisyPrefix_eq_of_lt {K D : ℕ} (code : CausalNoisyFeedbackCode K D)
    (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) (j : Fin D) :
    ∀ k : ℕ, j.val < k →
      (code.runNoisyPrefix m ωF ωB k).1 j =
          code.encodeRound j m (code.runNoisyPrefix m ωF ωB j.val).1
            (code.runNoisyPrefix m ωF ωB j.val).2.2 ∧
        (code.runNoisyPrefix m ωF ωB k).2.1 j =
          forwardRx ((code.runNoisyPrefix m ωF ωB k).1 j) (ωF j) ∧
        (code.runNoisyPrefix m ωF ωB k).2.2 j =
          feedbackRx ((code.runNoisyPrefix m ωF ωB k).2.1 j) (ωB j)
  | 0, h => False.elim (Nat.not_lt_zero _ h)
  | k + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
    · have hne : j.val ≠ k := Nat.ne_of_lt hlt
      have ih := runNoisyPrefix_eq_of_lt code m ωF ωB j k hlt
      simpa [CausalNoisyFeedbackCode.runNoisyPrefix, hne] using ih
    · subst heq
      simp [CausalNoisyFeedbackCode.runNoisyPrefix]

/-- Transmitted symbol trajectory `x : Fin D → ℝ` generated by `code` on `(m, ωF, ωB)`. -/
def CausalNoisyFeedbackCode.runNoisyTx {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) : Fin D → ℝ :=
  (code.runNoisyPrefix m ωF ωB D).1

/-- Forward channel output trajectory `y : Fin D → ℝ` generated by `code` on `(m, ωF, ωB)`. -/
def CausalNoisyFeedbackCode.runNoisyChannel {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) : Fin D → ℝ :=
  (code.runNoisyPrefix m ωF ωB D).2.1

/-- Passive feedback observation trajectory `ỹ : Fin D → ℝ` generated by `code` on
`(m, ωF, ωB)`. -/
def CausalNoisyFeedbackCode.runNoisyFeedback {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) : Fin D → ℝ :=
  (code.runNoisyPrefix m ωF ωB D).2.2

/-- Definitional unfolding of `CausalNoisyFeedbackCode.runNoisyTx`. -/
theorem CausalNoisyFeedbackCode.runNoisyTx_def {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) :
    code.runNoisyTx m ωF ωB = (code.runNoisyPrefix m ωF ωB D).1 := by
  rfl

/-- Definitional unfolding of `CausalNoisyFeedbackCode.runNoisyChannel`. -/
theorem CausalNoisyFeedbackCode.runNoisyChannel_def {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) :
    code.runNoisyChannel m ωF ωB = (code.runNoisyPrefix m ωF ωB D).2.1 := by
  rfl

/-- Definitional unfolding of `CausalNoisyFeedbackCode.runNoisyFeedback`. -/
theorem CausalNoisyFeedbackCode.runNoisyFeedback_def {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) :
    code.runNoisyFeedback m ωF ωB = (code.runNoisyPrefix m ωF ωB D).2.2 := by
  rfl

/-- Closed-loop encoder fixed-point equation `x_i = encodeRound i m x ỹ` for
`CausalNoisyFeedbackCode.runNoisyTx`. -/
theorem CausalNoisyFeedbackCode.runNoisyTx_apply {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) (i : Fin D) :
    code.runNoisyTx m ωF ωB i =
      code.encodeRound i m (code.runNoisyTx m ωF ωB) (code.runNoisyFeedback m ωF ωB) := by
  have hi := (runNoisyPrefix_eq_of_lt code m ωF ωB i D i.isLt).1
  rw [CausalNoisyFeedbackCode.runNoisyTx_def, hi]
  refine code.causal i m _ _ _ _ ?_ ?_
  · intro j hj
    exact ((runNoisyPrefix_eq_of_lt code m ωF ωB j i.val hj).1.trans
      (runNoisyPrefix_eq_of_lt code m ωF ωB j D j.isLt).1.symm)
  · intro j hj
    have hj1 := (runNoisyPrefix_eq_of_lt code m ωF ωB j i.val hj)
    have hj2 := (runNoisyPrefix_eq_of_lt code m ωF ωB j D j.isLt)
    rw [hj1.2.2, hj1.2.1, hj1.1, ← hj2.1, ← hj2.2.1, ← hj2.2.2,
      CausalNoisyFeedbackCode.runNoisyFeedback_def]

/-- Forward AWGN transition equation `y_i = forwardRx (x_i) (ωF i)` for
`CausalNoisyFeedbackCode.runNoisyChannel`. -/
theorem CausalNoisyFeedbackCode.runNoisyChannel_apply {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) (i : Fin D) :
    code.runNoisyChannel m ωF ωB i = forwardRx (code.runNoisyTx m ωF ωB i) (ωF i) :=
  (runNoisyPrefix_eq_of_lt code m ωF ωB i D i.isLt).2.1

/-- Feedback AWGN transition equation `ỹ_i = feedbackRx (y_i) (ωB i)` for
`CausalNoisyFeedbackCode.runNoisyFeedback`. -/
theorem CausalNoisyFeedbackCode.runNoisyFeedback_apply {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) (i : Fin D) :
    code.runNoisyFeedback m ωF ωB i = feedbackRx (code.runNoisyChannel m ωF ωB i) (ωB i) :=
  (runNoisyPrefix_eq_of_lt code m ωF ωB i D i.isLt).2.2

/-- Cumulative noise recovery identity `ỹ_i - x_i = ωF i + ωB i` along the closed-loop noisy
feedback trajectory. -/
theorem CausalNoisyFeedbackCode.runNoisyFeedback_sub_tx {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) (i : Fin D) :
    code.runNoisyFeedback m ωF ωB i - code.runNoisyTx m ωF ωB i = ωF i + ωB i := by
  rw [code.runNoisyFeedback_apply, code.runNoisyChannel_apply]
  exact feedbackRx_sub_tx_eq_cumNoise _ (ωF i) (ωB i)

/-- Uniqueness of the closed-loop causal trajectory `(x, y, ỹ)` satisfying
`x_i = encodeRound i m x ỹ`, `y_i = forwardRx (x_i) (ωF i)`, and `ỹ_i = feedbackRx (y_i) (ωB i)`
for every round `i : Fin D`. -/
theorem CausalNoisyFeedbackCode.runNoisyTrajectory_eq_of_eq {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (m : Fin (2 ^ K)) (ωF ωB x y yTilde : Fin D → ℝ)
    (hx : ∀ i : Fin D, x i = code.encodeRound i m x yTilde)
    (hy : ∀ i : Fin D, y i = forwardRx (x i) (ωF i))
    (hyTilde : ∀ i : Fin D, yTilde i = feedbackRx (y i) (ωB i)) :
    code.runNoisyTx m ωF ωB = x ∧
      code.runNoisyChannel m ωF ωB = y ∧
      code.runNoisyFeedback m ωF ωB = yTilde := by
  have hpoint : ∀ k : ℕ, ∀ i : Fin D, i.val = k →
      code.runNoisyTx m ωF ωB i = x i ∧
        code.runNoisyChannel m ωF ωB i = y i ∧
        code.runNoisyFeedback m ωF ωB i = yTilde i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hik
      subst hik
      have hxEq : code.runNoisyTx m ωF ωB i = x i := by
        rw [code.runNoisyTx_apply, hx i]
        exact code.causal i m _ x _ yTilde
          (fun j hj ↦ (ih j.val hj j rfl).1) (fun j hj ↦ (ih j.val hj j rfl).2.2)
      have hyEq : code.runNoisyChannel m ωF ωB i = y i := by
        rw [code.runNoisyChannel_apply, hxEq, hy i]
      have hyTildeEq : code.runNoisyFeedback m ωF ωB i = yTilde i := by
        rw [code.runNoisyFeedback_apply, hyEq, hyTilde i]
      exact ⟨hxEq, hyEq, hyTildeEq⟩
  refine ⟨?_, ?_, ?_⟩
  · ext i; exact (hpoint i.val i rfl).1
  · ext i; exact (hpoint i.val i rfl).2.1
  · ext i; exact (hpoint i.val i rfl).2.2

/-- Sum power constraint `∑_{i=0}^{D-1} E[x_i^2] ≤ D * P` (with finite per-round second moments)
averaged uniformly over all `2 ^ K` messages and over `noisyAwgnNoiseMeasure D ch`. -/
noncomputable def CausalNoisyFeedbackCode.satisfiesSumPowerConstraint {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (ch : NoisyAwgnFeedbackChannel) (P : ℝ) : Prop :=
  (∀ (i : Fin D) (m : Fin (2 ^ K)),
    Integrable (fun ω ↦ (code.runNoisyTx m ω.1 ω.2 i) ^ 2) (noisyAwgnNoiseMeasure D ch)) ∧
    (∑ i : Fin D, (∑ m : Fin (2 ^ K),
      ∫ ω, (code.runNoisyTx m ω.1 ω.2 i) ^ 2 ∂noisyAwgnNoiseMeasure D ch) / 2 ^ K) ≤ D * P

/-- Definitional unfolding of `CausalNoisyFeedbackCode.satisfiesSumPowerConstraint`. -/
theorem CausalNoisyFeedbackCode.satisfiesSumPowerConstraint_def {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (ch : NoisyAwgnFeedbackChannel) (P : ℝ) :
    code.satisfiesSumPowerConstraint ch P ↔
      (∀ (i : Fin D) (m : Fin (2 ^ K)),
        Integrable (fun ω ↦ (code.runNoisyTx m ω.1 ω.2 i) ^ 2) (noisyAwgnNoiseMeasure D ch)) ∧
        (∑ i : Fin D, (∑ m : Fin (2 ^ K),
          ∫ ω, (code.runNoisyTx m ω.1 ω.2 i) ^ 2 ∂noisyAwgnNoiseMeasure D ch) / 2 ^ K) ≤ D * P :=
  Iff.rfl

/-- Average block error probability `(1 / 2^K) ∑_m P(decode(y(m, ωF, ωB)) ≠ m)` over the joint
forward-and-feedback noise measure `noisyAwgnNoiseMeasure D ch`. -/
noncomputable def CausalNoisyFeedbackCode.blockErrorProb {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (ch : NoisyAwgnFeedbackChannel) : ℝ :=
  (∑ m : Fin (2 ^ K),
    (noisyAwgnNoiseMeasure D ch).real
      {ω | code.decode (code.runNoisyChannel m ω.1 ω.2) ≠ m}) / 2 ^ K

/-- Definitional unfolding of `CausalNoisyFeedbackCode.blockErrorProb`. -/
theorem CausalNoisyFeedbackCode.blockErrorProb_def {K D : ℕ}
    (code : CausalNoisyFeedbackCode K D) (ch : NoisyAwgnFeedbackChannel) :
    code.blockErrorProb ch =
      (∑ m : Fin (2 ^ K),
        (noisyAwgnNoiseMeasure D ch).real
          {ω | code.decode (code.runNoisyChannel m ω.1 ω.2) ≠ m}) / 2 ^ K := by
  rfl

/-! ### Embedding of noiseless feedback codes as zero-feedback-noise codes -/

/-- Canonical embedding of a `CausalNoiselessFeedbackCode K D` into `CausalNoisyFeedbackCode K D`
by ignoring the encoder-history slot and feeding `ỹ` into `code.encodeRound`. -/
def CausalNoiselessFeedbackCode.toNoisy {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) : CausalNoisyFeedbackCode K D where
  encodeRound i m _ yTilde := code.encodeRound i m yTilde
  causal i m _ _ yTilde yTilde' _ hY := code.causal i m yTilde yTilde' hY
  decode := code.decode

/-- Under zero feedback noise (`ωB = 0`), `code.toNoisy` produces the exact same channel output,
feedback output, and transmit trajectories as `code`. -/
theorem CausalNoiselessFeedbackCode.toNoisy_runNoisy_zero {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (m : Fin (2 ^ K)) (ωF : Fin D → ℝ) :
    code.toNoisy.runNoisyTx m ωF 0 = (fun i ↦ code.tx i m ωF) ∧
      code.toNoisy.runNoisyChannel m ωF 0 = code.runNoiselessChannel m ωF ∧
      code.toNoisy.runNoisyFeedback m ωF 0 = code.runNoiselessChannel m ωF := by
  have htraj := code.toNoisy.runNoisyTrajectory_eq_of_eq m ωF 0
    (fun i ↦ code.tx i m ωF) (code.runNoiselessChannel m ωF) (code.runNoiselessChannel m ωF)
    (fun i ↦ code.tx_def i m ωF)
    (fun i ↦ by
      rw [forwardRx_def, code.tx_def]
      exact code.runNoiselessChannel_apply m ωF i)
    (fun i ↦ by
      rw [feedbackRx_def, Pi.zero_apply, add_zero])
  exact htraj

/-- At zero feedback noise variance (`vfb = 0`), `awgnNoiseMeasure D 0 = Measure.dirac 0`. -/
theorem awgnNoiseMeasure_zero (D : ℕ) :
    awgnNoiseMeasure D 0 = Measure.dirac (0 : Fin D → ℝ) := by
  rw [awgnNoiseMeasure_def]
  simp only [ProbabilityTheory.gaussianReal_zero_var]
  refine Measure.pi_eq fun s hs ↦ ?_
  classical
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_apply, Pi.one_apply]
  have hprod : ∀ i : Fin D, Measure.dirac (0 : ℝ) (s i) = if (0 : ℝ) ∈ s i then 1 else 0 :=
    fun i ↦ by rw [Measure.dirac_apply' _ (hs i), Set.indicator_apply]; rfl
  simp_rw [hprod]
  by_cases h : ∀ i : Fin D, (0 : ℝ) ∈ s i
  · have hmem : (0 : Fin D → ℝ) ∈ Set.univ.pi s := fun i _ ↦ h i
    simp only [hmem, ↓reduceIte]
    exact (Finset.prod_eq_one fun i _ ↦ by simp only [h i, ↓reduceIte]).symm
  · have hnot : (0 : Fin D → ℝ) ∉ Set.univ.pi s := fun hm ↦ h fun i ↦ hm i (Set.mem_univ i)
    simp only [hnot, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])).symm

private lemma measurableEmbedding_prod_zero (D : ℕ) :
    MeasurableEmbedding (fun ωF : Fin D → ℝ ↦ (ωF, (0 : Fin D → ℝ))) where
  injective _ _ h := congrArg Prod.fst h
  measurable := by fun_prop
  measurableSet_image' s hs := by
    have himg : (fun ωF : Fin D → ℝ ↦ (ωF, (0 : Fin D → ℝ))) '' s =
        Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' {(0 : Fin D → ℝ)} := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [himg]
    exact (measurable_fst hs).inter (measurable_snd (MeasurableSet.singleton 0))

private lemma prod_dirac_zero_eq_map (D : ℕ) (vff : ℝ≥0) :
    (awgnNoiseMeasure D vff).prod (Measure.dirac (0 : Fin D → ℝ)) =
      (awgnNoiseMeasure D vff).map (fun ωF : Fin D → ℝ ↦ (ωF, (0 : Fin D → ℝ))) := by
  ext s hs
  let f : (Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ) := fun ωF ↦ (ωF, (0 : Fin D → ℝ))
  have hf : Measurable f := by fun_prop
  rw [Measure.map_apply hf hs, Measure.prod_apply hs]
  have hdir : ∀ ωF : Fin D → ℝ,
      Measure.dirac (0 : Fin D → ℝ) (Prod.mk ωF ⁻¹' s) =
        Set.indicator (f ⁻¹' s) (fun _ ↦ 1) ωF := by
    intro ωF
    rw [Measure.dirac_apply' (0 : Fin D → ℝ) (measurable_prodMk_left hs)]
    rfl
  simp_rw [hdir]
  rw [lintegral_indicator (hf hs), lintegral_one,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

/-- At zero feedback noise variance (`ch.vfb = 0`), the block error probability of `code.toNoisy`
coincides with `code.blockErrorProb ch.vff`. -/
theorem CausalNoiselessFeedbackCode.toNoisy_blockErrorProb_zero_vfb {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (ch : NoisyAwgnFeedbackChannel)
    (hvfb : ch.vfb = 0) :
    code.toNoisy.blockErrorProb ch = code.blockErrorProb ch.vff := by
  rw [CausalNoisyFeedbackCode.blockErrorProb_def, CausalNoiselessFeedbackCode.blockErrorProb_def]
  let f : (Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ) := fun ωF ↦ (ωF, (0 : Fin D → ℝ))
  have hf_emb : MeasurableEmbedding f := measurableEmbedding_prod_zero D
  have hmeas_eq : noisyAwgnNoiseMeasure D ch = (awgnNoiseMeasure D ch.vff).map f := by
    rw [noisyAwgnNoiseMeasure_def, hvfb, awgnNoiseMeasure_zero]
    exact prod_dirac_zero_eq_map D ch.vff
  have hterm : ∀ m : Fin (2 ^ K),
      (noisyAwgnNoiseMeasure D ch).real
          {ω | code.decode (code.toNoisy.runNoisyChannel m ω.1 ω.2) ≠ m} =
        (awgnNoiseMeasure D ch.vff).real
          {ωF | code.decode (code.runNoiselessChannel m ωF) ≠ m} := by
    intro m
    rw [measureReal_def, measureReal_def, hmeas_eq, hf_emb.map_apply]
    congr 2
    ext ωF
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, f]
    rw [(code.toNoisy_runNoisy_zero m ωF).2.1]
  change (∑ m : Fin (2 ^ K), (noisyAwgnNoiseMeasure D ch).real
      {ω | code.decode (code.toNoisy.runNoisyChannel m ω.1 ω.2) ≠ m}) / 2 ^ K = _
  simp_rw [hterm]

/-- At zero feedback noise variance (`ch.vfb = 0`), the sum power constraint of `code.toNoisy`
(including Bochner integrability of per-round squared transmissions) is equivalent to
`code.satisfiesSumPowerConstraint ch.vff P`. -/
theorem CausalNoiselessFeedbackCode.toNoisy_satisfiesSumPowerConstraint_zero_vfb {K D : ℕ}
    (code : CausalNoiselessFeedbackCode K D) (ch : NoisyAwgnFeedbackChannel) (P : ℝ)
    (hvfb : ch.vfb = 0) :
    code.toNoisy.satisfiesSumPowerConstraint ch P ↔
      code.satisfiesSumPowerConstraint ch.vff P := by
  rw [CausalNoisyFeedbackCode.satisfiesSumPowerConstraint_def,
    CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint_def]
  let f : (Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ) := fun ωF ↦ (ωF, (0 : Fin D → ℝ))
  have hf_emb : MeasurableEmbedding f := measurableEmbedding_prod_zero D
  have hmeas_eq : noisyAwgnNoiseMeasure D ch = (awgnNoiseMeasure D ch.vff).map f := by
    rw [noisyAwgnNoiseMeasure_def, hvfb, awgnNoiseMeasure_zero]
    exact prod_dirac_zero_eq_map D ch.vff
  have hcomp : ∀ (i : Fin D) (m : Fin (2 ^ K)),
      ((fun ω : (Fin D → ℝ) × (Fin D → ℝ) ↦ (code.toNoisy.runNoisyTx m ω.1 ω.2 i) ^ 2) ∘ f) =
        fun ωF ↦ (code.tx i m ωF) ^ 2 := by
    intro i m
    ext ωF
    dsimp only [Function.comp_apply, f]
    rw [congrFun (code.toNoisy_runNoisy_zero m ωF).1 i]
  have hint_iff : ∀ (i : Fin D) (m : Fin (2 ^ K)),
      Integrable (fun ω ↦ (code.toNoisy.runNoisyTx m ω.1 ω.2 i) ^ 2)
          (noisyAwgnNoiseMeasure D ch) ↔
        Integrable (fun ωF ↦ (code.tx i m ωF) ^ 2) (awgnNoiseMeasure D ch.vff) := by
    intro i m
    rw [hmeas_eq, hf_emb.integrable_map_iff, hcomp i m]
  have hint_eq : ∀ (i : Fin D) (m : Fin (2 ^ K)),
      ∫ ω, (code.toNoisy.runNoisyTx m ω.1 ω.2 i) ^ 2 ∂noisyAwgnNoiseMeasure D ch =
        ∫ ωF, (code.tx i m ωF) ^ 2 ∂awgnNoiseMeasure D ch.vff := by
    intro i m
    rw [hmeas_eq, hf_emb.integral_map]
    exact congrArg (fun g ↦ ∫ ωF, g ωF ∂awgnNoiseMeasure D ch.vff) (hcomp i m)
  simp_rw [hint_iff, hint_eq]

/-! ### LightCode end-to-end neural feedback codes -/

/-- Binary `{0, 1}`-valued real vector `u ∈ ℝ^K` associated to message index `m : Fin (2 ^ K)`. -/
def msgBitReal (K : ℕ) (m : Fin (2 ^ K)) : Fin K → ℝ :=
  fun k ↦ (((bitsToPamIndex K).symm m k : ℕ) : ℝ)

/-- Definitional unfolding of `msgBitReal`. -/
theorem msgBitReal_def (K : ℕ) (m : Fin (2 ^ K)) (k : Fin K) :
    msgBitReal K m k = (((bitsToPamIndex K).symm m k : ℕ) : ℝ) := by
  rfl

private noncomputable def argmaxIndexGo {n : ℕ} (f : Fin n → ℝ) : (k : ℕ) → k < n → Fin n
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
    let prev := argmaxIndexGo f k (Nat.lt_of_succ_lt hk)
    if f prev < f ⟨k + 1, hk⟩ then ⟨k + 1, hk⟩ else prev

/-- Constructive deterministic argmax index on `Fin n` (`0 < n`), breaking ties in favor of the
smallest index. -/
noncomputable def argmaxIndex {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Fin n :=
  argmaxIndexGo f (n - 1) (Nat.sub_lt hn zero_lt_one)

private lemma argmaxIndexGo_le {n : ℕ} (f : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n) (j : Fin n), j.val ≤ k → f j ≤ f (argmaxIndexGo f k hk)
  | 0, hk, j, hj => by
    have hj0 : j = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hj)
    subst hj0
    exact le_rfl
  | k + 1, hk, j, hj => by
    dsimp only [argmaxIndexGo]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | heq
    · have ih := argmaxIndexGo_le f k (Nat.lt_of_succ_lt hk) j (Nat.lt_succ_iff.mp hlt)
      split_ifs with hcmp
      · exact ih.trans hcmp.le
      · exact ih
    · have hjk : j = ⟨k + 1, hk⟩ := Fin.ext heq
      subst hjk
      split_ifs with hcmp
      · exact le_rfl
      · exact not_lt.mp hcmp

/-- Optimality of `argmaxIndex`: `f j ≤ f (argmaxIndex hn f)` for every `j : Fin n`. -/
theorem le_argmaxIndex {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (j : Fin n) :
    f j ≤ f (argmaxIndex hn f) :=
  argmaxIndexGo_le f (n - 1) (Nat.sub_lt hn zero_lt_one) j (Nat.le_pred_of_lt j.isLt)

/-- Monotonicity equivalence between SoftMax probabilities and raw logits. -/
theorem softmaxProb_le_iff {C : ℕ} (z : Fin C → ℝ) (j k : Fin C) :
    softmaxProb z j ≤ softmaxProb z k ↔ z j ≤ z k := by
  rw [softmaxProb_def, softmaxProb_def]
  have hSumPos : 0 < ∑ m : Fin C, Real.exp (z m) :=
    Finset.sum_pos (fun m _ ↦ Real.exp_pos (z m)) ⟨j, Finset.mem_univ j⟩
  rw [div_le_div_iff_of_pos_right hSumPos, Real.exp_le_exp]

/-- Maximizing SoftMax class probabilities `softmaxProb z` coincides with maximizing the raw logit
vector `z`. -/
theorem argmaxIndex_softmaxProb_eq {C : ℕ} (hC : 0 < C) (z : Fin C → ℝ) :
    argmaxIndex hC (softmaxProb z) = argmaxIndex hC z := by
  have hgo : ∀ (k : ℕ) (hk : k < C),
      argmaxIndexGo (softmaxProb z) k hk = argmaxIndexGo z k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [argmaxIndexGo]
      rw [ih (Nat.lt_of_succ_lt hk)]
      have hlt : softmaxProb z (argmaxIndexGo z k (Nat.lt_of_succ_lt hk)) <
          softmaxProb z ⟨k + 1, hk⟩ ↔
          z (argmaxIndexGo z k (Nat.lt_of_succ_lt hk)) < z ⟨k + 1, hk⟩ := by
        rw [← not_le, ← not_le, softmaxProb_le_iff]
      simp only [hlt]
  exact hgo (C - 1) (Nat.sub_lt hC zero_lt_one)

/-- End-to-end noiseless-feedback LightCode encoder-decoder pair with `(K + D)` zero-padded round
inputs packaged as a `CausalNoiselessFeedbackCode K D`. -/
noncomputable def lightcodeNoiselessCode (K D dHidden dFeat : ℕ) {dMlp : ℕ} (α : Fin D → ℝ)
    (enc : LightCodeEncoder (K + D) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K) : CausalNoiselessFeedbackCode K D where
  encodeRound i m y := α i * enc.eval (noiselessRoundInput K D i (msgBitReal K m) y)
  causal i m y y' hPast := by
    rw [noiselessRoundInput_causal K D i (msgBitReal K m) y y' hPast]
  decode y := argmaxIndex (by positivity) (dec.evalLogits y)

/-- Definitional evaluation of `lightcodeNoiselessCode.encodeRound`. -/
@[simp]
theorem lightcodeNoiselessCode_encodeRound (K D dHidden dFeat : ℕ) {dMlp : ℕ} (α : Fin D → ℝ)
    (enc : LightCodeEncoder (K + D) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K)
    (i : Fin D) (m : Fin (2 ^ K)) (y : Fin D → ℝ) :
    (lightcodeNoiselessCode K D dHidden dFeat α enc dec).encodeRound i m y =
      lightcodeRoundTx α (fun r ↦ enc.eval (noiselessRoundInput K D r (msgBitReal K m) y)) i := by
  rfl

/-- End-to-end noiseless-feedback LightCode encoder-decoder pair with compact `K + (D - 1)` round
inputs packaged as a `CausalNoiselessFeedbackCode K D`. -/
noncomputable def lightcodeCompactNoiselessCode (K D dHidden dFeat : ℕ) {dMlp : ℕ}
    (α : Fin D → ℝ) (enc : LightCodeEncoder (K + (D - 1)) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K) : CausalNoiselessFeedbackCode K D where
  encodeRound i m y := α i * enc.eval (noiselessCompactRoundInput K D i (msgBitReal K m) y)
  causal i m y y' hPast := by
    rw [noiselessCompactRoundInput_causal K D i (msgBitReal K m) y y' hPast]
  decode y := argmaxIndex (by positivity) (dec.evalLogits y)

/-- Definitional evaluation of `lightcodeCompactNoiselessCode.encodeRound`. -/
@[simp]
theorem lightcodeCompactNoiselessCode_encodeRound (K D dHidden dFeat : ℕ) {dMlp : ℕ}
    (α : Fin D → ℝ) (enc : LightCodeEncoder (K + (D - 1)) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K)
    (i : Fin D) (m : Fin (2 ^ K)) (y : Fin D → ℝ) :
    (lightcodeCompactNoiselessCode K D dHidden dFeat α enc dec).encodeRound i m y =
      lightcodeRoundTx α
        (fun r ↦ enc.eval (noiselessCompactRoundInput K D r (msgBitReal K m) y)) i := by
  rfl

/-- End-to-end noisy-feedback LightCode encoder-decoder pair with `(K + 2 * D)` zero-padded round
inputs packaged as a `CausalNoisyFeedbackCode K D`, passing previous encoder outputs `xHist` and
estimated channel noises `yTildeHist j - xHist j` into `noisyRoundInput`. -/
noncomputable def lightcodeNoisyCode (K D dHidden dFeat : ℕ) {dMlp : ℕ} (α : Fin D → ℝ)
    (enc : LightCodeEncoder (K + 2 * D) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K) : CausalNoisyFeedbackCode K D where
  encodeRound i m xHist yTildeHist :=
    α i * enc.eval (noisyRoundInput K D i (msgBitReal K m) xHist (fun j ↦ yTildeHist j - xHist j))
  causal i m xHist xHist' yTildeHist yTildeHist' hX hY := by
    have hDiff : ∀ j : Fin D, j.val < i.val →
        yTildeHist j - xHist j = yTildeHist' j - xHist' j := fun j hj ↦ by
      rw [hX j hj, hY j hj]
    rw [noisyRoundInput_causal K D i (msgBitReal K m) xHist xHist'
      (fun j ↦ yTildeHist j - xHist j) (fun j ↦ yTildeHist' j - xHist' j) hX hDiff]
  decode y := argmaxIndex (by positivity) (dec.evalLogits y)

/-- Closed-loop noisy-feedback trajectory identity for `lightcodeNoisyCode`: at round `i`,
`runNoisyTx` evaluates `enc.eval` on the past encoder outputs and cumulative noises
`ωF j + ωB j`. -/
theorem lightcodeNoisyCode_runNoisyTx_eq (K D dHidden dFeat : ℕ) {dMlp : ℕ} (α : Fin D → ℝ)
    (enc : LightCodeEncoder (K + 2 * D) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K)
    (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) (i : Fin D) :
    (lightcodeNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ωF ωB i =
      α i * enc.eval (noisyRoundInput K D i (msgBitReal K m)
        ((lightcodeNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ωF ωB)
        (fun j ↦ ωF j + ωB j)) := by
  let code := lightcodeNoisyCode K D dHidden dFeat α enc dec
  rw [code.runNoisyTx_apply]
  change α i * enc.eval (noisyRoundInput K D i (msgBitReal K m)
    (code.runNoisyTx m ωF ωB)
    (fun j ↦ code.runNoisyFeedback m ωF ωB j - code.runNoisyTx m ωF ωB j)) = _
  have hDiff : ∀ j : Fin D, j.val < i.val →
      code.runNoisyFeedback m ωF ωB j - code.runNoisyTx m ωF ωB j = ωF j + ωB j :=
    fun j _ ↦ code.runNoisyFeedback_sub_tx m ωF ωB j
  rw [noisyRoundInput_causal K D i (msgBitReal K m)
    (code.runNoisyTx m ωF ωB) (code.runNoisyTx m ωF ωB) _ _ (fun _ _ ↦ rfl) hDiff]

/-- End-to-end noisy-feedback LightCode encoder-decoder pair with compact `K + 2 * (D - 1)` round
inputs packaged as a `CausalNoisyFeedbackCode K D`. -/
noncomputable def lightcodeCompactNoisyCode (K D dHidden dFeat : ℕ) {dMlp : ℕ} (α : Fin D → ℝ)
    (enc : LightCodeEncoder (K + 2 * (D - 1)) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K) : CausalNoisyFeedbackCode K D where
  encodeRound i m xHist yTildeHist :=
    α i * enc.eval
      (noisyCompactRoundInput K D i (msgBitReal K m) xHist (fun j ↦ yTildeHist j - xHist j))
  causal i m xHist xHist' yTildeHist yTildeHist' hX hY := by
    have hDiff : ∀ j : Fin D, j.val < i.val →
        yTildeHist j - xHist j = yTildeHist' j - xHist' j := fun j hj ↦ by
      rw [hX j hj, hY j hj]
    rw [noisyCompactRoundInput_causal K D i (msgBitReal K m) xHist xHist'
      (fun j ↦ yTildeHist j - xHist j) (fun j ↦ yTildeHist' j - xHist' j) hX hDiff]
  decode y := argmaxIndex (by positivity) (dec.evalLogits y)

/-- Closed-loop noisy-feedback trajectory identity for `lightcodeCompactNoisyCode`: at round `i`,
`runNoisyTx` evaluates `enc.eval` on the past encoder outputs and cumulative noises
`ωF j + ωB j`. -/
theorem lightcodeCompactNoisyCode_runNoisyTx_eq (K D dHidden dFeat : ℕ) {dMlp : ℕ}
    (α : Fin D → ℝ) (enc : LightCodeEncoder (K + 2 * (D - 1)) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K)
    (m : Fin (2 ^ K)) (ωF ωB : Fin D → ℝ) (i : Fin D) :
    (lightcodeCompactNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ωF ωB i =
      α i * enc.eval (noisyCompactRoundInput K D i (msgBitReal K m)
        ((lightcodeCompactNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ωF ωB)
        (fun j ↦ ωF j + ωB j)) := by
  let code := lightcodeCompactNoisyCode K D dHidden dFeat α enc dec
  rw [code.runNoisyTx_apply]
  change α i * enc.eval (noisyCompactRoundInput K D i (msgBitReal K m)
    (code.runNoisyTx m ωF ωB)
    (fun j ↦ code.runNoisyFeedback m ωF ωB j - code.runNoisyTx m ωF ωB j)) = _
  have hDiff : ∀ j : Fin D, j.val < i.val →
      code.runNoisyFeedback m ωF ωB j - code.runNoisyTx m ωF ωB j = ωF j + ωB j :=
    fun j _ ↦ code.runNoisyFeedback_sub_tx m ωF ωB j
  rw [noisyCompactRoundInput_causal K D i (msgBitReal K m)
    (code.runNoisyTx m ωF ωB) (code.runNoisyTx m ωF ωB) _ _ (fun _ _ ↦ rfl) hDiff]

/-- Whenever the normalized raw encoder outputs have integrable squares with average second moment
`1` per round and `∑ i, α i ^ 2 = D`, `lightcodeNoiselessCode` satisfies the unit-average `D`-round
sum power constraint `D * 1`. -/
theorem lightcodeNoiselessCode_satisfiesSumPowerConstraint (K D dHidden dFeat : ℕ) {dMlp : ℕ}
    (α : Fin D → ℝ) (enc : LightCodeEncoder (K + D) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K) (vff : ℝ≥0)
    (hAlpha : ∑ i : Fin D, α i ^ 2 = D)
    (hUnit : ∀ i : Fin D,
      (∀ m : Fin (2 ^ K),
        Integrable (fun ω ↦ (enc.eval (noiselessRoundInput K D i (msgBitReal K m)
          ((lightcodeNoiselessCode K D dHidden dFeat α enc dec).runNoiselessChannel m ω))) ^ 2)
          (awgnNoiseMeasure D vff)) ∧
        (∑ m : Fin (2 ^ K), ∫ ω, (enc.eval (noiselessRoundInput K D i (msgBitReal K m)
          ((lightcodeNoiselessCode K D dHidden dFeat α enc dec).runNoiselessChannel m ω))) ^ 2
          ∂awgnNoiseMeasure D vff) / 2 ^ K = 1) :
    (lightcodeNoiselessCode K D dHidden dFeat α enc dec).satisfiesSumPowerConstraint vff 1 := by
  rw [CausalNoiselessFeedbackCode.satisfiesSumPowerConstraint_def]
  have hEq : ∀ (i : Fin D) (m : Fin (2 ^ K)),
      (fun ω ↦ ((lightcodeNoiselessCode K D dHidden dFeat α enc dec).tx i m ω) ^ 2) =
        fun ω ↦ α i ^ 2 * (enc.eval (noiselessRoundInput K D i (msgBitReal K m)
          ((lightcodeNoiselessCode K D dHidden dFeat α enc dec).runNoiselessChannel
            m ω))) ^ 2 := by
    intro i m
    ext ω
    rw [CausalNoiselessFeedbackCode.tx_def, lightcodeNoiselessCode_encodeRound,
      lightcodeRoundTx_def, mul_pow]
  refine ⟨fun i m ↦ ?_, ?_⟩
  · rw [hEq i m]
    exact ((hUnit i).1 m).const_mul (α i ^ 2)
  · have hRound : ∀ i : Fin D,
        (∑ m : Fin (2 ^ K), ∫ ω,
          ((lightcodeNoiselessCode K D dHidden dFeat α enc dec).tx i m ω) ^ 2
          ∂awgnNoiseMeasure D vff) / 2 ^ K = α i ^ 2 := by
      intro i
      simp_rw [hEq i, integral_const_mul, ← Finset.mul_sum, mul_div_assoc, (hUnit i).2, mul_one]
    simp_rw [hRound, hAlpha, mul_one, le_rfl]

/-- Whenever the normalized raw noisy-feedback encoder outputs have integrable squares with average
second moment `1` per round and `∑ i, α i ^ 2 = D`, `lightcodeNoisyCode` satisfies the `D`-round
sum power constraint `D * 1`. -/
theorem lightcodeNoisyCode_satisfiesSumPowerConstraint (K D dHidden dFeat : ℕ) {dMlp : ℕ}
    (α : Fin D → ℝ) (enc : LightCodeEncoder (K + 2 * D) dHidden dFeat)
    (dec : LightCodeDecoder D dHidden dFeat dMlp K) (ch : NoisyAwgnFeedbackChannel)
    (hAlpha : ∑ i : Fin D, α i ^ 2 = D)
    (hUnit : ∀ i : Fin D,
      (∀ m : Fin (2 ^ K),
        Integrable (fun ω : (Fin D → ℝ) × (Fin D → ℝ) ↦
          (enc.eval (noisyRoundInput K D i (msgBitReal K m)
            ((lightcodeNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ω.1 ω.2)
            (fun j ↦ ω.1 j + ω.2 j))) ^ 2)
          (noisyAwgnNoiseMeasure D ch)) ∧
        (∑ m : Fin (2 ^ K), ∫ ω,
          (enc.eval (noisyRoundInput K D i (msgBitReal K m)
            ((lightcodeNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ω.1 ω.2)
            (fun j ↦ ω.1 j + ω.2 j))) ^ 2
          ∂noisyAwgnNoiseMeasure D ch) / 2 ^ K = 1) :
    (lightcodeNoisyCode K D dHidden dFeat α enc dec).satisfiesSumPowerConstraint ch 1 := by
  rw [CausalNoisyFeedbackCode.satisfiesSumPowerConstraint_def]
  have hEq : ∀ (i : Fin D) (m : Fin (2 ^ K)),
      (fun ω : (Fin D → ℝ) × (Fin D → ℝ) ↦
        ((lightcodeNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ω.1 ω.2 i) ^ 2) =
        fun ω ↦ α i ^ 2 * (enc.eval (noisyRoundInput K D i (msgBitReal K m)
          ((lightcodeNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ω.1 ω.2)
          (fun j ↦ ω.1 j + ω.2 j))) ^ 2 := by
    intro i m
    ext ω
    rw [lightcodeNoisyCode_runNoisyTx_eq, mul_pow]
  refine ⟨fun i m ↦ ?_, ?_⟩
  · rw [hEq i m]
    exact ((hUnit i).1 m).const_mul (α i ^ 2)
  · have hRound : ∀ i : Fin D,
        (∑ m : Fin (2 ^ K), ∫ ω,
          ((lightcodeNoisyCode K D dHidden dFeat α enc dec).runNoisyTx m ω.1 ω.2 i) ^ 2
          ∂noisyAwgnNoiseMeasure D ch) / 2 ^ K = α i ^ 2 := by
      intro i
      simp_rw [hEq i, integral_const_mul, ← Finset.mul_sum, mul_div_assoc, (hUnit i).2, mul_one]
    simp_rw [hRound, hAlpha, mul_one, le_rfl]

/-- Constant-`1` LightCode encoder (`wOut = 0`, `bOut = 1`) witnessing joint satisfiability of the
Bochner-integrable unit-power hypotheses. -/
def unitBiasEncoder (dIn dHidden dFeat : ℕ) : LightCodeEncoder dIn dHidden dFeat where
  fe := projectionFeatureExtractor dIn dHidden dFeat
  wOut := fun _ ↦ 0
  bOut := 1

/-- `unitBiasEncoder` evaluates identically to `1` on every input vector. -/
@[simp]
theorem unitBiasEncoder_eval (dIn dHidden dFeat : ℕ) (x : Fin dIn → ℝ) :
    (unitBiasEncoder dIn dHidden dFeat).eval x = 1 := by
  simp [LightCodeEncoder.eval_def, unitBiasEncoder]

/-- Non-vacuity witness: `unitBiasEncoder` with `α = 1` satisfies all hypotheses of
`lightcodeNoiselessCode_satisfiesSumPowerConstraint`. -/
theorem unitBiasLightcodeNoiseless_satisfiesSumPowerConstraint
    (K D dHidden dFeat dMlp : ℕ) (dec : LightCodeDecoder D dHidden dFeat dMlp K) (vff : ℝ≥0) :
    (lightcodeNoiselessCode K D dHidden dFeat (fun _ ↦ 1)
      (unitBiasEncoder (K + D) dHidden dFeat) dec).satisfiesSumPowerConstraint vff 1 := by
  refine lightcodeNoiselessCode_satisfiesSumPowerConstraint K D dHidden dFeat
    (fun _ ↦ 1) (unitBiasEncoder (K + D) dHidden dFeat) dec vff (by simp) fun i ↦ ⟨?_, ?_⟩
  · intro m
    simp
  · have hpow : ((2 : ℝ) ^ K) ≠ 0 := by positivity
    simp [integral_const, probReal_univ, hpow]

/-- Non-vacuity witness: `unitBiasEncoder` with `α = 1` satisfies all hypotheses of
`lightcodeNoisyCode_satisfiesSumPowerConstraint`. -/
theorem unitBiasLightcodeNoisy_satisfiesSumPowerConstraint
    (K D dHidden dFeat dMlp : ℕ) (dec : LightCodeDecoder D dHidden dFeat dMlp K)
    (ch : NoisyAwgnFeedbackChannel) :
    (lightcodeNoisyCode K D dHidden dFeat (fun _ ↦ 1)
      (unitBiasEncoder (K + 2 * D) dHidden dFeat) dec).satisfiesSumPowerConstraint ch 1 := by
  refine lightcodeNoisyCode_satisfiesSumPowerConstraint K D dHidden dFeat
    (fun _ ↦ 1) (unitBiasEncoder (K + 2 * D) dHidden dFeat) dec ch (by simp) fun i ↦ ⟨?_, ?_⟩
  · intro m
    simp
  · have hpow : ((2 : ℝ) ^ K) ≠ 0 := by positivity
    simp [integral_const, probReal_univ, hpow]

/-! ### Concrete rate-3/9 noisy and noiseless closed-loop LightCode instantiations -/

/-- Combined parameter count of `canonicalNoisyEncoder` (`3873`) and `canonicalNoiselessDecoder`
(`3680`), totaling `7553`. -/
theorem canonical_noisy_paramCount :
    canonicalNoisyEncoder.paramCount + canonicalNoiselessDecoder.paramCount = 7553 := by
  decide

/-- Combined parameter count of `canonicalNoisyEncoder` (`3873`) and
`paddedFigureNoiselessDecoder` (`3880`), totaling `7753`. -/
theorem padded_figure_noisy_paramCount :
    canonicalNoisyEncoder.paramCount + paddedFigureNoiselessDecoder.paramCount = 7753 := by
  decide

/-- Combined parameter count of `figureCompactNoisyEncoder` (`3809`) and `figureNoiselessDecoder`
(`3880`), totaling `7689`. -/
theorem figure_compact_noisy_paramCount :
    figureCompactNoisyEncoder.paramCount + figureNoiselessDecoder.paramCount = 7689 := by
  decide

/-- Compact `11`-input rate-`3/9` noiseless-feedback LightCode instantiation packaged as a
`CausalNoiselessFeedbackCode 3 9`. -/
noncomputable def figureNoiselessLightcode : CausalNoiselessFeedbackCode 3 9 :=
  lightcodeCompactNoiselessCode 3 9 32 16 (fun _ ↦ 1)
    figureNoiselessEncoder figureNoiselessDecoder

/-- Zero-padded `12`-input rate-`3/9` noiseless-feedback LightCode instantiation packaged as a
`CausalNoiselessFeedbackCode 3 9`. -/
noncomputable def canonicalNoiselessLightcode : CausalNoiselessFeedbackCode 3 9 :=
  lightcodeNoiselessCode 3 9 32 16 (fun _ ↦ 1)
    canonicalNoiselessEncoder canonicalNoiselessDecoder

/-- Zero-padded `21`-input rate-`3/9` noisy-feedback LightCode instantiation packaged as a
`CausalNoisyFeedbackCode 3 9`. -/
noncomputable def canonicalNoisyLightcode : CausalNoisyFeedbackCode 3 9 :=
  lightcodeNoisyCode 3 9 32 16 (fun _ ↦ 1)
    canonicalNoisyEncoder canonicalNoiselessDecoder

/-- Compact `19`-input rate-`3/9` noisy-feedback LightCode instantiation packaged as a
`CausalNoisyFeedbackCode 3 9`. -/
noncomputable def figureCompactNoisyLightcode : CausalNoisyFeedbackCode 3 9 :=
  lightcodeCompactNoisyCode 3 9 32 16 (fun _ ↦ 1)
    figureCompactNoisyEncoder figureNoiselessDecoder

private theorem sum_fin16_lt_three (f : Fin 16 → ℝ) (hf : ∀ j : Fin 16, 3 ≤ j.val → f j = 0) :
    ∑ j : Fin 16, f j = f 0 + f 1 + f 2 := by
  have hSub : ∑ j ∈ ({0, 1, 2} : Finset (Fin 16)), f j = ∑ j : Fin 16, f j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjMem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hjMem
    apply hf j
    omega
  rw [← hSub, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- At round `0`, `figureNoiselessLightcode` transmits the sum of the `3` message bits `u_k`. -/
theorem figureNoiselessLightcode_round0_tx (m : Fin (2 ^ 3)) (ω : Fin 9 → ℝ) :
    figureNoiselessLightcode.tx 0 m ω = ∑ k : Fin 3, msgBitReal 3 m k := by
  let y : Fin 9 → ℝ := figureNoiselessLightcode.runNoiselessChannel m ω
  rw [CausalNoiselessFeedbackCode.tx_def]
  change (lightcodeCompactNoiselessCode 3 9 32 16 (fun _ ↦ 1)
    figureNoiselessEncoder figureNoiselessDecoder).encodeRound 0 m y = _
  rw [lightcodeCompactNoiselessCode_encodeRound, lightcodeRoundTx_def, one_mul,
    LightCodeEncoder.eval_def, figureNoiselessEncoder_def, rate39Encoder_wOut, rate39Encoder_fe,
    rate39Encoder_bOut, add_zero]
  have hv : ∀ j : Fin (3 + (9 - 1)),
      0 ≤ noiselessCompactRoundInput 3 9 0 (msgBitReal 3 m) y j := by
    intro j
    rw [noiselessCompactRoundInput_def]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · rw [Fin.append_left, msgBitReal_def]
      exact Nat.cast_nonneg _
    · rw [Fin.append_right, causalCompactHistoryPrefix_apply]
      split_ifs with hj
      · exact False.elim (Nat.not_lt_zero b.val hj)
      · exact le_rfl
  have h16 : ∀ j : Fin 16,
      (if j.val < 3 then (1 : ℝ) else 0) *
        (canonicalFeatureExtractor 11).eval
          (noiselessCompactRoundInput 3 9 0 (msgBitReal 3 m) y) j =
      if h : j.val < 3 then msgBitReal 3 m ⟨j.val, h⟩ else 0 := by
    intro j
    rw [canonicalFeatureExtractor_eval_of_nonneg 11 _ hv]
    split_ifs with h3 hd
    · have hidx : (⟨j.val, hd⟩ : Fin (3 + (9 - 1))) = Fin.castAdd (9 - 1) ⟨j.val, h3⟩ := rfl
      rw [hidx, noiselessCompactRoundInput_msg, one_mul]
    · exact False.elim (hd (by omega))
    · simp
    · simp
  simp_rw [h16]
  rw [sum_fin16_lt_three _ (fun j hj ↦ dite_eq_right (Nat.not_lt.mpr hj)), Fin.sum_univ_three]
  rfl

/-- At round `0`, `canonicalNoiselessLightcode` transmits the sum of the `3` message bits `u_k`. -/
theorem canonicalNoiselessLightcode_round0_tx (m : Fin (2 ^ 3)) (ω : Fin 9 → ℝ) :
    canonicalNoiselessLightcode.tx 0 m ω = ∑ k : Fin 3, msgBitReal 3 m k := by
  let y : Fin 9 → ℝ := canonicalNoiselessLightcode.runNoiselessChannel m ω
  rw [CausalNoiselessFeedbackCode.tx_def]
  change (lightcodeNoiselessCode 3 9 32 16 (fun _ ↦ 1)
    canonicalNoiselessEncoder canonicalNoiselessDecoder).encodeRound 0 m y = _
  rw [lightcodeNoiselessCode_encodeRound, lightcodeRoundTx_def, one_mul, LightCodeEncoder.eval_def]
  rw [canonicalNoiselessEncoder_wOut, canonicalNoiselessEncoder_fe, canonicalNoiselessEncoder_bOut,
    add_zero]
  have hv : ∀ j : Fin (3 + 9),
      0 ≤ noiselessRoundInput 3 9 0 (msgBitReal 3 m) y j := by
    intro j
    rw [noiselessRoundInput_def]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · rw [Fin.append_left, msgBitReal_def]
      exact Nat.cast_nonneg _
    · rw [Fin.append_right, causalHistoryPrefix_apply, Fin.val_zero,
        dite_eq_right (Nat.not_lt_zero b.1)]
  have h16 : ∀ j : Fin 16,
      (if j.val < 3 then (1 : ℝ) else 0) *
        (canonicalFeatureExtractor 12).eval
          (noiselessRoundInput 3 9 0 (msgBitReal 3 m) y) j =
      if h : j.val < 3 then msgBitReal 3 m ⟨j.val, h⟩ else 0 := by
    intro j
    rw [canonicalFeatureExtractor_eval_of_nonneg 12 _ hv]
    split_ifs with h3 hd
    · have hidx : (⟨j.val, hd⟩ : Fin (3 + 9)) = Fin.castAdd 9 ⟨j.val, h3⟩ := rfl
      rw [hidx, noiselessRoundInput_msg, one_mul]
    · exact False.elim (hd (by omega))
    · simp
    · simp
  simp_rw [h16]
  rw [sum_fin16_lt_three _ (fun j hj ↦ dite_eq_right (Nat.not_lt.mpr hj)), Fin.sum_univ_three]
  rfl

private lemma canonicalNoisyEncoder_round0_eval (m : Fin (2 ^ 3)) (x n : Fin 9 → ℝ) :
    canonicalNoisyEncoder.eval (noisyRoundInput 3 9 0 (msgBitReal 3 m) x n) =
      ∑ k : Fin 3, msgBitReal 3 m k := by
  rw [LightCodeEncoder.eval_def, canonicalNoisyEncoder_def, rate39Encoder_wOut, rate39Encoder_fe,
    rate39Encoder_bOut, add_zero]
  have hv : ∀ j : Fin (3 + 2 * 9),
      0 ≤ noisyRoundInput 3 9 0 (msgBitReal 3 m) x n j := by
    intro j
    rw [noisyRoundInput_def]
    dsimp only
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)
      (j.cast (congrArg (3 + ·) (Nat.two_mul 9)))
    · rw [Fin.append_left, msgBitReal_def]
      exact Nat.cast_nonneg _
    · rw [Fin.append_right]
      refine Fin.addCases (fun a ↦ ?_) (fun b' ↦ ?_) b
      · rw [Fin.append_left, causalHistoryPrefix_apply, Fin.val_zero,
          dite_eq_right (Nat.not_lt_zero a.1)]
      · rw [Fin.append_right, causalHistoryPrefix_apply, Fin.val_zero,
          dite_eq_right (Nat.not_lt_zero b'.1)]
  have hMsg : ∀ (a : Fin 3) (ha : (a : ℕ) < 21),
      noisyRoundInput 3 9 0 (msgBitReal 3 m) x n ⟨a.1, ha⟩ = msgBitReal 3 m a := by
    intro a ha
    rw [noisyRoundInput_def]
    dsimp only
    have hcast : (⟨a.1, ha⟩ : Fin (3 + 2 * 9)).cast (congrArg (3 + ·) (Nat.two_mul 9)) =
        Fin.castAdd (9 + 9) a := rfl
    rw [hcast, Fin.append_left]
  have h16 : ∀ j : Fin 16,
      (if j.val < 3 then (1 : ℝ) else 0) *
        (canonicalFeatureExtractor 21).eval
          (noisyRoundInput 3 9 0 (msgBitReal 3 m) x n) j =
      if h : j.val < 3 then msgBitReal 3 m ⟨j.val, h⟩ else 0 := by
    intro j
    rw [canonicalFeatureExtractor_eval_of_nonneg 21 _ hv]
    split_ifs with h3 hd
    · rw [hMsg ⟨j.val, h3⟩ hd, one_mul]
    · exact False.elim (hd (by omega))
    · simp
    · simp
  simp_rw [h16]
  rw [sum_fin16_lt_three _ (fun j hj ↦ dite_eq_right (Nat.not_lt.mpr hj)), Fin.sum_univ_three]
  rfl

/-- At round `0`, `canonicalNoisyLightcode` transmits the sum of the `3` message bits `u_k`. -/
theorem canonicalNoisyLightcode_round0_tx (m : Fin (2 ^ 3)) (ωF ωB : Fin 9 → ℝ) :
    canonicalNoisyLightcode.runNoisyTx m ωF ωB 0 = ∑ k : Fin 3, msgBitReal 3 m k := by
  rw [canonicalNoisyLightcode, lightcodeNoisyCode_runNoisyTx_eq, one_mul]
  exact canonicalNoisyEncoder_round0_eval m _ _

/-- Concrete evaluation witnesses showing that `figureNoiselessLightcode`,
`canonicalNoiselessLightcode`, and `canonicalNoisyLightcode` transmit `0` for `m = 0`
(`u = (0, 0, 0)`) and `3` for `m = 7` (`u = (1, 1, 1)`) at round `0`. -/
theorem canonicalLightcode_round0_witnesses (ωF ωB : Fin 9 → ℝ) :
    figureNoiselessLightcode.tx 0 0 ωF = 0 ∧
      figureNoiselessLightcode.tx 0 7 ωF = 3 ∧
      canonicalNoiselessLightcode.tx 0 0 ωF = 0 ∧
      canonicalNoiselessLightcode.tx 0 7 ωF = 3 ∧
      canonicalNoisyLightcode.runNoisyTx 0 ωF ωB 0 = 0 ∧
      canonicalNoisyLightcode.runNoisyTx 7 ωF ωB 0 = 3 := by
  rw [figureNoiselessLightcode_round0_tx, figureNoiselessLightcode_round0_tx,
    canonicalNoiselessLightcode_round0_tx, canonicalNoiselessLightcode_round0_tx,
    canonicalNoisyLightcode_round0_tx, canonicalNoisyLightcode_round0_tx]
  have hm0 : ∀ k : Fin 3, (bitsToPamIndex 3).symm 0 k = 0 := by decide
  have hm7 : ∀ k : Fin 3, (bitsToPamIndex 3).symm 7 k = 1 := by decide
  simp only [msgBitReal_def, hm0, hm7, Fin.val_zero, Nat.cast_zero, Finset.sum_const_zero,
    Fin.val_one, Nat.cast_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  norm_num

end Papers.arxiv_2403_10751

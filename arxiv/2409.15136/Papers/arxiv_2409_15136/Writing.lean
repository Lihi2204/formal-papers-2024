module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marieke Heidema, Henk van Waarde, Bart
   Besselink, "Learning in memristive electrical circuits", arXiv:2409.15136v1,
   https://arxiv.org/abs/2409.15136v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15136.Switches

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Writing Algorithms for Memristive Crossbar Arrays

Formalization of Section IV.B (`Writing/continuous.tex`) of H. M. Heidema, H. J. van Waarde, and
B. Besselink, *Learning in Memristive Electrical Circuits* (`arXiv:2409.15136`).

## Main declarations

- **Single-switch selector and decoupled dynamics**: `singleSwitch`, `singleSwitch_def`,
  `isSwitchMatrix_singleSwitch`, `singleSwitch_mulVec`, `crossbarFlux_singleSwitch_self`,
  `crossbarFlux_singleSwitch_ne`, `crossbarCurrent_singleSwitch_inr_self`,
  `crossbarCurrent_singleSwitch_inr_ne`.
- **Algorithm 1 discrete controller and Lyapunov convergence**: `writingCtrlStep`,
  `writingCtrlStep_def`, `writingCtrlState`, `writingVoltSeq`, `writingVoltSeq_def`,
  `writingFluxSeq`, `writingFluxSeq_def`, `writingCurrSeq`, `writingCurrSeq_def`,
  `writingCtrlState_step_of_gt`, `writingLyapunov`, `writing_lyapunov_step`,
  `writing_closedLoop_tendsto`.
- **Piecewise-constant continuous-time input and termination**: `writingWave`,
  `writingSingleInput`, `writingSingleInput_def`, `intervalIntegrable_writingSingleInput`,
  `crossbarFlux_writingSingleInput_self`, `crossbarFlux_writingSingleInput_ne`,
  `crossbarCurrent_writingSingleInput_sample`, `IsWritingStopStep`, `singleMemristorStopSteps`,
  `singleMemristorStopSteps_eq`, `singleMemristorStopSteps_spec`, `singleMemristorStopTime`,
  `writingAlgorithm_terminates`.
- **Phase concatenation, Algorithm 2, and Corollary 1**: `concatHorizon`, `concatSwitch`,
  `concatInput`, `concatSchedule`, `concatSchedule_def`, `concatSwitch_isSwitchMatrix`,
  `intervalIntegrable_concatInput`, `crossbarFlux_concat`, `singleMemristorPhase`,
  `sequentialWritingPhases`, `concatHorizon_sequentialWritingPhases`,
  `sequentialWriting_solves_problem`.
- **Diagonal parallel writing (Remark 4)**: `diagSwitch`, `diagSwitch_def`,
  `isSwitchMatrix_diagSwitch`, `diagBatch_col_unique`, `diagBatch_row_unique`,
  `diagBatch_existsUnique_round`, `diagColRow?`, `diagRoundTime`, `diagRoundInput`,
  `diagRoundPhase`, `diagParallelPhases`, `diagParallelPhases_length`,
  `crossbarCurrent_diagSwitch_inr`, `diagonalParallelWriting_solves_problem`.

## Source correspondence

- `Writing/continuous.tex`: Single-switch selector Eqs. `\eqref{eqn: controller switches}`–
  `\eqref{eqn: controller current}` (`singleSwitch`, `crossbarFlux_singleSwitch_self`,
  `crossbarFlux_singleSwitch_ne`, `crossbarCurrent_singleSwitch_inr_self`,
  `crossbarCurrent_singleSwitch_inr_ne`), Algorithm 1 `\label{algorithm controller}`
  (`writingCtrlStep`, `writingCtrlState`, `writingSingleInput`), Theorem
  `\label{theorem algorithm}` (`writing_lyapunov_step`, `writing_closedLoop_tendsto`,
  `writingAlgorithm_terminates`), Algorithm 2 `\label{algorithm 2}` (`concatSchedule`,
  `sequentialWritingPhases`), Corollary 1 (`sequentialWriting_solves_problem`), and Remark 4
  (`diagSwitch`, `diagParallelPhases`, `diagonalParallelWriting_solves_problem`).

- Note: Strict positivity and strict monotonicity of `W_{kl}` together with Lipschitz constant
  `β > 0` enter through `IsCrossbarMemristorArray g β`, combining Assumptions 1 and 2.
-/

@[expose] public section

namespace Papers.arxiv_2409_15136

open scoped Matrix

private lemma intervalIntegrable_pi_of_coords {ι : Type*} [Fintype ι] {f : ℝ → ι → ℝ}
    {a b : ℝ} (h : ∀ i : ι, IntervalIntegrable (fun u ↦ f u i) MeasureTheory.volume a b) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ⟨MeasureTheory.integrable_pi_iff.mpr fun i ↦ (h i).1,
    MeasureTheory.integrable_pi_iff.mpr fun i ↦ (h i).2⟩

/-! ### 1. Single-switch selector and decoupled dynamics -/

section SingleSwitch

/-- Single-memristor switch selector closing only switch `(k, l)` and opening all others. -/
def singleSwitch {m n : ℕ} (k : Fin m) (l : Fin n) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  switchMatrix fun i j ↦ decide (i = k ∧ j = l)

theorem singleSwitch_def {m n : ℕ} (k : Fin m) (l : Fin n) :
    singleSwitch k l = switchMatrix fun i j ↦ decide (i = k ∧ j = l) := rfl

/-- The single-memristor selector `singleSwitch k l` is a valid switch matrix. -/
theorem isSwitchMatrix_singleSwitch {m n : ℕ} (k : Fin m) (l : Fin n) :
    IsSwitchMatrix (singleSwitch k l) :=
  isSwitchMatrix_switchMatrix _

@[simp, grind =]
theorem singleSwitch_mulVec {m n : ℕ} (k : Fin m) (l : Fin n)
    (v : Fin n × Fin m → ℝ) (ji : Fin n × Fin m) :
    (singleSwitch k l *ᵥ v) ji = if ji = (l, k) then v (l, k) else 0 := by
  rw [singleSwitch_def, switchMatrix_mulVec]
  by_cases h : ji = (l, k)
  · subst h; simp
  · have h' : ¬(ji.2 = k ∧ ji.1 = l) := fun ⟨h2, h1⟩ ↦ h (Prod.ext h1 h2)
    simp [h, h']

/-- Under `singleSwitch k l`, memristor `(k, l)` integrates `P_l^A - P_k^B`. -/
theorem crossbarFlux_singleSwitch_self {m n : ℕ} (k : Fin m) (l : Fin n)
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ₀ : Fin n × Fin m → ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fun u ↦ singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t) :
    crossbarFlux (fun _ ↦ singleSwitch k l) P φ₀ t (l, k) =
      φ₀ (l, k) + ∫ u in (0 : ℝ)..t, P u (Sum.inl l) - P u (Sum.inr k) := by
  rw [crossbarFlux_apply hint (l, k)]
  simp only [singleSwitch_mulVec, ↓reduceIte, crossbarIncidence_transpose_mulVec]

/-- Under `singleSwitch k l`, every memristor `(k', l') ≠ (k, l)` keeps its initial flux. -/
theorem crossbarFlux_singleSwitch_ne {m n : ℕ} (k : Fin m) (l : Fin n)
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ₀ : Fin n × Fin m → ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fun u ↦ singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t)
    {k' : Fin m} {l' : Fin n} (hkl : (k', l') ≠ (k, l)) :
    crossbarFlux (fun _ ↦ singleSwitch k l) P φ₀ t (l', k') = φ₀ (l', k') := by
  rw [crossbarFlux_apply hint (l', k')]
  have hne : (l', k') ≠ (l, k) := fun h ↦ hkl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  simp [hne]

/-- Under `singleSwitch k l`, `-J_k^B(t) = W_{kl}(φ_{kl}(t)) * (P_l^A(t) - P_k^B(t))`. -/
theorem crossbarCurrent_singleSwitch_inr_self {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (k : Fin m) (l : Fin n) (P : ℝ → Fin n ⊕ Fin m → ℝ) (φ₀ : Fin n × Fin m → ℝ) (t : ℝ) :
    -crossbarCurrent g (fun _ ↦ singleSwitch k l) P φ₀ t (Sum.inr k) =
      memductance (g k l) (crossbarFlux (fun _ ↦ singleSwitch k l) P φ₀ t (l, k)) *
        (P t (Sum.inl l) - P t (Sum.inr k)) := by
  rw [crossbarCurrent_inr, neg_neg, Finset.sum_eq_single l]
  · simp only [singleSwitch_mulVec, ↓reduceIte, memductanceDiag_mulVec,
      crossbarIncidence_transpose_mulVec]
  · intro j _ hjl
    have hne : (j, k) ≠ (l, k) := fun h ↦ hjl (congrArg Prod.fst h)
    simp only [singleSwitch_mulVec, hne, ↓reduceIte]
  · intro hl; exact (hl (Finset.mem_univ l)).elim

/-- Under `singleSwitch k l`, every row terminal `i ≠ k` carries zero current. -/
theorem crossbarCurrent_singleSwitch_inr_ne {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (k : Fin m) (l : Fin n) (P : ℝ → Fin n ⊕ Fin m → ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (t : ℝ) {i : Fin m} (hik : i ≠ k) :
    crossbarCurrent g (fun _ ↦ singleSwitch k l) P φ₀ t (Sum.inr i) = 0 := by
  rw [crossbarCurrent_inr, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : (j, i) ≠ (l, k) := fun h ↦ hik (congrArg Prod.snd h)
  simp only [singleSwitch_mulVec, hne, ↓reduceIte]

end SingleSwitch

/-! ### 2. Algorithm 1 discrete controller and Lyapunov convergence -/

section DiscreteController

/-- One discrete closed-loop feedback step of the single-memristor controller updating `(P, φ, J)`
via `J / P`. -/
noncomputable def writingCtrlStep (Wkl : ℝ → ℝ) (w_d T α : ℝ) (st : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let P' := α * (w_d + st.2.2 / st.1)
  let φ' := st.2.1 + T * P'
  (P', φ', -Wkl φ' * P')

theorem writingCtrlStep_def (Wkl : ℝ → ℝ) (w_d T α : ℝ) (st : ℝ × ℝ × ℝ) :
    writingCtrlStep Wkl w_d T α st =
      let P' := α * (w_d + st.2.2 / st.1)
      let φ' := st.2.1 + T * P'
      (P', φ', -Wkl φ' * P') := rfl

/-- Discrete state sequence `(P^i, φ^i, J^i)` produced by the single-memristor writing
controller. -/
noncomputable def writingCtrlState (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, φ_init, 0)
  | 1 => (1, φ_init + T, -Wkl (φ_init + T))
  | n + 2 => writingCtrlStep Wkl w_d T α (writingCtrlState Wkl w_d φ_init T α (n + 1))

@[simp] theorem writingCtrlState_zero (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingCtrlState Wkl w_d φ_init T α 0 = (0, φ_init, 0) := rfl
@[simp] theorem writingCtrlState_one (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingCtrlState Wkl w_d φ_init T α 1 = (1, φ_init + T, -Wkl (φ_init + T)) := rfl
@[simp] theorem writingCtrlState_add_two (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (n : ℕ) :
    writingCtrlState Wkl w_d φ_init T α (n + 2) =
      writingCtrlStep Wkl w_d T α (writingCtrlState Wkl w_d φ_init T α (n + 1)) := rfl

/-- Discrete applied voltage sequence `P^i` generated by the single-memristor controller. -/
noncomputable def writingVoltSeq (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) : ℝ :=
  (writingCtrlState Wkl w_d φ_init T α i).1

theorem writingVoltSeq_def (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) :
    writingVoltSeq Wkl w_d φ_init T α i = (writingCtrlState Wkl w_d φ_init T α i).1 := rfl

/-- Discrete sampled flux sequence `φ^i` generated by the single-memristor controller. -/
noncomputable def writingFluxSeq (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) : ℝ :=
  (writingCtrlState Wkl w_d φ_init T α i).2.1

theorem writingFluxSeq_def (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) :
    writingFluxSeq Wkl w_d φ_init T α i = (writingCtrlState Wkl w_d φ_init T α i).2.1 := rfl

/-- Discrete sampled row current sequence `J^i` generated by the single-memristor controller. -/
noncomputable def writingCurrSeq (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) : ℝ :=
  (writingCtrlState Wkl w_d φ_init T α i).2.2

theorem writingCurrSeq_def (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) :
    writingCurrSeq Wkl w_d φ_init T α i = (writingCtrlState Wkl w_d φ_init T α i).2.2 := rfl

@[simp] theorem writingVoltSeq_zero (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingVoltSeq Wkl w_d φ_init T α 0 = 0 := rfl
@[simp] theorem writingVoltSeq_one (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingVoltSeq Wkl w_d φ_init T α 1 = 1 := rfl
@[simp] theorem writingVoltSeq_add_two (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (n : ℕ) :
    writingVoltSeq Wkl w_d φ_init T α (n + 2) =
      α * (w_d + writingCurrSeq Wkl w_d φ_init T α (n + 1) /
        writingVoltSeq Wkl w_d φ_init T α (n + 1)) := rfl
@[simp] theorem writingFluxSeq_zero (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingFluxSeq Wkl w_d φ_init T α 0 = φ_init := rfl
@[simp] theorem writingFluxSeq_one (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingFluxSeq Wkl w_d φ_init T α 1 = φ_init + T := rfl
@[simp] theorem writingFluxSeq_add_two (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (n : ℕ) :
    writingFluxSeq Wkl w_d φ_init T α (n + 2) =
      writingFluxSeq Wkl w_d φ_init T α (n + 1) +
        T * writingVoltSeq Wkl w_d φ_init T α (n + 2) := rfl
@[simp] theorem writingCurrSeq_zero (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingCurrSeq Wkl w_d φ_init T α 0 = 0 := rfl
@[simp] theorem writingCurrSeq_one (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) :
    writingCurrSeq Wkl w_d φ_init T α 1 = -Wkl (φ_init + T) := rfl
@[simp] theorem writingCurrSeq_add_two (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (n : ℕ) :
    writingCurrSeq Wkl w_d φ_init T α (n + 2) =
      -Wkl (writingFluxSeq Wkl w_d φ_init T α (n + 2)) *
        writingVoltSeq Wkl w_d φ_init T α (n + 2) := rfl

theorem writingFluxSeq_succ (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) :
    writingFluxSeq Wkl w_d φ_init T α (i + 1) =
      writingFluxSeq Wkl w_d φ_init T α i + T * writingVoltSeq Wkl w_d φ_init T α (i + 1) := by
  cases i <;> simp

theorem writingCurrSeq_succ (Wkl : ℝ → ℝ) (w_d φ_init T α : ℝ) (i : ℕ) :
    writingCurrSeq Wkl w_d φ_init T α (i + 1) =
      -Wkl (writingFluxSeq Wkl w_d φ_init T α (i + 1)) *
        writingVoltSeq Wkl w_d φ_init T α (i + 1) := by
  cases i <;> simp

/-- As long as the single-memristor controller has not stopped before step `i ≥ 1`, `P^i ≠ 0`,
`J^i / P^i = -Wkl φ^i`, and `φ^{i+1} = φ^i - α * T * (Wkl φ^i - w_d)`. -/
theorem writingCtrlState_step_of_gt {Wkl : ℝ → ℝ} {w_d φ_init T α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∀ i : ℕ, 1 ≤ i →
      (∀ j : ℕ, 1 ≤ j → j < i →
        ε < |w_d + writingCurrSeq Wkl w_d φ_init T α j /
          writingVoltSeq Wkl w_d φ_init T α j|) →
      writingVoltSeq Wkl w_d φ_init T α i ≠ 0 ∧
        writingCurrSeq Wkl w_d φ_init T α i / writingVoltSeq Wkl w_d φ_init T α i =
          -Wkl (writingFluxSeq Wkl w_d φ_init T α i) ∧
        writingFluxSeq Wkl w_d φ_init T α (i + 1) =
          writingFluxSeq Wkl w_d φ_init T α i -
            α * T * (Wkl (writingFluxSeq Wkl w_d φ_init T α i) - w_d) := by
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  cases k with
  | zero =>
    intro _; refine ⟨one_ne_zero, by simp, ?_⟩
    simp only [Nat.reduceAdd, writingFluxSeq_add_two, writingVoltSeq_add_two,
      writingCurrSeq_one, writingVoltSeq_one, writingFluxSeq_one, div_one]; ring
  | succ k =>
    intro hgt
    have hstop := hgt (k + 1) (by omega) (Nat.lt_succ_self (k + 1))
    have hdiff_ne : w_d + writingCurrSeq Wkl w_d φ_init T α (k + 1) /
        writingVoltSeq Wkl w_d φ_init T α (k + 1) ≠ 0 := fun hz ↦ by
      rw [hz, abs_zero] at hstop; linarith
    have hV : writingVoltSeq Wkl w_d φ_init T α (k + 1 + 1) ≠ 0 := by
      simpa only [writingVoltSeq_add_two] using mul_ne_zero hα.ne' hdiff_ne
    have hratio : writingCurrSeq Wkl w_d φ_init T α (k + 1 + 1) /
        writingVoltSeq Wkl w_d φ_init T α (k + 1 + 1) =
        -Wkl (writingFluxSeq Wkl w_d φ_init T α (k + 1 + 1)) := by
      rw [writingCurrSeq_add_two, mul_div_cancel_right₀ _ hV]
    refine ⟨hV, hratio, ?_⟩
    rw [show k + 1 + 1 + 1 = (k + 1) + 2 from rfl, writingFluxSeq_add_two,
      writingVoltSeq_add_two, hratio]
    ring

/-- Quadratic Lyapunov function `L(φ) = (φ - φ_d) ^ 2` around the target flux `φ_d`. -/
def writingLyapunov (φ_d φ : ℝ) : ℝ := (φ - φ_d) ^ 2

theorem writingLyapunov_def (φ_d φ : ℝ) : writingLyapunov φ_d φ = (φ - φ_d) ^ 2 := rfl

@[simp] theorem writingLyapunov_nonneg (φ_d φ : ℝ) : 0 ≤ writingLyapunov φ_d φ := sq_nonneg _
@[simp] theorem writingLyapunov_eq_zero_iff (φ_d φ : ℝ) :
    writingLyapunov φ_d φ = 0 ↔ φ = φ_d := by
  rw [writingLyapunov_def, sq_eq_zero_iff, sub_eq_zero]

private lemma lipschitz_lyapunov_step {Wkl : ℝ → ℝ} {β α T : ℝ}
    (hW : IsLipschitzMemductance Wkl β) (hα : 0 < α) (hT : 0 < T) (hαT : α * T < 2 / β)
    (φ φ_d : ℝ) :
    ((φ - α * T * (Wkl φ - Wkl φ_d) - φ_d) ^ 2 - (φ - φ_d) ^ 2 ≤
      (α ^ 2 * T ^ 2 - 2 * α * T / β) * (Wkl φ - Wkl φ_d) ^ 2) ∧
    (φ ≠ φ_d → (φ - α * T * (Wkl φ - Wkl φ_d) - φ_d) ^ 2 - (φ - φ_d) ^ 2 < 0) := by
  have hsq : (Wkl φ - Wkl φ_d) ^ 2 / β ≤ (Wkl φ - Wkl φ_d) * (φ - φ_d) :=
    (div_le_iff₀' hW.pos_beta).mpr (hW.sq_sub_le_mul φ φ_d)
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * α * T)
  have hstep : (φ - α * T * (Wkl φ - Wkl φ_d) - φ_d) ^ 2 - (φ - φ_d) ^ 2 ≤
      (α ^ 2 * T ^ 2 - 2 * α * T / β) * (Wkl φ - Wkl φ_d) ^ 2 := by
    have h1 : (φ - α * T * (Wkl φ - Wkl φ_d) - φ_d) ^ 2 - (φ - φ_d) ^ 2 =
        -(2 * α * T * ((Wkl φ - Wkl φ_d) * (φ - φ_d))) +
          α ^ 2 * T ^ 2 * (Wkl φ - Wkl φ_d) ^ 2 := by ring
    have h2 : -(2 * α * T * ((Wkl φ - Wkl φ_d) ^ 2 / β)) +
        α ^ 2 * T ^ 2 * (Wkl φ - Wkl φ_d) ^ 2 =
        (α ^ 2 * T ^ 2 - 2 * α * T / β) * (Wkl φ - Wkl φ_d) ^ 2 := by ring
    linarith
  refine ⟨hstep, fun hne ↦ ?_⟩
  have hWsq : 0 < (Wkl φ - Wkl φ_d) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (hW.injective.ne hne))
  have hneg : α ^ 2 * T ^ 2 - 2 * α * T / β < 0 := by
    rw [show α ^ 2 * T ^ 2 - 2 * α * T / β = α * T * (α * T - 2 / β) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos hα hT) (sub_neg.mpr hαT)
  exact lt_of_le_of_lt hstep (mul_neg_of_neg_of_pos hneg hWsq)

/-- One-step Lyapunov decrease bound for memristor `(k, l)` under `α * T < 2 / β`. -/
theorem writing_lyapunov_step {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β α T : ℝ}
    (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n)
    (hα : 0 < α) (hT : 0 < T) (hαT : α * T < 2 / β) (φ φ_d : ℝ) :
    ((φ - α * T * (memductance (g k l) φ - memductance (g k l) φ_d) - φ_d) ^ 2 -
        (φ - φ_d) ^ 2 ≤
      (α ^ 2 * T ^ 2 - 2 * α * T / β) *
        (memductance (g k l) φ - memductance (g k l) φ_d) ^ 2) ∧
    (φ ≠ φ_d →
      (φ - α * T * (memductance (g k l) φ - memductance (g k l) φ_d) - φ_d) ^ 2 -
        (φ - φ_d) ^ 2 < 0) :=
  lipschitz_lyapunov_step (hg.isLipschitzMemductance k l) hα hT hαT φ φ_d

/-- Any trajectory of `φ_{i+1} = φ_i - α * T * (Wkl φ_i - Wkl φ_d)` converges to `φ_d` when
`0 < α`, `0 < T`, and `α * T < 2 / β`. -/
theorem writing_closedLoop_tendsto {Wkl : ℝ → ℝ} {β α T : ℝ}
    (hW : IsLipschitzMemductance Wkl β) (hα : 0 < α) (hT : 0 < T) (hαT : α * T < 2 / β)
    (φ_d : ℝ) (φ_seq : ℕ → ℝ)
    (hrec : ∀ i : ℕ, φ_seq (i + 1) = φ_seq i - α * T * (Wkl (φ_seq i) - Wkl φ_d)) :
    Filter.Tendsto φ_seq Filter.atTop (nhds φ_d) := by
  set c : ℝ := 2 * α * T / β - α ^ 2 * T ^ 2
  have hc_pos : 0 < c := by
    have hprod : 0 < α * T * (2 / β - α * T) := mul_pos (mul_pos hα hT) (sub_pos.mpr hαT)
    linarith [show α * T * (2 / β - α * T) = c by dsimp [c]; ring]
  have hstep : ∀ i : ℕ,
      c * (Wkl (φ_seq i) - Wkl φ_d) ^ 2 ≤
        (φ_seq i - φ_d) ^ 2 - (φ_seq (i + 1) - φ_d) ^ 2 := fun i ↦ by
    have hlyap := (lipschitz_lyapunov_step hW hα hT hαT (φ_seq i) φ_d).1
    rw [← hrec i] at hlyap
    have hneg : c * (Wkl (φ_seq i) - Wkl φ_d) ^ 2 =
        -((α ^ 2 * T ^ 2 - 2 * α * T / β) * (Wkl (φ_seq i) - Wkl φ_d) ^ 2) := by
      dsimp [c]; ring
    linarith
  have hsum_bd : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (Wkl (φ_seq i) - Wkl φ_d) ^ 2 ≤ (φ_seq 0 - φ_d) ^ 2 / c :=
    fun N ↦ (le_div_iff₀' hc_pos).mpr <| calc
      c * ∑ i ∈ Finset.range N, (Wkl (φ_seq i) - Wkl φ_d) ^ 2
          = ∑ i ∈ Finset.range N, c * (Wkl (φ_seq i) - Wkl φ_d) ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i ∈ Finset.range N, ((φ_seq i - φ_d) ^ 2 - (φ_seq (i + 1) - φ_d) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (φ_seq 0 - φ_d) ^ 2 - (φ_seq N - φ_d) ^ 2 :=
        Finset.sum_range_sub' (fun i ↦ (φ_seq i - φ_d) ^ 2) N
      _ ≤ (φ_seq 0 - φ_d) ^ 2 := sub_le_self _ (sq_nonneg _)
  have hs_zero := (summable_of_sum_range_le (fun i ↦ sq_nonneg _) hsum_bd).tendsto_atTop_zero
  have hW_tendsto : Filter.Tendsto (fun i ↦ Wkl (φ_seq i)) Filter.atTop (nhds (Wkl φ_d)) := by
    rw [Metric.tendsto_atTop] at hs_zero ⊢
    intro η hη
    obtain ⟨N, hN⟩ := hs_zero (η ^ 2) (sq_pos_of_pos hη)
    refine ⟨N, fun i hi ↦ ?_⟩
    have hsq := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hsq
    rw [Real.dist_eq, ← abs_of_pos hη]
    exact sq_lt_sq.mp hsq
  rw [Metric.tendsto_atTop] at hW_tendsto ⊢
  intro δ hδ
  set η : ℝ := min (Wkl φ_d - Wkl (φ_d - δ)) (Wkl (φ_d + δ) - Wkl φ_d)
  have hη : 0 < η := lt_min
    (sub_pos.mpr (hW.strictMono (sub_lt_self φ_d hδ)))
    (sub_pos.mpr (hW.strictMono (lt_add_of_pos_right φ_d hδ)))
  obtain ⟨N, hN⟩ := hW_tendsto η hη
  refine ⟨N, fun i hi ↦ ?_⟩
  have hdist := hN i hi
  rw [Real.dist_eq, abs_lt] at hdist
  have hle1 : η ≤ Wkl φ_d - Wkl (φ_d - δ) := min_le_left _ _
  have hle2 : η ≤ Wkl (φ_d + δ) - Wkl φ_d := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hW.strictMono.lt_iff_lt.mp (by linarith : Wkl (φ_d - δ) < Wkl (φ_seq i))],
    by linarith [hW.strictMono.lt_iff_lt.mp (by linarith : Wkl (φ_seq i) < Wkl (φ_d + δ))]⟩

end DiscreteController

/-! ### 3. Piecewise-constant continuous-time input and termination -/

section ContinuousInput

/-- Scalar piecewise-constant waveform taking `P_seq 1` on `[0, T]`, `P_seq (j + 1)` on
`(j * T, (j + 1) * T]` for `1 ≤ j < N`, and `0` elsewhere (identically `0` when `N = 0`). -/
noncomputable def writingWave (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  if N = 0 then 0
  else Set.indicator (Set.Icc 0 T) (fun _ ↦ P_seq 1) t +
    ∑ j ∈ Finset.Ico 1 N,
      Set.indicator (Set.Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)) (fun _ ↦ P_seq (j + 1)) t

theorem writingWave_def (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ) (t : ℝ) :
    writingWave P_seq T N t =
      if N = 0 then 0
      else Set.indicator (Set.Icc 0 T) (fun _ ↦ P_seq 1) t +
        ∑ j ∈ Finset.Ico 1 N,
          Set.indicator (Set.Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T))
            (fun _ ↦ P_seq (j + 1)) t := rfl

@[simp] theorem writingWave_zero (P_seq : ℕ → ℝ) (T t : ℝ) : writingWave P_seq T 0 t = 0 := by
  simp [writingWave_def]

private lemma writingWave_of_mem_Icc {P_seq : ℕ → ℝ} {T t : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) :
    writingWave P_seq T N t = P_seq 1 := by
  have hN0 : N ≠ 0 := by omega
  simp only [writingWave_def, hN0, ↓reduceIte, Set.indicator_of_mem ht]
  have hsum : ∑ j ∈ Finset.Ico 1 N, Set.indicator
      (Set.Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)) (fun _ ↦ P_seq (j + 1)) t = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    nlinarith [hmem.1, ht.2]
  rw [hsum, add_zero]

private lemma writingWave_of_mem_Ioc {P_seq : ℕ → ℝ} {T t : ℝ} {j N : ℕ}
    (hT : 0 < T) (hj1 : 1 ≤ j) (hjN : j < N)
    (ht : t ∈ Set.Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)) :
    writingWave P_seq T N t = P_seq (j + 1) := by
  have hN0 : N ≠ 0 := by omega
  have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hnot : t ∉ Set.Icc 0 T := fun h ↦ by nlinarith [ht.1, h.2]
  simp only [writingWave_def, hN0, ↓reduceIte, Set.indicator_of_notMem hnot, zero_add]
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem ht _
  · intro j' hj' hne
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j' + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [ht.1, hmem.2]
    · have hle : ((j + 1 : ℕ) : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hgt
      nlinarith [ht.2, hmem.1]
  · intro hmem; exact (hmem (Finset.mem_Ico.mpr ⟨hj1, hjN⟩)).elim

/-- Outside `[0, N * T]`, `writingWave` vanishes when `T ≥ 0`. -/
theorem writingWave_eq_zero_of_gt {P_seq : ℕ → ℝ} {T t : ℝ} {N : ℕ}
    (hT : 0 ≤ T) (ht : (N : ℝ) * T < t) : writingWave P_seq T N t = 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hnot : t ∉ Set.Icc 0 T := fun h ↦ by nlinarith [h.2]
  simp only [writingWave_def, hN, ↓reduceIte, Set.indicator_of_notMem hnot, zero_add]
  refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _
  have hjle : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
  nlinarith [hmem.2]

/-- At every sample time `i * T` (`1 ≤ i ≤ N`), `writingWave` takes value `P_seq i`. -/
theorem writingWave_at_step {P_seq : ℕ → ℝ} {T : ℝ} {i N : ℕ}
    (hT : 0 < T) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    writingWave P_seq T N ((i : ℝ) * T) = P_seq i := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · exact writingWave_of_mem_Icc hiN hT ⟨by positivity, by simp⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine writingWave_of_mem_Ioc hT (by omega) (by omega) ⟨?_, le_rfl⟩
    have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
    nlinarith

private lemma intervalIntegrable_indicator_meas {s : Set ℝ} (hs : MeasurableSet s)
    (v a b : ℝ) :
    IntervalIntegrable (Set.indicator s (fun _ : ℝ ↦ v)) MeasureTheory.volume a b :=
  ⟨(intervalIntegrable_const (c := v)).1.indicator hs,
    (intervalIntegrable_const (c := v)).2.indicator hs⟩

/-- `writingWave P_seq T N` is interval integrable on every interval `a..b`. -/
theorem intervalIntegrable_writingWave (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (writingWave P_seq T N) MeasureTheory.volume a b := by
  by_cases hN : N = 0
  · subst hN
    have heq0 : writingWave P_seq T 0 = fun _ ↦ 0 := by ext t; simp
    rw [heq0]; exact intervalIntegrable_const
  have heq : writingWave P_seq T N = fun t ↦
      Set.indicator (Set.Icc 0 T) (fun _ ↦ P_seq 1) t +
        ∑ j ∈ Finset.Ico 1 N, Set.indicator
          (Set.Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)) (fun _ ↦ P_seq (j + 1)) t := by
    ext t; simp only [writingWave_def, hN, ↓reduceIte]
  rw [heq]
  refine (intervalIntegrable_indicator_meas measurableSet_Icc (P_seq 1) a b).add ?_
  induction (Finset.Ico 1 N) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have heq_s : (fun t ↦ ∑ x ∈ insert j s, Set.indicator
        (Set.Ioc ((x : ℝ) * T) (((x + 1 : ℕ) : ℝ) * T)) (fun _ ↦ P_seq (x + 1)) t) =
        fun t ↦ Set.indicator (Set.Ioc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T))
          (fun _ ↦ P_seq (j + 1)) t +
          ∑ x ∈ s, Set.indicator (Set.Ioc ((x : ℝ) * T) (((x + 1 : ℕ) : ℝ) * T))
            (fun _ ↦ P_seq (x + 1)) t := by
      ext t; rw [Finset.sum_insert hj]
    rw [heq_s]
    exact (intervalIntegrable_indicator_meas measurableSet_Ioc (P_seq (j + 1)) a b).add ih

/-- Continuous-time terminal voltage input for the single-memristor controller on column `l`. -/
noncomputable def writingSingleInput {m n : ℕ} (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ) (l : Fin n)
    (t : ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun l' ↦ if l' = l then writingWave P_seq T N t else 0) (fun _ ↦ 0)

theorem writingSingleInput_def {m n : ℕ} (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ) (l : Fin n)
    (t : ℝ) :
    writingSingleInput (m := m) P_seq T N l t =
      Sum.elim (fun l' ↦ if l' = l then writingWave P_seq T N t else 0) (fun _ ↦ 0) := rfl

@[simp] theorem writingSingleInput_inl {m n : ℕ} (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ)
    (l l' : Fin n) (t : ℝ) :
    writingSingleInput (m := m) P_seq T N l t (Sum.inl l') =
      if l' = l then writingWave P_seq T N t else 0 := rfl
@[simp] theorem writingSingleInput_inr {m n : ℕ} (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ)
    (l : Fin n) (k : Fin m) (t : ℝ) :
    writingSingleInput (m := m) P_seq T N l t (Sum.inr k) = 0 := rfl

/-- The driving term `singleSwitch k l *ᵥ Dᵀ *ᵥ writingSingleInput ...` is interval integrable. -/
theorem intervalIntegrable_writingSingleInput {m n : ℕ} (k : Fin m) (l : Fin n)
    (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable
      (fun u ↦ singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ writingSingleInput P_seq T N l u)
      MeasureTheory.volume a b := by
  refine intervalIntegrable_pi_of_coords fun ji ↦ ?_
  by_cases h : ji = (l, k)
  · subst h
    have heq : (fun u ↦ (singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ
        writingSingleInput P_seq T N l u) (l, k)) = writingWave P_seq T N := by ext u; simp
    rw [heq]; exact intervalIntegrable_writingWave P_seq T N a b
  · have heq : (fun u ↦ (singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ
        writingSingleInput P_seq T N l u) ji) = fun _ ↦ 0 := by ext u; simp [h]
    rw [heq]; exact intervalIntegrable_const

/-- Integral of `writingWave` over `[i * T, (i + 1) * T]` for `i < N`. -/
theorem integral_writingWave_step {P_seq : ℕ → ℝ} {T : ℝ} {i N : ℕ}
    (hT : 0 < T) (hi : i < N) :
    ∫ u in ((i : ℝ) * T)..(((i + 1 : ℕ) : ℝ) * T), writingWave P_seq T N u =
      T * P_seq (i + 1) := by
  have hle : (i : ℝ) * T ≤ ((i + 1 : ℕ) : ℝ) * T := by
    have hleN : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
    nlinarith
  have heq : Set.EqOn (writingWave P_seq T N) (fun _ ↦ P_seq (i + 1))
      (Set.Ioo ((i : ℝ) * T) (((i + 1 : ℕ) : ℝ) * T)) := fun u hu ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact writingWave_of_mem_Icc hi hT ⟨by simpa using hu.1.le, by simpa using hu.2.le⟩
    · exact writingWave_of_mem_Ioc hT hipos hi ⟨hu.1, hu.2.le⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hle heq]
  simp only [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Integral of `writingWave` over `[0, i * T]` for `i ≤ N`. -/
theorem integral_writingWave_eq {P_seq : ℕ → ℝ} {T : ℝ} {i N : ℕ}
    (hT : 0 < T) (hi : i ≤ N) :
    ∫ u in (0 : ℝ)..((i : ℝ) * T), writingWave P_seq T N u =
      ∑ j ∈ Finset.range i, T * P_seq (j + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_writingWave P_seq T N 0 ((i : ℝ) * T))
      (intervalIntegrable_writingWave P_seq T N ((i : ℝ) * T) (((i + 1 : ℕ) : ℝ) * T))
    rw [← hsplit, ih (Nat.le_of_succ_le hi), integral_writingWave_step hT hi,
      Finset.sum_range_succ]

/-- Exact discrete-continuous flux agreement for `writingSingleInput` at sample times `i * T`
(`i ≤ N`). -/
theorem crossbarFlux_writingSingleInput_self {m n : ℕ} (k : Fin m) (l : Fin n)
    (Wkl : ℝ → ℝ) (w_d T α : ℝ) (hT : 0 < T) (φ₀ : Fin n × Fin m → ℝ) {i N : ℕ} (hi : i ≤ N) :
    crossbarFlux (fun _ ↦ singleSwitch k l)
        (writingSingleInput (writingVoltSeq Wkl w_d (φ₀ (l, k)) T α) T N l)
        φ₀ ((i : ℝ) * T) (l, k) =
      writingFluxSeq Wkl w_d (φ₀ (l, k)) T α i := by
  rw [crossbarFlux_singleSwitch_self k l
    (intervalIntegrable_writingSingleInput k l _ T N 0 ((i : ℝ) * T))]
  simp only [writingSingleInput_inl, ↓reduceIte, writingSingleInput_inr, sub_zero]
  rw [integral_writingWave_eq hT hi]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih (Nat.le_of_succ_le hi), writingFluxSeq_succ]

/-- Under `singleSwitch k l` and `writingSingleInput`, all memristors `(k', l') ≠ (k, l)` remain
unchanged. -/
theorem crossbarFlux_writingSingleInput_ne {m n : ℕ} (k : Fin m) (l : Fin n)
    (P_seq : ℕ → ℝ) (T : ℝ) (N : ℕ) (φ₀ : Fin n × Fin m → ℝ) (t : ℝ)
    {k' : Fin m} {l' : Fin n} (hkl : (k', l') ≠ (k, l)) :
    crossbarFlux (fun _ ↦ singleSwitch k l) (writingSingleInput P_seq T N l) φ₀ t (l', k') =
      φ₀ (l', k') :=
  crossbarFlux_singleSwitch_ne k l (intervalIntegrable_writingSingleInput k l P_seq T N 0 t) hkl

/-- Exact sample current agreement `-J_k^B(i * T) = -J^i` for `1 ≤ i ≤ N`. -/
theorem crossbarCurrent_writingSingleInput_sample {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (k : Fin m) (l : Fin n) (w_d T α : ℝ) (hT : 0 < T) (φ₀ : Fin n × Fin m → ℝ)
    {i N : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    -crossbarCurrent g (fun _ ↦ singleSwitch k l)
        (writingSingleInput (writingVoltSeq (memductance (g k l)) w_d (φ₀ (l, k)) T α) T N l)
        φ₀ ((i : ℝ) * T) (Sum.inr k) =
      -writingCurrSeq (memductance (g k l)) w_d (φ₀ (l, k)) T α i := by
  rw [crossbarCurrent_singleSwitch_inr_self,
    crossbarFlux_writingSingleInput_self k l (memductance (g k l)) w_d T α hT φ₀ hiN]
  simp only [writingSingleInput_inl, ↓reduceIte, writingSingleInput_inr, sub_zero,
    writingWave_at_step hT hi1 hiN]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  rw [writingCurrSeq_succ]; ring

/-- Exact stopping step predicate for the single-memristor writing controller. -/
def IsWritingStopStep (Wkl : ℝ → ℝ) (w_d φ_init ε T α : ℝ) (N : ℕ) : Prop :=
  if N = 0 then |w_d - Wkl φ_init| ≤ ε
  else ε < |w_d - Wkl φ_init| ∧
    (∀ j : ℕ, 1 ≤ j → j < N →
      ε < |w_d + writingCurrSeq Wkl w_d φ_init T α j /
        writingVoltSeq Wkl w_d φ_init T α j|) ∧
    |w_d + writingCurrSeq Wkl w_d φ_init T α N /
      writingVoltSeq Wkl w_d φ_init T α N| ≤ ε

theorem isWritingStopStep_def (Wkl : ℝ → ℝ) (w_d φ_init ε T α : ℝ) (N : ℕ) :
    IsWritingStopStep Wkl w_d φ_init ε T α N ↔
      (if N = 0 then |w_d - Wkl φ_init| ≤ ε
       else ε < |w_d - Wkl φ_init| ∧
         (∀ j : ℕ, 1 ≤ j → j < N →
           ε < |w_d + writingCurrSeq Wkl w_d φ_init T α j /
             writingVoltSeq Wkl w_d φ_init T α j|) ∧
         |w_d + writingCurrSeq Wkl w_d φ_init T α N /
           writingVoltSeq Wkl w_d φ_init T α N| ≤ ε) := Iff.rfl

private lemma isWritingStopStep_unique {Wkl : ℝ → ℝ} {w_d φ_init ε T α : ℝ} {N₁ N₂ : ℕ}
    (h1 : IsWritingStopStep Wkl w_d φ_init ε T α N₁)
    (h2 : IsWritingStopStep Wkl w_d φ_init ε T α N₂) : N₁ = N₂ := by
  by_contra hne
  wlog hlt : N₁ < N₂ generalizing N₁ N₂
  · exact this h2 h1 (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have h2ne : N₂ ≠ 0 := by omega
  simp only [isWritingStopStep_def, h2ne, ↓reduceIte] at h2
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN1
  · simp only [isWritingStopStep_def, ↓reduceIte] at h1; linarith [h2.1]
  · simp only [isWritingStopStep_def, hN1.ne', ↓reduceIte] at h1
    linarith [h2.2.1 N₁ hN1 hlt, h1.2.2]

private lemma exists_isWritingStopStep_of_lipschitz {Wkl : ℝ → ℝ} {β w_d φ_init ε T α φ_d : ℝ}
    (hW : IsLipschitzMemductance Wkl β) (hw : Wkl φ_d = w_d)
    (hε : 0 < ε) (hα : 0 < α) (hT : 0 < T) (hαT : α * T < 2 / β) :
    ∃ N : ℕ, IsWritingStopStep Wkl w_d φ_init ε T α N := by
  classical
  by_cases h0 : |w_d - Wkl φ_init| ≤ ε
  · exact ⟨0, by simp [isWritingStopStep_def, h0]⟩
  have h0gt : ε < |w_d - Wkl φ_init| := lt_of_not_ge h0
  by_contra hno
  have hall : ∀ j : ℕ, 1 ≤ j →
      ε < |w_d + writingCurrSeq Wkl w_d φ_init T α j /
        writingVoltSeq Wkl w_d φ_init T α j| := fun j hj1 ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_contra hle
      apply hno
      refine ⟨j, ?_⟩
      have hj0 : j ≠ 0 := by omega
      simp only [isWritingStopStep_def, hj0, ↓reduceIte]
      exact ⟨h0gt, fun j' hj'1 hj'lt ↦ ih j' hj'lt hj'1, le_of_not_gt hle⟩
  let φ_cl : ℕ → ℝ := fun r ↦ writingFluxSeq Wkl w_d φ_init T α (r + 1)
  have hrec : ∀ r : ℕ, φ_cl (r + 1) = φ_cl r - α * T * (Wkl (φ_cl r) - Wkl φ_d) := fun r ↦ by
    simpa [φ_cl, hw] using (writingCtrlState_step_of_gt hα hε (r + 1) (by omega)
      fun j hj1 _ ↦ hall j hj1).2.2
  have hWt : Filter.Tendsto (fun r ↦ Wkl (φ_cl r)) Filter.atTop (nhds w_d) :=
    hw ▸ hW.continuous.continuousAt.tendsto.comp
      (writing_closedLoop_tendsto hW hα hT hαT φ_d φ_cl hrec)
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp hWt) ε hε
  have hrat := (writingCtrlState_step_of_gt hα hε (r + 1) (by omega)
    fun j hj1 _ ↦ hall j hj1).2.1
  have hgt_r := hall (r + 1) (by omega)
  rw [hrat, ← sub_eq_add_neg] at hgt_r
  have hdist := hr r le_rfl
  rw [Real.dist_eq, abs_sub_comm] at hdist
  linarith

/-- Canonical stopping step count `N` of the single-memristor controller for memristor `(k, l)`. -/
noncomputable def singleMemristorStopSteps {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (k : Fin m) (l : Fin n) : ℕ := by
  classical
  exact if h : ∃ N, IsWritingStopStep (memductance (g k l)) (W_d k l) (φ₀ (l, k)) ε T α N
    then Nat.find h else 0

/-- Any step index `N` satisfying `IsWritingStopStep` equals `singleMemristorStopSteps`. -/
theorem singleMemristorStopSteps_eq {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ}
    {W_d : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} {φ₀ : Fin n × Fin m → ℝ}
    {T α : ℝ} {k : Fin m} {l : Fin n} {N : ℕ}
    (h : IsWritingStopStep (memductance (g k l)) (W_d k l) (φ₀ (l, k)) ε T α N) :
    singleMemristorStopSteps g W_d ε φ₀ T α k l = N := by
  classical
  dsimp only [singleMemristorStopSteps]
  split_ifs with hex
  · exact isWritingStopStep_unique (Nat.find_spec hex) h
  · exact absurd ⟨N, h⟩ hex

/-- Canonical finite stopping time `N * T` of the single-memristor controller for `(k, l)`. -/
noncomputable def singleMemristorStopTime {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (k : Fin m) (l : Fin n) : ℝ :=
  (singleMemristorStopSteps g W_d ε φ₀ T α k l : ℝ) * T

theorem singleMemristorStopTime_def {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (k : Fin m) (l : Fin n) :
    singleMemristorStopTime g W_d ε φ₀ T α k l =
      (singleMemristorStopSteps g W_d ε φ₀ T α k l : ℝ) * T := rfl

theorem singleMemristorStopTime_nonneg {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (k : Fin m) (l : Fin n) :
    0 ≤ singleMemristorStopTime g W_d ε φ₀ T α k l :=
  mul_nonneg (Nat.cast_nonneg _) hT

/-- Exact specification of `singleMemristorStopSteps` when `W_d ∈ desiredMemductances g`,
`0 < ε`, `0 < α`, `0 < T`, and `α * T < 2 / β`. -/
theorem singleMemristorStopSteps_spec {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}
    (hg : IsCrossbarMemristorArray g β) {W_d : Matrix (Fin m) (Fin n) ℝ}
    (hW : W_d ∈ desiredMemductances g) {ε α T : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hT : 0 < T) (hαT : α * T < 2 / β) (φ₀ : Fin n × Fin m → ℝ) (k : Fin m) (l : Fin n) :
    let N := singleMemristorStopSteps g W_d ε φ₀ T α k l
    let P := writingSingleInput
      (writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α) T N l
    IsWritingStopStep (memductance (g k l)) (W_d k l) (φ₀ (l, k)) ε T α N ∧
    IntervalIntegrable (fun u ↦ singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 ((N : ℝ) * T) ∧
    |W_d k l - memductanceMat g
      (crossbarFlux (fun _ ↦ singleSwitch k l) P φ₀ ((N : ℝ) * T)) k l| ≤ ε ∧
    (∀ k' l', (k', l') ≠ (k, l) →
      crossbarFlux (fun _ ↦ singleSwitch k l) P φ₀ ((N : ℝ) * T) (l', k') = φ₀ (l', k')) := by
  obtain ⟨φ_hat, hφ_hat⟩ := (mem_desiredMemductances_iff_of_array hg).mp hW
  have hw : memductance (g k l) (φ_hat (l, k)) = W_d k l := by
    rw [← memductanceMat_apply g φ_hat k l, hφ_hat]
  obtain ⟨N₀, hN₀⟩ := exists_isWritingStopStep_of_lipschitz (φ_init := φ₀ (l, k))
    (hg.isLipschitzMemductance k l) hw hε hα hT hαT
  have hstop : IsWritingStopStep (memductance (g k l)) (W_d k l) (φ₀ (l, k)) ε T α
      (singleMemristorStopSteps g W_d ε φ₀ T α k l) :=
    (singleMemristorStopSteps_eq hN₀).symm ▸ hN₀
  set N := singleMemristorStopSteps g W_d ε φ₀ T α k l
  refine ⟨hstop, intervalIntegrable_writingSingleInput k l _ T N 0 ((N : ℝ) * T), ?_, ?_⟩
  · rw [memductanceMat_apply, crossbarFlux_writingSingleInput_self k l _ _ T α hT φ₀ le_rfl]
    rcases Nat.eq_zero_or_pos N with hN0 | hN
    · simp only [isWritingStopStep_def, hN0, ↓reduceIte] at hstop; simpa [hN0] using hstop
    · simp only [isWritingStopStep_def, hN.ne', ↓reduceIte] at hstop
      have hrat := (writingCtrlState_step_of_gt hα hε N hN hstop.2.1).2.1
      have hle := hstop.2.2; rw [hrat] at hle; simpa [sub_eq_add_neg] using hle
  · intro k' l' hne; exact crossbarFlux_writingSingleInput_ne k l _ T N φ₀ ((N : ℝ) * T) hne

/-- Under `IsCrossbarMemristorArray g β`, `W_d ∈ desiredMemductances g`, `0 < ε`, `0 < α`,
`0 < T`, and `α * T < 2 / β`, the single-memristor writing controller terminates in finite time
`(N : ℝ) * T ≥ 0`, driving memristor `(k, l)` within `ε` of `W_d k l` while leaving all other
memristors unchanged. -/
theorem writingAlgorithm_terminates {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}
    (hg : IsCrossbarMemristorArray g β) {W_d : Matrix (Fin m) (Fin n) ℝ}
    (hW : W_d ∈ desiredMemductances g) {ε : ℝ} (hε : 0 < ε) (k : Fin m) (l : Fin n)
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (hαT : α * T < 2 / β) (φ₀ : Fin n × Fin m → ℝ) :
    ∃ N : ℕ,
      let P := writingSingleInput
        (writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α) T N l
      IntervalIntegrable (fun u ↦ singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
        MeasureTheory.volume 0 ((N : ℝ) * T) ∧
      |W_d k l - memductanceMat g
        (crossbarFlux (fun _ ↦ singleSwitch k l) P φ₀ ((N : ℝ) * T)) k l| ≤ ε ∧
      (∀ k' l', (k', l') ≠ (k, l) →
        crossbarFlux (fun _ ↦ singleSwitch k l) P φ₀ ((N : ℝ) * T) (l', k') = φ₀ (l', k')) ∧
      (N = 0 → |W_d k l - memductanceMat g φ₀ k l| ≤ ε) ∧
      (1 ≤ N →
        |W_d k l + writingCurrSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α N /
          writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α N| ≤ ε ∧
        (∀ j, 1 ≤ j → j < N →
          ε < |W_d k l + writingCurrSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α j /
            writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α j|) ∧
        (∀ i, 1 ≤ i → i ≤ N →
          writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α i ≠ 0)) := by
  have hs := singleMemristorStopSteps_spec hg hW hε hα hT hαT φ₀ k l
  set N := singleMemristorStopSteps g W_d ε φ₀ T α k l
  refine ⟨N, hs.2.1, hs.2.2.1, hs.2.2.2, fun hN0 ↦ ?_, fun hN1 ↦ ?_⟩
  · have hstop := hs.1
    simp only [isWritingStopStep_def, hN0, ↓reduceIte] at hstop
    simpa [memductanceMat_apply] using hstop
  · have hstop := hs.1
    have hN0 : N ≠ 0 := by omega
    simp only [isWritingStopStep_def, hN0, ↓reduceIte] at hstop
    refine ⟨hstop.2.2, hstop.2.1, fun i hi1 hiN ↦ (writingCtrlState_step_of_gt hα hε i hi1
      fun j hj1 hji ↦ hstop.2.1 j hj1 (lt_of_lt_of_le hji hiN)).1⟩

end ContinuousInput

/-! ### 4. Phase concatenation, Algorithm 2, and Corollary 1 -/

section PhaseConcatenation

/-- Total horizon obtained by summing durations of a list of `(duration, S, P)` phases. -/
def concatHorizon {m n : ℕ} :
    List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ)) → ℝ
  | [] => 0
  | (d, _, _) :: rest => d + concatHorizon rest

@[simp] theorem concatHorizon_nil {m n : ℕ} :
    concatHorizon (m := m) (n := n) [] = 0 := rfl
@[simp] theorem concatHorizon_cons {m n : ℕ} (d : ℝ)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (P : ℝ → Fin n ⊕ Fin m → ℝ)
    (rest : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))) :
    concatHorizon ((d, S, P) :: rest) = d + concatHorizon rest := rfl

theorem concatHorizon_nonneg {m n : ℕ}
    {phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))}
    (hdur : ∀ p ∈ phases, 0 ≤ p.1) : 0 ≤ concatHorizon phases := by
  induction phases with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨d, S, P⟩
    exact add_nonneg (hdur (d, S, P) (by simp)) (ih fun q hq ↦ hdur q (by simp [hq]))

/-- Concatenated switch trajectory across a list of phases (defaulting to `1` on empty lists). -/
noncomputable def concatSwitch {m n : ℕ} :
    List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ)) →
      ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ
  | [], _ => 1
  | (d, S, _) :: rest, t => if t ≤ d then S t else concatSwitch rest (t - d)

/-- Concatenated terminal voltage input across a list of phases. -/
noncomputable def concatInput {m n : ℕ} :
    List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ)) →
      ℝ → Fin n ⊕ Fin m → ℝ
  | [], _ => 0
  | (d, _, P) :: rest, t => if t ≤ d then P t else concatInput rest (t - d)

/-- Concatenated `(switch, input)` pair across a list of `(duration, S, P)` phases. -/
noncomputable def concatSchedule {m n : ℕ}
    (phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))) :
    (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ) :=
  (concatSwitch phases, concatInput phases)

theorem concatSchedule_def {m n : ℕ}
    (phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))) :
    concatSchedule phases = (concatSwitch phases, concatInput phases) := rfl

@[simp]
theorem concatSchedule_fst {m n : ℕ}
    (phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))) :
    (concatSchedule phases).1 = concatSwitch phases := rfl

@[simp]
theorem concatSchedule_snd {m n : ℕ}
    (phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))) :
    (concatSchedule phases).2 = concatInput phases := rfl

/-- `concatSwitch` produces a valid switch matrix at every time `t ∈ [0, concatHorizon phases]`. -/
theorem concatSwitch_isSwitchMatrix {m n : ℕ}
    {phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))}
    (hdur : ∀ p ∈ phases, 0 ≤ p.1)
    (hS : ∀ p ∈ phases, ∀ t ∈ Set.Icc 0 p.1, IsSwitchMatrix (p.2.1 t)) :
    ∀ t ∈ Set.Icc 0 (concatHorizon phases), IsSwitchMatrix (concatSwitch phases t) := by
  induction phases with
  | nil => intro t _; exact isSwitchMatrix_one m n
  | cons p rest ih =>
    rcases p with ⟨d, S, P⟩
    intro t ⟨ht0, htle⟩
    rw [concatHorizon_cons] at htle
    rw [concatSwitch]
    split_ifs with htd
    · exact hS (d, S, P) (by simp) t ⟨ht0, htd⟩
    · exact ih (fun q hq ↦ hdur q (by simp [hq])) (fun q hq ↦ hS q (by simp [hq])) (t - d)
        ⟨by linarith, by linarith⟩

private lemma intervalIntegrable_concat_head {m n : ℕ} (d : ℝ) (hd : 0 ≤ d)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (P : ℝ → Fin n ⊕ Fin m → ℝ)
    (rest : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ)))
    (hint : IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 d) :
    IntervalIntegrable (fun u ↦ concatSwitch ((d, S, P) :: rest) u *ᵥ
        (crossbarIncidence m n)ᵀ *ᵥ concatInput ((d, S, P) :: rest) u)
      MeasureTheory.volume 0 d := by
  refine hint.congr fun u hu ↦ ?_
  rw [Set.uIoc_of_le hd] at hu
  simp [concatSwitch, concatInput, hu.2]

private lemma intervalIntegrable_concat_tail {m n : ℕ} (d : ℝ)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (P : ℝ → Fin n ⊕ Fin m → ℝ)
    (rest : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ)))
    (hT_rest : 0 ≤ concatHorizon rest)
    (hrest : IntervalIntegrable (fun u ↦ concatSwitch rest u *ᵥ
        (crossbarIncidence m n)ᵀ *ᵥ concatInput rest u)
      MeasureTheory.volume 0 (concatHorizon rest)) :
    IntervalIntegrable (fun u ↦ concatSwitch ((d, S, P) :: rest) u *ᵥ
        (crossbarIncidence m n)ᵀ *ᵥ concatInput ((d, S, P) :: rest) u)
      MeasureTheory.volume d (d + concatHorizon rest) := by
  have hshift := hrest.comp_sub_right d
  rw [zero_add, add_comm (concatHorizon rest) d] at hshift
  refine hshift.congr fun u hu ↦ ?_
  rw [Set.uIoc_of_le (le_add_of_nonneg_right hT_rest)] at hu
  simp [concatSwitch, concatInput, not_le.mpr hu.1]

/-- The concatenated driving term is interval integrable on `[0, concatHorizon phases]`. -/
theorem intervalIntegrable_concatInput {m n : ℕ}
    {phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))}
    (hdur : ∀ p ∈ phases, 0 ≤ p.1)
    (hint : ∀ p ∈ phases,
      IntervalIntegrable (fun u ↦ p.2.1 u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ p.2.2 u)
        MeasureTheory.volume 0 p.1) :
    IntervalIntegrable
      (fun u ↦ concatSwitch phases u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ concatInput phases u)
      MeasureTheory.volume 0 (concatHorizon phases) := by
  induction phases with
  | nil => simp [concatHorizon_nil]
  | cons p rest ih =>
    rcases p with ⟨d, S, P⟩
    have hrest_dur : ∀ q ∈ rest, 0 ≤ q.1 := fun q hq ↦ hdur q (by simp [hq])
    rw [concatHorizon_cons]
    exact (intervalIntegrable_concat_head d (hdur (d, S, P) (by simp)) S P rest
        (hint (d, S, P) (by simp))).trans
      (intervalIntegrable_concat_tail d S P rest (concatHorizon_nonneg hrest_dur)
        (ih hrest_dur fun q hq ↦ hint q (by simp [hq])))

/-- The terminal flux after a concatenated schedule equals the sequential fold of phase updates. -/
theorem crossbarFlux_concat {m n : ℕ}
    {phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))}
    (hdur : ∀ p ∈ phases, 0 ≤ p.1)
    (hint : ∀ p ∈ phases,
      IntervalIntegrable (fun u ↦ p.2.1 u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ p.2.2 u)
        MeasureTheory.volume 0 p.1)
    (φ₀ : Fin n × Fin m → ℝ) :
    crossbarFlux (concatSwitch phases) (concatInput phases) φ₀ (concatHorizon phases) =
      phases.foldl (fun φ p ↦ crossbarFlux p.2.1 p.2.2 φ p.1) φ₀ := by
  induction phases generalizing φ₀ with
  | nil => simp [concatHorizon_nil, crossbarFlux_zero]
  | cons p rest ih =>
    rcases p with ⟨d, S, P⟩
    have hd : 0 ≤ d := hdur (d, S, P) (by simp)
    have hrest_dur : ∀ q ∈ rest, 0 ≤ q.1 := fun q hq ↦ hdur q (by simp [hq])
    have hrest_int : ∀ q ∈ rest,
        IntervalIntegrable (fun u ↦ q.2.1 u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ q.2.2 u)
          MeasureTheory.volume 0 q.1 := fun q hq ↦ hint q (by simp [hq])
    have hT_rest : 0 ≤ concatHorizon rest := concatHorizon_nonneg hrest_dur
    let F : List _ → ℝ → Fin n × Fin m → ℝ :=
      fun ph u ↦ concatSwitch ph u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ concatInput ph u
    have h1_int := intervalIntegrable_concat_head d hd S P rest (hint (d, S, P) (by simp))
    have h2_int := intervalIntegrable_concat_tail d S P rest hT_rest
      (intervalIntegrable_concatInput hrest_dur hrest_int)
    have h1_eq : ∫ u in (0 : ℝ)..d, F ((d, S, P) :: rest) u =
        ∫ u in (0 : ℝ)..d, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hd] at hu; simp [F, concatSwitch, concatInput, hu.2]
    have h2_eq : ∫ u in d..(d + concatHorizon rest), F ((d, S, P) :: rest) u =
        ∫ v in (0 : ℝ)..(concatHorizon rest), F rest v := by
      have hcongr : ∫ u in d..(d + concatHorizon rest), F ((d, S, P) :: rest) u =
          ∫ u in d..(d + concatHorizon rest), F rest (u - d) :=
        intervalIntegral.integral_congr_Ioo_of_le (le_add_of_nonneg_right hT_rest) fun u hu ↦ by
          simp [F, concatSwitch, concatInput, not_le.mpr hu.1]
      rw [hcongr, intervalIntegral.integral_comp_sub_right (F rest) d, sub_self,
        add_sub_cancel_left]
    rw [List.foldl_cons, ← ih hrest_dur hrest_int (crossbarFlux S P φ₀ d),
      crossbarFlux_def, crossbarFlux_def, crossbarFlux_def, concatHorizon_cons]
    change φ₀ + ∫ u in (0 : ℝ)..(d + concatHorizon rest), F ((d, S, P) :: rest) u =
      (φ₀ + ∫ u in (0 : ℝ)..d, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u) +
        ∫ v in (0 : ℝ)..(concatHorizon rest), F rest v
    rw [← intervalIntegral.integral_add_adjacent_intervals h1_int h2_int, h1_eq, h2_eq, add_assoc]

/-- Single-memristor phase `(duration, singleSwitch k l, writingSingleInput ...)`. -/
noncomputable def singleMemristorPhase {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (k : Fin m) (l : Fin n) :
    ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ) :=
  (singleMemristorStopTime g W_d ε φ₀ T α k l,
    fun _ ↦ singleSwitch k l,
    writingSingleInput (writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α)
      T (singleMemristorStopSteps g W_d ε φ₀ T α k l) l)

/-- Sequential writing phase list over `List.product (List.finRange m) (List.finRange n)`. -/
noncomputable def sequentialWritingPhases {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) :
    List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ)) :=
  (List.product (List.finRange m) (List.finRange n)).map fun p ↦
    singleMemristorPhase g W_d ε φ₀ T α p.1 p.2

/-- Total duration of `sequentialWritingPhases` equals `∑ k, ∑ l, singleMemristorStopTime`. -/
theorem concatHorizon_sequentialWritingPhases {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ) (T α : ℝ) :
    concatHorizon (sequentialWritingPhases g W_d ε φ₀ T α) =
      ∑ k : Fin m, ∑ l : Fin n, singleMemristorStopTime g W_d ε φ₀ T α k l := by
  have hconcat : ∀ (A B : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ))),
      concatHorizon (A ++ B) = concatHorizon A + concatHorizon B := by
    intro A B; induction A with
    | nil => simp
    | cons x xs iha => rcases x with ⟨d, S, P⟩; simp [iha, add_assoc]
  have hprod : ∀ (L₁ : List (Fin m)) (L₂ : List (Fin n)),
      concatHorizon ((L₁.product L₂).map fun p ↦ singleMemristorPhase g W_d ε φ₀ T α p.1 p.2) =
      (L₁.map fun k ↦ (L₂.map fun l ↦
        singleMemristorStopTime g W_d ε φ₀ T α k l).sum).sum := by
    intro L₁ L₂; induction L₁ with
    | nil => simp [List.product]
    | cons k rest ih =>
      have hmap : ∀ (L : List (Fin n)),
          concatHorizon (L.map fun l ↦ singleMemristorPhase g W_d ε φ₀ T α k l) =
          (L.map fun l ↦ singleMemristorStopTime g W_d ε φ₀ T α k l).sum := fun L ↦ by
        induction L with
        | nil => simp
        | cons l ls ihl =>
          rw [List.map_cons, concatHorizon_cons, List.map_cons, List.sum_cons, ihl]; rfl
      change concatHorizon (((L₂.map (k, ·)) ++ rest.product L₂).map _) = _
      rw [List.map_append, hconcat, List.map_map, Function.comp_def]
      simp [hmap, ih]
  rw [sequentialWritingPhases, hprod]
  simp only [← Fin.sum_univ_def]

private lemma foldl_singleMemristorPhase_invariant {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ}
    {β : ℝ} (hg : IsCrossbarMemristorArray g β) {W_d : Matrix (Fin m) (Fin n) ℝ}
    (hW : W_d ∈ desiredMemductances g) {ε α T : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hT : 0 < T) (hαT : α * T < 2 / β) (φ₀ : Fin n × Fin m → ℝ) :
    ∀ (L : List (Fin m × Fin n)), L.Nodup →
      ∀ ψ : Fin n × Fin m → ℝ, (∀ p ∈ L, ψ (p.2, p.1) = φ₀ (p.2, p.1)) →
      let φ_end := (L.map fun p ↦ singleMemristorPhase g W_d ε φ₀ T α p.1 p.2).foldl
        (fun φ q ↦ crossbarFlux q.2.1 q.2.2 φ q.1) ψ
      (∀ p ∈ L, |W_d p.1 p.2 - memductanceMat g φ_end p.1 p.2| ≤ ε) ∧
      (∀ q : Fin m × Fin n, q ∉ L → φ_end (q.2, q.1) = ψ (q.2, q.1)) := by
  intro L; induction L with
  | nil => intro _ ψ _; simp
  | cons a rest ih =>
    intro hnodup ψ hagree
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_notin, hrest_nodup⟩ := hnodup
    have hspec := singleMemristorStopSteps_spec hg hW hε hα hT hαT φ₀ a.1 a.2
    let S_a : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := fun _ ↦ singleSwitch a.1 a.2
    let P_a := writingSingleInput (m := m)
      (writingVoltSeq (memductance (g a.1 a.2)) (W_d a.1 a.2) (φ₀ (a.2, a.1)) T α)
      T (singleMemristorStopSteps g W_d ε φ₀ T α a.1 a.2) a.2
    let d_a := singleMemristorStopTime g W_d ε φ₀ T α a.1 a.2
    let ψ₁ := crossbarFlux S_a P_a ψ d_a
    have hψ₁_self : ψ₁ (a.2, a.1) = crossbarFlux S_a P_a φ₀ d_a (a.2, a.1) := by
      have hint_ψ := intervalIntegrable_writingSingleInput a.1 a.2
        (writingVoltSeq (memductance (g a.1 a.2)) (W_d a.1 a.2) (φ₀ (a.2, a.1)) T α)
        T (singleMemristorStopSteps g W_d ε φ₀ T α a.1 a.2) 0 d_a
      change crossbarFlux S_a P_a ψ d_a (a.2, a.1) = crossbarFlux S_a P_a φ₀ d_a (a.2, a.1)
      rw [crossbarFlux_singleSwitch_self a.1 a.2 hint_ψ,
        crossbarFlux_singleSwitch_self a.1 a.2 hint_ψ, hagree a (by simp)]
    have hψ₁_ne : ∀ q : Fin m × Fin n, q ≠ a → ψ₁ (q.2, q.1) = ψ (q.2, q.1) := fun q hqa ↦
      crossbarFlux_writingSingleInput_ne a.1 a.2 _ T _ ψ d_a
        (fun h ↦ hqa (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
    have ih_res := ih hrest_nodup ψ₁ fun p hp ↦ by
      rw [hψ₁_ne p (fun h ↦ ha_notin (h ▸ hp))]; exact hagree p (by simp [hp])
    rw [List.map_cons, List.foldl_cons]
    change (∀ p ∈ a :: rest, |W_d p.1 p.2 - memductanceMat g
      ((rest.map fun p ↦ singleMemristorPhase g W_d ε φ₀ T α p.1 p.2).foldl
        (fun φ q ↦ crossbarFlux q.2.1 q.2.2 φ q.1) ψ₁) p.1 p.2| ≤ ε) ∧
      (∀ q : Fin m × Fin n, q ∉ a :: rest →
        ((rest.map fun p ↦ singleMemristorPhase g W_d ε φ₀ T α p.1 p.2).foldl
          (fun φ q ↦ crossbarFlux q.2.1 q.2.2 φ q.1) ψ₁) (q.2, q.1) = ψ (q.2, q.1))
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hprest
      · rw [memductanceMat_apply, ih_res.2 p ha_notin, hψ₁_self]
        simpa [memductanceMat_apply, S_a, P_a, d_a, singleMemristorStopTime_def] using hspec.2.2.1
      · exact ih_res.1 p hprest
    · rw [ih_res.2 q (fun h ↦ hq (by simp [h])), hψ₁_ne q (fun h ↦ hq (by simp [h]))]

private lemma solvesWritingProblem_concat {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ}
    {W_d : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} {φ₀ : Fin n × Fin m → ℝ}
    (phases : List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ×
      (ℝ → Fin n ⊕ Fin m → ℝ)))
    (hdur : ∀ p ∈ phases, 0 ≤ p.1)
    (hS : ∀ p ∈ phases, ∀ t ∈ Set.Icc 0 p.1, IsSwitchMatrix (p.2.1 t))
    (hint : ∀ p ∈ phases,
      IntervalIntegrable (fun u ↦ p.2.1 u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ p.2.2 u)
        MeasureTheory.volume 0 p.1)
    (hfold : ∀ (k : Fin m) (l : Fin n),
      |W_d k l - memductanceMat g
        (phases.foldl (fun φ p ↦ crossbarFlux p.2.1 p.2.2 φ p.1) φ₀) k l| ≤ ε) :
    SolvesWritingProblem g W_d ε φ₀ (concatHorizon phases)
      (concatSwitch phases) (concatInput phases) := by
  rw [solvesWritingProblem_iff]
  refine ⟨concatHorizon_nonneg hdur, concatSwitch_isSwitchMatrix hdur hS,
    intervalIntegrable_concatInput hdur hint, fun k l ↦ ?_⟩
  rw [crossbarFlux_concat hdur hint φ₀]
  exact hfold k l

/-- Concatenating single-memristor writing phases sequentially across all memristors solves the
writing problem in finite time `∑ k, ∑ l, singleMemristorStopTime ... k l`. -/
theorem sequentialWriting_solves_problem {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}
    (hg : IsCrossbarMemristorArray g β) {W_d : Matrix (Fin m) (Fin n) ℝ}
    (hW : W_d ∈ desiredMemductances g) {ε α T : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hT : 0 < T) (hαT : α * T < 2 / β) (φ₀ : Fin n × Fin m → ℝ) :
    SolvesWritingProblem g W_d ε φ₀
      (∑ k : Fin m, ∑ l : Fin n, singleMemristorStopTime g W_d ε φ₀ T α k l)
      (concatSwitch (sequentialWritingPhases g W_d ε φ₀ T α))
      (concatInput (sequentialWritingPhases g W_d ε φ₀ T α)) := by
  let phases := sequentialWritingPhases g W_d ε φ₀ T α
  rw [← concatHorizon_sequentialWritingPhases g W_d ε φ₀ T α]
  refine solvesWritingProblem_concat phases ?_ ?_ ?_ fun k l ↦ ?_
  · rintro p hp; rcases List.mem_map.mp hp with ⟨⟨k, l⟩, _, rfl⟩
    exact singleMemristorStopTime_nonneg g W_d ε φ₀ hT.le α k l
  · rintro p hp t _; rcases List.mem_map.mp hp with ⟨⟨k, l⟩, _, rfl⟩
    exact isSwitchMatrix_singleSwitch k l
  · rintro p hp; rcases List.mem_map.mp hp with ⟨⟨k, l⟩, _, rfl⟩
    exact (singleMemristorStopSteps_spec hg hW hε hα hT hαT φ₀ k l).2.1
  · exact (foldl_singleMemristorPhase_invariant hg hW hε hα hT hαT φ₀
      (List.product (List.finRange m) (List.finRange n))
      ((List.nodup_finRange m).product (List.nodup_finRange n)) φ₀ (fun _ _ ↦ rfl)).1
      (k, l) (List.mem_product.mpr ⟨List.mem_finRange k, List.mem_finRange l⟩)

end PhaseConcatenation

/-! ### 5. Diagonal parallel writing -/

section DiagonalParallel

private lemma eq_of_add_mod_eq {a b c R : ℕ} (ha : a < R) (hb : b < R)
    (h : (a + c) % R = (b + c) % R) : a = b := by
  wlog hab : a ≤ b
  · exact (this hb ha h.symm (le_of_not_ge hab)).symm
  have hdiv1 := Nat.div_add_mod (a + c) R
  have hdiv2 := Nat.div_add_mod (b + c) R
  rcases eq_or_lt_of_le (Nat.div_le_div_right (Nat.add_le_add_right hab c)) with hqe | hqlt
  · rw [hqe, h] at hdiv1; omega
  · have : R ≤ R * ((b + c) / R) - R * ((a + c) / R) := by
      have : (a + c) / R + 1 ≤ (b + c) / R := hqlt; nlinarith
    omega

/-- Diagonal parallel switch matrix for round `r : Fin (max m n)`. -/
def diagSwitch (m n : ℕ) (r : Fin (max m n)) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  switchMatrix fun k l ↦ decide ((k.1 + r.1) % max m n = l.1)

theorem diagSwitch_def (m n : ℕ) (r : Fin (max m n)) :
    diagSwitch m n r = switchMatrix fun k l ↦ decide ((k.1 + r.1) % max m n = l.1) := rfl

/-- The diagonal round selector `diagSwitch m n r` is a valid switch matrix. -/
theorem isSwitchMatrix_diagSwitch (m n : ℕ) (r : Fin (max m n)) :
    IsSwitchMatrix (diagSwitch m n r) :=
  isSwitchMatrix_switchMatrix _

@[simp, grind =]
theorem diagSwitch_mulVec {m n : ℕ} (r : Fin (max m n))
    (v : Fin n × Fin m → ℝ) (lk : Fin n × Fin m) :
    (diagSwitch m n r *ᵥ v) lk =
      if (lk.2.1 + r.1) % max m n = lk.1.1 then v lk else 0 := by
  rw [diagSwitch_def, switchMatrix_mulVec]
  by_cases h : (lk.2.1 + r.1) % max m n = lk.1.1 <;> simp [h]

/-- Within each diagonal round `r`, each row `k` has at most one active column `l`. -/
theorem diagBatch_col_unique {m n : ℕ} (r : Fin (max m n)) (k : Fin m)
    {l₁ l₂ : Fin n}
    (h1 : (k.1 + r.1) % max m n = l₁.1) (h2 : (k.1 + r.1) % max m n = l₂.1) :
    l₁ = l₂ :=
  Fin.ext (h1.symm.trans h2)

/-- Within each diagonal round `r`, each column `l` has at most one active row `k`. -/
theorem diagBatch_row_unique {m n : ℕ} (r : Fin (max m n)) (l : Fin n)
    {k₁ k₂ : Fin m}
    (h1 : (k₁.1 + r.1) % max m n = l.1) (h2 : (k₂.1 + r.1) % max m n = l.1) :
    k₁ = k₂ :=
  Fin.ext (eq_of_add_mod_eq (lt_of_lt_of_le k₁.2 (le_max_left m n))
    (lt_of_lt_of_le k₂.2 (le_max_left m n)) (h1.trans h2.symm))

/-- Every memristor `(k, l)` belongs to a unique diagonal round `r : Fin (max m n)`. -/
theorem diagBatch_existsUnique_round {m n : ℕ} (k : Fin m) (l : Fin n) :
    ∃! r : Fin (max m n), (k.1 + r.1) % max m n = l.1 := by
  let R := max m n
  have hR : 0 < R := lt_of_lt_of_le k.pos (le_max_left m n)
  let r₀ : Fin R := ⟨(l.1 + R - k.1) % R, Nat.mod_lt _ hR⟩
  have hk_lt : k.1 < R := lt_of_lt_of_le k.2 (le_max_left m n)
  have hl_lt : l.1 < R := lt_of_lt_of_le l.2 (le_max_right m n)
  have hr₀ : (k.1 + r₀.1) % R = l.1 := by
    change (k.1 + (l.1 + R - k.1) % R) % R = l.1
    rw [Nat.add_mod_mod, show k.1 + (l.1 + R - k.1) = l.1 + R by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hl_lt]
  refine ⟨r₀, hr₀, fun r hr ↦ Fin.ext ?_⟩
  exact eq_of_add_mod_eq r.2 r₀.2 (c := k.1) (by rw [add_comm r.1, add_comm r₀.1, hr, hr₀])

/-- Unique active row index paired with column `l` during diagonal round `r`, if any. -/
def diagColRow? (m n : ℕ) (r : Fin (max m n)) (l : Fin n) : Option (Fin m) :=
  let kVal := (l.1 + max m n - r.1) % max m n
  if hk : kVal < m then some ⟨kVal, hk⟩ else none

theorem diagColRow?_eq_some_iff {m n : ℕ} (r : Fin (max m n)) (l : Fin n) (k : Fin m) :
    diagColRow? m n r l = some k ↔ (k.1 + r.1) % max m n = l.1 := by
  let R := max m n
  have hR : 0 < R := lt_of_lt_of_le k.pos (le_max_left m n)
  have hl_lt : l.1 < R := lt_of_lt_of_le l.2 (le_max_right m n)
  have hk_lt : k.1 < R := lt_of_lt_of_le k.2 (le_max_left m n)
  have hmod : ((l.1 + R - r.1) % R + r.1) % R = l.1 := by
    rw [Nat.mod_add_mod, show l.1 + R - r.1 + r.1 = l.1 + R by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hl_lt]
  constructor
  · intro h; dsimp [diagColRow?] at h; split_ifs at h with hk
    cases h; exact hmod
  · intro h
    have heq : (l.1 + R - r.1) % R = k.1 :=
      eq_of_add_mod_eq (Nat.mod_lt _ hR) hk_lt (hmod.trans h.symm)
    dsimp only [diagColRow?]
    split_ifs with hk
    · exact congrArg some (Fin.ext heq)
    · exact absurd (heq ▸ k.2) hk

private lemma le_foldr_max_zero {x : ℝ} {L : List ℝ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_max_left _ _
    · exact (ih hrest).trans (le_max_right _ _)

private lemma zero_le_foldr_max_zero (L : List ℝ) : 0 ≤ L.foldr max 0 := by
  induction L with | nil => simp | cons a rest ih => exact ih.trans (le_max_right _ _)

/-- Duration of diagonal round `r` (maximum single-memristor stopping time among active pairs). -/
noncomputable def diagRoundTime {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (r : Fin (max m n)) : ℝ :=
  (((List.finRange m).product (List.finRange n)).filterMap fun p ↦
    if (p.1.1 + r.1) % max m n = p.2.1 then
      some (singleMemristorStopTime g W_d ε φ₀ T α p.1 p.2)
    else none).foldr max 0

theorem diagRoundTime_nonneg {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (r : Fin (max m n)) :
    0 ≤ diagRoundTime g W_d ε φ₀ T α r :=
  zero_le_foldr_max_zero _

/-- Every active memristor `(k, l)` in round `r` stops at or before `diagRoundTime`. -/
theorem singleMemristorStopTime_le_diagRoundTime {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) {r : Fin (max m n)} {k : Fin m} {l : Fin n}
    (hkl : (k.1 + r.1) % max m n = l.1) :
    singleMemristorStopTime g W_d ε φ₀ T α k l ≤ diagRoundTime g W_d ε φ₀ T α r :=
  le_foldr_max_zero (List.mem_filterMap.mpr
    ⟨(k, l), List.mem_product.mpr ⟨List.mem_finRange k, List.mem_finRange l⟩, by simp [hkl]⟩)

/-- Column-grounded parallel voltage input for diagonal round `r`. -/
noncomputable def diagRoundInput {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (r : Fin (max m n)) (t : ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim
    (fun l ↦ match diagColRow? m n r l with
      | some k => writingWave
          (writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α)
          T (singleMemristorStopSteps g W_d ε φ₀ T α k l) t
      | none => 0)
    (fun _ ↦ 0)

@[simp] theorem diagRoundInput_inr {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (r : Fin (max m n)) (k : Fin m) (t : ℝ) :
    diagRoundInput g W_d ε φ₀ T α r t (Sum.inr k) = 0 := rfl

theorem diagRoundInput_inl_of_match {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) {r : Fin (max m n)} {k : Fin m} {l : Fin n}
    (hkl : (k.1 + r.1) % max m n = l.1) (t : ℝ) :
    diagRoundInput g W_d ε φ₀ T α r t (Sum.inl l) =
      writingWave (writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α)
        T (singleMemristorStopSteps g W_d ε φ₀ T α k l) t := by
  rw [diagRoundInput, Sum.elim_inl, (diagColRow?_eq_some_iff r l k).mpr hkl]

/-- Decoupled row-current evaluation during diagonal round `r`. -/
theorem crossbarCurrent_diagSwitch_inr {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ ψ : Fin n × Fin m → ℝ)
    (T α : ℝ) (r : Fin (max m n)) (k : Fin m) (t : ℝ) :
    -crossbarCurrent g (fun _ ↦ diagSwitch m n r)
        (diagRoundInput g W_d ε φ₀ T α r) ψ t (Sum.inr k) =
      ∑ l : Fin n,
        (if (k.1 + r.1) % max m n = l.1 then
          memductance (g k l)
            (crossbarFlux (fun _ ↦ diagSwitch m n r)
              (diagRoundInput g W_d ε φ₀ T α r) ψ t (l, k)) *
            diagRoundInput g W_d ε φ₀ T α r t (Sum.inl l)
        else 0) := by
  rw [crossbarCurrent_inr, neg_neg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hkl : (k.1 + r.1) % max m n = l.1
  · simp only [diagSwitch_mulVec, hkl, ↓reduceIte, memductanceDiag_mulVec,
      crossbarIncidence_transpose_mulVec, diagRoundInput_inr, sub_zero]
  · simp only [diagSwitch_mulVec, hkl, ↓reduceIte]

/-- Diagonal parallel round phase `(duration, diagSwitch, diagRoundInput)`. -/
noncomputable def diagRoundPhase {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (r : Fin (max m n)) :
    ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ) :=
  (diagRoundTime g W_d ε φ₀ T α r, fun _ ↦ diagSwitch m n r, diagRoundInput g W_d ε φ₀ T α r)

/-- Diagonal parallel writing schedule consisting of `max m n` phases. -/
noncomputable def diagParallelPhases {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) :
    List (ℝ × (ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) × (ℝ → Fin n ⊕ Fin m → ℝ)) :=
  (List.finRange (max m n)).map fun r ↦ diagRoundPhase g W_d ε φ₀ T α r

@[simp] theorem diagParallelPhases_length {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ) (T α : ℝ) :
    (diagParallelPhases g W_d ε φ₀ T α).length = max m n := by
  simp [diagParallelPhases]

private lemma intervalIntegrable_diagRoundInput {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (T α : ℝ) (r : Fin (max m n)) (a b : ℝ) :
    IntervalIntegrable
      (fun u ↦ diagSwitch m n r *ᵥ (crossbarIncidence m n)ᵀ *ᵥ
        diagRoundInput g W_d ε φ₀ T α r u)
      MeasureTheory.volume a b := by
  refine intervalIntegrable_pi_of_coords fun ⟨l, k⟩ ↦ ?_
  by_cases hkl : (k.1 + r.1) % max m n = l.1
  · have heq : (fun u ↦ (diagSwitch m n r *ᵥ (crossbarIncidence m n)ᵀ *ᵥ
        diagRoundInput g W_d ε φ₀ T α r u) (l, k)) =
        writingWave (writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α)
          T (singleMemristorStopSteps g W_d ε φ₀ T α k l) := by
      ext u; simp [hkl, diagRoundInput_inl_of_match _ _ _ _ _ _ hkl]
    rw [heq]; exact intervalIntegrable_writingWave _ T _ a b
  · have heq : (fun u ↦ (diagSwitch m n r *ᵥ (crossbarIncidence m n)ᵀ *ᵥ
        diagRoundInput g W_d ε φ₀ T α r u) (l, k)) = fun _ ↦ 0 := by ext u; simp [hkl]
    rw [heq]; exact intervalIntegrable_const

private lemma foldl_diagParallelPhases_invariant {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ}
    {β : ℝ} (hg : IsCrossbarMemristorArray g β) {W_d : Matrix (Fin m) (Fin n) ℝ}
    (hW : W_d ∈ desiredMemductances g) {ε α T : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hT : 0 < T) (hαT : α * T < 2 / β) (φ₀ : Fin n × Fin m → ℝ) :
    ∀ (R : List (Fin (max m n))), R.Nodup →
      ∀ ψ : Fin n × Fin m → ℝ,
        (∀ r ∈ R, ∀ (k : Fin m) (l : Fin n),
          (k.1 + r.1) % max m n = l.1 → ψ (l, k) = φ₀ (l, k)) →
      let φ_end := (R.map fun r ↦ diagRoundPhase g W_d ε φ₀ T α r).foldl
        (fun φ q ↦ crossbarFlux q.2.1 q.2.2 φ q.1) ψ
      (∀ r ∈ R, ∀ (k : Fin m) (l : Fin n),
        (k.1 + r.1) % max m n = l.1 → |W_d k l - memductanceMat g φ_end k l| ≤ ε) ∧
      (∀ (k : Fin m) (l : Fin n),
        (∀ r ∈ R, (k.1 + r.1) % max m n ≠ l.1) → φ_end (l, k) = ψ (l, k)) := by
  intro R; induction R with
  | nil => intro _ ψ _; simp
  | cons r₀ rest ih =>
    intro hnodup ψ hagree
    rw [List.nodup_cons] at hnodup
    obtain ⟨hr₀_notin, hrest_nodup⟩ := hnodup
    let D_r := diagRoundTime g W_d ε φ₀ T α r₀
    let P_r := diagRoundInput g W_d ε φ₀ T α r₀
    let ψ₁ := crossbarFlux (fun _ ↦ diagSwitch m n r₀) P_r ψ D_r
    have hint_r := intervalIntegrable_diagRoundInput g W_d ε φ₀ T α r₀ 0 D_r
    have hψ₁_ne : ∀ (k : Fin m) (l : Fin n),
        (k.1 + r₀.1) % max m n ≠ l.1 → ψ₁ (l, k) = ψ (l, k) := fun k l hne ↦ by
      change crossbarFlux (fun _ ↦ diagSwitch m n r₀) P_r ψ D_r (l, k) = ψ (l, k)
      rw [crossbarFlux_apply hint_r (l, k)]; simp [hne]
    have hψ₁_match : ∀ (k : Fin m) (l : Fin n),
        (k.1 + r₀.1) % max m n = l.1 → |W_d k l - memductanceMat g ψ₁ k l| ≤ ε := by
      intro k l hkl
      have hspec := singleMemristorStopSteps_spec hg hW hε hα hT hαT φ₀ k l
      let N := singleMemristorStopSteps g W_d ε φ₀ T α k l
      let d := singleMemristorStopTime g W_d ε φ₀ T α k l
      let pseq := writingVoltSeq (memductance (g k l)) (W_d k l) (φ₀ (l, k)) T α
      let wv := writingWave pseq T N
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_writingWave pseq T N 0 d)
        (intervalIntegrable_writingWave pseq T N d D_r)
      have htail : ∫ u in d..D_r, wv u = 0 := by
        rw [intervalIntegral.integral_congr_Ioo_of_le
          (singleMemristorStopTime_le_diagRoundTime g W_d ε φ₀ T α hkl) fun u hu ↦
          writingWave_eq_zero_of_gt hT.le (by simpa [d, singleMemristorStopTime_def] using hu.1)]
        simp
      have hint_kl := intervalIntegrable_writingSingleInput k l pseq T N 0 d
      have hflux_eq : ψ₁ (l, k) =
          crossbarFlux (fun _ ↦ singleSwitch k l)
            (writingSingleInput pseq T N l) φ₀ d (l, k) := by
        change crossbarFlux (fun _ ↦ diagSwitch m n r₀) P_r ψ D_r (l, k) = _
        rw [crossbarFlux_apply hint_r (l, k), crossbarFlux_apply hint_kl (l, k),
          hagree r₀ (by simp) k l hkl]
        have hdiag_int : ∫ u in (0 : ℝ)..D_r,
            (diagSwitch m n r₀ *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P_r u) (l, k) =
            ∫ u in (0 : ℝ)..D_r, wv u := intervalIntegral.integral_congr fun u _ ↦ by
          simp [P_r, wv, pseq, N, hkl, diagRoundInput_inl_of_match _ _ _ _ _ _ hkl]
        have hhead : ∫ u in (0 : ℝ)..d, wv u =
            ∫ u in (0 : ℝ)..d, (singleSwitch k l *ᵥ (crossbarIncidence m n)ᵀ *ᵥ
              writingSingleInput pseq T N l u) (l, k) :=
          intervalIntegral.integral_congr fun u _ ↦ by simp [wv]
        rw [hdiag_int, ← hsplit, htail, add_zero, hhead]
      rw [memductanceMat_apply, hflux_eq]
      simpa [memductanceMat_apply, pseq, d, singleMemristorStopTime_def] using hspec.2.2.1
    have ih_res := ih hrest_nodup ψ₁ fun r' hr' k l hkl' ↦ by
      have hne_r : r' ≠ r₀ := fun h ↦ hr₀_notin (h ▸ hr')
      rw [hψ₁_ne k l (fun hkl ↦ hne_r ((diagBatch_existsUnique_round k l).unique hkl' hkl))]
      exact hagree r' (by simp [hr']) k l hkl'
    rw [List.map_cons, List.foldl_cons]
    change (∀ r' ∈ r₀ :: rest, ∀ (k : Fin m) (l : Fin n),
      (k.1 + r'.1) % max m n = l.1 → |W_d k l - memductanceMat g
        ((rest.map fun r'' ↦ diagRoundPhase g W_d ε φ₀ T α r'').foldl
          (fun φ q ↦ crossbarFlux q.2.1 q.2.2 φ q.1) ψ₁) k l| ≤ ε) ∧
      (∀ (k : Fin m) (l : Fin n), (∀ r' ∈ r₀ :: rest, (k.1 + r'.1) % max m n ≠ l.1) →
        ((rest.map fun r'' ↦ diagRoundPhase g W_d ε φ₀ T α r'').foldl
          (fun φ q ↦ crossbarFlux q.2.1 q.2.2 φ q.1) ψ₁) (l, k) = ψ (l, k))
    refine ⟨fun r' hr' k l hkl' ↦ ?_, fun k l hnone ↦ ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hrest
      · have hrest_mem : ∀ r₂ ∈ rest, (k.1 + r₂.1) % max m n ≠ l.1 := fun r₂ hr₂ hkl₂ ↦
          hr₀_notin (((diagBatch_existsUnique_round k l).unique hkl' hkl₂) ▸ hr₂)
        rw [memductanceMat_apply, ih_res.2 k l hrest_mem]
        simpa [memductanceMat_apply] using hψ₁_match k l hkl'
      · exact ih_res.1 r' hrest k l hkl'
    · rw [ih_res.2 k l (fun r' hr' ↦ hnone r' (by simp [hr'])),
        hψ₁_ne k l (hnone r₀ (by simp))]

/-- Diagonal parallel writing solves the writing problem in a concatenation of `max m n` switch
phases. -/
theorem diagonalParallelWriting_solves_problem {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}
    (hg : IsCrossbarMemristorArray g β) {W_d : Matrix (Fin m) (Fin n) ℝ}
    (hW : W_d ∈ desiredMemductances g) {ε α T : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hT : 0 < T) (hαT : α * T < 2 / β) (φ₀ : Fin n × Fin m → ℝ) :
    (diagParallelPhases g W_d ε φ₀ T α).length = max m n ∧
      SolvesWritingProblem g W_d ε φ₀
        (concatHorizon (diagParallelPhases g W_d ε φ₀ T α))
        (concatSwitch (diagParallelPhases g W_d ε φ₀ T α))
        (concatInput (diagParallelPhases g W_d ε φ₀ T α)) := by
  refine ⟨diagParallelPhases_length g W_d ε φ₀ T α,
    solvesWritingProblem_concat (diagParallelPhases g W_d ε φ₀ T α) ?_ ?_ ?_ fun k l ↦ ?_⟩
  · rintro p hp; rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
    exact diagRoundTime_nonneg g W_d ε φ₀ T α r
  · rintro p hp t _; rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
    exact isSwitchMatrix_diagSwitch m n r
  · rintro p hp; rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
    exact intervalIntegrable_diagRoundInput g W_d ε φ₀ T α r 0 (diagRoundTime g W_d ε φ₀ T α r)
  · obtain ⟨r, hr, _⟩ := diagBatch_existsUnique_round k l
    exact (foldl_diagParallelPhases_invariant hg hW hε hα hT hαT φ₀
      (List.finRange (max m n)) (List.nodup_finRange _) φ₀ (fun _ _ _ _ _ ↦ rfl)).1
      r (List.mem_finRange r) k l hr

end DiagonalParallel

end Papers.arxiv_2409_15136

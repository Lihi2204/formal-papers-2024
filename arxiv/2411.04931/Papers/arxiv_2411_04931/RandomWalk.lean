module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Laura Mančinska,
   Manaswi Paraashar, "Quantum Advantage with Faulty Oracle", arXiv:2411.04931,
   https://arxiv.org/abs/2411.04931. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2411_04931.Prelims
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Walk Analysis for the Faulty Boolean Oracle

This module formalizes Section 4 (up to Lemma `lem:reflection-rotation-identity`) of
David Rasmussen Lolck, Laura Mančinska, and Manaswi Paraashar,
*Quantum Advantage with Faulty Oracle* (`arXiv:2411.04931`):

- Definition 4.1 (`StepAction`, `actionSeqOfCoins`, `IsValidActionSeq`) and
  Definition 4.2 (`actionSucceeded`, `coinsUnitary`, `seqUnitary`).
- Observation 4.3 (`obs:sequence-actions`): both the compiling counterexample to the
  literal index-`i` guard (`obs_sequence_actions_literal_counterexample`) and the sharp
  repaired statement with the index-`i - 1` guard (`absAngleDiff_seqUnitary_step`),
  together with the zero-angle transition (`absAngleDiff_seqUnitary_step_of_zero`).
- Lemma 4.4 (`stepSign_map_uniform`, `stepSign_iIndepFun`): i.i.d. uniform distribution
  of the step signs `X_i ∈ {-1, 1}` via an explicit bijection `coinsToStepSignEquiv`.
- Lemma 4.5 (`lem:random-walk-upper-bound`): both the compiling counterexample to the
  literal pointwise equality (`lem_random_walk_upper_bound_literal_counterexample`) and
  the exact repaired parity-sign identity (`absAngleDiff_seqUnitary_eq_parityWalk`) and
  distributional equality (`absAngleDiff_seqUnitary_distrib`).
- Lemma 4.6 (`lem:prob-bound`, `prob_abs_rademacher_sum_lt`) proved via Hoeffding's
  inequality from `CslibFrontier.Probability.Concentration`.
- Lemma 4.7 (`lem:reflection-rotation-identity`, `prob_absAngleDiff_coinsOp_le`).
-/

public section

namespace Papers.arxiv_2411_04931

open Cslib.Quantum Matrix
open scoped Kronecker

/-! ### Kron-lifted single-qubit unitaries and step-by-step circuit unitaries -/

/-- Lift a single-qubit unitary `U` on register `B` to `I_Z ⊗ U` on `Z × B`. -/
def liftRightUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] (U : unitaryGroup Bool ℂ) :
    unitaryGroup (ι × Bool) ℂ :=
  ⟨(1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix Bool Bool ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    have hU : (U : Matrix Bool Bool ℂ) * (U : Matrix Bool Bool ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hU, one_kronecker_one]⟩

@[simp]
theorem coe_liftRightUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] (U : unitaryGroup Bool ℂ) :
    (liftRightUnitary ι U : Matrix (ι × Bool) (ι × Bool) ℂ) =
      (1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix Bool Bool ℂ) := by rfl

theorem liftRightUnitary_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    liftRightUnitary ι 1 = 1 := by
  apply Subtype.ext
  rw [coe_liftRightUnitary]
  change (1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) = 1
  rw [one_kronecker_one]

theorem liftRightUnitary_mul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (U V : unitaryGroup Bool ℂ) :
    liftRightUnitary ι U * liftRightUnitary ι V = liftRightUnitary ι (U * V) := by
  apply Subtype.ext
  change ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix Bool Bool ℂ)) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ (V : Matrix Bool Bool ℂ)) = _
  rw [← mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem liftRightUnitary_pow (ι : Type*) [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup Bool ℂ) (k : ℕ) :
    liftRightUnitary ι U ^ k = liftRightUnitary ι (U ^ k) := by
  induction k with
  | zero =>
    apply Subtype.ext
    change (1 : Matrix (ι × Bool) (ι × Bool) ℂ) = (1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)
    rw [one_kronecker_one]
  | succ k ih =>
    rw [pow_succ, ih, liftRightUnitary_mul, ← pow_succ]

theorem unitaryEquiv_liftRightUnitary_prodState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup Bool ℂ) (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ Bool) :
    unitaryEquiv (liftRightUnitary ι U) (prodState ψ φ) = prodState ψ (unitaryEquiv U φ) := by
  ext ⟨i, b⟩
  rw [unitaryEquiv_apply, coe_liftRightUnitary, kronecker_mulVec_prodState, Matrix.one_mulVec,
    prodState_apply, unitaryEquiv_apply]

/-- Single-qubit product `∏_{k=r-1}^0 (R_θ · X^{c_k})` representing the `f(z) = 1` action. -/
noncomputable def oneQubitCoinsUnitaryWithAngle (θ : ℝ) :
    {r : ℕ} → (Fin r → Bool) → unitaryGroup Bool ℂ
  | 0, _ => 1
  | _ + 1, c =>
    rotUnitary θ * (if c (Fin.last _) then pauliXUnitary else 1) *
      oneQubitCoinsUnitaryWithAngle θ (fun i => c i.castSucc)

@[simp]
theorem oneQubitCoinsUnitaryWithAngle_zero (θ : ℝ) (c : Fin 0 → Bool) :
    oneQubitCoinsUnitaryWithAngle θ c = 1 := by rfl

theorem oneQubitCoinsUnitaryWithAngle_succ (θ : ℝ) {r : ℕ} (c : Fin (r + 1) → Bool) :
    oneQubitCoinsUnitaryWithAngle θ c =
      rotUnitary θ * (if c (Fin.last r) then pauliXUnitary else 1) *
        oneQubitCoinsUnitaryWithAngle θ (fun i => c i.castSucc) := by rfl

/-- Bipartite product `∏_{k=r-1}^0 ((I_Z ⊗ R_θ) · O_f^{c_k})` (`main.tex:629`). -/
noncomputable def coinsUnitaryWithAngle {n : ℕ} (f : (Fin n → Bool) → Bool) (θ : ℝ) :
    {r : ℕ} → (Fin r → Bool) → unitaryGroup ((Fin n → Bool) × Bool) ℂ
  | 0, _ => 1
  | _ + 1, c =>
    liftRightUnitary (Fin n → Bool) (rotUnitary θ) *
      faultyBoolOracleUnitary f (c (Fin.last _)) *
      coinsUnitaryWithAngle f θ (fun i => c i.castSucc)

/-- The `t`-step faulty-oracle rotation circuit `U(c) = ∏_{k=t-1}^0 ((I ⊗ R_{π/(2t)}) O_f^{c_k})`
with angle `θ = π / (2t)` (`main.tex:629`). -/
noncomputable def coinsUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ) (c : Fin t → Bool) :
    unitaryGroup ((Fin n → Bool) × Bool) ℂ :=
  coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) c

theorem coinsUnitary_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ) (c : Fin t → Bool) :
    coinsUnitary f t c = coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) c := by rfl

/-- The `t`-step circuit `U(c)` as a linear isometry equivalence. -/
noncomputable def coinsOp {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ) (c : Fin t → Bool) :
    EuclideanSpace ℂ ((Fin n → Bool) × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin n → Bool) × Bool) :=
  unitaryEquiv (coinsUnitary f t c)

/-- Signed integer multiple of `θ = π / (2t)` measuring the clockwise angle from `|+⟩`
after executing coin flips `c : Fin r → Bool`. -/
def signedAngleStep : {r : ℕ} → (Fin r → Bool) → ℤ
  | 0, _ => 0
  | _ + 1, c =>
    let prev := signedAngleStep (fun i => c i.castSucc)
    (if c (Fin.last _) then -prev else prev) + 1

theorem abs_signedAngleStep_le {r : ℕ} (c : Fin r → Bool) :
    |signedAngleStep c| ≤ r := by
  induction r with
  | zero => simp [signedAngleStep]
  | succ r ih =>
    simp only [signedAngleStep]
    have hprev := ih (fun i => c i.castSucc)
    have hprev_lo : -(r : ℤ) ≤ signedAngleStep (fun i => c i.castSucc) :=
      (abs_le.mp hprev).1
    have hprev_hi : signedAngleStep (fun i => c i.castSucc) ≤ (r : ℤ) :=
      (abs_le.mp hprev).2
    rw [abs_le]
    split_ifs <;> constructor <;> omega

theorem oneQubitCoinsUnitaryWithAngle_ketPlus (θ : ℝ) {r : ℕ} (c : Fin r → Bool) :
    unitaryEquiv (oneQubitCoinsUnitaryWithAngle θ c) ketPlus =
      angleState ((signedAngleStep c : ℝ) * θ) := by
  induction r with
  | zero =>
    simp [oneQubitCoinsUnitaryWithAngle, unitaryEquiv_one, signedAngleStep, angleState_zero]
  | succ r ih =>
    simp only [oneQubitCoinsUnitaryWithAngle, unitaryEquiv_mul, ih, signedAngleStep]
    cases h : c (Fin.last r)
    · simp only [Bool.false_eq_true, ↓reduceIte, unitaryEquiv_one, ← rotOp_eq_unitaryEquiv]
      rw [rotOp_angleState]
      congr 1
      push_cast
      ring
    · simp only [↓reduceIte, ← rotOp_eq_unitaryEquiv, ← pauliXOp_eq_unitaryEquiv]
      rw [pauliXOp_angleState, rotOp_angleState]
      congr 1
      push_cast
      ring

theorem coinsUnitaryWithAngle_prodState_ket_of_true {n : ℕ} (f : (Fin n → Bool) → Bool)
    (θ : ℝ) {r : ℕ} (c : Fin r → Bool) {z : Fin n → Bool} (hf : f z = true)
    (φ : EuclideanSpace ℂ Bool) :
    unitaryEquiv (coinsUnitaryWithAngle f θ c) (prodState (ket z) φ) =
      prodState (ket z) (unitaryEquiv (oneQubitCoinsUnitaryWithAngle θ c) φ) := by
  induction r with
  | zero =>
    simp [coinsUnitaryWithAngle, oneQubitCoinsUnitaryWithAngle, unitaryEquiv_one]
  | succ r ih =>
    simp only [coinsUnitaryWithAngle, oneQubitCoinsUnitaryWithAngle, unitaryEquiv_mul, ih]
    cases h : c (Fin.last r)
    · simp only [Bool.false_eq_true, ↓reduceIte, faultyBoolOracleUnitary_false, unitaryEquiv_one,
        unitaryEquiv_liftRightUnitary_prodState]
    · simp only [↓reduceIte, faultyBoolOracleUnitary_true, ← boolOracleOp_eq_unitaryEquiv]
      rw [boolOracleOp_prodState_ket, hf, ite_eq_left rfl,
        unitaryEquiv_liftRightUnitary_prodState, pauliXOp_eq_unitaryEquiv]

theorem coinsUnitaryWithAngle_prodState_ket_of_false {n : ℕ} (f : (Fin n → Bool) → Bool)
    (θ : ℝ) {r : ℕ} (c : Fin r → Bool) {z : Fin n → Bool} (hf : f z = false)
    (φ : EuclideanSpace ℂ Bool) :
    unitaryEquiv (coinsUnitaryWithAngle f θ c) (prodState (ket z) φ) =
      prodState (ket z) (rotOp ((r : ℝ) * θ) φ) := by
  induction r with
  | zero =>
    simp [coinsUnitaryWithAngle, unitaryEquiv_one, rotOp_zero]
  | succ r ih =>
    simp only [coinsUnitaryWithAngle, unitaryEquiv_mul, ih]
    have horacle : unitaryEquiv (faultyBoolOracleUnitary f (c (Fin.last r)))
        (prodState (ket z) (rotOp ((r : ℝ) * θ) φ)) =
        prodState (ket z) (rotOp ((r : ℝ) * θ) φ) := by
      rw [← faultyBoolOracleOp_eq_unitaryEquiv]
      exact (faultyBoolOracleOp_action f z _ (c (Fin.last r))).1 hf
    rw [horacle, unitaryEquiv_liftRightUnitary_prodState, ← rotOp_eq_unitaryEquiv, rotOp_comp]
    congr 1
    rw [show θ + (r : ℝ) * θ = ((r + 1 : ℕ) : ℝ) * θ by push_cast; ring]

/-! ### Definition 4.1, Definition 4.2, and Observation 4.3 (`obs:sequence-actions`) -/

/-- **Definition 4.1 (`main.tex:623-625`)**: The four action labels `{rf, rs, lf, ls}`
recording whether the state before step `i` is on the right or left of `|z, +⟩` and whether
the faulty oracle failed or succeeded. -/
inductive StepAction : Type
  | rf
  | rs
  | lf
  | ls
  deriving DecidableEq

/-- Explicit equivalence `StepAction ≃ Bool × Bool` witnessing finiteness. -/
def stepActionEquiv : StepAction ≃ Bool × Bool where
  toFun
    | .rf => (true, false)
    | .rs => (true, true)
    | .lf => (false, false)
    | .ls => (false, true)
  invFun
    | (true, false) => .rf
    | (true, true) => .rs
    | (false, false) => .lf
    | (false, true) => .ls
  left_inv a := by cases a <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

instance instFintypeStepAction : Fintype StepAction :=
  Fintype.ofEquiv (Bool × Bool) stepActionEquiv.symm

/-- **Definition 4.2 (`main.tex:627-628`)**: Indicator `c_i = 1` iff `a_i ∈ {rs, ls}`. -/
def actionSucceeded : StepAction → Bool
  | .rs => true
  | .ls => true
  | .rf => false
  | .lf => false

/-- Step sign `X_i = 1` iff `a_i ∈ {rf, ls}` and `-1` otherwise (`main.tex:691, 700`). -/
def stepSign : StepAction → ℤ
  | .rf => 1
  | .ls => 1
  | .rs => -1
  | .lf => -1

/-- Boolean encoding of `stepSign` (`true` for `+1`, `false` for `-1`). -/
def stepSignBool : StepAction → Bool
  | .rf => true
  | .ls => true
  | .rs => false
  | .lf => false

/-- Prefix of length `r ≤ t` of a coin sequence `c : Fin t → Bool`. -/
def coinPrefix {t : ℕ} (c : Fin t → Bool) (r : ℕ) (hr : r ≤ t) : Fin r → Bool :=
  fun i => c ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩

/-- Action label `a_i ∈ {rf, rs, lf, ls}` produced at step `i` of a computation with coin
outcomes `c : Fin t → Bool`, taking `|z, +⟩` (`signedAngleStep = 0`) to be on the right
(`main.tex:621`). -/
def actionAtStep {t : ℕ} (c : Fin t → Bool) (i : Fin t) : StepAction :=
  let prev := signedAngleStep (coinPrefix c i.1 (Nat.le_of_lt i.2))
  if 0 ≤ prev then
    if c i then .rs else .rf
  else
    if c i then .ls else .lf

/-- Full action sequence `a = (a_1, …, a_t)` generated by coin outcomes `c : Fin t → Bool`. -/
def actionSeqOfCoins (t : ℕ) (c : Fin t → Bool) : Fin t → StepAction :=
  actionAtStep c

/-- **Definition 4.1 (Validity, `main.tex:624-625`)**: A sequence `a : Fin t → StepAction` is
valid if it arises from some execution `c : Fin t → Bool`. -/
def IsValidActionSeq (t : ℕ) (a : Fin t → StepAction) : Prop :=
  ∃ c : Fin t → Bool, actionSeqOfCoins t c = a

/-- **Definition 4.2 (`main.tex:629`)**: The unitary `U(a)` determined by an action sequence
`a : Fin t → StepAction`, obtained by setting `c_i = actionSucceeded (a i)`. -/
noncomputable def seqUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (a : Fin t → StepAction) : unitaryGroup ((Fin n → Bool) × Bool) ℂ :=
  coinsUnitary f t (fun i => actionSucceeded (a i))

/-- Prefix unitary `U(a_1, …, a_r)` for `r ≤ t` with rotation angle `π / (2t)`. -/
noncomputable def seqPrefixUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℕ)
    (a : Fin t → StepAction) (r : ℕ) (hr : r ≤ t) :
    unitaryGroup ((Fin n → Bool) × Bool) ℂ :=
  coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ)))
    (fun i : Fin r => actionSucceeded (a ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩))

@[simp]
theorem actionSucceeded_actionAtStep {t : ℕ} (c : Fin t → Bool) (i : Fin t) :
    actionSucceeded (actionAtStep c i) = c i := by
  unfold actionAtStep
  dsimp only
  by_cases hp : 0 ≤ signedAngleStep (coinPrefix c i.1 (Nat.le_of_lt i.2)) <;>
    cases c i <;> simp [hp, actionSucceeded]

theorem actionSucceeded_comp_actionSeqOfCoins (t : ℕ) (c : Fin t → Bool) :
    (fun i => actionSucceeded (actionSeqOfCoins t c i)) = c := by
  ext i
  exact actionSucceeded_actionAtStep c i

theorem absAngleDiff_coinsPrefix_eq {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) (c : Fin t → Bool) (r : ℕ) (hr : r ≤ t)
    {z : Fin n → Bool} (hf : f z = true) :
    absAngleDiff
      (unitaryEquiv (coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) (coinPrefix c r hr))
        (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) =
      |(signedAngleStep (coinPrefix c r hr) : ℝ)| * (Real.pi / (2 * (t : ℝ))) := by
  rw [coinsUnitaryWithAngle_prodState_ket_of_true f _ _ hf,
    oneQubitCoinsUnitaryWithAngle_ketPlus, absAngleDiff_prodState_ket, ← angleState_zero]
  have hβ : 0 < Real.pi / (2 * (t : ℝ)) := by
    have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    positivity
  have hstep_le : |(signedAngleStep (coinPrefix c r hr) : ℝ)| *
      (Real.pi / (2 * (t : ℝ))) ≤ Real.pi := by
    have hstep : |(signedAngleStep (coinPrefix c r hr) : ℝ)| ≤ (t : ℝ) := by
      have h1 : |signedAngleStep (coinPrefix c r hr)| ≤ (r : ℤ) :=
        abs_signedAngleStep_le (coinPrefix c r hr)
      have h2 : |(signedAngleStep (coinPrefix c r hr) : ℝ)| ≤ (r : ℝ) := by
        exact_mod_cast h1
      exact h2.trans (Nat.cast_le.mpr hr)
    have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    calc |(signedAngleStep (coinPrefix c r hr) : ℝ)| *
          (Real.pi / (2 * (t : ℝ)))
        ≤ (t : ℝ) * (Real.pi / (2 * (t : ℝ))) := by gcongr
      _ = Real.pi / 2 := by field_simp
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have habs_le : |(signedAngleStep (coinPrefix c r hr) : ℝ) * (Real.pi / (2 * (t : ℝ))) - 0| ≤
      Real.pi := by
    rw [sub_zero, abs_mul, abs_of_pos hβ]
    exact hstep_le
  rw [absAngleDiff_angleState habs_le, sub_zero, abs_mul, abs_of_pos hβ]

/-- **Counterexample to the literal index-`i` guard of Observation 4.3 (`obs:sequence-actions`,
`main.tex:674-682`)**:
With `n = 1`, `f = const true`, `t = 2`, and valid sequence `a = (rs, rf)`
(from `c = (true, false)`), at step `i = 0` (the 1st step) we have
`Φ(U(a_1)|z, +⟩, |z, +⟩) = π/4 ≠ 0` and `a_1 = rs`, yet
`Φ(U(a_1)|z, +⟩, |z, +⟩) ≠ Φ(|z, +⟩, |z, +⟩) - π/4`. -/
theorem obs_sequence_actions_literal_counterexample :
    ∃ (f : (Fin 1 → Bool) → Bool) (z : Fin 1 → Bool) (a : Fin 2 → StepAction),
      f z = true ∧
      IsValidActionSeq 2 a ∧
      a ⟨0, by decide⟩ = StepAction.rs ∧
      absAngleDiff
        (unitaryEquiv (seqPrefixUnitary f 2 a 1 (by decide)) (prodState (ket z) ketPlus))
        (prodState (ket z) ketPlus) ≠ 0 ∧
      absAngleDiff
        (unitaryEquiv (seqPrefixUnitary f 2 a 1 (by decide)) (prodState (ket z) ketPlus))
        (prodState (ket z) ketPlus) ≠
      absAngleDiff
        (unitaryEquiv (seqPrefixUnitary f 2 a 0 (by decide)) (prodState (ket z) ketPlus))
        (prodState (ket z) ketPlus) - Real.pi / (2 * (2 : ℝ)) := by
  let f : (Fin 1 → Bool) → Bool := fun _ => true
  let z : Fin 1 → Bool := fun _ => false
  let c : Fin 2 → Bool := fun i => i.1 == 0
  let a : Fin 2 → StepAction := actionSeqOfCoins 2 c
  have ha0 : a ⟨0, by decide⟩ = StepAction.rs := by
    simp [a, actionSeqOfCoins, actionAtStep, signedAngleStep, c]
  have h1 : absAngleDiff
      (unitaryEquiv (seqPrefixUnitary f 2 a 1 (by decide)) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) = Real.pi / 4 := by
    have heq : seqPrefixUnitary f 2 a 1 (by decide) =
        coinsUnitaryWithAngle f (Real.pi / (2 * ((2 : ℕ) : ℝ))) (coinPrefix c 1 (by decide)) := by
      unfold seqPrefixUnitary
      congr 1
      ext i
      exact actionSucceeded_actionAtStep c ⟨i.1, Nat.lt_of_lt_of_le i.2 (by decide)⟩
    rw [heq, absAngleDiff_coinsPrefix_eq f (by decide) c 1 (by decide) rfl]
    have hs : signedAngleStep (coinPrefix c 1 (by decide)) = 1 := by
      simp [signedAngleStep, coinPrefix, c]
    rw [hs]
    norm_num
  have h0 : absAngleDiff
      (unitaryEquiv (seqPrefixUnitary f 2 a 0 (by decide)) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) = 0 := by
    have heq : seqPrefixUnitary f 2 a 0 (by decide) =
        coinsUnitaryWithAngle f (Real.pi / (2 * ((2 : ℕ) : ℝ))) (coinPrefix c 0 (by decide)) := by
      unfold seqPrefixUnitary
      congr 1
      ext i
      exact Fin.elim0 i
    rw [heq, absAngleDiff_coinsPrefix_eq f (by decide) c 0 (by decide) rfl]
    simp [signedAngleStep]
  refine ⟨f, z, a, rfl, ⟨c, rfl⟩, ha0, ?_, ?_⟩
  · rw [h1]; positivity
  · rw [h1, h0]; linarith [Real.pi_pos]

/-- **Repaired Observation 4.3 (`obs:sequence-actions`, `main.tex:674-682`)**:
For a valid computation sequence `a = (a_1, …, a_t)` and `f(z) = 1`, whenever the angle
difference *before* step `i` is nonzero (`Φ(U(a_1, …, a_{i-1})|z, +⟩, |z, +⟩) ≠ 0`),
all four transition formulas (`rf`, `rs`, `lf`, `ls`) hold exactly. -/
theorem absAngleDiff_seqUnitary_step {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) {a : Fin t → StepAction} (hvalid : IsValidActionSeq t a)
    {z : Fin n → Bool} (hf : f z = true) (i : Fin t)
    (hprev_ne : absAngleDiff
      (unitaryEquiv (seqPrefixUnitary f t a i.1 (Nat.le_of_lt i.2)) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) ≠ 0) :
    absAngleDiff
      (unitaryEquiv (seqPrefixUnitary f t a (i.1 + 1) i.2) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) =
    absAngleDiff
      (unitaryEquiv (seqPrefixUnitary f t a i.1 (Nat.le_of_lt i.2)) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) + (stepSign (a i) : ℝ) * (Real.pi / (2 * (t : ℝ))) := by
  obtain ⟨c, rfl⟩ := hvalid
  have hpre_eq : seqPrefixUnitary f t (actionSeqOfCoins t c) i.1 (Nat.le_of_lt i.2) =
      coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) (coinPrefix c i.1 (Nat.le_of_lt i.2)) := by
    unfold seqPrefixUnitary
    congr 1
    ext j
    exact actionSucceeded_actionAtStep c ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩
  have hsucc_eq : seqPrefixUnitary f t (actionSeqOfCoins t c) (i.1 + 1) i.2 =
      coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) (coinPrefix c (i.1 + 1) i.2) := by
    unfold seqPrefixUnitary
    congr 1
    ext j
    exact actionSucceeded_actionAtStep c ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩
  rw [hpre_eq, absAngleDiff_coinsPrefix_eq f ht c i.1 (Nat.le_of_lt i.2) hf] at hprev_ne ⊢
  rw [hsucc_eq, absAngleDiff_coinsPrefix_eq f ht c (i.1 + 1) i.2 hf]
  have hβ : 0 < Real.pi / (2 * (t : ℝ)) := by
    have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    positivity
  set prev : ℤ := signedAngleStep (coinPrefix c i.1 (Nat.le_of_lt i.2))
  have hprev_int_ne : prev ≠ 0 := by
    intro h0
    apply hprev_ne
    simp [prev, h0]
  have hnext : signedAngleStep (coinPrefix c (i.1 + 1) i.2) =
      (if c i then -prev else prev) + 1 := by
    have hlast : coinPrefix c (i.1 + 1) i.2 (Fin.last i.1) = c i := rfl
    have hinit : (fun j : Fin i.1 => coinPrefix c (i.1 + 1) i.2 j.castSucc) =
        coinPrefix c i.1 (Nat.le_of_lt i.2) := rfl
    simp only [signedAngleStep, hlast, hinit, prev]
  have habs_eq : |signedAngleStep (coinPrefix c (i.1 + 1) i.2)| =
      |prev| + stepSign (actionSeqOfCoins t c i) := by
    rw [hnext]
    unfold actionSeqOfCoins actionAtStep
    dsimp only
    change |((if c i then -prev else prev) + 1)| =
      |prev| + stepSign (if 0 ≤ prev then if c i then .rs else .rf else if c i then .ls else .lf)
    cases hc : c i <;> by_cases hp : 0 ≤ prev
    · simp only [Bool.false_eq_true, ↓reduceIte, hp, stepSign]
      rw [abs_of_nonneg (by omega), abs_of_nonneg hp]
    · simp only [Bool.false_eq_true, ↓reduceIte, hp, stepSign]
      rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]
      omega
    · simp only [↓reduceIte, hp, stepSign]
      rw [abs_of_nonpos (by omega), abs_of_nonneg hp]
      omega
    · simp only [↓reduceIte, hp, stepSign]
      rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]
  have habs_real : |(signedAngleStep (coinPrefix c (i.1 + 1) i.2) : ℝ)| =
      |(prev : ℝ)| + (stepSign (actionSeqOfCoins t c i) : ℝ) := by
    exact_mod_cast habs_eq
  rw [habs_real]
  ring

/-- Companion to Observation 4.3 (`main.tex:712-715`): when the angle before step `i` is zero,
the angle after step `i` always equals `π / (2t)`. -/
theorem absAngleDiff_seqUnitary_step_of_zero {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) {a : Fin t → StepAction} (hvalid : IsValidActionSeq t a)
    {z : Fin n → Bool} (hf : f z = true) (i : Fin t)
    (hprev_zero : absAngleDiff
      (unitaryEquiv (seqPrefixUnitary f t a i.1 (Nat.le_of_lt i.2)) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) = 0) :
    absAngleDiff
      (unitaryEquiv (seqPrefixUnitary f t a (i.1 + 1) i.2) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) = Real.pi / (2 * (t : ℝ)) := by
  obtain ⟨c, rfl⟩ := hvalid
  have hpre_eq : seqPrefixUnitary f t (actionSeqOfCoins t c) i.1 (Nat.le_of_lt i.2) =
      coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) (coinPrefix c i.1 (Nat.le_of_lt i.2)) := by
    unfold seqPrefixUnitary
    congr 1
    ext j
    exact actionSucceeded_actionAtStep c ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩
  have hsucc_eq : seqPrefixUnitary f t (actionSeqOfCoins t c) (i.1 + 1) i.2 =
      coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) (coinPrefix c (i.1 + 1) i.2) := by
    unfold seqPrefixUnitary
    congr 1
    ext j
    exact actionSucceeded_actionAtStep c ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩
  rw [hpre_eq, absAngleDiff_coinsPrefix_eq f ht c i.1 (Nat.le_of_lt i.2) hf] at hprev_zero
  rw [hsucc_eq, absAngleDiff_coinsPrefix_eq f ht c (i.1 + 1) i.2 hf]
  have hβ : 0 < Real.pi / (2 * (t : ℝ)) := by
    have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    positivity
  have hprev0 : signedAngleStep (coinPrefix c i.1 (Nat.le_of_lt i.2)) = 0 := by
    have hmul0 : |(signedAngleStep (coinPrefix c i.1 (Nat.le_of_lt i.2)) : ℝ)| = 0 :=
      (mul_eq_zero.mp hprev_zero).resolve_right (ne_of_gt hβ)
    exact Int.cast_eq_zero.mp (abs_eq_zero.mp hmul0)
  have hnext : signedAngleStep (coinPrefix c (i.1 + 1) i.2) = 1 := by
    have hlast : coinPrefix c (i.1 + 1) i.2 (Fin.last i.1) = c i := rfl
    have hinit : (fun j : Fin i.1 => coinPrefix c (i.1 + 1) i.2 j.castSucc) =
        coinPrefix c i.1 (Nat.le_of_lt i.2) := rfl
    simp only [signedAngleStep, hlast, hinit, hprev0, neg_zero, ite_self, zero_add]
  rw [hnext]
  simp

/-! ### Lemma 4.4 (Unlabeled, `main.tex:690-696`): Independence and uniformity of `X_i` -/

private theorem stepSignBool_actionAtStep {t : ℕ} (c : Fin t → Bool) (i : Fin t) :
    stepSignBool (actionAtStep c i) =
      xor (c i) (decide (0 ≤ signedAngleStep (coinPrefix c i.1 (Nat.le_of_lt i.2)))) := by
  unfold actionAtStep
  dsimp only
  by_cases hp : 0 ≤ signedAngleStep (coinPrefix c i.1 (Nat.le_of_lt i.2)) <;>
    cases c i <;> simp [hp, stepSignBool]

/-- Inverse of `c ↦ (stepSignBool (actionSeqOfCoins t c i))_i`, reconstructing the coin sequence
step-by-step from the sign sequence. -/
private def coinsOfStepSignBool : {t : ℕ} → (Fin t → Bool) → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | _ + 1, s =>
    let cPrev := coinsOfStepSignBool (fun i => s i.castSucc)
    Fin.snoc cPrev (xor (s (Fin.last _)) (decide (0 ≤ signedAngleStep cPrev)))

private theorem coinPrefix_snoc {t : ℕ} (c : Fin t → Bool) (b : Bool)
    (r : ℕ) (hr : r ≤ t) :
    coinPrefix (Fin.snoc c b) r (Nat.le_succ_of_le hr) = coinPrefix c r hr := by
  ext i
  have hlt : i.1 < t := Nat.lt_of_lt_of_le i.2 hr
  simp [coinPrefix, Fin.snoc, hlt]

private theorem coinsOfStepSignBool_left_inv {t : ℕ} (c : Fin t → Bool) :
    coinsOfStepSignBool (fun i => stepSignBool (actionSeqOfCoins t c i)) = c := by
  induction t with
  | zero => ext i; exact Fin.elim0 i
  | succ t ih =>
    let cInit : Fin t → Bool := fun i => c i.castSucc
    have hinit : (fun i : Fin t => stepSignBool (actionSeqOfCoins (t + 1) c i.castSucc)) =
        fun i : Fin t => stepSignBool (actionSeqOfCoins t cInit i) := by
      ext i
      simp only [actionSeqOfCoins, stepSignBool_actionAtStep]
      congr 2
    change Fin.snoc (coinsOfStepSignBool (fun i : Fin t =>
        stepSignBool (actionSeqOfCoins (t + 1) c i.castSucc))) _ = c
    rw [hinit, ih cInit]
    ext i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      dsimp only
      rw [actionSeqOfCoins, stepSignBool_actionAtStep]
      have hcp : coinPrefix c (Fin.last t).1 (Nat.le_of_lt (Fin.last t).2) = cInit := rfl
      rw [hcp]
      cases c (Fin.last t) <;> cases decide (0 ≤ signedAngleStep cInit) <;> rfl
    · intro j
      rw [Fin.snoc_castSucc]

private theorem coinsOfStepSignBool_right_inv {t : ℕ} (s : Fin t → Bool) :
    (fun i => stepSignBool (actionSeqOfCoins t (coinsOfStepSignBool s) i)) = s := by
  induction t with
  | zero => ext i; exact Fin.elim0 i
  | succ t ih =>
    let sInit : Fin t → Bool := fun i => s i.castSucc
    let cPrev : Fin t → Bool := coinsOfStepSignBool sInit
    let bLast : Bool := xor (s (Fin.last t)) (decide (0 ≤ signedAngleStep cPrev))
    have hc : coinsOfStepSignBool s = Fin.snoc cPrev bLast := rfl
    ext i
    rw [hc, actionSeqOfCoins, stepSignBool_actionAtStep]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      have hcp : coinPrefix (Fin.snoc cPrev bLast) (Fin.last t).1
          (Nat.le_of_lt (Fin.last t).2) = cPrev := by
        ext j
        simp [coinPrefix, Fin.snoc]
      rw [hcp]
      dsimp only [bLast]
      cases s (Fin.last t) <;> cases decide (0 ≤ signedAngleStep cPrev) <;> rfl
    · intro j
      rw [Fin.snoc_castSucc]
      have hcp : coinPrefix (Fin.snoc cPrev bLast) j.castSucc.1 (Nat.le_of_lt j.castSucc.2) =
          coinPrefix cPrev j.1 (Nat.le_of_lt j.2) :=
        coinPrefix_snoc cPrev bLast j.1 (Nat.le_of_lt j.2)
      rw [hcp]
      have hstep := congrFun (ih sInit) j
      simpa only [actionSeqOfCoins, stepSignBool_actionAtStep, cPrev, sInit] using hstep

/-- Explicit bijection between coin sequences `c : Fin t → Bool` and step-sign sequences
`i ↦ stepSignBool (actionSeqOfCoins t c i)`. -/
def coinsToStepSignEquiv (t : ℕ) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun c i := stepSignBool (actionSeqOfCoins t c i)
  invFun := coinsOfStepSignBool
  left_inv := coinsOfStepSignBool_left_inv
  right_inv := coinsOfStepSignBool_right_inv

/-- **Lemma 4.4 (`main.tex:690-696`)**: Under uniform fair coin flips `c ∈ {0, 1}^t`, the step
signs `X_i ∈ {-1, 1}` (represented via `stepSignBool`) are uniformly distributed on `Fin t → Bool`,
hence i.i.d. uniform with `Pr[X_i = 1] = Pr[X_i = -1] = 1/2`. -/
theorem stepSignBool_map_uniform (t : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).map
        (fun c i => stepSignBool (actionSeqOfCoins t c i)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv (coinsToStepSignEquiv t)

/-- Marginal probability consequence of Lemma 4.4: for each `i : Fin t`,
`Pr[X_i = 1] = Pr[X_i = -1] = 1/2`. -/
theorem stepSign_marginal_prob (t : ℕ) (i : Fin t) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {c | stepSign (actionSeqOfCoins t c i) = 1}).toReal = 1 / 2 ∧
    ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {c | stepSign (actionSeqOfCoins t c i) = -1}).toReal = 1 / 2 := by
  have hiff1 : ∀ c, stepSign (actionSeqOfCoins t c i) = 1 ↔
      stepSignBool (actionSeqOfCoins t c i) = true := fun c => by
    cases actionSeqOfCoins t c i <;> decide
  have hiff2 : ∀ c, stepSign (actionSeqOfCoins t c i) = -1 ↔
      stepSignBool (actionSeqOfCoins t c i) = false := fun c => by
    cases actionSeqOfCoins t c i <;> decide
  have hprob (b : Bool) :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
        {c | stepSignBool (actionSeqOfCoins t c i) = b}).toReal = 1 / 2 := by
    have hmap : (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
        {c | stepSignBool (actionSeqOfCoins t c i) = b} =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).map
          (fun c j => stepSignBool (actionSeqOfCoins t c j))).toOuterMeasure
          {s | s i = b} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap, stepSignBool_map_uniform, ← Cslib.Probability.PMF.pi_uniformOfFintype]
    have hev : (Cslib.Probability.PMF.pi fun _ : Fin t =>
          Cslib.Probability.PMF.uniformOfFintype Bool).toOuterMeasure {s | s i = b} =
        ((Cslib.Probability.PMF.pi fun _ : Fin t =>
          Cslib.Probability.PMF.uniformOfFintype Bool).map (fun s => s i)).toOuterMeasure {b} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hev, Cslib.Probability.PMF.pi_map_eval]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  exact ⟨by simpa only [hiff1] using hprob true, by simpa only [hiff2] using hprob false⟩

/-- Full joint independence consequence of Lemma 4.4 (`main.tex:691`): the variables `X_1, …, X_t`
are mutually independent (`iIndepFun`). -/
theorem stepSign_iIndepFun (t : ℕ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin t) (c : Fin t → Bool) =>
      stepSign (actionSeqOfCoins t c i))
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toMeasure := by
  let e := coinsToStepSignEquiv t
  let g : Bool → ℤ := fun b => if b then 1 else -1
  have hfactor : ∀ i c, stepSign (actionSeqOfCoins t c i) = g (e c i) := by
    intro i c
    change stepSign (actionSeqOfCoins t c i) =
      if stepSignBool (actionSeqOfCoins t c i) then 1 else -1
    cases actionSeqOfCoins t c i <;> rfl
  have hind_bool : ProbabilityTheory.iIndepFun (fun (i : Fin t) (s : Fin t → Bool) => s i)
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toMeasure := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
    exact Cslib.Probability.PMF.iIndepFun_pi
      (fun _ : Fin t => Cslib.Probability.PMF.uniformOfFintype Bool)
  have hind_g : ProbabilityTheory.iIndepFun (fun (i : Fin t) (s : Fin t → Bool) => g (s i))
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toMeasure :=
    hind_bool.comp (fun _ => g) (fun _ => measurable_of_countable _)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hind := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_g) S hsets
  have hpre (A : Set (Fin t → Bool)) :
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toMeasure (e ⁻¹' A) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toMeasure A := by
    rw [← PMF.toMeasure_map_apply (f := e)
        (p := Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)) (s := A)
        (measurable_of_countable e) MeasurableSet.of_discrete,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  have heq_inter : (⋂ i ∈ S, (fun c => stepSign (actionSeqOfCoins t c i)) ⁻¹' sets i) =
      e ⁻¹' (⋂ i ∈ S, (fun s => g (s i)) ⁻¹' sets i) := by
    ext c; simp [hfactor]
  have heq_single (i : Fin t) :
      (fun c => stepSign (actionSeqOfCoins t c i)) ⁻¹' sets i =
        e ⁻¹' ((fun s => g (s i)) ⁻¹' sets i) := by
    ext c; simp [hfactor]
  rw [heq_inter, hpre]
  simp only [heq_single, hpre]
  exact hind

/-! ### Lemma 4.5 (`lem:random-walk-upper-bound`, `main.tex:699-720`): Counterexample & repair -/

/-- **Counterexample to the literal pointwise statement of Lemma 4.5 (`lem:random-walk-upper-bound`,
`main.tex:699-702`)**:
For `n = 1`, `f = const true`, `t = 2`, and valid computation sequence `a = (rs, rf)`
(corresponding to coin flips `c = (true, false)`), we have `Φ(U(a)|z, +⟩, |z, +⟩) = π / 2`,
whereas `(π / (2t)) * |∑_i X_i| = (π / 4) * |-1 + 1| = 0`, refuting both `=` and `≤`. -/
theorem lem_random_walk_upper_bound_literal_counterexample :
    ∃ (f : (Fin 1 → Bool) → Bool) (z : Fin 1 → Bool) (a : Fin 2 → StepAction),
      f z = true ∧
      IsValidActionSeq 2 a ∧
      absAngleDiff (unitaryEquiv (seqUnitary f 2 a) (prodState (ket z) ketPlus))
        (prodState (ket z) ketPlus) = Real.pi / 2 ∧
      (Real.pi / (2 * (2 : ℝ))) * |(∑ i : Fin 2, (stepSign (a i) : ℝ))| = 0 ∧
      ¬ (absAngleDiff (unitaryEquiv (seqUnitary f 2 a) (prodState (ket z) ketPlus))
          (prodState (ket z) ketPlus) ≤
        (Real.pi / (2 * (2 : ℝ))) * |(∑ i : Fin 2, (stepSign (a i) : ℝ))|) := by
  let f : (Fin 1 → Bool) → Bool := fun _ => true
  let z : Fin 1 → Bool := fun _ => false
  let c : Fin 2 → Bool := fun i => i.1 == 0
  let a : Fin 2 → StepAction := actionSeqOfCoins 2 c
  have hphi : absAngleDiff (unitaryEquiv (seqUnitary f 2 a) (prodState (ket z) ketPlus))
      (prodState (ket z) ketPlus) = Real.pi / 2 := by
    have heq : seqUnitary f 2 a =
        coinsUnitaryWithAngle f (Real.pi / (2 * ((2 : ℕ) : ℝ))) (coinPrefix c 2 le_rfl) := by
      unfold seqUnitary coinsUnitary
      congr 1
      ext i
      exact actionSucceeded_actionAtStep c i
    rw [heq, absAngleDiff_coinsPrefix_eq f (by decide) c 2 le_rfl rfl]
    have hs : signedAngleStep (coinPrefix c 2 le_rfl) = 2 := by
      simp [signedAngleStep, coinPrefix, c]
    rw [hs]
    norm_num
    ring
  have hsum : (∑ i : Fin 2, (stepSign (a i) : ℝ)) = 0 := by
    have ha0 : a 0 = StepAction.rs := by
      simp [a, actionSeqOfCoins, actionAtStep, signedAngleStep, c]
    have ha1 : a 1 = StepAction.rf := by
      simp [a, actionSeqOfCoins, actionAtStep, signedAngleStep, coinPrefix, c]
    rw [Fin.sum_univ_two, ha0, ha1]
    simp [stepSign]
  refine ⟨f, z, a, rfl, ⟨c, rfl⟩, hphi, by rw [hsum, abs_zero, mul_zero], ?_⟩
  rw [hphi, hsum, abs_zero, mul_zero]
  linarith [Real.pi_pos]

/-- Parity sign `(-1)^b ∈ {-1, 1}` (`false ↦ 1`, `true ↦ -1`). -/
def parityInt (b : Bool) : ℤ := if b then -1 else 1

/-- Real Rademacher value `(-1)^b ∈ {-1, 1}` (`false ↦ 1`, `true ↦ -1`). -/
def rademacherVal (b : Bool) : ℝ := if b then -1 else 1

@[simp]
theorem parityInt_xor (a b : Bool) : parityInt (xor a b) = parityInt a * parityInt b := by
  cases a <;> cases b <;> rfl

/-- Tail XOR parity `⊕_{k > j} c_k` for `c : Fin t → Bool` and `j : Fin t`. -/
def tailParity : {t : ℕ} → (Fin t → Bool) → Fin t → Bool
  | 0, _, j => Fin.elim0 j
  | t + 1, c, j =>
    Fin.lastCases false
      (fun i : Fin t => xor (tailParity (fun k => c k.castSucc) i) (c (Fin.last t))) j

theorem signedAngleStep_eq_sum_tailParity {t : ℕ} (c : Fin t → Bool) :
    signedAngleStep c = ∑ j : Fin t, parityInt (tailParity c j) := by
  induction t with
  | zero => simp [signedAngleStep]
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [tailParity, Fin.lastCases_last, Fin.lastCases_castSucc, parityInt_xor]
    have hlast : parityInt false = 1 := rfl
    rw [hlast, ← Finset.sum_mul, ← ih (fun k => c k.castSucc)]
    simp only [signedAngleStep]
    cases c (Fin.last t) <;> simp [parityInt]

/-- Exact Rademacher coordinates `Z_j(c) = (-1)^{c_0 + ∑_{k > j} c_k}` (`Bool` parity encoding). -/
def paritySignBool (t : ℕ) (c : Fin t → Bool) (j : Fin t) : Bool :=
  xor (c ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.2⟩) (tailParity c j)

/-- Exact closed-form inverse of `paritySignBool t`: recovers `c_0 = s_{t-1}` and
`c_{i+1} = s_i ⊕ s_{i+1}` for all `i < t - 1`. -/
private def coinsOfParitySignBool : (t : ℕ) → (Fin t → Bool) → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | t + 1, s => fun i =>
    Fin.cases (s (Fin.last t)) (fun j : Fin t => xor (s j.castSucc) (s j.succ)) i

private theorem tailParity_castSucc_xor_succ {t : ℕ} (c : Fin (t + 1) → Bool) (j : Fin t) :
    xor (tailParity c j.castSucc) (tailParity c j.succ) = c j.succ := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
    refine Fin.lastCases ?_ ?_ j
    · simp only [tailParity, Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]
      cases c (Fin.last (t + 1)) <;> rfl
    · intro k
      have h1 : tailParity c k.castSucc.castSucc =
          xor (tailParity (fun m => c m.castSucc) k.castSucc) (c (Fin.last (t + 1))) := by
        simp only [tailParity, Fin.lastCases_castSucc]
      have h2 : tailParity c k.castSucc.succ =
          xor (tailParity (fun m => c m.castSucc) k.succ) (c (Fin.last (t + 1))) := by
        have hsucc : k.castSucc.succ = k.succ.castSucc := rfl
        rw [hsucc]
        simp only [tailParity, Fin.lastCases_castSucc]
      rw [h1, h2]
      have hih := ih (fun m => c m.castSucc) k
      have harg : k.castSucc.succ = k.succ.castSucc := rfl
      rw [harg]
      generalize tailParity (fun m => c m.castSucc) k.castSucc = x at hih ⊢
      generalize tailParity (fun m => c m.castSucc) k.succ = y at hih ⊢
      generalize c (Fin.last (t + 1)) = w
      rw [← hih]
      cases x <;> cases y <;> cases w <;> rfl

private theorem coinsOfParitySignBool_left_inv {t : ℕ} (c : Fin t → Bool) :
    coinsOfParitySignBool t (paritySignBool t c) = c := by
  cases t with
  | zero => ext i; exact Fin.elim0 i
  | succ t =>
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [coinsOfParitySignBool, paritySignBool, tailParity]
    · intro j
      simp only [coinsOfParitySignBool, Fin.cases_succ, paritySignBool]
      have h := tailParity_castSucc_xor_succ c j
      change xor (xor (c 0) (tailParity c j.castSucc)) (xor (c 0) (tailParity c j.succ)) = c j.succ
      generalize c 0 = a
      generalize tailParity c j.castSucc = x at h ⊢
      generalize tailParity c j.succ = y at h ⊢
      rw [← h]
      cases a <;> cases x <;> cases y <;> rfl

private theorem coinsOfParitySignBool_right_inv {t : ℕ} (s : Fin t → Bool) :
    paritySignBool t (coinsOfParitySignBool t s) = s := by
  cases t with
  | zero => ext i; exact Fin.elim0 i
  | succ t =>
    let c := coinsOfParitySignBool (t + 1) s
    have hc0 : c 0 = s (Fin.last t) := rfl
    have hc_succ : ∀ j : Fin t, c j.succ = xor (s j.castSucc) (s j.succ) := fun _ => rfl
    have htail : ∀ k : ℕ, (hk : k ≤ t) →
        tailParity c ⟨t - k, by omega⟩ = xor (s ⟨t - k, by omega⟩) (s (Fin.last t)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hlast : (⟨t - 0, by omega⟩ : Fin (t + 1)) = Fin.last t := by
          ext; simp
        rw [hlast]
        simp [tailParity]
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        let j : Fin t := ⟨t - (k + 1), by omega⟩
        have h1 : (⟨t - (k + 1), by omega⟩ : Fin (t + 1)) = j.castSucc := rfl
        have h2 : (⟨t - k, by omega⟩ : Fin (t + 1)) = j.succ := by
          ext; simp [j]; omega
        rw [h2] at hprev
        rw [h1]
        have hstep := tailParity_castSucc_xor_succ c j
        rw [hc_succ j, hprev] at hstep
        generalize tailParity c j.castSucc = x at hstep ⊢
        generalize s j.castSucc = a at hstep ⊢
        generalize s j.succ = b at hstep ⊢
        generalize s (Fin.last t) = w at hstep ⊢
        cases x <;> cases a <;> cases b <;> cases w <;> simp_all
    ext i
    have hi : i = ⟨t - (t - i.1), by omega⟩ := by ext; simp; omega
    rw [hi, paritySignBool]
    have ht' := htail (t - i.1) (Nat.sub_le t i.1)
    rw [ht']
    change xor (c 0) (xor (s ⟨t - (t - i.1), by omega⟩) (s (Fin.last t))) = _
    rw [hc0]
    cases s (Fin.last t) <;> cases s ⟨t - (t - i.1), by omega⟩ <;> rfl

/-- Explicit bijection `coinsToParitySignEquiv t : (Fin t → Bool) ≃ (Fin t → Bool)` mapping
coin outcomes `c` to the exact Rademacher signs `Z_j(c) = (-1)^{c_0 + ∑_{k > j} c_k}`. -/
def coinsToParitySignEquiv (t : ℕ) : (Fin t → Bool) ≃ (Fin t → Bool) where
  toFun := paritySignBool t
  invFun := coinsOfParitySignBool t
  left_inv := coinsOfParitySignBool_left_inv
  right_inv := coinsOfParitySignBool_right_inv

theorem abs_signedAngleStep_eq_abs_sum_paritySign {t : ℕ} (c : Fin t → Bool) :
    |signedAngleStep c| = |∑ j : Fin t, parityInt (paritySignBool t c j)| := by
  cases t with
  | zero => simp [signedAngleStep]
  | succ t =>
    rw [signedAngleStep_eq_sum_tailParity]
    have hsum : ∑ j : Fin (t + 1), parityInt (paritySignBool (t + 1) c j) =
        parityInt (c 0) * ∑ j : Fin (t + 1), parityInt (tailParity c j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [paritySignBool]
    rw [hsum, abs_mul]
    have h1 : |parityInt (c 0)| = 1 := by cases c 0 <;> decide
    rw [h1, one_mul]

/-- **Repaired Lemma 4.5 (Pointwise Exact Identity, `lem:random-walk-upper-bound`)**:
For every coin sequence `c : Fin t → Bool` (and every `z` with `f(z) = 1`), the absolute angle
difference equals `(π / (2t)) * |∑_j Z_j(c)|` where `Z_j(c) = rademacherVal (paritySignBool t c j)`
are i.i.d. uniform `{-1, 1}` variables via the bijection `coinsToParitySignEquiv t`. -/
theorem absAngleDiff_coinsOp_eq_parityWalk {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) (c : Fin t → Bool) {z : Fin n → Bool} (hf : f z = true) :
    absAngleDiff (coinsOp f t c (prodState (ket z) ketPlus)) (prodState (ket z) ketPlus) =
      (Real.pi / (2 * (t : ℝ))) * |∑ j : Fin t, rademacherVal (paritySignBool t c j)| := by
  have heq : coinsUnitary f t c =
      coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) (coinPrefix c t le_rfl) := rfl
  rw [coinsOp, heq, absAngleDiff_coinsPrefix_eq f ht c t le_rfl hf]
  have hcast : |(signedAngleStep (coinPrefix c t le_rfl) : ℝ)| =
      |∑ j : Fin t, rademacherVal (paritySignBool t c j)| := by
    have h1 : |(signedAngleStep c : ℝ)| =
        |(∑ j : Fin t, parityInt (paritySignBool t c j) : ℤ)| := by
      exact_mod_cast abs_signedAngleStep_eq_abs_sum_paritySign c
    rw [show coinPrefix c t le_rfl = c from rfl, h1]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    cases paritySignBool t c j <;> simp [parityInt, rademacherVal]
  rw [hcast, mul_comm]

/-- **Repaired Lemma 4.5 (Distributional Equality)**:
Under uniform coin flips `c ∈ {0, 1}^t`, the random angle `Φ(U(c)|z, +⟩, |z, +⟩)` has the
exact same distribution as `(π / (2t)) * |∑_{j=1}^t Z_j|` for i.i.d. uniform `Z_j ∈ {-1, 1}`. -/
theorem absAngleDiff_coinsOp_distrib {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} (ht : 0 < t) {z : Fin n → Bool} (hf : f z = true) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).map
        (fun c => absAngleDiff (coinsOp f t c (prodState (ket z) ketPlus))
          (prodState (ket z) ketPlus)) =
    (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).map
        (fun b => (Real.pi / (2 * (t : ℝ))) * |∑ j : Fin t, rademacherVal (b j)|) := by
  have hcongr : (fun c => absAngleDiff (coinsOp f t c (prodState (ket z) ketPlus))
        (prodState (ket z) ketPlus)) =
      (fun b => (Real.pi / (2 * (t : ℝ))) * |∑ j : Fin t, rademacherVal (b j)|) ∘
        (coinsToParitySignEquiv t) := by
    ext c
    exact absAngleDiff_coinsOp_eq_parityWalk f ht c hf
  rw [hcongr, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-! ### Lemma 4.6 (`lem:prob-bound`) and Lemma 4.7 (`lem:reflection-rotation-identity`) -/

/-- **Lemma 4.6 (`lem:prob-bound`, `main.tex:728-742`)**:
For `t ≥ 1`, `0 < δ ≤ 1`, and i.i.d. uniform Rademacher random variables `X_1, …, X_t ∈ {-1, 1}`,
`Pr[|∑_i X_i| < √(6 t ln(2 δ⁻¹))] ≥ 1 - δ`.
Proved via Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`), which gives
the sharper bound `2 exp(-3 ln(2 δ⁻¹)) = δ³ / 4 ≤ δ` without needing a small-deviation side
condition. -/
theorem prob_abs_rademacher_sum_lt {t : ℕ} (ht : 0 < t) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {b : Fin t → Bool |
        |∑ i : Fin t, rademacherVal (b i)| <
          Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹))}).toReal := by
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool))
    {b : Fin t → Bool |
      |∑ i : Fin t, rademacherVal (b i)| < Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹))}
  suffices hbad : ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {b : Fin t → Bool |
        Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹)) ≤
          |∑ i : Fin t, rademacherVal (b i)|}).toReal ≤ δ by
    have heq : {b : Fin t → Bool |
        |∑ i : Fin t, rademacherVal (b i)| < Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹))}ᶜ =
      {b : Fin t → Bool |
        Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹)) ≤ |∑ i : Fin t, rademacherVal (b i)|} := by
      ext b; simp [Set.mem_compl_iff]
    rw [heq] at hcompl
    linarith
  set score : Fin t → Bool → ℝ := fun _ b => if b then 0 else 1
  set ε : ℝ := Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹)) / 2
  have hlog_pos : 0 < Real.log (2 * δ⁻¹) := by
    apply Real.log_pos
    have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
    linarith
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hε0 : 0 ≤ ε := by positivity
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
    (fun _ : Fin t => Cslib.Probability.PMF.uniformOfFintype Bool) score
    zero_le_one (fun _ b _ => by cases b <;> simp [score]) hε0
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at hhoeff
  have hmean : ∀ i : Fin t,
      ∑ a : Bool, ((Cslib.Probability.PMF.uniformOfFintype Bool a).toReal * score i a) =
        1 / 2 := by
    intro i
    simp [score, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hevent : {b : Fin t → Bool |
      Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹)) ≤ |∑ i : Fin t, rademacherVal (b i)|} =
    {b : Fin t → Bool |
      ε ≤ |(∑ i : Fin t, score i (b i)) -
        ∑ i : Fin t, ∑ a : Bool,
          (Cslib.Probability.PMF.uniformOfFintype Bool a).toReal * score i a|} := by
    ext b
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum : ∑ i : Fin t, rademacherVal (b i) =
        2 * ((∑ i : Fin t, score i (b i)) - (t : ℝ) * (1 / 2)) := by
      have h1 : ∀ i : Fin t, rademacherVal (b i) = 2 * score i (b i) - 1 := fun i => by
        cases b i <;> simp [rademacherVal, score]
        norm_num
      simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [ε]
    constructor <;> intro h <;> linarith
  rw [hevent]
  refine hhoeff.trans ?_
  have hexp : -2 * ε ^ 2 / ((Fintype.card (Fin t) : ℝ) * 1 ^ 2) =
      -3 * Real.log (2 * δ⁻¹) := by
    simp only [Fintype.card_fin, one_pow, mul_one, ε]
    have hsq : (Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹))) ^ 2 =
        6 * (t : ℝ) * Real.log (2 * δ⁻¹) := Real.sq_sqrt (by positivity)
    rw [div_pow, hsq]
    field_simp
    ring
  rw [hexp]
  have h2d_pos : 0 < 2 * δ⁻¹ := by positivity
  have hpow : Real.exp (-3 * Real.log (2 * δ⁻¹)) = (δ / 2) ^ 3 := by
    rw [show -3 * Real.log (2 * δ⁻¹) = Real.log ((δ / 2) ^ 3) by
      rw [Real.log_pow, show δ / 2 = (2 * δ⁻¹)⁻¹ by field_simp, Real.log_inv]
      ring]
    exact Real.exp_log (by positivity)
  rw [hpow]
  nlinarith [sq_nonneg δ]

/-- Deterministic concentration threshold: a coin sequence `c : Fin t → Bool` is `γ`-good when
its signed angle displacement `(π / (2t)) * |signedAngleStep c|` is at most `γ`. -/
def GoodCoins (t : ℕ) (γ : ℝ) (c : Fin t → Bool) : Prop :=
  |(signedAngleStep c : ℝ)| * (Real.pi / (2 * (t : ℝ))) ≤ γ

theorem GoodCoins.le {t : ℕ} {γ : ℝ} {c : Fin t → Bool} (h : GoodCoins t γ c) :
    |(signedAngleStep c : ℝ)| * (Real.pi / (2 * (t : ℝ))) ≤ γ := h

/-- Under `t ≥ (3/2) π² ln(2 δ⁻¹) / γ²` (with `0 < γ`, `0 < δ ≤ 1`), a uniform coin sequence
`c : Fin t → Bool` satisfies `GoodCoins t γ c` with probability at least `1 - δ`. -/
theorem prob_goodCoins {t : ℕ} {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {c : Fin t → Bool | GoodCoins t γ c}).toReal := by
  have hlog_pos : 0 < Real.log (2 * δ⁻¹) := by
    apply Real.log_pos
    have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
    linarith
  have ht_pos_real : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_bound
  have ht : 0 < t := Nat.cast_pos.mp ht_pos_real
  have hprob := prob_abs_rademacher_sum_lt ht hδ0 hδ1
  have hmap_eq : (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {c : Fin t → Bool |
        |∑ j : Fin t, rademacherVal (paritySignBool t c j)| <
          Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹))} =
      (Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {b : Fin t → Bool |
        |∑ j : Fin t, rademacherVal (b j)| <
          Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹))} := by
    conv_rhs =>
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (coinsToParitySignEquiv t)]
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  refine hprob.trans ?_
  rw [← hmap_eq]
  apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  apply MeasureTheory.OuterMeasure.mono
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  unfold GoodCoins
  have hcast : |(signedAngleStep c : ℝ)| =
      |∑ j : Fin t, rademacherVal (paritySignBool t c j)| := by
    have h1 : |(signedAngleStep c : ℝ)| =
        |(∑ j : Fin t, parityInt (paritySignBool t c j) : ℤ)| := by
      exact_mod_cast abs_signedAngleStep_eq_abs_sum_paritySign c
    rw [h1]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    cases paritySignBool t c j <;> simp [parityInt, rademacherVal]
  rw [hcast]
  have hβ_pos : 0 < Real.pi / (2 * (t : ℝ)) := by positivity
  have hmul_le : |∑ j : Fin t, rademacherVal (paritySignBool t c j)| * (Real.pi / (2 * (t : ℝ))) ≤
      Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹)) * (Real.pi / (2 * (t : ℝ))) :=
    mul_le_mul_of_nonneg_right (le_of_lt hc) (le_of_lt hβ_pos)
  refine hmul_le.trans ?_
  have hsq : (Real.sqrt (6 * (t : ℝ) * Real.log (2 * δ⁻¹)) * (Real.pi / (2 * (t : ℝ)))) ^ 2 ≤
      γ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
    have hsimp : 6 * (t : ℝ) * Real.log (2 * δ⁻¹) * (Real.pi ^ 2 / (2 * (t : ℝ)) ^ 2) =
        (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * δ⁻¹) / (t : ℝ) := by
      field_simp
      ring
    rw [hsimp, div_le_iff₀ ht_pos_real]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < γ ^ 2)).mp ht_bound
    linarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg (6 * (t : ℝ) * Real.log (2 * δ⁻¹))) (le_of_lt hβ_pos)]

/-- **Lemma 4.7 (`lem:reflection-rotation-identity`, `main.tex:746-760`)**:
Let `t ≥ (3/2) π² ln(2 δ⁻¹) / γ²` with `γ > 0` and `0 < δ ≤ 1` (generalizing `δ ≤ 1/5`).
Then with probability at least `1 - δ`, simultaneously for every computational basis state
`|z, +⟩` with `f(z) = 1`, `Φ(((I ⊗ R_{π/(2t)}) O_{f,1/2})^t |z, +⟩, |z, +⟩) ≤ γ`. -/
theorem prob_absAngleDiff_coinsOp_le {n : ℕ} (f : (Fin n → Bool) → Bool)
    {t : ℕ} {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (ht_bound : (3 / 2 : ℝ) * Real.pi ^ 2 * Real.log (2 * δ⁻¹) / γ ^ 2 ≤ (t : ℝ)) :
    1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin t → Bool)).toOuterMeasure
      {c : Fin t → Bool |
        ∀ z : Fin n → Bool, f z = true →
          absAngleDiff (coinsOp f t c (prodState (ket z) ketPlus))
            (prodState (ket z) ketPlus) ≤ γ}).toReal := by
  have hlog_pos : 0 < Real.log (2 * δ⁻¹) := by
    apply Real.log_pos
    have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
    linarith
  have ht : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ht_bound)
  refine (prob_goodCoins hγ hδ0 hδ1 ht_bound).trans ?_
  apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  apply MeasureTheory.OuterMeasure.mono
  intro c hc z hf
  simp only [Set.mem_ofPred_eq] at hc
  have heq : coinsUnitary f t c =
      coinsUnitaryWithAngle f (Real.pi / (2 * (t : ℝ))) (coinPrefix c t le_rfl) := rfl
  rw [coinsOp, heq, absAngleDiff_coinsPrefix_eq f ht c t le_rfl hf]
  exact hc

end Papers.arxiv_2411_04931

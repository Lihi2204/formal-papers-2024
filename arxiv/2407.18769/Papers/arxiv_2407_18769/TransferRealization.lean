module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.TransferFunction
public import Papers.arxiv_2407_18769.MatrixExponential
public import Papers.arxiv_2407_18769.MimoTimeDelay
public import Papers.arxiv_2407_18769.StepDoubling

/-!
# MIMO Time-Delay Transfer Matrix Realization and Numerical Benchmark Instantiation

Formalization of the two-input two-output multi-delay transfer-function benchmark and its exact
observable canonical state-space realization in Section 4 of Zhanhao Zhang, Steen Hørsholt, and
John Bagterp Jørgensen, *Numerical Discretization Methods for the Discounted Linear Quadratic
Control Problem* (`arXiv:2407.18769v1`), proved under standard Lean axioms:
1. Exact rational-exponential `2 × 2` MIMO transfer matrix `expTransferMatrix` over `ℂ`.
2. Channelwise observable canonical state-space realization `(expStateIdx, expAc, expBc, expCc,
   expDc, expTau)` of total state dimension `6`, channel observability
   (`expChannel_isObservable`), characteristic denominator factorizations
   (`expChannel_sisoDenomPoly_eval`, `expChannel_sisoDenomPoly_eval_ne_zero_iff`), and
   transfer-function realization away from poles (`expChannel_sisoTransferFun_eq`).
3. Benchmark LQ-OCP weight, discount, sampling, horizon, and step-doubling parameters (`expQc`,
   `expMu`, `expTs`, `expHorizonSteps`, `expMaxDelay`, `expDoublingSteps`), positive
   semidefiniteness (`expQc_posSemidef`), and exact integer-ceiling and fractional-advance delay
   tables (`expTau_delay_table`, `expTau_nonneg`, `expTau_delayIntPart_le`).
4. Joint instantiation of the exact MIMO discrete state-step and trajectory theorem
   (`expBenchmark_discrete_state_step`), an explicit non-vacuous continuous-time constant-input
   trajectory (`expConstInputTraj`, `expBenchmark_constantInput_trajectory`), the Van Loan matrix
   exponential exactness and stage-cost theorem (`expBenchmark_matExp_eq_prop2`), and exact
   agreement between `10` step-doubling updates and `2 ^ 10 = 1024` classical RK4 fixed-step ODE
   updates (`expBenchmark_rk4_stepDoubling_eq_ode`).

## Main declarations

- `expTransferMatrix`: `2 × 2` complex transfer matrix with channel transport delays.
- `expStateIdx`, `expStateIdx_card_eq_six`, `expAc`, `expBc`, `expCc`, `expDc`, `expTau`:
  observable canonical realization of each `(i, j)` channel with total state dimension `6`.
- `expChannel_isObservable`, `expChannelLiteralDenom`, `expChannelDenomScale`,
  `expChannel_sisoDenomPoly_eval`, `expChannel_sisoDenomPoly_eval_ne_zero_iff`,
  `expChannel_sisoTransferFun_eq`: observability and exact transfer-function realization.
- `expQc`, `expMu`, `expTs`, `expHorizonSteps`, `expMaxDelay`, `expDoublingSteps`,
  `expQc_posSemidef`, `expTau_delay_table`: benchmark parameters and delay decompositions.
- `expBenchmark_discrete_state_step`, `expConstInputTraj`,
  `expBenchmark_constantInput_trajectory`, `expBenchmark_matExp_eq_prop2`,
  `expBenchmark_rk4_stepDoubling_eq_ode`: joint instantiations of all discretization theorems on
  the Section 4 benchmark.

## Source correspondence

- `tex/NumericalExperiments.tex`
  (`\label{sec:NumericalExperiments}`, lines 5–46):
  - Display transfer matrix `G(s)` (lines 6–11) and observable canonical conversion (lines 12–13):
    `expTransferMatrix`, `expStateIdx`, `expStateIdx_card_eq_six`, `expAc`, `expBc`, `expCc`,
    `expDc`, `expTau`, `expChannel_isObservable`, `expChannel_sisoDenomPoly_eval`,
    `expChannel_sisoTransferFun_eq`.
  - Discounted LQ-OCP benchmark parameters `Q_c = diag(1, 2)`, `μ = 0.2`, `T = 20`, `T_s = 1`
    (lines 14–15): `expQc`, `expMu`, `expTs`, `expHorizonSteps`, `expMaxDelay`,
    `expQc_posSemidef`, `expTau_delay_table`, `expBenchmark_discrete_state_step`,
    `expBenchmark_constantInput_trajectory`, `expBenchmark_matExp_eq_prop2`.
  - Classical RK4 comparison at `j = 10` and `N = 2 ^ 10`
    (`\label{fig:ErrorPlotsandCPUTime_LQDiscretization}`, lines 16–46): `expDoublingSteps`,
    `expBenchmark_rk4_stepDoubling_eq_ode`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_18769

/-! ### 1. Exact `2 × 2` MIMO transfer matrix over `ℂ` -/

section TransferMatrix

/-- Exact `2 × 2` complex transfer matrix `G(s)` of the multi-delay input-output benchmark, with
rational channel factors and transport delays `1 / 10`, `8 / 5`, `2`, and `9 / 10`. -/
noncomputable def expTransferMatrix (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(1 / ((3 / 2 * s + 1) * (3 * s + 1))) * Complex.exp (-(1 / 10) * s),
        (-2 * (2 * s + 1) / (17 / 5 * s + 1)) * Complex.exp (-(8 / 5) * s)],
      ![(-(1 / 2) / (23 / 10 * s + 1)) * Complex.exp (-2 * s),
        ((12 / 5) / ((17 / 10 * s + 1) * (9 / 10 * s + 1))) * Complex.exp (-(9 / 10) * s)]]

/-- Definitional unfolding of `expTransferMatrix`. -/
lemma expTransferMatrix_def (s : ℂ) :
    expTransferMatrix s =
      Matrix.of
        ![![(1 / ((3 / 2 * s + 1) * (3 * s + 1))) * Complex.exp (-(1 / 10) * s),
            (-2 * (2 * s + 1) / (17 / 5 * s + 1)) * Complex.exp (-(8 / 5) * s)],
          ![(-(1 / 2) / (23 / 10 * s + 1)) * Complex.exp (-2 * s),
            ((12 / 5) / ((17 / 10 * s + 1) * (9 / 10 * s + 1))) *
              Complex.exp (-(9 / 10) * s)]] := by
  rfl

/-- Entry `(0, 0)` of `expTransferMatrix`. -/
@[simp, grind =]
lemma expTransferMatrix_zero_zero (s : ℂ) :
    expTransferMatrix s 0 0 =
      (1 / ((3 / 2 * s + 1) * (3 * s + 1))) * Complex.exp (-(1 / 10) * s) := by
  rfl

/-- Entry `(0, 1)` of `expTransferMatrix`. -/
@[simp, grind =]
lemma expTransferMatrix_zero_one (s : ℂ) :
    expTransferMatrix s 0 1 =
      (-2 * (2 * s + 1) / (17 / 5 * s + 1)) * Complex.exp (-(8 / 5) * s) := by
  rfl

/-- Entry `(1, 0)` of `expTransferMatrix`. -/
@[simp, grind =]
lemma expTransferMatrix_one_zero (s : ℂ) :
    expTransferMatrix s 1 0 = (-(1 / 2) / (23 / 10 * s + 1)) * Complex.exp (-2 * s) := by
  rfl

/-- Entry `(1, 1)` of `expTransferMatrix`. -/
@[simp, grind =]
lemma expTransferMatrix_one_one (s : ℂ) :
    expTransferMatrix s 1 1 =
      ((12 / 5) / ((17 / 10 * s + 1) * (9 / 10 * s + 1))) * Complex.exp (-(9 / 10) * s) := by
  rfl

end TransferMatrix

/-! ### 2. Observable canonical state-space realization per channel -/

section ObservableRealization

/-- Channel state index family of the observable canonical realization: `Fin 2` on the
second-order diagonal channels `(0, 0)` and `(1, 1)`, and `Fin 1` on the first-order off-diagonal
channels `(0, 1)` and `(1, 0)`. -/
abbrev expStateIdx (i j : Fin 2) : Type :=
  Fin (if i = j then 2 else 1)

/-- The stacked MIMO state space `TDStateIdx expStateIdx` across all four channels has dimension
`2 + 1 + 1 + 2 = 6`. -/
theorem expStateIdx_card_eq_six : Fintype.card (TDStateIdx expStateIdx) = 6 := by
  decide

/-- Observable canonical state generator `A_{c,ij}` for each `(i, j)` channel. -/
noncomputable def expAc : ∀ i j : Fin 2, Matrix (expStateIdx i j) (expStateIdx i j) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => Matrix.of ![![-1, 1], ![-2 / 9, 0]]
  | ⟨0, _⟩, ⟨1, _⟩ => Matrix.of ![![-5 / 17]]
  | ⟨1, _⟩, ⟨0, _⟩ => Matrix.of ![![-10 / 23]]
  | ⟨1, _⟩, ⟨1, _⟩ => Matrix.of ![![-260 / 153, 1], ![-100 / 153, 0]]

/-- Definitional unfolding of `expAc`. -/
lemma expAc_def (i j : Fin 2) :
    expAc i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => Matrix.of ![![-1, 1], ![-2 / 9, 0]]
      | ⟨0, _⟩, ⟨1, _⟩ => Matrix.of ![![-5 / 17]]
      | ⟨1, _⟩, ⟨0, _⟩ => Matrix.of ![![-10 / 23]]
      | ⟨1, _⟩, ⟨1, _⟩ => Matrix.of ![![-260 / 153, 1], ![-100 / 153, 0]] := by
  rfl

/-- Channel `(0, 0)` state generator of `expAc`. -/
@[simp, grind =]
lemma expAc_zero_zero : expAc 0 0 = Matrix.of ![![-1, 1], ![-2 / 9, 0]] := by rfl

/-- Channel `(0, 1)` state generator of `expAc`. -/
@[simp, grind =]
lemma expAc_zero_one : expAc 0 1 = Matrix.of ![![-5 / 17]] := by rfl

/-- Channel `(1, 0)` state generator of `expAc`. -/
@[simp, grind =]
lemma expAc_one_zero : expAc 1 0 = Matrix.of ![![-10 / 23]] := by rfl

/-- Channel `(1, 1)` state generator of `expAc`. -/
@[simp, grind =]
lemma expAc_one_one : expAc 1 1 = Matrix.of ![![-260 / 153, 1], ![-100 / 153, 0]] := by rfl

/-- Observable canonical input vector `B_{c,ij}` for each `(i, j)` channel. -/
noncomputable def expBc : ∀ i j : Fin 2, expStateIdx i j → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => ![0, 2 / 9]
  | ⟨0, _⟩, ⟨1, _⟩ => ![-70 / 289]
  | ⟨1, _⟩, ⟨0, _⟩ => ![-5 / 23]
  | ⟨1, _⟩, ⟨1, _⟩ => ![0, 80 / 51]

/-- Definitional unfolding of `expBc`. -/
lemma expBc_def (i j : Fin 2) :
    expBc i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => ![0, 2 / 9]
      | ⟨0, _⟩, ⟨1, _⟩ => ![-70 / 289]
      | ⟨1, _⟩, ⟨0, _⟩ => ![-5 / 23]
      | ⟨1, _⟩, ⟨1, _⟩ => ![0, 80 / 51] := by
  rfl

/-- Channel `(0, 0)` input vector of `expBc`. -/
@[simp, grind =]
lemma expBc_zero_zero : expBc 0 0 = ![0, 2 / 9] := by rfl

/-- Channel `(0, 1)` input vector of `expBc`. -/
@[simp, grind =]
lemma expBc_zero_one : expBc 0 1 = ![-70 / 289] := by rfl

/-- Channel `(1, 0)` input vector of `expBc`. -/
@[simp, grind =]
lemma expBc_one_zero : expBc 1 0 = ![-5 / 23] := by rfl

/-- Channel `(1, 1)` input vector of `expBc`. -/
@[simp, grind =]
lemma expBc_one_one : expBc 1 1 = ![0, 80 / 51] := by rfl

/-- Observable canonical output vector `C_{c,ij}` selecting the first coordinate in every
channel. -/
def expCc : ∀ i j : Fin 2, expStateIdx i j → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => ![1, 0]
  | ⟨0, _⟩, ⟨1, _⟩ => ![1]
  | ⟨1, _⟩, ⟨0, _⟩ => ![1]
  | ⟨1, _⟩, ⟨1, _⟩ => ![1, 0]

/-- Definitional unfolding of `expCc`. -/
lemma expCc_def (i j : Fin 2) :
    expCc i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => ![1, 0]
      | ⟨0, _⟩, ⟨1, _⟩ => ![1]
      | ⟨1, _⟩, ⟨0, _⟩ => ![1]
      | ⟨1, _⟩, ⟨1, _⟩ => ![1, 0] := by
  rfl

/-- Channel `(0, 0)` output vector of `expCc`. -/
@[simp, grind =]
lemma expCc_zero_zero : expCc 0 0 = ![1, 0] := by rfl

/-- Channel `(0, 1)` output vector of `expCc`. -/
@[simp, grind =]
lemma expCc_zero_one : expCc 0 1 = ![1] := by rfl

/-- Channel `(1, 0)` output vector of `expCc`. -/
@[simp, grind =]
lemma expCc_one_zero : expCc 1 0 = ![1] := by rfl

/-- Channel `(1, 1)` output vector of `expCc`. -/
@[simp, grind =]
lemma expCc_one_one : expCc 1 1 = ![1, 0] := by rfl

/-- Direct feedthrough coefficients `D_{c,ij}`, nonzero only on the biproper channel `(0, 1)`. -/
noncomputable def expDc : Fin 2 → Fin 2 → ℝ :=
  Matrix.of ![![0, -20 / 17], ![0, 0]]

/-- Definitional unfolding of `expDc`. -/
lemma expDc_def : expDc = Matrix.of ![![0, -20 / 17], ![0, 0]] := by rfl

/-- Channel `(0, 0)` feedthrough coefficient of `expDc`. -/
@[simp, grind =]
lemma expDc_zero_zero : expDc 0 0 = 0 := by rfl

/-- Channel `(0, 1)` feedthrough coefficient of `expDc`. -/
@[simp, grind =]
lemma expDc_zero_one : expDc 0 1 = -20 / 17 := by rfl

/-- Channel `(1, 0)` feedthrough coefficient of `expDc`. -/
@[simp, grind =]
lemma expDc_one_zero : expDc 1 0 = 0 := by rfl

/-- Channel `(1, 1)` feedthrough coefficient of `expDc`. -/
@[simp, grind =]
lemma expDc_one_one : expDc 1 1 = 0 := by rfl

/-- Channel transport delays `τ_{ij}` of the `2 × 2` MIMO benchmark. -/
noncomputable def expTau : Fin 2 → Fin 2 → ℝ :=
  Matrix.of ![![1 / 10, 8 / 5], ![2, 9 / 10]]

/-- Definitional unfolding of `expTau`. -/
lemma expTau_def : expTau = Matrix.of ![![1 / 10, 8 / 5], ![2, 9 / 10]] := by rfl

/-- Channel `(0, 0)` transport delay of `expTau`. -/
@[simp, grind =]
lemma expTau_zero_zero : expTau 0 0 = 1 / 10 := by rfl

/-- Channel `(0, 1)` transport delay of `expTau`. -/
@[simp, grind =]
lemma expTau_zero_one : expTau 0 1 = 8 / 5 := by rfl

/-- Channel `(1, 0)` transport delay of `expTau`. -/
@[simp, grind =]
lemma expTau_one_zero : expTau 1 0 = 2 := by rfl

/-- Channel `(1, 1)` transport delay of `expTau`. -/
@[simp, grind =]
lemma expTau_one_one : expTau 1 1 = 9 / 10 := by rfl

private lemma isObservable_fin_two_canonical (a₁ a₀ : ℝ) :
    Matrix.IsObservable (Matrix.of ![![a₁, 1], ![a₀, 0]])
      (Matrix.of fun (_ : Unit) (r : Fin 2) ↦ (![1, 0] : Fin 2 → ℝ) r) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hx0 : x 0 = 0 := by
    have h0 := congr_fun (hx 0) ()
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hx1 : x 1 = 0 := by
    have h1 := congr_fun (hx 1) ()
    simp only [pow_one, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hx0, mul_zero, zero_add,
      one_mul, zero_mul, add_zero] at h1
    exact h1
  ext r
  fin_cases r
  · exact hx0
  · exact hx1

private lemma isObservable_fin_one_canonical (a₀ : ℝ) :
    Matrix.IsObservable (Matrix.of ![![a₀]])
      (Matrix.of fun (_ : Unit) (r : Fin 1) ↦ (![1] : Fin 1 → ℝ) r) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hx0 : x 0 = 0 := by
    have h0 := congr_fun (hx 0) ()
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h0
  ext r
  fin_cases r
  exact hx0

/-- Every channel `(i, j)` of `(expAc, expCc)` is observable in canonical `Matrix.IsObservable`
form. -/
theorem expChannel_isObservable (i j : Fin 2) :
    Matrix.IsObservable (expAc i j) (Matrix.of fun (_ : Unit) r ↦ expCc i j r) := by
  fin_cases i <;> fin_cases j
  · exact isObservable_fin_two_canonical (-1) (-2 / 9)
  · exact isObservable_fin_one_canonical (-5 / 17)
  · exact isObservable_fin_one_canonical (-10 / 23)
  · exact isObservable_fin_two_canonical (-260 / 153) (-100 / 153)

/-- Literal rational denominator polynomial factor appearing in `expTransferMatrix s i j`. -/
noncomputable def expChannelLiteralDenom (i j : Fin 2) (s : ℂ) : ℂ :=
  Matrix.of
    ![![(3 / 2 * s + 1) * (3 * s + 1), 17 / 5 * s + 1],
      ![23 / 10 * s + 1, (17 / 10 * s + 1) * (9 / 10 * s + 1)]] i j

/-- Definitional unfolding of `expChannelLiteralDenom`. -/
lemma expChannelLiteralDenom_def (i j : Fin 2) (s : ℂ) :
    expChannelLiteralDenom i j s =
      Matrix.of
        ![![(3 / 2 * s + 1) * (3 * s + 1), 17 / 5 * s + 1],
          ![23 / 10 * s + 1, (17 / 10 * s + 1) * (9 / 10 * s + 1)]] i j := by
  rfl

/-- Channel `(0, 0)` literal denominator factor of `expChannelLiteralDenom`. -/
@[simp, grind =]
lemma expChannelLiteralDenom_zero_zero (s : ℂ) :
    expChannelLiteralDenom 0 0 s = (3 / 2 * s + 1) * (3 * s + 1) := by rfl

/-- Channel `(0, 1)` literal denominator factor of `expChannelLiteralDenom`. -/
@[simp, grind =]
lemma expChannelLiteralDenom_zero_one (s : ℂ) :
    expChannelLiteralDenom 0 1 s = 17 / 5 * s + 1 := by rfl

/-- Channel `(1, 0)` literal denominator factor of `expChannelLiteralDenom`. -/
@[simp, grind =]
lemma expChannelLiteralDenom_one_zero (s : ℂ) :
    expChannelLiteralDenom 1 0 s = 23 / 10 * s + 1 := by rfl

/-- Channel `(1, 1)` literal denominator factor of `expChannelLiteralDenom`. -/
@[simp, grind =]
lemma expChannelLiteralDenom_one_one (s : ℂ) :
    expChannelLiteralDenom 1 1 s = (17 / 10 * s + 1) * (9 / 10 * s + 1) := by rfl

/-- Nonzero constant ratio relating the monic characteristic polynomial `Matrix.sisoDenomPoly` of
`expAc i j` to the literal denominator `expChannelLiteralDenom i j`. -/
noncomputable def expChannelDenomScale : Fin 2 → Fin 2 → ℂ :=
  Matrix.of ![![2 / 9, 5 / 17], ![10 / 23, 100 / 153]]

/-- Definitional unfolding of `expChannelDenomScale`. -/
lemma expChannelDenomScale_def :
    expChannelDenomScale = Matrix.of ![![2 / 9, 5 / 17], ![10 / 23, 100 / 153]] := by rfl

/-- Channel `(0, 0)` denominator scale factor of `expChannelDenomScale`. -/
@[simp, grind =]
lemma expChannelDenomScale_zero_zero : expChannelDenomScale 0 0 = 2 / 9 := by rfl

/-- Channel `(0, 1)` denominator scale factor of `expChannelDenomScale`. -/
@[simp, grind =]
lemma expChannelDenomScale_zero_one : expChannelDenomScale 0 1 = 5 / 17 := by rfl

/-- Channel `(1, 0)` denominator scale factor of `expChannelDenomScale`. -/
@[simp, grind =]
lemma expChannelDenomScale_one_zero : expChannelDenomScale 1 0 = 10 / 23 := by rfl

/-- Channel `(1, 1)` denominator scale factor of `expChannelDenomScale`. -/
@[simp, grind =]
lemma expChannelDenomScale_one_one : expChannelDenomScale 1 1 = 100 / 153 := by rfl

/-- Every channel denominator scale factor `expChannelDenomScale i j` is nonzero. -/
theorem expChannelDenomScale_ne_zero (i j : Fin 2) : expChannelDenomScale i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [expChannelDenomScale_def]

/-- For every channel `(i, j)`, evaluating `Matrix.sisoDenomPoly` of `(expAc i j).map
Complex.ofRealHom` at `s` yields `expChannelDenomScale i j * expChannelLiteralDenom i j s`. -/
theorem expChannel_sisoDenomPoly_eval (i j : Fin 2) (s : ℂ) :
    (Matrix.sisoDenomPoly ((expAc i j).map Complex.ofRealHom)).eval s =
      expChannelDenomScale i j * expChannelLiteralDenom i j s := by
  fin_cases i <;> fin_cases j
  · dsimp only [Fin.zero_eta, expStateIdx, reduceIte]
    simp [Matrix.sisoDenomPoly_eval, Matrix.det_fin_two]
    ring
  · dsimp only [Fin.zero_eta, Fin.mk_one, expStateIdx, Fin.zero_eq_one_iff, Nat.succ_ne_self,
      reduceIte]
    simp [Matrix.sisoDenomPoly_eval]
    ring
  · dsimp only [Fin.mk_one, Fin.zero_eta, expStateIdx, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      reduceIte]
    simp [Matrix.sisoDenomPoly_eval]
    ring
  · dsimp only [Fin.mk_one, expStateIdx, reduceIte]
    simp [Matrix.sisoDenomPoly_eval, Matrix.det_fin_two]
    ring

/-- Pole-freeness equivalence: `(Matrix.sisoDenomPoly ((expAc i j).map Complex.ofRealHom)).eval s`
is nonzero if and only if the literal channel denominator `expChannelLiteralDenom i j s` is
nonzero. -/
theorem expChannel_sisoDenomPoly_eval_ne_zero_iff (i j : Fin 2) (s : ℂ) :
    (Matrix.sisoDenomPoly ((expAc i j).map Complex.ofRealHom)).eval s ≠ 0 ↔
      expChannelLiteralDenom i j s ≠ 0 := by
  rw [expChannel_sisoDenomPoly_eval]
  exact mul_ne_zero_iff_left (expChannelDenomScale_ne_zero i j)

private lemma expChannel_sisoNumerPoly_eval (i j : Fin 2) (s : ℂ) :
    (Matrix.sisoNumerPoly ((expAc i j).map Complex.ofRealHom)
        (Complex.ofReal ∘ expBc i j) (Complex.ofReal ∘ expCc i j)).eval s =
      Matrix.of ![![(2 / 9 : ℂ), -70 / 289], ![-5 / 23, 80 / 51]] i j := by
  fin_cases i <;> fin_cases j
  · dsimp only [Fin.zero_eta, expStateIdx, reduceIte]
    simp [Matrix.sisoNumerPoly_eval, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · dsimp only [Fin.zero_eta, Fin.mk_one, expStateIdx, Fin.zero_eq_one_iff, Nat.succ_ne_self,
      reduceIte]
    simp [Matrix.sisoNumerPoly_eval, Matrix.adjugate_fin_one, Matrix.mulVec, dotProduct]
  · dsimp only [Fin.mk_one, Fin.zero_eta, expStateIdx, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      reduceIte]
    simp [Matrix.sisoNumerPoly_eval, Matrix.adjugate_fin_one, Matrix.mulVec, dotProduct]
  · dsimp only [Fin.mk_one, expStateIdx, reduceIte]
    simp [Matrix.sisoNumerPoly_eval, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- Away from channel poles, the observable canonical state-space tuple
`(expAc i j, expBc i j, expCc i j, expDc i j, expTau i j)` realizes `expTransferMatrix s i j`
identically. -/
theorem expChannel_sisoTransferFun_eq (i j : Fin 2) (s : ℂ)
    (hs : (Matrix.sisoDenomPoly ((expAc i j).map Complex.ofRealHom)).eval s ≠ 0) :
    ((expDc i j : ℂ) +
        Matrix.sisoTransferFun ((expAc i j).map Complex.ofRealHom)
          (Complex.ofReal ∘ expBc i j) (Complex.ofReal ∘ expCc i j) s) *
      Complex.exp (-(expTau i j : ℂ) * s) = expTransferMatrix s i j := by
  have hlit : expChannelLiteralDenom i j s ≠ 0 :=
    (expChannel_sisoDenomPoly_eval_ne_zero_iff i j s).mp hs
  rw [Matrix.sisoTransferFun_eq_div _ _ _ hs, expChannel_sisoNumerPoly_eval,
    expChannel_sisoDenomPoly_eval]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, expDc_zero_zero, Complex.ofReal_zero, zero_add, Matrix.of_apply,
      Matrix.cons_val_zero, expChannelDenomScale_zero_zero, expChannelLiteralDenom_zero_zero,
      expTau_zero_zero, expTransferMatrix_zero_zero] at hlit ⊢
    push_cast
    field_simp [hlit]
  · simp only [Fin.zero_eta, Fin.mk_one, expDc_zero_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, expChannelDenomScale_zero_one, expChannelLiteralDenom_zero_one,
      expTau_zero_one, expTransferMatrix_zero_one] at hlit ⊢
    have hden : (5 / 17 : ℂ) * (17 / 5 * s + 1) ≠ 0 := mul_ne_zero (by norm_num) hlit
    push_cast
    congr 1
    rw [add_div' _ _ _ hden, div_eq_div_iff hden hlit]
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, expDc_one_zero, Complex.ofReal_zero, zero_add,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, expChannelDenomScale_one_zero,
      expChannelLiteralDenom_one_zero, expTau_one_zero, expTransferMatrix_one_zero] at hlit ⊢
    push_cast
    field_simp [hlit]
    ring
  · simp only [Fin.mk_one, expDc_one_one, Complex.ofReal_zero, zero_add, Matrix.of_apply,
      Matrix.cons_val_one, expChannelDenomScale_one_one, expChannelLiteralDenom_one_one,
      expTau_one_one, expTransferMatrix_one_one] at hlit ⊢
    push_cast
    field_simp [hlit]
    ring

/-- Transfer-function realization under nonvanishing of the literal denominator polynomial factor
`expChannelLiteralDenom i j s ≠ 0`. -/
theorem expChannel_sisoTransferFun_eq_of_literalDenom_ne_zero (i j : Fin 2) (s : ℂ)
    (hs : expChannelLiteralDenom i j s ≠ 0) :
    ((expDc i j : ℂ) +
        Matrix.sisoTransferFun ((expAc i j).map Complex.ofRealHom)
          (Complex.ofReal ∘ expBc i j) (Complex.ofReal ∘ expCc i j) s) *
      Complex.exp (-(expTau i j : ℂ) * s) = expTransferMatrix s i j :=
  expChannel_sisoTransferFun_eq i j s
    ((expChannel_sisoDenomPoly_eval_ne_zero_iff i j s).mpr hs)

end ObservableRealization

/-! ### 3. Benchmark LQ-OCP parameters and exact delay decompositions -/

section BenchmarkParameters

/-- Continuous-time output weight matrix `Q_c = diag(1, 2)`. -/
def expQc : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2]

/-- Definitional unfolding of `expQc`. -/
lemma expQc_def : expQc = Matrix.diagonal ![1, 2] := by rfl

/-- Continuous-time discount rate `μ = 1 / 5 = 0.2`. -/
noncomputable def expMu : ℝ := 1 / 5

/-- Definitional unfolding of `expMu`. -/
lemma expMu_def : expMu = 1 / 5 := by rfl

/-- Sampling period `T_s = 1`. -/
def expTs : ℝ := 1

/-- Definitional unfolding of `expTs`. -/
lemma expTs_def : expTs = 1 := by rfl

/-- Discrete control horizon `N = 20` corresponding to `T = 20` at `T_s = 1`. -/
def expHorizonSteps : ℕ := 20

/-- Definitional unfolding of `expHorizonSteps`. -/
lemma expHorizonSteps_def : expHorizonSteps = 20 := by rfl

/-- Maximum integer delay bound `m̄ = 2` across all four channels at `T_s = 1`. -/
def expMaxDelay : ℕ := 2

/-- Definitional unfolding of `expMaxDelay`. -/
lemma expMaxDelay_def : expMaxDelay = 2 := by rfl

/-- Step-doubling exponent `j = 10` corresponding to `2 ^ 10 = 1024` integration substeps. -/
def expDoublingSteps : ℕ := 10

/-- Definitional unfolding of `expDoublingSteps`. -/
lemma expDoublingSteps_def : expDoublingSteps = 10 := by rfl

/-- Symmetry of the diagonal output weight matrix `expQc`. -/
@[simp]
theorem expQc_transpose : expQcᵀ = expQc := by
  rw [expQc_def, Matrix.diagonal_transpose]

/-- Cholesky-type factorization `expQc = W_zᵀ * W_z` with `W_z = diag(1, √2)` and quadratic
nonnegativity `0 ≤ v ⬝ᵥ (expQc *ᵥ v)` for all `v : Fin 2 → ℝ`. -/
theorem expQc_posSemidef :
    expQc = (Matrix.diagonal ![1, Real.sqrt 2])ᵀ * Matrix.diagonal ![1, Real.sqrt 2] ∧
      ∀ v : Fin 2 → ℝ, 0 ≤ dotProduct v (expQc *ᵥ v) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [expQc_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [expQc_def]
    simp only [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Positivity of the benchmark discount rate `expMu = 1 / 5`. -/
theorem expMu_pos : 0 < expMu := by
  rw [expMu_def]; norm_num

/-- Positivity of the benchmark sampling period `expTs = 1`. -/
theorem expTs_pos : 0 < expTs := by
  rw [expTs_def]; norm_num

/-- Exact integer-ceiling and fractional-advance delay decompositions at `expTs = 1` for all four
channels `(0, 0)`, `(0, 1)`, `(1, 0)`, and `(1, 1)`. -/
theorem expTau_delay_table :
    (delayIntPart (expTau 0 0) expTs = 1 ∧ delayFracAdvance (expTau 0 0) expTs = 9 / 10) ∧
      (delayIntPart (expTau 0 1) expTs = 2 ∧ delayFracAdvance (expTau 0 1) expTs = 2 / 5) ∧
      (delayIntPart (expTau 1 0) expTs = 2 ∧ delayFracAdvance (expTau 1 0) expTs = 0) ∧
      (delayIntPart (expTau 1 1) expTs = 1 ∧ delayFracAdvance (expTau 1 1) expTs = 1 / 10) := by
  have h00 := delay_decomposition_unique expTs_pos (m := 1) (v := 9 / 10) (τ := expTau 0 0)
    (by norm_num) (by norm_num) (by norm_num [expTau_zero_zero, expTs_def])
  have h01 := delay_decomposition_unique expTs_pos (m := 2) (v := 2 / 5) (τ := expTau 0 1)
    (by norm_num) (by norm_num) (by norm_num [expTau_zero_one, expTs_def])
  have h10 := delay_decomposition_unique expTs_pos (m := 2) (v := 0) (τ := expTau 1 0)
    (by norm_num) (by norm_num) (by norm_num [expTau_one_zero, expTs_def])
  have h11 := delay_decomposition_unique expTs_pos (m := 1) (v := 1 / 10) (τ := expTau 1 1)
    (by norm_num) (by norm_num) (by norm_num [expTau_one_one, expTs_def])
  exact ⟨⟨h00.1.symm, h00.2.symm⟩, ⟨h01.1.symm, h01.2.symm⟩,
    ⟨h10.1.symm, h10.2.symm⟩, ⟨h11.1.symm, h11.2.symm⟩⟩

/-- Integer ceiling delay `m_{00} = 1` at `expTs = 1`. -/
lemma expTau_delayIntPart_zero_zero : delayIntPart (expTau 0 0) expTs = 1 :=
  expTau_delay_table.1.1

/-- Fractional advance `v_{00} = 9 / 10` at `expTs = 1`. -/
lemma expTau_delayFracAdvance_zero_zero : delayFracAdvance (expTau 0 0) expTs = 9 / 10 :=
  expTau_delay_table.1.2

/-- Integer ceiling delay `m_{01} = 2` at `expTs = 1`. -/
lemma expTau_delayIntPart_zero_one : delayIntPart (expTau 0 1) expTs = 2 :=
  expTau_delay_table.2.1.1

/-- Fractional advance `v_{01} = 2 / 5` at `expTs = 1`. -/
lemma expTau_delayFracAdvance_zero_one : delayFracAdvance (expTau 0 1) expTs = 2 / 5 :=
  expTau_delay_table.2.1.2

/-- Integer ceiling delay `m_{10} = 2` at `expTs = 1`. -/
lemma expTau_delayIntPart_one_zero : delayIntPart (expTau 1 0) expTs = 2 :=
  expTau_delay_table.2.2.1.1

/-- Fractional advance `v_{10} = 0` at `expTs = 1`. -/
lemma expTau_delayFracAdvance_one_zero : delayFracAdvance (expTau 1 0) expTs = 0 :=
  expTau_delay_table.2.2.1.2

/-- Integer ceiling delay `m_{11} = 1` at `expTs = 1`. -/
lemma expTau_delayIntPart_one_one : delayIntPart (expTau 1 1) expTs = 1 :=
  expTau_delay_table.2.2.2.1

/-- Fractional advance `v_{11} = 1 / 10` at `expTs = 1`. -/
lemma expTau_delayFracAdvance_one_one : delayFracAdvance (expTau 1 1) expTs = 1 / 10 :=
  expTau_delay_table.2.2.2.2

/-- Nonnegativity of all four channel transport delays `expTau i j`. -/
theorem expTau_nonneg (i j : Fin 2) : 0 ≤ expTau i j := by
  fin_cases i <;> fin_cases j <;> norm_num [expTau_def]

/-- Every integer ceiling delay `delayIntPart (expTau i j) expTs` is bounded by
`expMaxDelay = 2`. -/
theorem expTau_delayIntPart_le (i j : Fin 2) :
    delayIntPart (expTau i j) expTs ≤ expMaxDelay := by
  fin_cases i <;> fin_cases j
  · exact expTau_delayIntPart_zero_zero.trans_le (by decide)
  · exact expTau_delayIntPart_zero_one.trans_le (by decide)
  · exact expTau_delayIntPart_one_zero.trans_le (by decide)
  · exact expTau_delayIntPart_one_one.trans_le (by decide)

end BenchmarkParameters

/-! ### 4. Joint instantiation of the main discretization theorems on the MIMO benchmark -/

section BenchmarkInstantiations

/-- Exact discrete-time state transition, `20`-step `Matrix.controlTrajectory` recurrence, and
sampled MIMO output identity instantiated on `(expAc, expBc, expCc, expDc, expTau)` at
`expTs = 1`, `expMaxDelay = 2`, and `expHorizonSteps = 20`. -/
theorem expBenchmark_discrete_state_step (t₀ : ℝ) (u : ℤ → Fin 2 → ℝ)
    {x : ∀ i j, ℝ → expStateIdx i j → ℝ}
    (hx_cont : ∀ i j,
      ContinuousOn (x i j) (Set.Icc t₀ (t₀ + (expHorizonSteps : ℝ) * expTs)))
    (hx_deriv : ∀ k < expHorizonSteps, ∀ i j,
      ∀ t ∈ Set.Ioo (t₀ + (k : ℝ) * expTs)
          (t₀ + (k : ℝ) * expTs + (1 - delayFracAdvance (expTau i j) expTs) * expTs) ∪
        Set.Ioo (t₀ + (k : ℝ) * expTs + (1 - delayFracAdvance (expTau i j) expTs) * expTs)
          (t₀ + ((k : ℝ) + 1) * expTs),
        HasDerivAt (x i j)
          (expAc i j *ᵥ x i j t + uCont u t₀ expTs (t - expTau i j) j • expBc i j) t) :
    (∀ k < expHorizonSteps,
      mimoStateVec x (t₀ + ((k : ℝ) + 1) * expTs) =
        tdA (mimoAc expAc) expTs *ᵥ mimoStateVec x (t₀ + (k : ℝ) * expTs) +
          tdBo (mimoAc expAc) (mimoV expTau expTs)
              (mimoB1c expBc expTau expTs expMaxDelay)
              (mimoB2c expBc expTau expTs expMaxDelay) expTs *ᵥ
            uAug u expMaxDelay (k : ℤ)) ∧
      (∀ k ≤ expHorizonSteps,
        Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * expTs)) (uHist u expMaxDelay (k : ℤ)) =
          Matrix.controlTrajectory
            (mimoAugA expAc expBc expTau expTs expMaxDelay)
            (mimoAugB expAc expBc expTau expTs expMaxDelay)
            (Sum.elim (mimoStateVec x t₀) (uHist u expMaxDelay 0))
            (fun n : ℕ ↦ u (n : ℤ)) k) ∧
      (∀ k ≤ expHorizonSteps,
        mimoOutput expCc expDc x (uCont u t₀ expTs) expTau (t₀ + (k : ℝ) * expTs) =
          mimoAugC expCc expDc expTau expTs expMaxDelay *ᵥ
              Sum.elim (mimoStateVec x (t₀ + (k : ℝ) * expTs))
                (uHist u expMaxDelay (k : ℤ)) +
            mimoAugD expDc expTau expTs expMaxDelay *ᵥ u (k : ℤ)) :=
  mimo_discrete_state_step_exact expAc expBc expCc expDc expTau expTs_pos expMaxDelay
    expHorizonSteps expTau_nonneg expTau_delayIntPart_le u hx_cont hx_deriv

/-- Explicit continuous-time channel state trajectory of the MIMO benchmark under a constant
input `u ≡ u₀` starting from channel initial states `x₀` at `t = 0`. -/
noncomputable def expConstInputTraj (x₀ : ∀ i j, expStateIdx i j → ℝ) (u₀ : Fin 2 → ℝ)
    (i j : Fin 2) (t : ℝ) : expStateIdx i j → ℝ :=
  Dynamics.zohStateMat (expAc i j) t *ᵥ x₀ i j +
    Dynamics.zohInputMat (expAc i j) (Matrix.of fun r (_ : Unit) ↦ expBc i j r) t *ᵥ
      fun _ ↦ u₀ j

/-- Definitional unfolding of `expConstInputTraj`. -/
lemma expConstInputTraj_def (x₀ : ∀ i j, expStateIdx i j → ℝ) (u₀ : Fin 2 → ℝ)
    (i j : Fin 2) (t : ℝ) :
    expConstInputTraj x₀ u₀ i j t =
      Dynamics.zohStateMat (expAc i j) t *ᵥ x₀ i j +
        Dynamics.zohInputMat (expAc i j) (Matrix.of fun r (_ : Unit) ↦ expBc i j r) t *ᵥ
          fun _ ↦ u₀ j := by
  rfl

/-- At `t = 0`, `expConstInputTraj x₀ u₀ i j` equals `x₀ i j`. -/
@[simp]
lemma expConstInputTraj_zero (x₀ : ∀ i j, expStateIdx i j → ℝ) (u₀ : Fin 2 → ℝ) (i j : Fin 2) :
    expConstInputTraj x₀ u₀ i j 0 = x₀ i j := by
  simp [expConstInputTraj_def]

private lemma hasDerivAt_expConstInputTraj (x₀ : ∀ i j, expStateIdx i j → ℝ) (u₀ : Fin 2 → ℝ)
    (i j : Fin 2) (t : ℝ) :
    HasDerivAt (expConstInputTraj x₀ u₀ i j)
      (expAc i j *ᵥ expConstInputTraj x₀ u₀ i j t +
        uCont (fun _ : ℤ ↦ u₀) 0 expTs (t - expTau i j) j • expBc i j) t := by
  let Bcol : Matrix (expStateIdx i j) Unit ℝ := Matrix.of fun r _ ↦ expBc i j r
  have hd1 := Dynamics.hasDerivAt_zohStateMat_mulVec (expAc i j) (x₀ i j) t
  have hd2 := Dynamics.hasDerivAt_zohInputMat_mulVec (expAc i j) Bcol (fun _ : Unit ↦ u₀ j) t
  have hd := hd1.add hd2
  have hBcol : Bcol *ᵥ (fun _ : Unit ↦ u₀ j) = u₀ j • expBc i j := by
    ext r; simp [Bcol, Matrix.mulVec, dotProduct, mul_comm]
  have hderiv_eq :
      (expAc i j * Dynamics.zohStateMat (expAc i j) t) *ᵥ x₀ i j +
          (Dynamics.zohStateMat (expAc i j) t * Bcol) *ᵥ (fun _ : Unit ↦ u₀ j) =
        expAc i j *ᵥ expConstInputTraj x₀ u₀ i j t +
          uCont (fun _ : ℤ ↦ u₀) 0 expTs (t - expTau i j) j • expBc i j := by
    rw [← Dynamics.mul_zohInputMat_add (expAc i j) Bcol t, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBcol, uCont_apply, expConstInputTraj_def,
      Matrix.mulVec_add, add_assoc]
  exact hderiv_eq ▸ hd

private lemma mimoStateVec_expConstInputTraj_ne_zero_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    mimoStateVec (expConstInputTraj (fun _ _ ↦ 0) ![1, -1]) t ≠ 0 := by
  intro hzero
  have h10 : expConstInputTraj (fun _ _ ↦ 0) ![1, -1] 1 0 t = 0 := by
    ext r
    have hr := congr_fun hzero ⟨(1, 0), r⟩
    simpa [mimoStateVec_apply] using hr
  let A10 : Matrix (Fin 1) (Fin 1) ℝ := expAc 1 0
  let Bcol : Matrix (Fin 1) Unit ℝ := Matrix.of fun r _ ↦ expBc 1 0 r
  have hzoh : Dynamics.zohInputMat A10 Bcol t *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = 0 := by
    rw [expConstInputTraj_def] at h10
    dsimp only [expStateIdx, Fin.one_eq_zero_iff, Nat.succ_ne_self, reduceIte] at h10
    simpa [A10, Bcol] using h10
  have hrel := congr_arg (fun M : Matrix (Fin 1) Unit ℝ ↦ M *ᵥ fun _ : Unit ↦ (1 : ℝ))
    (Dynamics.mul_zohInputMat_add A10 Bcol t)
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hzoh, Matrix.mulVec_zero, zero_add,
    ← Matrix.mulVec_mulVec] at hrel
  have hA : A10 = (-(10 / 23 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r c; fin_cases r; fin_cases c; norm_num [A10, expAc_one_zero]
  rw [hA, Dynamics.zohStateMat_fin_one_neg_smul] at hrel
  have h0 := congr_fun hrel 0
  exact ht (by simpa [Bcol, expBc_one_zero, Matrix.mulVec, dotProduct] using h0)

/-- Non-vacuous constant-input trajectory theorem for the `2 × 2` MIMO benchmark under the nonzero
ZOH input `u ≡ ![1, -1]` on `[0, 20]`: for every initial channel state `x₀`,
`expConstInputTraj x₀ ![1, -1]` satisfies all continuity and ODE hypotheses of
`expBenchmark_discrete_state_step` across all `20` steps, and starting from rest `x₀ = 0` produces
nonzero state vectors at every positive sampling instant. -/
theorem expBenchmark_constantInput_trajectory (x₀ : ∀ i j, expStateIdx i j → ℝ) :
    let u₀ : Fin 2 → ℝ := ![1, -1]
    let u : ℤ → Fin 2 → ℝ := fun _ ↦ u₀
    let x := expConstInputTraj x₀ u₀
    (∀ i j, ContinuousOn (x i j) (Set.Icc 0 (0 + (expHorizonSteps : ℝ) * expTs))) ∧
      (∀ i j t,
        HasDerivAt (x i j)
          (expAc i j *ᵥ x i j t + uCont u 0 expTs (t - expTau i j) j • expBc i j) t) ∧
      (∀ k < expHorizonSteps,
        mimoStateVec x (0 + ((k : ℝ) + 1) * expTs) =
          tdA (mimoAc expAc) expTs *ᵥ mimoStateVec x (0 + (k : ℝ) * expTs) +
            tdBo (mimoAc expAc) (mimoV expTau expTs)
                (mimoB1c expBc expTau expTs expMaxDelay)
                (mimoB2c expBc expTau expTs expMaxDelay) expTs *ᵥ
              uAug u expMaxDelay (k : ℤ)) ∧
      (∀ k ≤ expHorizonSteps,
        Sum.elim (mimoStateVec x (0 + (k : ℝ) * expTs)) (uHist u expMaxDelay (k : ℤ)) =
          Matrix.controlTrajectory
            (mimoAugA expAc expBc expTau expTs expMaxDelay)
            (mimoAugB expAc expBc expTau expTs expMaxDelay)
            (Sum.elim (mimoStateVec x 0) (uHist u expMaxDelay 0))
            (fun n : ℕ ↦ u (n : ℤ)) k) ∧
      (∀ k : ℕ, 1 ≤ k →
        mimoStateVec (expConstInputTraj (fun _ _ ↦ 0) u₀) (0 + (k : ℝ) * expTs) ≠
          mimoStateVec (expConstInputTraj (fun _ _ ↦ 0) u₀) 0) := by
  intro u₀ u x
  have hderiv : ∀ i j t,
      HasDerivAt (x i j)
        (expAc i j *ᵥ x i j t + uCont u 0 expTs (t - expTau i j) j • expBc i j) t :=
    hasDerivAt_expConstInputTraj x₀ u₀
  have hcont : ∀ i j, ContinuousOn (x i j) (Set.Icc 0 (0 + (expHorizonSteps : ℝ) * expTs)) :=
    fun i j ↦ (continuous_iff_continuousAt.mpr fun t ↦ (hderiv i j t).continuousAt).continuousOn
  obtain ⟨hstep, htraj, _⟩ :=
    expBenchmark_discrete_state_step 0 u hcont fun k _ i j t _ ↦ hderiv i j t
  refine ⟨hcont, hderiv, hstep, htraj, fun k hk ↦ ?_⟩
  have hinit : mimoStateVec (expConstInputTraj (fun _ _ ↦ 0) u₀) 0 = 0 := by
    ext ⟨⟨i, j⟩, r⟩; simp
  rw [hinit]
  apply mimoStateVec_expConstInputTraj_ne_zero_of_ne_zero
  rw [expTs_def, mul_one, zero_add]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- Instantiation of the Van Loan matrix-exponential exactness theorem and single-stage discounted
cost integral identity on the assembled `6`-state MIMO benchmark matrices. -/
theorem expBenchmark_matExp_eq_prop2 :
    let Ac := mimoAc expAc
    let V := mimoV (ιx := expStateIdx) expTau expTs
    let B1c := mimoB1c expBc expTau expTs expMaxDelay
    let B2c := mimoB2c expBc expTau expTs expMaxDelay
    let Cc := mimoCc expCc
    let Do := mimoDo expDc expTau expTs expMaxDelay
    (matExpGamma Ac V B1c B2c expTs = tdGamma Ac V B1c B2c expTs ∧
      matExpA Ac V B1c B2c expTs = tdA Ac expTs ∧
      matExpBo Ac V B1c B2c expTs = tdBo Ac V B1c B2c expTs ∧
      matExpM Ac V B1c B2c Cc Do expQc expMu expTs = tdM Ac V B1c B2c Cc Do expQc expMu expTs ∧
      matExpQ Ac V B1c B2c Cc Do expQc expMu expTs = tdQ Ac V B1c B2c Cc Do expQc expMu expTs) ∧
      ∀ (t_k : ℝ) (x_k : TDStateIdx expStateIdx → ℝ)
        (uTilde_k : (Fin expMaxDelay × Fin 2) ⊕ Fin 2 → ℝ) (zBar_k : Fin 2 → ℝ),
        (∫ s in (0 : ℝ)..expTs,
            noDelayStageCost expMu expQc (t_k + s)
              (Matrix.fromCols Cc Do *ᵥ
                (matExpGamma Ac V B1c B2c s *ᵥ Sum.elim x_k uTilde_k) - zBar_k)) =
          noDelayDiscreteStageCost expMu expTs t_k
            (matExpQ Ac V B1c B2c Cc Do expQc expMu expTs)
            (matExpM Ac V B1c B2c Cc Do expQc expMu expTs)
            expQc x_k uTilde_k zBar_k := by
  intro Ac V B1c B2c Cc Do
  exact ⟨matExp_eq_td_solutions Ac V B1c B2c Cc Do expQc expMu expTs,
    fun t_k x_k uTilde_k zBar_k ↦
      matExp_model_stage_cost_eq Ac V B1c B2c Cc Do expQc expQc_transpose expMu_pos expTs t_k
        x_k uTilde_k zBar_k⟩

/-- Exact equality between `expDoublingSteps = 10` iterations of the classical RK4 step-doubling
method and `2 ^ 10 = 1024` steps of the classical RK4 fixed-time-step ODE method on the assembled
MIMO benchmark matrices. -/
theorem expBenchmark_rk4_stepDoubling_eq_ode :
    let Ac := mimoAc expAc
    let V := mimoV (ιx := expStateIdx) expTau expTs
    let B1c := mimoB1c expBc expTau expTs expMaxDelay
    let B2c := mimoB2c expBc expTau expTs expMaxDelay
    let Cc := mimoCc expCc
    let Do := mimoDo expDc expTau expTs expMaxDelay
    alg2Discretize classicRK4Tableau Ac V B1c B2c Cc Do expQc expMu expTs expDoublingSteps =
        alg1Discretize classicRK4Tableau Ac V B1c B2c Cc Do expQc expMu expTs
          (2 ^ expDoublingSteps) ∧
      alg2Discretize classicRK4Tableau Ac V B1c B2c Cc Do expQc expMu expTs expDoublingSteps =
        alg1Discretize classicRK4Tableau Ac V B1c B2c Cc Do expQc expMu expTs 1024 := by
  intro Ac V B1c B2c Cc Do
  have heq := alg2Discretize_eq_alg1Discretize classicRK4Tableau Ac V B1c B2c Cc Do expQc expMu
    expTs expDoublingSteps
  refine ⟨heq, ?_⟩
  simpa [expDoublingSteps_def] using heq

end BenchmarkInstantiations

end Papers.arxiv_2407_18769

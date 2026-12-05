module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zainab Alalawi, Paolo Bova, Theodor
   Cimpeanu, Alessandro Di Stefano, Manh Hong Duong, Elias Fernandez Domingos, The Anh Han,
   Marcus Krellner, Bianca Ogbo, Simon T. Powers, Filippo Zimmaro, "Trust AI Regulation?
   Discerning users are vital to build trust and effective AI regulation", arXiv:2403.09510
   (v1), https://arxiv.org/abs/2403.09510. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Data.Fin.VecNotation

/-!
# Three-Population AI Governance Games

This module formalizes the three-population evolutionary game-theoretic models of AI governance
between Users (`0 : Fin 3`), Creators (`1 : Fin 3`), and Regulators (`2 : Fin 3`), each choosing
between two pure strategies (`0 : Fin 2` for Trust / Conditional Trust / Cooperate and `1 : Fin 2`
for Not Trust / Defect):

- `baselinePayoff`: the baseline three-population AI governance game;
- `rewardPayoff`: the extended game with institutional rewards `bfo` for regulators catching
  defective creators when users adopt;
- `conditionalTrustPayoff`: the extended game where users observe regulator reputation and adopt
  only when the regulator cooperates (`CT`);
- Multilinear expected payoffs (`GameTheory.multilinearPayoff`) against pure deviations, explicit
  fitness differences, and pure-strategy Nash equilibrium characterizations under standard Lean
  axioms.
-/

namespace Papers.arxiv_2403_09510

open GameTheory

public section

/-! ## Strategy Profiles and Mixed Frequency Vectors -/

/-- Pure strategy profile `(aU, aC, aR)` for Users (`0`), Creators (`1`), and Regulators (`2`). -/
def actionProfile (aU aC aR : Fin 2) : ∀ _ : Fin 3, Fin 2 :=
  ![aU, aC, aR]

/-- Definitional equation for `actionProfile`. -/
theorem actionProfile_def (aU aC aR : Fin 2) :
    actionProfile aU aC aR = ![aU, aC, aR] := by
  unfold actionProfile
  rfl

/-- User action in `actionProfile`. -/
@[simp]
theorem actionProfile_zero (aU aC aR : Fin 2) :
    actionProfile aU aC aR 0 = aU := by
  unfold actionProfile
  rfl

/-- Creator action in `actionProfile`. -/
@[simp]
theorem actionProfile_one (aU aC aR : Fin 2) :
    actionProfile aU aC aR 1 = aC := by
  unfold actionProfile
  rfl

/-- Regulator action in `actionProfile`. -/
@[simp]
theorem actionProfile_two (aU aC aR : Fin 2) :
    actionProfile aU aC aR 2 = aR := by
  unfold actionProfile
  rfl

/-- Every three-player pure strategy profile equals `actionProfile (a 0) (a 1) (a 2)`. -/
theorem actionProfile_eq (a : ∀ _ : Fin 3, Fin 2) :
    a = actionProfile (a 0) (a 1) (a 2) := by
  ext i
  fin_cases i <;> rfl

/-- Population strategy-frequency profile where `x`, `y`, `z` are the fractions of Users,
Creators, and Regulators playing strategy `0`. -/
def freqProfile (x y z : ℝ) : ∀ _ : Fin 3, Fin 2 → ℝ :=
  ![![x, 1 - x], ![y, 1 - y], ![z, 1 - z]]

/-- Definitional equation for `freqProfile`. -/
theorem freqProfile_def (x y z : ℝ) :
    freqProfile x y z = ![![x, 1 - x], ![y, 1 - y], ![z, 1 - z]] := by
  unfold freqProfile
  rfl

/-- User weight vector in `freqProfile`. -/
@[simp]
theorem freqProfile_zero (x y z : ℝ) :
    freqProfile x y z 0 = ![x, 1 - x] := by
  unfold freqProfile
  rfl

/-- Creator weight vector in `freqProfile`. -/
@[simp]
theorem freqProfile_one (x y z : ℝ) :
    freqProfile x y z 1 = ![y, 1 - y] := by
  unfold freqProfile
  rfl

/-- Regulator weight vector in `freqProfile`. -/
@[simp]
theorem freqProfile_two (x y z : ℝ) :
    freqProfile x y z 2 = ![z, 1 - z] := by
  unfold freqProfile
  rfl

/-- Mixed-environment weight profile where a focal User plays pure strategy `aU` while Creators
and Regulators play with frequencies `y` and `z`. -/
def pureUserProfile (aU : Fin 2) (y z : ℝ) : ∀ _ : Fin 3, Fin 2 → ℝ :=
  ![Pi.single aU 1, ![y, 1 - y], ![z, 1 - z]]

/-- Definitional equation for `pureUserProfile`. -/
theorem pureUserProfile_def (aU : Fin 2) (y z : ℝ) :
    pureUserProfile aU y z = ![Pi.single aU 1, ![y, 1 - y], ![z, 1 - z]] := by
  unfold pureUserProfile
  rfl

/-- User weight vector in `pureUserProfile`. -/
@[simp]
theorem pureUserProfile_zero (aU : Fin 2) (y z : ℝ) :
    pureUserProfile aU y z 0 = Pi.single aU 1 := by
  unfold pureUserProfile
  rfl

/-- Creator weight vector in `pureUserProfile`. -/
@[simp]
theorem pureUserProfile_one (aU : Fin 2) (y z : ℝ) :
    pureUserProfile aU y z 1 = ![y, 1 - y] := by
  unfold pureUserProfile
  rfl

/-- Regulator weight vector in `pureUserProfile`. -/
@[simp]
theorem pureUserProfile_two (aU : Fin 2) (y z : ℝ) :
    pureUserProfile aU y z 2 = ![z, 1 - z] := by
  unfold pureUserProfile
  rfl

/-- Mixed-environment weight profile where a focal Creator plays pure strategy `aC` while Users
and Regulators play with frequencies `x` and `z`. -/
def pureCreatorProfile (x : ℝ) (aC : Fin 2) (z : ℝ) : ∀ _ : Fin 3, Fin 2 → ℝ :=
  ![![x, 1 - x], Pi.single aC 1, ![z, 1 - z]]

/-- Definitional equation for `pureCreatorProfile`. -/
theorem pureCreatorProfile_def (x : ℝ) (aC : Fin 2) (z : ℝ) :
    pureCreatorProfile x aC z = ![![x, 1 - x], Pi.single aC 1, ![z, 1 - z]] := by
  unfold pureCreatorProfile
  rfl

/-- User weight vector in `pureCreatorProfile`. -/
@[simp]
theorem pureCreatorProfile_zero (x : ℝ) (aC : Fin 2) (z : ℝ) :
    pureCreatorProfile x aC z 0 = ![x, 1 - x] := by
  unfold pureCreatorProfile
  rfl

/-- Creator weight vector in `pureCreatorProfile`. -/
@[simp]
theorem pureCreatorProfile_one (x : ℝ) (aC : Fin 2) (z : ℝ) :
    pureCreatorProfile x aC z 1 = Pi.single aC 1 := by
  unfold pureCreatorProfile
  rfl

/-- Regulator weight vector in `pureCreatorProfile`. -/
@[simp]
theorem pureCreatorProfile_two (x : ℝ) (aC : Fin 2) (z : ℝ) :
    pureCreatorProfile x aC z 2 = ![z, 1 - z] := by
  unfold pureCreatorProfile
  rfl

/-- Mixed-environment weight profile where a focal Regulator plays pure strategy `aR` while Users
and Creators play with frequencies `x` and `y`. -/
def pureRegulatorProfile (x y : ℝ) (aR : Fin 2) : ∀ _ : Fin 3, Fin 2 → ℝ :=
  ![![x, 1 - x], ![y, 1 - y], Pi.single aR 1]

/-- Definitional equation for `pureRegulatorProfile`. -/
theorem pureRegulatorProfile_def (x y : ℝ) (aR : Fin 2) :
    pureRegulatorProfile x y aR = ![![x, 1 - x], ![y, 1 - y], Pi.single aR 1] := by
  unfold pureRegulatorProfile
  rfl

/-- User weight vector in `pureRegulatorProfile`. -/
@[simp]
theorem pureRegulatorProfile_zero (x y : ℝ) (aR : Fin 2) :
    pureRegulatorProfile x y aR 0 = ![x, 1 - x] := by
  unfold pureRegulatorProfile
  rfl

/-- Creator weight vector in `pureRegulatorProfile`. -/
@[simp]
theorem pureRegulatorProfile_one (x y : ℝ) (aR : Fin 2) :
    pureRegulatorProfile x y aR 1 = ![y, 1 - y] := by
  unfold pureRegulatorProfile
  rfl

/-- Regulator weight vector in `pureRegulatorProfile`. -/
@[simp]
theorem pureRegulatorProfile_two (x y : ℝ) (aR : Fin 2) :
    pureRegulatorProfile x y aR 2 = Pi.single aR 1 := by
  unfold pureRegulatorProfile
  rfl

/-! ## Baseline AI Governance Payoff Tensor -/

/-- Payoff tensor for the baseline three-population AI governance game with user benefit `bU`,
risk factor `ε`, creator sales benefit `bP`, creator compliance cost `cP`, regulator adoption
funding `bR`, regulation cost `cR`, institutional punishment cost `v`, and punishment impact `u`. -/
def baselinePayoff (bU ε bP cP bR cR v u : ℝ) : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ :=
  fun i a ↦
    if i = 0 then
      if a 0 = 0 then (if a 1 = 0 then bU else ε * bU) else 0
    else if i = 1 then
      if a 0 = 0 then
        if a 1 = 0 then bP - cP else if a 2 = 0 then bP - u else bP
      else
        if a 1 = 0 then -cP else 0
    else
      if a 0 = 0 then
        if a 2 = 0 then (if a 1 = 0 then bR - cR else bR - cR - v) else bR
      else
        if a 2 = 0 then -cR else 0

/-- Definitional equation for `baselinePayoff`. -/
theorem baselinePayoff_def (bU ε bP cP bR cR v u : ℝ) (i : Fin 3) (a : ∀ _ : Fin 3, Fin 2) :
    baselinePayoff bU ε bP cP bR cR v u i a =
      if i = 0 then
        if a 0 = 0 then (if a 1 = 0 then bU else ε * bU) else 0
      else if i = 1 then
        if a 0 = 0 then
          if a 1 = 0 then bP - cP else if a 2 = 0 then bP - u else bP
        else
          if a 1 = 0 then -cP else 0
      else
        if a 0 = 0 then
          if a 2 = 0 then (if a 1 = 0 then bR - cR else bR - cR - v) else bR
        else
          if a 2 = 0 then -cR else 0 := by
  unfold baselinePayoff
  rfl

/-- Evaluation of the baseline User payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem baselinePayoff_user_actionProfile (bU ε bP cP bR cR v u : ℝ) (aU aC aR : Fin 2) :
    baselinePayoff bU ε bP cP bR cR v u 0 (actionProfile aU aC aR) =
      if aU = 0 then (if aC = 0 then bU else ε * bU) else 0 := by
  simp [baselinePayoff_def]

/-- Evaluation of the baseline Creator payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem baselinePayoff_creator_actionProfile (bU ε bP cP bR cR v u : ℝ) (aU aC aR : Fin 2) :
    baselinePayoff bU ε bP cP bR cR v u 1 (actionProfile aU aC aR) =
      if aU = 0 then
        if aC = 0 then bP - cP else if aR = 0 then bP - u else bP
      else
        if aC = 0 then -cP else 0 := by
  simp [baselinePayoff_def]

/-- Evaluation of the baseline Regulator payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem baselinePayoff_regulator_actionProfile (bU ε bP cP bR cR v u : ℝ) (aU aC aR : Fin 2) :
    baselinePayoff bU ε bP cP bR cR v u 2 (actionProfile aU aC aR) =
      if aU = 0 then
        if aR = 0 then (if aC = 0 then bR - cR else bR - cR - v) else bR
      else
        if aR = 0 then -cR else 0 := by
  simp [baselinePayoff_def]

/-! ## Extended Regulator-Reward Payoff Tensor -/

/-- Payoff tensor for the extended AI governance game in which a cooperative regulator receives an
additional reward `bfo` upon catching a defecting creator when users adopt (`T, D, C`). -/
def rewardPayoff (bU ε bP cP bR cR v u bfo : ℝ) : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ :=
  fun i a ↦
    if i = 0 then
      if a 0 = 0 then (if a 1 = 0 then bU else ε * bU) else 0
    else if i = 1 then
      if a 0 = 0 then
        if a 1 = 0 then bP - cP else if a 2 = 0 then bP - u else bP
      else
        if a 1 = 0 then -cP else 0
    else
      if a 0 = 0 then
        if a 2 = 0 then (if a 1 = 0 then bR - cR else bR - cR - v + bfo) else bR
      else
        if a 2 = 0 then -cR else 0

/-- Definitional equation for `rewardPayoff`. -/
theorem rewardPayoff_def (bU ε bP cP bR cR v u bfo : ℝ) (i : Fin 3) (a : ∀ _ : Fin 3, Fin 2) :
    rewardPayoff bU ε bP cP bR cR v u bfo i a =
      if i = 0 then
        if a 0 = 0 then (if a 1 = 0 then bU else ε * bU) else 0
      else if i = 1 then
        if a 0 = 0 then
          if a 1 = 0 then bP - cP else if a 2 = 0 then bP - u else bP
        else
          if a 1 = 0 then -cP else 0
      else
        if a 0 = 0 then
          if a 2 = 0 then (if a 1 = 0 then bR - cR else bR - cR - v + bfo) else bR
        else
          if a 2 = 0 then -cR else 0 := by
  unfold rewardPayoff
  rfl

/-- Setting the regulator capture reward `bfo = 0` recovers `baselinePayoff`. -/
theorem rewardPayoff_zero (bU ε bP cP bR cR v u : ℝ) :
    rewardPayoff bU ε bP cP bR cR v u 0 = baselinePayoff bU ε bP cP bR cR v u := by
  ext i a
  fin_cases i <;> simp [rewardPayoff_def, baselinePayoff_def]

/-- Evaluation of the regulator-reward User payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem rewardPayoff_user_actionProfile (bU ε bP cP bR cR v u bfo : ℝ) (aU aC aR : Fin 2) :
    rewardPayoff bU ε bP cP bR cR v u bfo 0 (actionProfile aU aC aR) =
      if aU = 0 then (if aC = 0 then bU else ε * bU) else 0 := by
  simp [rewardPayoff_def]

/-- Evaluation of the regulator-reward Creator payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem rewardPayoff_creator_actionProfile (bU ε bP cP bR cR v u bfo : ℝ) (aU aC aR : Fin 2) :
    rewardPayoff bU ε bP cP bR cR v u bfo 1 (actionProfile aU aC aR) =
      if aU = 0 then
        if aC = 0 then bP - cP else if aR = 0 then bP - u else bP
      else
        if aC = 0 then -cP else 0 := by
  simp [rewardPayoff_def]

/-- Evaluation of the regulator-reward Regulator payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem rewardPayoff_regulator_actionProfile (bU ε bP cP bR cR v u bfo : ℝ) (aU aC aR : Fin 2) :
    rewardPayoff bU ε bP cP bR cR v u bfo 2 (actionProfile aU aC aR) =
      if aU = 0 then
        if aR = 0 then (if aC = 0 then bR - cR else bR - cR - v + bfo) else bR
      else
        if aR = 0 then -cR else 0 := by
  simp [rewardPayoff_def]

/-! ## Conditional-Trust Payoff Tensor -/

/-- Payoff tensor for the conditional-trust AI governance game, where user strategy `0` (`CT`)
adopts only when the regulator cooperates (`0`) and abstains otherwise. -/
def conditionalTrustPayoff (bU ε bP cP bR cR v u bfo : ℝ) :
    Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ :=
  fun i a ↦
    if i = 0 then
      if a 0 = 0 ∧ a 2 = 0 then (if a 1 = 0 then bU else ε * bU) else 0
    else if i = 1 then
      if a 0 = 0 ∧ a 2 = 0 then
        if a 1 = 0 then bP - cP else bP - u
      else
        if a 1 = 0 then -cP else 0
    else
      if a 2 = 0 then
        if a 0 = 0 then (if a 1 = 0 then bR - cR else bR - cR - v + bfo) else -cR
      else
        0

/-- Definitional equation for `conditionalTrustPayoff`. -/
theorem conditionalTrustPayoff_def (bU ε bP cP bR cR v u bfo : ℝ) (i : Fin 3)
    (a : ∀ _ : Fin 3, Fin 2) :
    conditionalTrustPayoff bU ε bP cP bR cR v u bfo i a =
      if i = 0 then
        if a 0 = 0 ∧ a 2 = 0 then (if a 1 = 0 then bU else ε * bU) else 0
      else if i = 1 then
        if a 0 = 0 ∧ a 2 = 0 then
          if a 1 = 0 then bP - cP else bP - u
        else
          if a 1 = 0 then -cP else 0
      else
        if a 2 = 0 then
          if a 0 = 0 then (if a 1 = 0 then bR - cR else bR - cR - v + bfo) else -cR
        else
          0 := by
  unfold conditionalTrustPayoff
  rfl

/-- Evaluation of the conditional-trust User payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem conditionalTrustPayoff_user_actionProfile (bU ε bP cP bR cR v u bfo : ℝ)
    (aU aC aR : Fin 2) :
    conditionalTrustPayoff bU ε bP cP bR cR v u bfo 0 (actionProfile aU aC aR) =
      if aU = 0 ∧ aR = 0 then (if aC = 0 then bU else ε * bU) else 0 := by
  simp [conditionalTrustPayoff_def]

/-- Evaluation of the conditional-trust Creator payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem conditionalTrustPayoff_creator_actionProfile (bU ε bP cP bR cR v u bfo : ℝ)
    (aU aC aR : Fin 2) :
    conditionalTrustPayoff bU ε bP cP bR cR v u bfo 1 (actionProfile aU aC aR) =
      if aU = 0 ∧ aR = 0 then
        if aC = 0 then bP - cP else bP - u
      else
        if aC = 0 then -cP else 0 := by
  simp [conditionalTrustPayoff_def]

/-- Evaluation of the conditional-trust Regulator payoff on `actionProfile aU aC aR`. -/
@[simp]
theorem conditionalTrustPayoff_regulator_actionProfile (bU ε bP cP bR cR v u bfo : ℝ)
    (aU aC aR : Fin 2) :
    conditionalTrustPayoff bU ε bP cP bR cR v u bfo 2 (actionProfile aU aC aR) =
      if aR = 0 then
        if aU = 0 then (if aC = 0 then bR - cR else bR - cR - v + bfo) else -cR
      else
        0 := by
  simp [conditionalTrustPayoff_def]

/-! ## Multilinear Expected Payoffs -/

private def tripleEquivProfile : Fin 2 × Fin 2 × Fin 2 ≃ (∀ _ : Fin 3, Fin 2) where
  toFun p := actionProfile p.1 p.2.1 p.2.2
  invFun a := (a 0, a 1, a 2)
  left_inv p := by
    rcases p with ⟨a0, a1, a2⟩
    rfl
  right_inv a := (actionProfile_eq a).symm

private theorem multilinearPayoff_three_two (u : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ)
    (i : Fin 3) (w : ∀ _ : Fin 3, Fin 2 → ℝ) :
    multilinearPayoff u i w =
      w 0 0 * w 1 0 * w 2 0 * u i (actionProfile 0 0 0) +
        w 0 0 * w 1 0 * w 2 1 * u i (actionProfile 0 0 1) +
        w 0 0 * w 1 1 * w 2 0 * u i (actionProfile 0 1 0) +
        w 0 0 * w 1 1 * w 2 1 * u i (actionProfile 0 1 1) +
        w 0 1 * w 1 0 * w 2 0 * u i (actionProfile 1 0 0) +
        w 0 1 * w 1 0 * w 2 1 * u i (actionProfile 1 0 1) +
        w 0 1 * w 1 1 * w 2 0 * u i (actionProfile 1 1 0) +
        w 0 1 * w 1 1 * w 2 1 * u i (actionProfile 1 1 1) := by
  rw [multilinearPayoff_apply, ← Equiv.sum_comp tripleEquivProfile]
  simp only [tripleEquivProfile, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.prod_univ_three, actionProfile_zero, actionProfile_one, actionProfile_two]
  ring

/-- Four-term expansion of a focal User's expected payoff when Creators and Regulators cooperate
with frequencies `y` and `z`. -/
theorem multilinearPayoff_user_eq (u : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ)
    (aU : Fin 2) (y z : ℝ) :
    multilinearPayoff u 0 (pureUserProfile aU y z) =
      y * z * u 0 (actionProfile aU 0 0) +
        (1 - y) * z * u 0 (actionProfile aU 1 0) +
        y * (1 - z) * u 0 (actionProfile aU 0 1) +
        (1 - y) * (1 - z) * u 0 (actionProfile aU 1 1) := by
  rw [multilinearPayoff_three_two]
  fin_cases aU <;> simp <;> ring

/-- Four-term expansion of a focal Creator's expected payoff when Users and Regulators cooperate
with frequencies `x` and `z`. -/
theorem multilinearPayoff_creator_eq (u : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ)
    (x : ℝ) (aC : Fin 2) (z : ℝ) :
    multilinearPayoff u 1 (pureCreatorProfile x aC z) =
      x * z * u 1 (actionProfile 0 aC 0) +
        (1 - x) * z * u 1 (actionProfile 1 aC 0) +
        x * (1 - z) * u 1 (actionProfile 0 aC 1) +
        (1 - x) * (1 - z) * u 1 (actionProfile 1 aC 1) := by
  rw [multilinearPayoff_three_two]
  fin_cases aC <;> simp <;> ring

/-- Four-term expansion of a focal Regulator's expected payoff when Users and Creators cooperate
with frequencies `x` and `y`. -/
theorem multilinearPayoff_regulator_eq (u : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ)
    (x y : ℝ) (aR : Fin 2) :
    multilinearPayoff u 2 (pureRegulatorProfile x y aR) =
      x * y * u 2 (actionProfile 0 0 aR) +
        (1 - x) * y * u 2 (actionProfile 1 0 aR) +
        x * (1 - y) * u 2 (actionProfile 0 1 aR) +
        (1 - x) * (1 - y) * u 2 (actionProfile 1 1 aR) := by
  rw [multilinearPayoff_three_two]
  fin_cases aR <;> simp <;> ring

/-- Replacing the `(1 - x) * y` weight on `(N, C, aR)` by `(1 - x) * z` changes the Regulator's
expected payoff whenever `x ≠ 1`, `y ≠ z`, and `u 2 (actionProfile 1 0 aR) ≠ 0`. -/
theorem regulator_eq3_discrepancy (u : Fin 3 → (∀ _ : Fin 3, Fin 2) → ℝ)
    {x y z : ℝ} {aR : Fin 2} (hx : x ≠ 1) (hyz : y ≠ z)
    (hu : u 2 (actionProfile 1 0 aR) ≠ 0) :
    multilinearPayoff u 2 (pureRegulatorProfile x y aR) ≠
      x * y * u 2 (actionProfile 0 0 aR) +
        (1 - x) * z * u 2 (actionProfile 1 0 aR) +
        x * (1 - y) * u 2 (actionProfile 0 1 aR) +
        (1 - x) * (1 - y) * u 2 (actionProfile 1 1 aR) := by
  rw [multilinearPayoff_regulator_eq]
  intro h
  have h0 : (1 - x) * (y - z) * u 2 (actionProfile 1 0 aR) = 0 := by
    linarith
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h2 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  exact mul_ne_zero (mul_ne_zero h1 h2) hu h0

/-! ## Strategy Fitness Differences -/

/-- User fitness difference `f^U_T - f^U_N` in the baseline AI governance game. -/
theorem baseline_user_fitness_diff (bU ε bP cP bR cR v u y z : ℝ) :
    multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 0 (pureUserProfile 0 y z) -
      multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 0 (pureUserProfile 1 y z) =
      bU * (y + ε * (1 - y)) := by
  simp only [multilinearPayoff_user_eq, baselinePayoff_user_actionProfile]
  simp
  ring

/-- Creator fitness difference `f^C_C - f^C_D` in the baseline AI governance game. -/
theorem baseline_creator_fitness_diff (bU ε bP cP bR cR v u x z : ℝ) :
    multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 1 (pureCreatorProfile x 0 z) -
      multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 1 (pureCreatorProfile x 1 z) =
      -cP + u * x * z := by
  simp only [multilinearPayoff_creator_eq, baselinePayoff_creator_actionProfile]
  simp
  ring

/-- Regulator fitness difference `f^R_C - f^R_D` in the baseline AI governance game. -/
theorem baseline_regulator_fitness_diff (bU ε bP cP bR cR v u x y : ℝ) :
    multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 2 (pureRegulatorProfile x y 0) -
      multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 2 (pureRegulatorProfile x y 1) =
      -cR - x * (1 - y) * v := by
  simp only [multilinearPayoff_regulator_eq, baselinePayoff_regulator_actionProfile]
  simp
  ring

/-- In the baseline model, the Regulator fitness difference `f^R_C - f^R_D` is strictly negative
whenever `cR > 0`, `x ≥ 0`, `y ≤ 1`, and `v ≥ 0`. -/
theorem baseline_regulator_fitness_diff_neg (bU ε bP cP bR cR v u x y : ℝ)
    (hcR : 0 < cR) (hx : 0 ≤ x) (hy : y ≤ 1) (hv : 0 ≤ v) :
    multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 2 (pureRegulatorProfile x y 0) -
      multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) 2 (pureRegulatorProfile x y 1) <
      0 := by
  rw [baseline_regulator_fitness_diff]
  have hnonneg : 0 ≤ x * (1 - y) * v :=
    mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hy)) hv
  linarith

/-- User fitness difference `f^U_T - f^U_N` in the extended regulator-reward game. -/
theorem reward_user_fitness_diff (bU ε bP cP bR cR v u bfo y z : ℝ) :
    multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 0 (pureUserProfile 0 y z) -
      multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 0 (pureUserProfile 1 y z) =
      bU * (y + ε * (1 - y)) := by
  simp only [multilinearPayoff_user_eq, rewardPayoff_user_actionProfile]
  simp
  ring

/-- Creator fitness difference `f^C_C - f^C_D` in the extended regulator-reward game. -/
theorem reward_creator_fitness_diff (bU ε bP cP bR cR v u bfo x z : ℝ) :
    multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 1 (pureCreatorProfile x 0 z) -
      multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 1 (pureCreatorProfile x 1 z) =
      -cP + u * x * z := by
  simp only [multilinearPayoff_creator_eq, rewardPayoff_creator_actionProfile]
  simp
  ring

/-- Regulator fitness difference `f^R_C - f^R_D` in the extended regulator-reward game. -/
theorem reward_regulator_fitness_diff (bU ε bP cP bR cR v u bfo x y : ℝ) :
    multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 2 (pureRegulatorProfile x y 0) -
      multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) 2 (pureRegulatorProfile x y 1) =
      -cR + x * (1 - y) * (bfo - v) := by
  simp only [multilinearPayoff_regulator_eq, rewardPayoff_regulator_actionProfile]
  simp
  ring

/-- User fitness difference `f^U_{CT} - f^U_N` in the conditional-trust game. -/
theorem conditionalTrust_user_fitness_diff (bU ε bP cP bR cR v u bfo y z : ℝ) :
    multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
        (pureUserProfile 0 y z) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
        (pureUserProfile 1 y z) =
      bU * z * (y + ε * (1 - y)) := by
  simp only [multilinearPayoff_user_eq, conditionalTrustPayoff_user_actionProfile]
  simp
  ring

/-- Creator fitness difference `f^C_C - f^C_D` in the conditional-trust game. -/
theorem conditionalTrust_creator_fitness_diff (bU ε bP cP bR cR v u bfo x z : ℝ) :
    multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile x 0 z) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 1
        (pureCreatorProfile x 1 z) =
      -cP + u * x * z := by
  simp only [multilinearPayoff_creator_eq, conditionalTrustPayoff_creator_actionProfile]
  simp
  ring

/-- Regulator fitness difference `f^R_C - f^R_D` in the conditional-trust game. -/
theorem conditionalTrust_regulator_fitness_diff (bU ε bP cP bR cR v u bfo x y : ℝ) :
    multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile x y 0) -
      multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 2
        (pureRegulatorProfile x y 1) =
      -cR + bR * x + (bfo - v) * x * (1 - y) := by
  simp only [multilinearPayoff_regulator_eq, conditionalTrustPayoff_regulator_actionProfile]
  simp
  ring

/-! ## Pure-Strategy Nash Equilibria -/

private theorem update_actionProfile_zero (aU aC aR b : Fin 2) :
    Function.update (actionProfile aU aC aR) 0 b = actionProfile b aC aR := by
  ext i
  fin_cases i <;> simp

private theorem update_actionProfile_one (aU aC aR b : Fin 2) :
    Function.update (actionProfile aU aC aR) 1 b = actionProfile aU b aR := by
  ext i
  fin_cases i <;> simp

private theorem update_actionProfile_two (aU aC aR b : Fin 2) :
    Function.update (actionProfile aU aC aR) 2 b = actionProfile aU aC b := by
  ext i
  fin_cases i <;> simp

/-- In the baseline game, `(N, D, D)` is a pure-strategy Nash equilibrium if and only if
`ε * bU ≤ 0`, `-cP ≤ 0`, and `-cR ≤ 0`. -/
theorem isNashEquilibrium_baseline_NDD_iff (bU ε bP cP bR cR v u : ℝ) :
    IsNashEquilibrium (baselinePayoff bU ε bP cP bR cR v u) (actionProfile 1 1 1) ↔
      ε * bU ≤ 0 ∧ -cP ≤ 0 ∧ -cR ≤ 0 := by
  rw [isNashEquilibrium_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [update_actionProfile_zero] using h 0 0
    · simpa [update_actionProfile_one] using h 1 0
    · simpa [update_actionProfile_two] using h 2 0
  · rintro ⟨h0, h1, h2⟩ i y
    fin_cases i <;> fin_cases y <;>
      simp [update_actionProfile_zero, update_actionProfile_one, update_actionProfile_two] <;>
      linarith

/-- In the baseline game, `(T, D, D)` is a pure-strategy Nash equilibrium if and only if
`0 ≤ ε * bU`, `-cP ≤ 0`, and `-cR - v ≤ 0`. -/
theorem isNashEquilibrium_baseline_TDD_iff (bU ε bP cP bR cR v u : ℝ) :
    IsNashEquilibrium (baselinePayoff bU ε bP cP bR cR v u) (actionProfile 0 1 1) ↔
      0 ≤ ε * bU ∧ -cP ≤ 0 ∧ -cR - v ≤ 0 := by
  rw [isNashEquilibrium_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [update_actionProfile_zero] using h 0 1
    · have h' := h 1 0
      simp only [update_actionProfile_one, baselinePayoff_creator_actionProfile] at h'
      norm_num at h'
      linarith
    · have h' := h 2 0
      simp only [update_actionProfile_two, baselinePayoff_regulator_actionProfile] at h'
      norm_num at h'
      linarith
  · rintro ⟨h0, h1, h2⟩ i y
    fin_cases i <;> fin_cases y <;>
      simp [update_actionProfile_zero, update_actionProfile_one, update_actionProfile_two] <;>
      linarith

/-- In the conditional-trust game, `(CT, C, C)` is a pure-strategy Nash equilibrium if and only if
`0 ≤ bU`, `cP ≤ u`, and `cR ≤ bR`. -/
theorem isNashEquilibrium_conditionalTrust_CTCC_iff (bU ε bP cP bR cR v u bfo : ℝ) :
    IsNashEquilibrium (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) (actionProfile 0 0 0) ↔
      0 ≤ bU ∧ cP ≤ u ∧ cR ≤ bR := by
  rw [isNashEquilibrium_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [update_actionProfile_zero] using h 0 1
    · have h' := h 1 1
      simp only [update_actionProfile_one, conditionalTrustPayoff_creator_actionProfile] at h'
      norm_num at h'
      linarith
    · have h' := h 2 1
      simp only [update_actionProfile_two, conditionalTrustPayoff_regulator_actionProfile] at h'
      norm_num at h'
      linarith
  · rintro ⟨h0, h1, h2⟩ i y
    fin_cases i <;> fin_cases y <;>
      simp [update_actionProfile_zero, update_actionProfile_one, update_actionProfile_two] <;>
      linarith

end

end Papers.arxiv_2403_09510

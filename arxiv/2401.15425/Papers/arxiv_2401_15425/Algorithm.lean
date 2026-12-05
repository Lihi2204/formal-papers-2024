module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muideen Adegoke, Lateef O. Jolaoso,
   Mardiyyah Oduwole, "A robust regularized extreme learning machine for regression problems
   based on self-adaptive accelerated extra-gradient algorithm", arXiv:2401.15425 (v1),
   https://arxiv.org/abs/2401.15425. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15425.Tools
public import PaperLib.Optimization.MonotoneOperator.TsengForwardBackward

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General Adaptive Accelerated Extra-Gradient Method (GAME) and Lyapunov Analysis

Formalization of Sections 3.1–3.2 of Adegoke, Jolaoso, and Oduwole (`arXiv:2401.15425v1`):
standing assumptions (`Assumption1`, `Assumption2`), Algorithm 1 (`GameInput`, `GameIterate`,
`gameStep`, `gameSeq`, `gameS`, `gameSPrev`, `gameLam`, `gameA`, `gameB`, `gameC`, `gameE`),
stopping-criterion optimality (Lemma 3.1), step-size bounds and convergence (repaired Lemma 3.2),
specializations to DIEM, IREM, REM, and EM (Remark 3.1), extragradient contraction (Lemma 3.3),
and Lyapunov descent, convergence, boundedness, and square-summability (repaired Lemma 3.4).

## Source correspondence

Anchored to `New_article.tex` (`arXiv:2401.15425v1`):
- Assumptions 1–2 (`\label{as1}`, `\label{as2}`, lines 265–273): `Assumption1`, `Assumption2`.
- Algorithm 1 (`\label{game}`, lines 277–299): `GameInput`, `GameIterate`, `gameStep`, `gameSeq`,
  `gameS`, `gameSPrev`, `gameLam`, `gameA`, `gameB`, `gameC`, `gameE`.
- Lemma 3.1 (`\label{Res1}`, lines 308–318): `viSol_of_gameC_eq_gameB_of_lam_pos`,
  `viSol_of_gameC_eq_gameB`.
- Lemma 3.2 (lines 321–331): `min_le_gameLam`, `gameLam_pos`, `gameLam_le_add_tsum`,
  `exists_tendsto_gameLam`.
- Remark 3.1 (`\label{Rmk1}`, lines 333–342): `gameS_succ_eq_gameE_of_rho_eq_one`,
  `gameA_eq_gameS_of_alpha_eq_zero`, `gameB_eq_gameS_of_beta_eq_zero`, `gameS_succ_eq_tsengStep`.
- Lemma 3.3 (`\label{lem2}`, lines 354–359): `norm_gameE_sub_sq_le_sub_two_inner`,
  `norm_gameE_sub_sq_le`.
- Lemma 3.4 (lines 351 & 362–435): `lyapunovH`, `lyapunovH_step_le`, `exists_lyapunovH_step_le`,
  `exists_tendsto_lyapunovH`, `bddAbove_range_norm_gameS_sub_sq`,
  `summable_norm_gameS_succ_sub_sq`, `summable_norm_gameB_sub_gameC_sq`,
  `tendsto_norm_gameS_succ_sub_zero`, `tendsto_norm_gameB_sub_gameC_zero`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2401_15425

/-! ### Standing Assumptions (Assumptions 1 and 2) -/

section StandingAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Assumption 1**: `F : E → E` is globally monotone and `L`-Lipschitz with `0 < L`. -/
@[expose] def Assumption1 (F : E → E) (L : ℝ) : Prop :=
  GameTheory.IsMonotoneOperatorOn Set.univ F ∧ 0 < L ∧ ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `Assumption1`. -/
lemma assumption1_def (F : E → E) (L : ℝ) :
    Assumption1 F L = (GameTheory.IsMonotoneOperatorOn Set.univ F ∧ 0 < L ∧
      ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) := rfl

/-- Logical equivalence unfolding `Assumption1`. -/
@[simp, grind =] lemma assumption1_iff {F : E → E} {L : ℝ} :
    Assumption1 F L ↔ GameTheory.IsMonotoneOperatorOn Set.univ F ∧ 0 < L ∧
      ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Global monotonicity extracted from `Assumption1`. -/
lemma Assumption1.isMonotoneOperatorOn {F : E → E} {L : ℝ} (h : Assumption1 F L) :
    GameTheory.IsMonotoneOperatorOn Set.univ F := h.1

/-- Monotonicity on any subset `K` extracted from `Assumption1`. -/
lemma Assumption1.isMonotoneOperatorOn_subset {F : E → E} {L : ℝ} (h : Assumption1 F L)
    (K : Set E) : GameTheory.IsMonotoneOperatorOn K F := fun x _ y _ ↦ h.1 x trivial y trivial

/-- Positivity of the Lipschitz constant `L` extracted from `Assumption1`. -/
lemma Assumption1.pos {F : E → E} {L : ℝ} (h : Assumption1 F L) : 0 < L := h.2.1

/-- Global `L`-Lipschitz bound extracted from `Assumption1`. -/
lemma Assumption1.norm_sub_le {F : E → E} {L : ℝ} (h : Assumption1 F L) (x y : E) :
    ‖F x - F y‖ ≤ L * ‖x - y‖ := h.2.2 x y

/-- `LipschitzWith` witness extracted from `Assumption1`. -/
theorem Assumption1.lipschitzWith {F : E → E} {L : ℝ} (h : Assumption1 F L) :
    LipschitzWith (⟨L, h.pos.le⟩ : NNReal) F :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact h.norm_sub_le x y

/-- Global continuity of `F` under `Assumption1`. -/
theorem Assumption1.continuous {F : E → E} {L : ℝ} (h : Assumption1 F L) : Continuous F :=
  h.lipschitzWith.continuous

/-- **Assumption 2**: the variational inequality solution set `VI(K, F)` is nonempty. -/
@[expose] def Assumption2 (K : Set E) (F : E → E) : Prop :=
  {x : E | GameTheory.IsVariationalInequalitySol K F x}.Nonempty

/-- Definitional unfolding of `Assumption2`. -/
lemma assumption2_def (K : Set E) (F : E → E) :
    Assumption2 K F = {x : E | GameTheory.IsVariationalInequalitySol K F x}.Nonempty := rfl

/-- Logical equivalence unfolding `Assumption2`. -/
@[simp, grind =] lemma assumption2_iff {K : Set E} {F : E → E} :
    Assumption2 K F ↔ {x : E | GameTheory.IsVariationalInequalitySol K F x}.Nonempty := Iff.rfl

/-- Existential characterization of `Assumption2`. -/
lemma assumption2_iff_exists {K : Set E} {F : E → E} :
    Assumption2 K F ↔ ∃ x, GameTheory.IsVariationalInequalitySol K F x := Iff.rfl

end StandingAssumptions

/-! ### Algorithm 1 (GAME): Inputs, Iterates, and Recurrence -/

section AlgorithmDef

/-- Input starting points and algorithm parameters for Algorithm 1 (GAME). -/
@[ext] structure GameInput (E : Type*) where
  /-- Initial iterate `s₀`. -/
  s₀ : E
  /-- Auxiliary previous initial point `s₋₁`. -/
  sNegOne : E
  /-- First inertial sequence `{αₙ}`. -/
  α : ℕ → ℝ
  /-- Second inertial sequence `{βₙ}`. -/
  β : ℕ → ℝ
  /-- Relaxation parameter `ρ`. -/
  ρ : ℝ
  /-- Adaptive step-size scaling factor `μ`. -/
  μ : ℝ
  /-- Initial step size `λ₀`. -/
  lam₀ : ℝ
  /-- Nonnegative additive step-size perturbation sequence `{ζₙ}`. -/
  ζ : ℕ → ℝ

/-- Iteration triple `(sₙ₋₁, sₙ, λₙ)` maintained by Algorithm 1 (GAME). -/
@[ext] structure GameIterate (E : Type*) where
  /-- Previous iterate `sₙ₋₁`. -/
  sPrev : E
  /-- Current iterate `sₙ`. -/
  sCurr : E
  /-- Current step size `λₙ`. -/
  lam : ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single iteration transition `(sₙ₋₁, sₙ, λₙ) ↦ (sₙ, sₙ₊₁, λₙ₊₁)` of Algorithm 1 (GAME). -/
@[expose] noncomputable def gameStep {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ)
    (st : GameIterate E) : GameIterate E :=
  let a := st.sCurr + cfg.α n • (st.sCurr - st.sPrev)
  let b := st.sCurr + cfg.β n • (st.sCurr - st.sPrev)
  let c := GameTheory.hilbertProjection K hne hcomp hconv (b - st.lam • F b)
  let e := c - st.lam • (F c - F b)
  ⟨st.sCurr, (1 - cfg.ρ) • a + cfg.ρ • e, by
    classical
    exact if F b ≠ F c then min (cfg.μ * ‖b - c‖ / ‖F b - F c‖) (st.lam + cfg.ζ n)
    else st.lam + cfg.ζ n⟩

/-- Definitional unfolding of `gameStep`. -/
lemma gameStep_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) (st : GameIterate E) :
    gameStep hne hcomp hconv F cfg n st =
      let a := st.sCurr + cfg.α n • (st.sCurr - st.sPrev)
      let b := st.sCurr + cfg.β n • (st.sCurr - st.sPrev)
      let c := GameTheory.hilbertProjection K hne hcomp hconv (b - st.lam • F b)
      let e := c - st.lam • (F c - F b)
      ⟨st.sCurr, (1 - cfg.ρ) • a + cfg.ρ • e, by
        classical
        exact if F b ≠ F c then min (cfg.μ * ‖b - c‖ / ‖F b - F c‖) (st.lam + cfg.ζ n)
        else st.lam + cfg.ζ n⟩ := rfl

/-- Sequence of iteration triples `(sₙ₋₁, sₙ, λₙ)` generated by Algorithm 1 (GAME). -/
@[expose] noncomputable def gameSeq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) : ℕ → GameIterate E
  | 0 => ⟨cfg.sNegOne, cfg.s₀, cfg.lam₀⟩
  | n + 1 => gameStep hne hcomp hconv F cfg n (gameSeq hne hcomp hconv F cfg n)

/-- Definitional unfolding of `gameSeq`. -/
lemma gameSeq_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    ∀ n : ℕ, gameSeq hne hcomp hconv F cfg n =
      match n with
      | 0 => ⟨cfg.sNegOne, cfg.s₀, cfg.lam₀⟩
      | k + 1 => gameStep hne hcomp hconv F cfg k (gameSeq hne hcomp hconv F cfg k)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state of `gameSeq`. -/
@[simp] lemma gameSeq_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameSeq hne hcomp hconv F cfg 0 = ⟨cfg.sNegOne, cfg.s₀, cfg.lam₀⟩ := rfl

/-- Recurrence step of `gameSeq`. -/
@[simp] lemma gameSeq_succ {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameSeq hne hcomp hconv F cfg (n + 1) =
      gameStep hne hcomp hconv F cfg n (gameSeq hne hcomp hconv F cfg n) := rfl

/-- Main iterate sequence `sₙ` of Algorithm 1 (GAME). -/
@[expose] noncomputable def gameS {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) : E :=
  (gameSeq hne hcomp hconv F cfg n).sCurr

/-- Definitional unfolding of `gameS`. -/
lemma gameS_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameS hne hcomp hconv F cfg = fun n ↦ (gameSeq hne hcomp hconv F cfg n).sCurr := rfl

/-- Initial value `s₀` of `gameS`. -/
@[simp] lemma gameS_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameS hne hcomp hconv F cfg 0 = cfg.s₀ := rfl

/-- Previous iterate sequence `sₙ₋₁` of Algorithm 1 (GAME). -/
@[expose] noncomputable def gameSPrev {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) : E :=
  (gameSeq hne hcomp hconv F cfg n).sPrev

/-- Definitional unfolding of `gameSPrev`. -/
lemma gameSPrev_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameSPrev hne hcomp hconv F cfg = fun n ↦ (gameSeq hne hcomp hconv F cfg n).sPrev := rfl

/-- Initial value `s₋₁` of `gameSPrev`. -/
@[simp] lemma gameSPrev_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameSPrev hne hcomp hconv F cfg 0 = cfg.sNegOne := rfl

/-- Shift identity `gameSPrev ... (n + 1) = gameS ... n`. -/
@[simp] lemma gameSPrev_succ {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameSPrev hne hcomp hconv F cfg (n + 1) = gameS hne hcomp hconv F cfg n := rfl

/-- Adaptive step-size sequence `λₙ` of Algorithm 1 (GAME). -/
@[expose] noncomputable def gameLam {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) : ℝ :=
  (gameSeq hne hcomp hconv F cfg n).lam

/-- Definitional unfolding of `gameLam`. -/
lemma gameLam_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameLam hne hcomp hconv F cfg = fun n ↦ (gameSeq hne hcomp hconv F cfg n).lam := rfl

/-- Initial value `λ₀` of `gameLam`. -/
@[simp] lemma gameLam_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameLam hne hcomp hconv F cfg 0 = cfg.lam₀ := rfl

/-- First inertial extrapolation point `aₙ = sₙ + αₙ (sₙ - sₙ₋₁)`. -/
@[expose] noncomputable def gameA {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) : E :=
  gameS hne hcomp hconv F cfg n +
    cfg.α n • (gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n)

/-- Definitional unfolding of `gameA`. -/
lemma gameA_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameA hne hcomp hconv F cfg = fun n ↦ gameS hne hcomp hconv F cfg n +
      cfg.α n • (gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n) := rfl

/-- Pointwise formula for `gameA`. -/
@[simp] lemma gameA_apply {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameA hne hcomp hconv F cfg n = gameS hne hcomp hconv F cfg n +
      cfg.α n • (gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n) := rfl

/-- Second inertial extrapolation point `bₙ = sₙ + βₙ (sₙ - sₙ₋₁)`. -/
@[expose] noncomputable def gameB {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) : E :=
  gameS hne hcomp hconv F cfg n +
    cfg.β n • (gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n)

/-- Definitional unfolding of `gameB`. -/
lemma gameB_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameB hne hcomp hconv F cfg = fun n ↦ gameS hne hcomp hconv F cfg n +
      cfg.β n • (gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n) := rfl

/-- Pointwise formula for `gameB`. -/
@[simp] lemma gameB_apply {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameB hne hcomp hconv F cfg n = gameS hne hcomp hconv F cfg n +
      cfg.β n • (gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n) := rfl

/-- Projected forward step `cₙ = P_K(bₙ - λₙ F(bₙ))`. -/
@[expose] noncomputable def gameC {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) : E :=
  GameTheory.hilbertProjection K hne hcomp hconv
    (gameB hne hcomp hconv F cfg n - gameLam hne hcomp hconv F cfg n •
      F (gameB hne hcomp hconv F cfg n))

/-- Definitional unfolding of `gameC`. -/
lemma gameC_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameC hne hcomp hconv F cfg = fun n ↦ GameTheory.hilbertProjection K hne hcomp hconv
      (gameB hne hcomp hconv F cfg n - gameLam hne hcomp hconv F cfg n •
        F (gameB hne hcomp hconv F cfg n)) := rfl

/-- Pointwise formula for `gameC`. -/
@[simp] lemma gameC_apply {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameC hne hcomp hconv F cfg n = GameTheory.hilbertProjection K hne hcomp hconv
      (gameB hne hcomp hconv F cfg n - gameLam hne hcomp hconv F cfg n •
        F (gameB hne hcomp hconv F cfg n)) := rfl

/-- Every projected iterate `cₙ` belongs to `K`. -/
lemma gameC_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameC hne hcomp hconv F cfg n ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv _

/-- Extragradient corrector `eₙ = cₙ - λₙ (F(cₙ) - F(bₙ))`. -/
@[expose] noncomputable def gameE {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) : E :=
  gameC hne hcomp hconv F cfg n - gameLam hne hcomp hconv F cfg n •
    (F (gameC hne hcomp hconv F cfg n) - F (gameB hne hcomp hconv F cfg n))

/-- Definitional unfolding of `gameE`. -/
lemma gameE_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) :
    gameE hne hcomp hconv F cfg = fun n ↦ gameC hne hcomp hconv F cfg n -
      gameLam hne hcomp hconv F cfg n •
        (F (gameC hne hcomp hconv F cfg n) - F (gameB hne hcomp hconv F cfg n)) := rfl

/-- Pointwise formula for `gameE`. -/
@[simp] lemma gameE_apply {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameE hne hcomp hconv F cfg n = gameC hne hcomp hconv F cfg n -
      gameLam hne hcomp hconv F cfg n •
        (F (gameC hne hcomp hconv F cfg n) - F (gameB hne hcomp hconv F cfg n)) := rfl

/-- Recurrence step `sₙ₊₁ = (1 - ρ) aₙ + ρ eₙ` for `gameS`. -/
@[simp] lemma gameS_succ {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameS hne hcomp hconv F cfg (n + 1) =
      (1 - cfg.ρ) • gameA hne hcomp hconv F cfg n + cfg.ρ • gameE hne hcomp hconv F cfg n := rfl

/-- Recurrence step for the adaptive step size `gameLam`. -/
@[simp] lemma gameLam_succ {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameLam hne hcomp hconv F cfg (n + 1) = by
      classical
      exact if F (gameB hne hcomp hconv F cfg n) ≠ F (gameC hne hcomp hconv F cfg n) then
        min (cfg.μ * ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ /
              ‖F (gameB hne hcomp hconv F cfg n) - F (gameC hne hcomp hconv F cfg n)‖)
          (gameLam hne hcomp hconv F cfg n + cfg.ζ n)
      else gameLam hne hcomp hconv F cfg n + cfg.ζ n := rfl

end AlgorithmDef

/-! ### Stopping Criterion, Step-Size Convergence, and Specializations (Lemmas 3.1–3.2) -/

section StepSizeAndSpecializations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3.1 (positive step-size form)**: if `0 < λₙ` and `cₙ = bₙ`, then `bₙ ∈ VI(K, F)`. -/
theorem viSol_of_gameC_eq_gameB_of_lam_pos {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {cfg : GameInput E} {n : ℕ}
    (hlam : 0 < gameLam hne hcomp hconv F cfg n)
    (hcb : gameC hne hcomp hconv F cfg n = gameB hne hcomp hconv F cfg n) :
    GameTheory.IsVariationalInequalitySol K F (gameB hne hcomp hconv F cfg n) :=
  (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hlam).mpr hcb

/-- **Repaired Lemma 3.2 (uniform positive lower bound)**: `min λ₀ (μ / L) ≤ λₙ`. -/
theorem min_le_gameLam {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hμ : 0 < cfg.μ) (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (n : ℕ) :
    min cfg.lam₀ (cfg.μ / L) ≤ gameLam hne hcomp hconv F cfg n := by
  induction n with
  | zero => rw [gameLam_zero]; exact min_le_left _ _
  | succ k ih =>
    rw [gameLam_succ]
    have hadd : min cfg.lam₀ (cfg.μ / L) ≤ gameLam hne hcomp hconv F cfg k + cfg.ζ k :=
      le_add_of_le_of_nonneg ih (hζ_nn k)
    split_ifs with hneF
    · refine le_min ?_ hadd
      have hF_pos := norm_sub_pos_iff.mpr hneF
      have hratio : cfg.μ / L ≤
          cfg.μ * ‖gameB hne hcomp hconv F cfg k - gameC hne hcomp hconv F cfg k‖ /
            ‖F (gameB hne hcomp hconv F cfg k) - F (gameC hne hcomp hconv F cfg k)‖ := by
        rw [div_le_div_iff₀ hL hF_pos]
        have hlip_k := hlip (gameB hne hcomp hconv F cfg k) (gameC hne hcomp hconv F cfg k)
        linarith [mul_le_mul_of_nonneg_left hlip_k hμ.le]
      exact (min_le_right _ _).trans hratio
    · exact hadd

/-- Positivity of every adaptive step size `λₙ`. -/
theorem gameLam_pos {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hlam₀ : 0 < cfg.lam₀) (hμ : 0 < cfg.μ) (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (n : ℕ) :
    0 < gameLam hne hcomp hconv F cfg n :=
  lt_of_lt_of_le (lt_min hlam₀ (div_pos hμ hL))
    (min_le_gameLam hne hcomp hconv hL hlip hμ hζ_nn n)

/-- **Lemma 3.1**: if `cₙ = bₙ` for some `n ≥ 0`, then `bₙ` solves `VI(K, F)`. -/
theorem viSol_of_gameC_eq_gameB {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hlam₀ : 0 < cfg.lam₀) (hμ : 0 < cfg.μ) (hζ_nn : ∀ k : ℕ, 0 ≤ cfg.ζ k) {n : ℕ}
    (hcb : gameC hne hcomp hconv F cfg n = gameB hne hcomp hconv F cfg n) :
    GameTheory.IsVariationalInequalitySol K F (gameB hne hcomp hconv F cfg n) :=
  viSol_of_gameC_eq_gameB_of_lam_pos hne hcomp hconv
    (gameLam_pos hne hcomp hconv hL hlip hlam₀ hμ hζ_nn n) hcb

private lemma gameLam_step_le_add_ζ {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameLam hne hcomp hconv F cfg (n + 1) ≤ gameLam hne hcomp hconv F cfg n + cfg.ζ n := by
  rw [gameLam_succ]
  split_ifs <;> [exact min_le_right _ _; exact le_rfl]

private lemma gameLam_le_add_sum_range {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (n : ℕ) :
    gameLam hne hcomp hconv F cfg n ≤ cfg.lam₀ + ∑ k ∈ Finset.range n, cfg.ζ k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [gameLam_step_le_add_ζ hne hcomp hconv F cfg m]

/-- **Repaired Lemma 3.2 (summable upper bound)**: when `0 ≤ ζₙ` and `Summable cfg.ζ`,
`λₙ ≤ λ₀ + ∑' k, ζₖ`. -/
theorem gameLam_le_add_tsum {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E}
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ) (n : ℕ) :
    gameLam hne hcomp hconv F cfg n ≤ cfg.lam₀ + ∑' k, cfg.ζ k := by
  have hsum_le := hζ_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hζ_nn k
  linarith [gameLam_le_add_sum_range hne hcomp hconv F cfg n]

/-- **Repaired Lemma 3.2 (convergence of step sizes)**: `{λₙ}` converges to a positive limit
`λ ∈ [min {λ₀, μ / L}, λ₀ + ∑' k, ζₖ]`. -/
theorem exists_tendsto_gameLam {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hμ : 0 < cfg.μ) (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n)
    (hζ_sum : Summable cfg.ζ) :
    ∃ lam ∈ Set.Icc (min cfg.lam₀ (cfg.μ / L)) (cfg.lam₀ + ∑' k, cfg.ζ k),
      Filter.Tendsto (gameLam hne hcomp hconv F cfg) Filter.atTop (𝓝 lam) := by
  let v : ℕ → ℝ := fun n ↦ gameLam hne hcomp hconv F cfg n - ∑ k ∈ Finset.range n, cfg.ζ k
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [v]
    rw [Finset.sum_range_succ]
    linarith [gameLam_step_le_add_ζ hne hcomp hconv F cfg n]
  have hv_bdd : BddBelow (Set.range v) := by
    refine ⟨min cfg.lam₀ (cfg.μ / L) - ∑' k, cfg.ζ k, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only [v]
    have hlow := min_le_gameLam hne hcomp hconv hL hlip hμ hζ_nn n
    have hsum_le := hζ_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hζ_nn k
    linarith
  set lam : ℝ := (⨅ n, v n) + ∑' k, cfg.ζ k
  have hlam_lim : Filter.Tendsto (gameLam hne hcomp hconv F cfg) Filter.atTop (𝓝 lam) := by
    simpa [v, lam] using (tendsto_atTop_ciInf hv_anti hv_bdd).add hζ_sum.hasSum.tendsto_sum_nat
  exact ⟨lam, ⟨ge_of_tendsto' hlam_lim (min_le_gameLam hne hcomp hconv hL hlip hμ hζ_nn),
    le_of_tendsto' hlam_lim (gameLam_le_add_tsum hne hcomp hconv F hζ_nn hζ_sum)⟩, hlam_lim⟩

/-- **Remark 3.1 (DIEM specialization)**: when `ρ = 1`, `sₙ₊₁ = eₙ`. -/
theorem gameS_succ_eq_gameE_of_rho_eq_one {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E} (hρ : cfg.ρ = 1) (n : ℕ) :
    gameS hne hcomp hconv F cfg (n + 1) = gameE hne hcomp hconv F cfg n := by simp [hρ]

/-- **Remark 3.1 (IREM specialization)**: when `αₙ = 0`, `aₙ = sₙ`. -/
theorem gameA_eq_gameS_of_alpha_eq_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E} {n : ℕ} (hα : cfg.α n = 0) :
    gameA hne hcomp hconv F cfg n = gameS hne hcomp hconv F cfg n := by simp [hα]

/-- **Remark 3.1 (REM specialization)**: when `βₙ = 0`, `bₙ = sₙ`. -/
theorem gameB_eq_gameS_of_beta_eq_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E} {n : ℕ} (hβ : cfg.β n = 0) :
    gameB hne hcomp hconv F cfg n = gameS hne hcomp hconv F cfg n := by simp [hβ]

/-- Compatibility between `GameTheory.hilbertProjection` and `Metric.nearestPointProj`. -/
theorem hilbertProjection_eq_nearestPointProj [CompleteSpace E] {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (z : E) :
    GameTheory.hilbertProjection K hne hclosed.isComplete hconv z =
      Metric.nearestPointProj K z := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv]
  exact VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne hclosed hconv z

/-- **Remark 3.1 (EM / Tseng specialization)**: when `ρ = 1`, `αₙ = 0`, `βₙ = 0`, and `λₙ = lam`,
both inertial extrapolations equal `sₙ` and `sₙ₊₁ = MonotoneOperator.tsengStep K F lam (sₙ)`. -/
theorem gameS_succ_eq_tsengStep [CompleteSpace E] {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E}
    (hρ : cfg.ρ = 1) {n : ℕ} (hα : cfg.α n = 0) (hβ : cfg.β n = 0) {lam : ℝ}
    (hlam : gameLam hne hclosed.isComplete hconv F cfg n = lam) :
    gameA hne hclosed.isComplete hconv F cfg n = gameS hne hclosed.isComplete hconv F cfg n ∧
      gameB hne hclosed.isComplete hconv F cfg n = gameS hne hclosed.isComplete hconv F cfg n ∧
      gameS hne hclosed.isComplete hconv F cfg (n + 1) =
        MonotoneOperator.tsengStep K F lam (gameS hne hclosed.isComplete hconv F cfg n) := by
  refine ⟨gameA_eq_gameS_of_alpha_eq_zero hne hclosed.isComplete hconv F hα,
    gameB_eq_gameS_of_beta_eq_zero hne hclosed.isComplete hconv F hβ, ?_⟩
  rw [gameS_succ_eq_gameE_of_rho_eq_one hne hclosed.isComplete hconv F hρ, gameE_apply,
    gameC_apply, gameB_eq_gameS_of_beta_eq_zero hne hclosed.isComplete hconv F hβ, hlam,
    hilbertProjection_eq_nearestPointProj hne hclosed hconv, MonotoneOperator.tsengStep_apply,
    MonotoneOperator.tsengTildeStep_apply]

end StepSizeAndSpecializations

/-! ### Extragradient Contraction and Lyapunov Descent (Lemmas 3.3 and 3.4) -/

section ExtragradientAndLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3.3 (pre-monotonicity identity)**: for any `sStar ∈ K`,
`‖eₙ - sStar‖² ≤ ‖bₙ - sStar‖² - (1 - μ² λₙ² / λₙ₊₁²) ‖bₙ - cₙ‖² - 2 λₙ ⟪F(cₙ), cₙ - sStar⟫`. -/
theorem norm_gameE_sub_sq_le_sub_two_inner {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hlam₀ : 0 < cfg.lam₀) (hμ : 0 < cfg.μ) (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n)
    {sStar : E} (hsStar : sStar ∈ K) (n : ℕ) :
    ‖gameE hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 -
        (1 - cfg.μ ^ 2 * gameLam hne hcomp hconv F cfg n ^ 2 /
          gameLam hne hcomp hconv F cfg (n + 1) ^ 2) *
          ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 -
        2 * gameLam hne hcomp hconv F cfg n *
          inner ℝ (F (gameC hne hcomp hconv F cfg n))
            (gameC hne hcomp hconv F cfg n - sStar) := by
  classical
  set b := gameB hne hcomp hconv F cfg n
  set c := gameC hne hcomp hconv F cfg n
  set e := gameE hne hcomp hconv F cfg n
  set lam := gameLam hne hcomp hconv F cfg n
  set lam' := gameLam hne hcomp hconv F cfg (n + 1)
  have hlam : 0 < lam := gameLam_pos hne hcomp hconv hL hlip hlam₀ hμ hζ_nn n
  have hlam' : 0 < lam' := gameLam_pos hne hcomp hconv hL hlip hlam₀ hμ hζ_nn (n + 1)
  have he_sq : ‖e - sStar‖ ^ 2 = ‖c - sStar‖ ^ 2 -
      2 * lam * inner ℝ (F c - F b) (c - sStar) + lam ^ 2 * ‖F c - F b‖ ^ 2 := by
    rw [show e - sStar = (c - sStar) - lam • (F c - F b) by
          simp only [e, gameE_apply, c, b, lam]; abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (c - sStar),
      norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]; ring
  have hc_sq : ‖c - sStar‖ ^ 2 =
      ‖b - sStar‖ ^ 2 - ‖b - c‖ ^ 2 + 2 * inner ℝ (c - b) (c - sStar) := by
    have h1 : ‖b - sStar‖ ^ 2 =
        ‖b - c‖ ^ 2 + 2 * inner ℝ (b - c) (c - sStar) + ‖c - sStar‖ ^ 2 := by
      rw [show b - sStar = (b - c) + (c - sStar) by abel, norm_add_sq_real]
    rw [show b - c = -(c - b) by abel, inner_neg_left,
      show ‖-(c - b)‖ = ‖b - c‖ by rw [norm_neg, norm_sub_rev]] at h1
    linarith
  have hproj_le : inner ℝ (b - lam • F b - c) (sStar - c) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (b - lam • F b) hsStar
  have hproj_ge : 0 ≤ inner ℝ (b - lam • F b - c) (c - sStar) := by
    rw [show sStar - c = -(c - sStar) by abel, inner_neg_right] at hproj_le; linarith
  have hinner_split :
      inner ℝ (c - b) (c - sStar) - lam * inner ℝ (F c - F b) (c - sStar) =
        -(inner ℝ (b - lam • F b - c) (c - sStar) + lam * inner ℝ (F c) (c - sStar)) := by
    rw [show c - b = -(b - lam • F b - c) - lam • F b by abel, inner_sub_left, inner_neg_left,
      inner_sub_left (F c) (F b), inner_sub_left, real_inner_smul_left]; ring
  have hF_bound : lam ^ 2 * ‖F c - F b‖ ^ 2 ≤
      (cfg.μ ^ 2 * lam ^ 2 / lam' ^ 2) * ‖b - c‖ ^ 2 := by
    by_cases hneF : F b ≠ F c
    · have hlam'_le : lam' ≤ cfg.μ * ‖b - c‖ / ‖F b - F c‖ := by
        dsimp only [lam']; rw [gameLam_succ, ite_eq_left_iff.mpr fun h ↦ absurd hneF h]
        exact min_le_left _ _
      have hmul : lam' * ‖F c - F b‖ ≤ cfg.μ * ‖b - c‖ := by
        rw [norm_sub_rev]; exact (le_div_iff₀ (norm_sub_pos_iff.mpr hneF)).mp hlam'_le
      have hsq : lam' ^ 2 * ‖F c - F b‖ ^ 2 ≤ cfg.μ ^ 2 * ‖b - c‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (mul_nonneg hlam'.le (norm_nonneg _)) hmul 2
        linarith [show (lam' * ‖F c - F b‖) ^ 2 = lam' ^ 2 * ‖F c - F b‖ ^ 2 by ring,
          show (cfg.μ * ‖b - c‖) ^ 2 = cfg.μ ^ 2 * ‖b - c‖ ^ 2 by ring]
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlam')]
      have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
      linarith [show lam ^ 2 * (lam' ^ 2 * ‖F c - F b‖ ^ 2) =
          lam ^ 2 * ‖F c - F b‖ ^ 2 * lam' ^ 2 by ring,
        show lam ^ 2 * (cfg.μ ^ 2 * ‖b - c‖ ^ 2) = cfg.μ ^ 2 * lam ^ 2 * ‖b - c‖ ^ 2 by ring]
    · push Not at hneF
      rw [hneF, sub_self, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  linarith

/-- **Lemma 3.3 (`\label{lem2}`)**: if `F` is globally monotone and `L`-Lipschitz (`0 < L`) and
`sStar ∈ VI(K, F)`, then `‖eₙ - sStar‖² ≤ ‖bₙ - sStar‖² - (1 - μ² λₙ² / λₙ₊₁²) ‖bₙ - cₙ‖²`. -/
theorem norm_gameE_sub_sq_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) (hL : 0 < L) {cfg : GameInput E}
    (hμ : 0 < cfg.μ) (hlam₀ : 0 < cfg.lam₀) (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n)
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) (n : ℕ) :
    ‖gameE hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 -
        (1 - cfg.μ ^ 2 * gameLam hne hcomp hconv F cfg n ^ 2 /
          gameLam hne hcomp hconv F cfg (n + 1) ^ 2) *
          ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 := by
  have hbase := norm_gameE_sub_sq_le_sub_two_inner hne hcomp hconv hL hlip hlam₀ hμ hζ_nn hsol.mem n
  have hlam := gameLam_pos hne hcomp hconv hL hlip hlam₀ hμ hζ_nn n
  have hm := hmono (gameC hne hcomp hconv F cfg n) trivial sStar trivial
  rw [inner_sub_left] at hm
  have hvi := hsol.inner_nonneg (gameC_mem hne hcomp hconv F cfg n)
  have hprod : 0 ≤ 2 * gameLam hne hcomp hconv F cfg n *
      inner ℝ (F (gameC hne hcomp hconv F cfg n)) (gameC hne hcomp hconv F cfg n - sStar) := by
    have hFc : 0 ≤ inner ℝ (F (gameC hne hcomp hconv F cfg n))
        (gameC hne hcomp hconv F cfg n - sStar) := by linarith
    positivity
  linarith

/-- Squared-norm expansion of `‖aₙ - sStar‖²` (Eq. (383)). -/
theorem norm_gameA_sub_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (sStar : E) (n : ℕ) :
    ‖gameA hne hcomp hconv F cfg n - sStar‖ ^ 2 =
      (1 + cfg.α n) * ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 -
        cfg.α n * ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2 +
        cfg.α n * (1 + cfg.α n) *
          ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2 := by
  have hcomb : gameA hne hcomp hconv F cfg n - sStar =
      (1 + cfg.α n) • (gameS hne hcomp hconv F cfg n - sStar) +
        (1 - (1 + cfg.α n)) • (gameSPrev hne hcomp hconv F cfg n - sStar) := by
    rw [gameA_apply]; module
  rw [hcomb, norm_affine_comb_sq, show (gameS hne hcomp hconv F cfg n - sStar) -
      (gameSPrev hne hcomp hconv F cfg n - sStar) =
      gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n by abel]
  ring

/-- Squared-norm expansion of `‖bₙ - sStar‖²` (Eq. (387)). -/
theorem norm_gameB_sub_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (sStar : E) (n : ℕ) :
    ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 =
      (1 + cfg.β n) * ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 -
        cfg.β n * ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2 +
        cfg.β n * (1 + cfg.β n) *
          ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2 := by
  have hcomb : gameB hne hcomp hconv F cfg n - sStar =
      (1 + cfg.β n) • (gameS hne hcomp hconv F cfg n - sStar) +
        (1 - (1 + cfg.β n)) • (gameSPrev hne hcomp hconv F cfg n - sStar) := by
    rw [gameB_apply]; module
  rw [hcomb, norm_affine_comb_sq, show (gameS hne hcomp hconv F cfg n - sStar) -
      (gameSPrev hne hcomp hconv F cfg n - sStar) =
      gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n by abel]
  ring

/-- Lower bound on `‖sₙ₊₁ - aₙ‖²` when `0 ≤ αₙ` (Eq. (393)). -/
theorem norm_gameS_succ_sub_gameA_sq_ge {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E} {n : ℕ} (hα : 0 ≤ cfg.α n) :
    (1 - cfg.α n) * ‖gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n‖ ^ 2 +
        (cfg.α n ^ 2 - cfg.α n) *
          ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2 ≤
      ‖gameS hne hcomp hconv F cfg (n + 1) - gameA hne hcomp hconv F cfg n‖ ^ 2 := by
  set u := gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n
  set v := gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n
  have hsub : gameS hne hcomp hconv F cfg (n + 1) - gameA hne hcomp hconv F cfg n =
      u - cfg.α n • v := by simp only [u, v, gameA_apply]; abel
  have hexp : ‖u - cfg.α n • v‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * cfg.α n * inner ℝ u v + cfg.α n ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow]; ring
  have hcs : 2 * inner ℝ u v ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h1 := real_inner_le_norm u v; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hmul := mul_le_mul_of_nonneg_left hcs hα
  rw [hsub, hexp]; linarith

/-- Affine-combination identity for `‖sₙ₊₁ - sStar‖²` when `0 < ρ` (Eq. (377)). -/
theorem norm_gameS_succ_sub_sq_eq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E} (hρ : 0 < cfg.ρ) (sStar : E) (n : ℕ) :
    ‖gameS hne hcomp hconv F cfg (n + 1) - sStar‖ ^ 2 =
      (1 - cfg.ρ) * ‖gameA hne hcomp hconv F cfg n - sStar‖ ^ 2 +
        cfg.ρ * ‖gameE hne hcomp hconv F cfg n - sStar‖ ^ 2 -
        ((1 - cfg.ρ) / cfg.ρ) *
          ‖gameS hne hcomp hconv F cfg (n + 1) - gameA hne hcomp hconv F cfg n‖ ^ 2 := by
  have hcomb : gameS hne hcomp hconv F cfg (n + 1) - sStar =
      (1 - cfg.ρ) • (gameA hne hcomp hconv F cfg n - sStar) +
        (1 - (1 - cfg.ρ)) • (gameE hne hcomp hconv F cfg n - sStar) := by
    rw [gameS_succ]; module
  have hstep_diff : gameS hne hcomp hconv F cfg (n + 1) - gameA hne hcomp hconv F cfg n =
      -(cfg.ρ • (gameA hne hcomp hconv F cfg n - gameE hne hcomp hconv F cfg n)) := by
    rw [gameS_succ]; module
  have hnorm_step :
      ‖gameS hne hcomp hconv F cfg (n + 1) - gameA hne hcomp hconv F cfg n‖ ^ 2 =
        cfg.ρ ^ 2 * ‖gameA hne hcomp hconv F cfg n - gameE hne hcomp hconv F cfg n‖ ^ 2 := by
    rw [hstep_diff, norm_neg, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
  rw [hcomb, norm_affine_comb_sq, show (gameA hne hcomp hconv F cfg n - sStar) -
      (gameE hne hcomp hconv F cfg n - sStar) =
      gameA hne hcomp hconv F cfg n - gameE hne hcomp hconv F cfg n by abel,
    sub_sub_cancel, hnorm_step]
  have hρ_ne : cfg.ρ ≠ 0 := hρ.ne'
  field_simp [hρ_ne]

/-- Discrete Lyapunov functional `Hₙ` (Eq. (351)). -/
@[expose] noncomputable def lyapunovH {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (sStar : E) (n : ℕ) : ℝ :=
  ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 -
    ((1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n) *
      ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2 +
    ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) *
      ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2

/-- Definitional unfolding of `lyapunovH`. -/
lemma lyapunovH_def {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (sStar : E) :
    lyapunovH hne hcomp hconv F cfg sStar = fun n ↦
      ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 -
        ((1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n) *
          ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2 +
        ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) *
          ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `lyapunovH`. -/
@[simp] lemma lyapunovH_apply {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) (cfg : GameInput E) (sStar : E) (n : ℕ) :
    lyapunovH hne hcomp hconv F cfg sStar n =
      ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 -
        ((1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n) *
          ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2 +
        ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) *
          ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2 := rfl

/-- One-step inequality for `lyapunovH` when `0 < ρ < 1`, `0 ≤ αₙ`, `Monotone α`, and `Monotone β`
(repaired Eqs. (408)–(411)). -/
theorem lyapunovH_step_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ : 0 < cfg.μ) (hlam₀ : 0 < cfg.lam₀) (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n)
    (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1) (hα_nn : ∀ n : ℕ, 0 ≤ cfg.α n)
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) (n : ℕ) :
    lyapunovH hne hcomp hconv F cfg sStar (n + 1) -
        lyapunovH hne hcomp hconv F cfg sStar n ≤
      -(((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) ^ 2 -
          (1 - cfg.ρ) * cfg.α n * (1 + cfg.α n) - cfg.ρ * cfg.β n * (1 + cfg.β n)) *
        ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2 -
      cfg.ρ * (1 - cfg.μ ^ 2 * gameLam hne hcomp hconv F cfg n ^ 2 /
        gameLam hne hcomp hconv F cfg (n + 1) ^ 2) *
        ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 := by
  have h1ρ_nn : 0 ≤ 1 - cfg.ρ := sub_nonneg.mpr hρ_lt.le
  have hratio_pos : 0 < (1 - cfg.ρ) / cfg.ρ := div_pos (sub_pos.mpr hρ_lt) hρ_pos
  set D0 := ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2
  set Dm := ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2
  set d0 := ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2
  set d1 := ‖gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n‖ ^ 2
  set bc := ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2
  set cbc := 1 - cfg.μ ^ 2 * gameLam hne hcomp hconv F cfg n ^ 2 /
      gameLam hne hcomp hconv F cfg (n + 1) ^ 2
  have hs_eq := norm_gameS_succ_sub_sq_eq hne hcomp hconv F hρ_pos sStar n
  have he_le := norm_gameE_sub_sq_le hne hcomp hconv hF.isMonotoneOperatorOn
    hF.norm_sub_le hF.pos hμ hlam₀ hζ_nn hsol n
  have ha_eq := norm_gameA_sub_sq hne hcomp hconv F cfg sStar n
  have hb_eq := norm_gameB_sub_sq hne hcomp hconv F cfg sStar n
  have hstep_ge := norm_gameS_succ_sub_gameA_sq_ge hne hcomp hconv F (hα_nn n)
  have hγ_mono : (1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n ≤
      (1 - cfg.ρ) * cfg.α (n + 1) + cfg.ρ * cfg.β (n + 1) :=
    add_le_add (mul_le_mul_of_nonneg_left (hα_mono (Nat.le_succ n)) h1ρ_nn)
      (mul_le_mul_of_nonneg_left (hβ_mono (Nat.le_succ n)) hρ_pos.le)
  have h1α_anti : 1 - cfg.α (n + 1) ≤ 1 - cfg.α n := sub_le_sub_left (hα_mono (Nat.le_succ n)) 1
  have hH_succ_le :
      lyapunovH hne hcomp hconv F cfg sStar (n + 1) ≤
        ‖gameS hne hcomp hconv F cfg (n + 1) - sStar‖ ^ 2 -
          ((1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n) * D0 +
          ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) * d1 := by
    rw [lyapunovH_apply, gameSPrev_succ]
    have h1 := mul_le_mul_of_nonneg_right hγ_mono (show 0 ≤ D0 by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1α_anti hratio_pos.le) (show 0 ≤ d1 by positivity)
    linarith
  have he_mul := mul_le_mul_of_nonneg_left he_le hρ_pos.le
  have hstep_mul := mul_le_mul_of_nonneg_left hstep_ge hratio_pos.le
  have hHn_eq := lyapunovH_apply hne hcomp hconv F cfg sStar n
  have hid :
      (1 - cfg.ρ) * ((1 + cfg.α n) * D0 - cfg.α n * Dm + cfg.α n * (1 + cfg.α n) * d0) +
          cfg.ρ * ((1 + cfg.β n) * D0 - cfg.β n * Dm + cfg.β n * (1 + cfg.β n) * d0 - cbc * bc) -
          ((1 - cfg.ρ) / cfg.ρ) * ((1 - cfg.α n) * d1 + (cfg.α n ^ 2 - cfg.α n) * d0) -
          ((1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n) * D0 +
          ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) * d1 -
          (D0 - ((1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n) * Dm +
            ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) * d0) =
        -(((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) ^ 2 -
            (1 - cfg.ρ) * cfg.α n * (1 + cfg.α n) - cfg.ρ * cfg.β n * (1 + cfg.β n)) * d0 -
          cfg.ρ * cbc * bc := by ring
  dsimp only [D0, Dm, d0, d1, bc, cbc] at *
  rw [ha_eq] at hs_eq
  rw [hb_eq] at he_mul
  linarith

private lemma param_bounds_of_delta {δ ρ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1 / (1 + δ)) (hαBar : αBar < 1 - Real.sqrt (2 / δ)) :
    ρ < 1 ∧ δ < (1 - ρ) / ρ ∧ αBar < 1 ∧ 2 < δ * (1 - αBar) ^ 2 := by
  have hδ_pos : 0 < δ := by linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hρ_lt_one : ρ < 1 := lt_of_lt_of_le hρ_lt ((div_le_one h1δ_pos).mpr (by linarith))
  have hratio_gt : δ < (1 - ρ) / ρ := by
    rw [lt_div_iff₀ hρ_pos]; have hmul := (lt_div_iff₀ h1δ_pos).mp hρ_lt; linarith
  have hαBar_lt_one : αBar < 1 := by linarith [Real.sqrt_nonneg (2 / δ)]
  have h2δ_lt : 2 / δ < (1 - αBar) ^ 2 := by
    have hsq := pow_lt_pow_left₀ (by linarith : Real.sqrt (2 / δ) < 1 - αBar)
      (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (div_nonneg zero_le_two hδ_pos.le)] at hsq
  have hprod_gt : 2 < δ * (1 - αBar) ^ 2 := by
    have hmul := (div_lt_iff₀ hδ_pos).mp h2δ_lt; linarith
  exact ⟨hρ_lt_one, hratio_gt, hαBar_lt_one, hprod_gt⟩

private lemma theta_ge_of_bounds {δ ρ αBar a b : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < 1 / (1 + δ)) (hb_nn : 0 ≤ b) (hba : b ≤ a) (ha_le : a ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ)) :
    δ * (1 - αBar) ^ 2 - 2 ≤
      ((1 - ρ) / ρ) * (1 - a) ^ 2 - (1 - ρ) * a * (1 + a) - ρ * b * (1 + b) := by
  obtain ⟨hρ_lt_one, hratio_gt, hαBar_lt_one, _⟩ := param_bounds_of_delta hδ hρ_pos hρ_lt hαBar
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_lt_one.le
  have ha_nn : 0 ≤ a := le_trans hb_nn hba
  have ha_lt_one : a < 1 := lt_of_le_of_lt ha_le hαBar_lt_one
  have hquad_bound : (1 - ρ) * a * (1 + a) + ρ * b * (1 + b) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by nlinarith : b * (1 + b) ≤ a * (1 + a)) hρ_pos.le
    nlinarith
  have h1a_sq : (1 - αBar) ^ 2 ≤ (1 - a) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hαBar_lt_one.le) (sub_le_sub_left ha_le 1) 2
  have hpos_term : δ * (1 - αBar) ^ 2 ≤ ((1 - ρ) / ρ) * (1 - a) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h1a_sq (by linarith : 0 ≤ δ)
    have h2 := mul_le_mul_of_nonneg_right hratio_gt.le (sq_nonneg (1 - a))
    linarith
  linarith

/-- Coercive lower bound `((1 - αBar) / 2) * ‖sₙ - sStar‖² ≤ Hₙ` for all `n : ℕ`. -/
theorem half_one_sub_mul_norm_sq_le_lyapunovH {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E}
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ)) (sStar : E) (n : ℕ) :
    ((1 - αBar) / 2) * ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      lyapunovH hne hcomp hconv F cfg sStar n := by
  obtain ⟨hb_nn, hba, ha_le⟩ := hαβ n
  have ha_nn : 0 ≤ cfg.α n := le_trans hb_nn hba
  have hαBar_nn : 0 ≤ αBar := le_trans ha_nn ha_le
  obtain ⟨hρ_lt_one, hratio_gt, hαBar_lt_one, hprod_gt⟩ :=
    param_bounds_of_delta hδ hρ_pos hρ_lt hαBar
  have h1ρ_nn : 0 ≤ 1 - cfg.ρ := sub_nonneg.mpr hρ_lt_one.le
  have h1αBar_pos : 0 < 1 - αBar := sub_pos.mpr hαBar_lt_one
  set γ := (1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n
  have hγ_nn : 0 ≤ γ := add_nonneg (mul_nonneg h1ρ_nn ha_nn) (mul_nonneg hρ_pos.le hb_nn)
  have hγ_le : γ ≤ αBar := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hba ha_le) hρ_pos.le
    have h2 := mul_le_mul_of_nonneg_left ha_le h1ρ_nn
    dsimp only [γ]; linarith
  rw [lyapunovH_apply]
  set u := ‖gameS hne hcomp hconv F cfg n - sStar‖
  set v := ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖
  rcases eq_or_lt_of_le hαBar_nn with rfl | hαBar_pos
  · have hγ0 : γ = 0 := le_antisymm hγ_le hγ_nn
    dsimp only [γ] at hγ0; rw [hγ0]
    have hratio_nn : 0 ≤ (1 - cfg.ρ) / cfg.ρ := div_nonneg h1ρ_nn hρ_pos.le
    have h1a_nn : 0 ≤ 1 - cfg.α n := by linarith
    have hterm : 0 ≤ ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) * v ^ 2 := by positivity
    linarith [sq_nonneg u]
  · have htri : ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ≤ u + v := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub
        sStar (gameS hne hcomp hconv F cfg n) (gameSPrev hne hcomp hconv F cfg n)
      rw [norm_sub_rev sStar, norm_sub_rev sStar] at h1
      dsimp only [u, v] at h1 ⊢; linarith
    have hsq_prev : ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤ (u + v) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    set p := (1 - αBar) / (2 * αBar)
    have hp_pos : 0 < p := div_pos h1αBar_pos (by positivity)
    have hyoung : 2 * u * v ≤ p * u ^ 2 + (1 / p) * v ^ 2 := by
      have h1 : 2 * p * u * v ≤ p ^ 2 * u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (p * u - v)]
      have h2 : p * (2 * u * v) ≤ p * (p * u ^ 2 + (1 / p) * v ^ 2) := by
        have hrew : p * (p * u ^ 2 + (1 / p) * v ^ 2) = p ^ 2 * u ^ 2 + v ^ 2 := by
          field_simp [hp_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h2 hp_pos
    have hprev_bound : ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
        (1 + p) * u ^ 2 + (1 + 1 / p) * v ^ 2 := by linarith
    have h1p : γ * (1 + p) ≤ (1 + αBar) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hγ_le (by positivity : 0 ≤ 1 + p)
      have h2 : αBar * (1 + p) = (1 + αBar) / 2 := by
        dsimp only [p]; field_simp [hαBar_pos.ne']; ring
      linarith
    have h1ip : γ * (1 + 1 / p) ≤ 2 / (1 - αBar) := by
      have h1 := mul_le_mul_of_nonneg_right hγ_le (by positivity : 0 ≤ 1 + 1 / p)
      have h2 : αBar * (1 + 1 / p) = αBar * (1 + αBar) / (1 - αBar) := by
        dsimp only [p]; field_simp [hαBar_pos.ne', h1αBar_pos.ne']; ring
      have h3 : αBar * (1 + αBar) / (1 - αBar) ≤ 2 / (1 - αBar) :=
        div_le_div_of_nonneg_right (by nlinarith) h1αBar_pos.le
      linarith
    have hcoef_v : 2 / (1 - αBar) ≤ ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) := by
      have h2δ : 2 / (1 - αBar) ≤ δ * (1 - αBar) := by
        rw [div_le_iff₀ h1αBar_pos]
        linarith [show δ * (1 - αBar) * (1 - αBar) = δ * (1 - αBar) ^ 2 by ring]
      have hδ_term : δ * (1 - αBar) ≤ ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) := by
        have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left ha_le 1) (by linarith : 0 ≤ δ)
        have h2 := mul_le_mul_of_nonneg_right hratio_gt.le (by linarith : 0 ≤ 1 - cfg.α n)
        linarith
      linarith
    have hγ_prev := mul_le_mul_of_nonneg_left hprev_bound hγ_nn
    have h_u : ((1 - αBar) / 2) * u ^ 2 ≤ (1 - γ * (1 + p)) * u ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
    have h_v : 0 ≤ (((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) - γ * (1 + 1 / p)) * v ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg v)
    dsimp only [γ] at hγ_prev h_u h_v; linarith

/-- Nonnegativity of `lyapunovH` for all `n : ℕ`. -/
theorem lyapunovH_nonneg {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E}
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ)) (sStar : E) (n : ℕ) :
    0 ≤ lyapunovH hne hcomp hconv F cfg sStar n := by
  obtain ⟨_, _, hαBar_lt_one, _⟩ := param_bounds_of_delta hδ hρ_pos hρ_lt hαBar
  have hlow := half_one_sub_mul_norm_sq_le_lyapunovH hne hcomp hconv F hδ hρ_pos hρ_lt hαβ
    hαBar sStar n
  have h1 : 0 < (1 - αBar) / 2 := half_pos (sub_pos.mpr hαBar_lt_one)
  have hnn : 0 ≤ ((1 - αBar) / 2) * ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 := by positivity
  linarith

/-- **Repaired Lemma 3.4(i) (asymptotic strict Lyapunov descent)**: there exist `N₀ : ℕ` and
`θMin > 0` such that for all `n ≥ N₀`,
`Hₙ₊₁ - Hₙ ≤ -θMin ‖sₙ - sₙ₋₁‖² - (1 / 2) (1 - μ²) ρ ‖bₙ - cₙ‖²`. -/
theorem exists_lyapunovH_step_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    ∃ N₀ : ℕ, ∃ θMin > 0, ∀ n ≥ N₀,
      lyapunovH hne hcomp hconv F cfg sStar (n + 1) -
          lyapunovH hne hcomp hconv F cfg sStar n ≤
        -θMin * ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2 -
          ((1 / 2) * (1 - cfg.μ ^ 2) * cfg.ρ) *
            ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 := by
  obtain ⟨hρ_lt_one, _, _, hprod_gt⟩ := param_bounds_of_delta hδ hρ_pos hρ_lt hαBar
  have hα_nn : ∀ n : ℕ, 0 ≤ cfg.α n := fun n ↦ le_trans (hαβ n).1 (hαβ n).2.1
  obtain ⟨lam, hlam_mem, hlam_lim⟩ :=
    exists_tendsto_gameLam hne hcomp hconv hF.pos hF.norm_sub_le hμ_pos hζ_nn hζ_sum
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_min hlam₀ (div_pos hμ_pos hF.pos)) hlam_mem.1
  have hcoef_lim :
      Filter.Tendsto
        (fun n ↦ 1 - cfg.μ ^ 2 * gameLam hne hcomp hconv F cfg n ^ 2 /
          gameLam hne hcomp hconv F cfg (n + 1) ^ 2)
        Filter.atTop (𝓝 (1 - cfg.μ ^ 2)) := by
    have hdiv := (hlam_lim.pow 2).div (((Filter.tendsto_add_atTop_iff_nat 1).mpr hlam_lim).pow 2)
      (pow_ne_zero 2 hlam_pos.ne')
    have hlim_eq : 1 - cfg.μ ^ 2 * (lam ^ 2 / lam ^ 2) = 1 - cfg.μ ^ 2 := by
      have hne2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'; field_simp [hne2]
    simp_rw [mul_div_assoc, ← hlim_eq]
    exact tendsto_const_nhds.sub (hdiv.const_mul _)
  have h1μ_pos : 0 < 1 - cfg.μ ^ 2 := by nlinarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 hcoef_lim).1 ((1 / 2) * (1 - cfg.μ ^ 2)) (by linarith) |>.mono fun _ h ↦ h.le)
  refine ⟨N₀, δ * (1 - αBar) ^ 2 - 2, by linarith, fun n hn ↦ ?_⟩
  have hstep := lyapunovH_step_le hne hcomp hconv hF hμ_pos hlam₀ hζ_nn hρ_pos hρ_lt_one
    hα_nn hα_mono hβ_mono hsol n
  have hθ_ge := theta_ge_of_bounds hδ hρ_pos hρ_lt (hαβ n).1 (hαβ n).2.1 (hαβ n).2.2 hαBar
  have hθ_mul := mul_le_mul_of_nonneg_right hθ_ge
    (sq_nonneg ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖)
  have hbc_mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN₀ n hn) hρ_pos.le)
    (sq_nonneg ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖)
  linarith [show cfg.ρ * ((1 / 2) * (1 - cfg.μ ^ 2)) = (1 / 2) * (1 - cfg.μ ^ 2) * cfg.ρ by ring]

/-- **Repaired Lemma 3.4(i) (convergence of `{Hₙ}`)**: `{Hₙ}` converges to a nonnegative limit. -/
theorem exists_tendsto_lyapunovH {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    ∃ hLim : ℝ, 0 ≤ hLim ∧
      Filter.Tendsto (lyapunovH hne hcomp hconv F cfg sStar) Filter.atTop (𝓝 hLim) := by
  obtain ⟨N₀, θMin, hθ_pos, hstep⟩ := exists_lyapunovH_step_le hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol
  have h1μ_pos : 0 < 1 - cfg.μ ^ 2 := by nlinarith
  let hs : ℕ → ℝ := fun k ↦ lyapunovH hne hcomp hconv F cfg sStar (k + N₀)
  have hs_anti : Antitone hs := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [hs]
    have h1 := hstep (k + N₀) (Nat.le_add_left N₀ k)
    have hnn1 : 0 ≤ θMin *
        ‖gameS hne hcomp hconv F cfg (k + N₀) - gameSPrev hne hcomp hconv F cfg (k + N₀)‖ ^ 2 := by
      positivity
    have hnn2 : 0 ≤ ((1 / 2) * (1 - cfg.μ ^ 2) * cfg.ρ) *
        ‖gameB hne hcomp hconv F cfg (k + N₀) - gameC hne hcomp hconv F cfg (k + N₀)‖ ^ 2 := by
      positivity
    rw [Nat.succ_add]; linarith
  have hs_bdd : BddBelow (Set.range hs) :=
    ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact lyapunovH_nonneg (cfg := cfg) hne hcomp hconv F hδ hρ_pos hρ_lt hαβ
        hαBar sStar (k + N₀)⟩
  have hinf : Filter.Tendsto (fun k ↦ lyapunovH hne hcomp hconv F cfg sStar (k + N₀))
      Filter.atTop (𝓝 (⨅ k, hs k)) := tendsto_atTop_ciInf hs_anti hs_bdd
  have hlim := (Filter.tendsto_add_atTop_iff_nat N₀).mp hinf
  exact ⟨⨅ k, hs k, ge_of_tendsto' hlim
    (lyapunovH_nonneg (cfg := cfg) hne hcomp hconv F hδ hρ_pos hρ_lt hαβ hαBar sStar), hlim⟩

/-- Boundedness of `{‖sₙ - sStar‖²}` under the hypotheses of Lemma 3.4. -/
theorem bddAbove_range_norm_gameS_sub_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    BddAbove (Set.range fun n ↦ ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2) := by
  obtain ⟨_, _, hαBar_lt_one, _⟩ := param_bounds_of_delta hδ hρ_pos hρ_lt hαBar
  have h1αBar_pos : 0 < 1 - αBar := sub_pos.mpr hαBar_lt_one
  obtain ⟨_, _, hlim⟩ := exists_tendsto_lyapunovH hne hcomp hconv hF hμ_pos hμ_lt hlam₀ hζ_nn
    hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol
  obtain ⟨M, hM⟩ := hlim.bddAbove_range
  refine ⟨(2 / (1 - αBar)) * M, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hlow := half_one_sub_mul_norm_sq_le_lyapunovH hne hcomp hconv F hδ hρ_pos hρ_lt hαβ
    hαBar sStar n
  have hbound : ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      (2 / (1 - αBar)) * lyapunovH hne hcomp hconv F cfg sStar n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1αBar_pos]; linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (by positivity))

/-- **Repaired Lemma 3.4(ii) (square-summability of consecutive iterate differences)**:
`∑ₙ ‖sₙ₊₁ - sₙ‖² < ∞`. -/
theorem summable_norm_gameS_succ_sub_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    Summable
      (fun n ↦ ‖gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n‖ ^ 2) := by
  obtain ⟨N₀, θMin, hθ_pos, hstep⟩ := exists_lyapunovH_step_le hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol
  have h1μ_pos : 0 < 1 - cfg.μ ^ 2 := by nlinarith
  let hs : ℕ → ℝ := fun k ↦ lyapunovH hne hcomp hconv F cfg sStar (k + N₀)
  let d : ℕ → ℝ := fun k ↦
    ‖gameS hne hcomp hconv F cfg (k + N₀) - gameSPrev hne hcomp hconv F cfg (k + N₀)‖ ^ 2
  have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M, d k ≤ hs 0 / θMin := by
    intro M
    have hsum : ∑ k ∈ Finset.range M, θMin * d k ≤ hs 0 - hs M := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h1 := hstep (m + N₀) (Nat.le_add_left N₀ m)
        have hnn2 : 0 ≤ ((1 / 2) * (1 - cfg.μ ^ 2) * cfg.ρ) *
            ‖gameB hne hcomp hconv F cfg (m + N₀) - gameC hne hcomp hconv F cfg (m + N₀)‖ ^ 2 := by
          positivity
        dsimp only [hs, d] at ih ⊢; rw [Nat.succ_add]; linarith
    have hhsM := lyapunovH_nonneg hne hcomp hconv F hδ hρ_pos hρ_lt hαβ hαBar sStar (M + N₀)
    rw [← Finset.mul_sum] at hsum; rw [le_div_iff₀ hθ_pos]; linarith
  have hfull : Summable
      (fun n ↦ ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2) :=
    (summable_nat_add_iff N₀).mp (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) htele)
  simpa only [gameSPrev_succ] using (summable_nat_add_iff 1).mpr hfull

/-- **Repaired Lemma 3.4(ii) (square-summability of projection residuals)**:
`∑ₙ ‖bₙ - cₙ‖² < ∞`. -/
theorem summable_norm_gameB_sub_gameC_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    Summable
      (fun n ↦ ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2) := by
  obtain ⟨N₀, θMin, hθ_pos, hstep⟩ := exists_lyapunovH_step_le hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol
  have h1μ_pos : 0 < 1 - cfg.μ ^ 2 := by nlinarith
  set cbc := (1 / 2) * (1 - cfg.μ ^ 2) * cfg.ρ
  have hcbc_pos : 0 < cbc := by positivity
  let hs : ℕ → ℝ := fun k ↦ lyapunovH hne hcomp hconv F cfg sStar (k + N₀)
  let r : ℕ → ℝ := fun k ↦
    ‖gameB hne hcomp hconv F cfg (k + N₀) - gameC hne hcomp hconv F cfg (k + N₀)‖ ^ 2
  have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M, r k ≤ hs 0 / cbc := by
    intro M
    have hsum : ∑ k ∈ Finset.range M, cbc * r k ≤ hs 0 - hs M := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h1 := hstep (m + N₀) (Nat.le_add_left N₀ m)
        have hnn1 : 0 ≤ θMin *
            ‖gameS hne hcomp hconv F cfg (m + N₀) -
              gameSPrev hne hcomp hconv F cfg (m + N₀)‖ ^ 2 := by positivity
        dsimp only [hs, r, cbc] at h1 ih ⊢; rw [Nat.succ_add]; linarith
    have hhsM := lyapunovH_nonneg hne hcomp hconv F hδ hρ_pos hρ_lt hαβ hαBar sStar (M + N₀)
    rw [← Finset.mul_sum] at hsum; rw [le_div_iff₀ hcbc_pos]; linarith
  exact (summable_nat_add_iff N₀).mp (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) htele)

private lemma tendsto_zero_of_tendsto_sq_zero {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hsq : Filter.Tendsto (fun n ↦ u n ^ 2) Filter.atTop (𝓝 0)) :
    Filter.Tendsto u Filter.atTop (𝓝 0) := by
  have hsqrt : Filter.Tendsto (fun n ↦ Real.sqrt (u n ^ 2)) Filter.atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_sq (hu _), Real.sqrt_zero] using hsqrt

/-- Vanishing of consecutive iterate steps `‖sₙ₊₁ - sₙ‖ → 0` (Lemma 3.4). -/
theorem tendsto_norm_gameS_succ_sub_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    Filter.Tendsto
      (fun n ↦ ‖gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n‖)
      Filter.atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _)
    (summable_norm_gameS_succ_sub_sq hne hcomp hconv hF hμ_pos hμ_lt hlam₀ hζ_nn hζ_sum
      hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol).tendsto_atTop_zero

/-- Vanishing of projected-step residuals `‖bₙ - cₙ‖ → 0` (Lemma 3.4). -/
theorem tendsto_norm_gameB_sub_gameC_zero {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    Filter.Tendsto
      (fun n ↦ ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖)
      Filter.atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_sq_zero (fun _ ↦ norm_nonneg _)
    (summable_norm_gameB_sub_gameC_sq hne hcomp hconv hF hμ_pos hμ_lt hlam₀ hζ_nn hζ_sum
      hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol).tendsto_atTop_zero

end ExtragradientAndLyapunov

end Papers.arxiv_2401_15425

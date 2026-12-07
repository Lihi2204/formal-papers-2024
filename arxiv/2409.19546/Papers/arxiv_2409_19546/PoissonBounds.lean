module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import Papers.arxiv_2409_19546.LearningRates
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Poisson Equation, Measurability, and Martingale Moment Bounds

Deterministic operator bounds, Poisson-equation decomposition, measurability, $L^2$ closure,
martingale-difference structure, and pathwise/moment estimates for the Markovian stochastic
Krasnoselskii–Mann iteration in Blaser–Zhang (`arXiv:2409.19546v5`).

## Main results

* `norm_H_le_const_add`, `stationaryOp_nonexpansive`, `lipschitzWith_one_stationaryOp`:
  linear growth of `H` (`eq:H linear growth`) and nonexpansivity of `h` (`eq:h nonexpansive`).
* `poissonLift_sub_markovLift`, `poissonNoiseDecomp`: Poisson equation (`eq: Poisson decomp`) and
  Markovian error decomposition (`eq: poisson noise representation`).
* `lipschitz_poissonLift`, `norm_poissonLift_le_add`, `norm_poissonLift_le`: Lipschitz and linear
  growth bounds for the Poisson potential `ν` (`lem:v Lipschitz`).
* `norm_skmIterate_le_sum`, `norm_skmIterate_le_add_tauClock`,
  `norm_skmIterate_le_one_add_tauClock`, `norm_skmIterate_le_tauClock`: pathwise growth of `x_n`
  (`lem:xn_norm`).
* `toEuclidean`, `stronglyMeasurable_skmIterate`, `memLp_skmIterate`, `memLp_poissonMartingale`,
  `isMartingaleDifference_poissonMartingale`: filtration measurability, $L^2$ closure, and the
  martingale-difference property of `M_{n+1}`.
* `norm_poissonLift_skmIterate_le_ae`, `integral_norm_poissonLift_skmIterate_le`,
  `norm_poissonMartingale_le_ae`, `condExp_norm_poissonMartingale_sq_le`,
  `integral_norm_poissonMartingale_sq_le`, `integral_toEuclidean_norm_poissonMartingale_sq_le`:
  pathwise and moment bounds (`lem:v_norm`, `lem:M_norm_bound`, `lem: M second moment`), stated
  for both `n ≥ 1` (`τ_n`) and all `n : ℕ` (`1 + τ_n`).

## Source correspondence

* `icml2025.tex`:
  - `eq:H linear growth`: `norm_H_le_const_add`.
  - `eq:h nonexpansive`: `stationaryOp_nonexpansive`, `lipschitzWith_one_stationaryOp`.
  - `eq: Poisson decomp`, `eq poisson noise representation`: `poissonLift_sub_markovLift`,
    `poissonNoiseDecomp`.
  - `lem:xn_norm`: `norm_skmIterate_le_sum`, `norm_skmIterate_le_add_tauClock`,
    `norm_skmIterate_le_one_add_tauClock`, `norm_skmIterate_le_tauClock`.
  - `lem:v Lipschitz`: `lipschitz_poissonLift`, `norm_poissonLift_le_add`, `norm_poissonLift_le`.
  - `lem:v_norm`: `norm_poissonLift_skmIterate_le_ae`, `integral_norm_poissonLift_skmIterate_le`.
  - `lem:M_norm_bound`: `norm_poissonMartingale_le_ae`.
  - `lem: M second moment` (`eq: Mn squared growth`, `eq: M second moment bound`):
    `condExp_norm_poissonMartingale_sq_le`, `integral_norm_poissonMartingale_sq_le`,
    `integral_toEuclidean_norm_poissonMartingale_sq_le`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2409_19546

/-! ### Euclidean Equivalence Bridge -/

section EuclideanBridge

/-- Canonical continuous linear equivalence `E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`
induced by `Module.finBasis ℝ E`. -/
noncomputable def toEuclidean (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

/-- Definitional equation for `toEuclidean`. -/
theorem toEuclidean_def (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    toEuclidean E =
      (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
        (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm :=
  by rfl

/-- Operator-norm comparison `‖toEuclidean E x‖ ≤ ‖(toEuclidean E).toContinuousLinearMap‖ * ‖x‖`.
-/
theorem norm_toEuclidean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) :
    ‖toEuclidean E x‖ ≤ ‖(toEuclidean E).toContinuousLinearMap‖ * ‖x‖ :=
  (toEuclidean E).toContinuousLinearMap.le_opNorm x

end EuclideanBridge

/-! ### Deterministic Operator, Poisson Potential, and Lipschitz Bounds -/

section DeterministicBounds

/-- Nonnegativity of `C_H := max_y ‖H 0 y‖`. -/
theorem zero_le_sup'_norm_H_zero {E Y : Type*} [SeminormedAddCommGroup E] [Fintype Y]
    [Nonempty Y] (H : E → Y → E) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact (norm_nonneg (H 0 y₀)).trans
    (Finset.le_sup' (fun y : Y ↦ ‖H 0 y‖) (Finset.mem_univ y₀))

/-- Linear growth of a 1-Lipschitz operator `H` (`eq:H linear growth`). -/
theorem norm_H_le_const_add {E Y : Type*} [SeminormedAddCommGroup E] [Fintype Y] [Nonempty Y]
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (x : E) (y : Y) :
    ‖H x y‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun y' : Y ↦ ‖H 0 y'‖) + ‖x‖ := by
  have h1 : ‖H x y‖ ≤ ‖H 0 y‖ + ‖x‖ := by
    calc ‖H x y‖ = ‖(H x y - H 0 y) + H 0 y‖ := by simp
      _ ≤ ‖H x y - H 0 y‖ + ‖H 0 y‖ := norm_add_le _ _
      _ ≤ ‖x - 0‖ + ‖H 0 y‖ := add_le_add_left (hH x 0 y) _
      _ = ‖H 0 y‖ + ‖x‖ := by rw [sub_zero, add_comm]
  linarith [Finset.le_sup' (fun y' : Y ↦ ‖H 0 y'‖) (Finset.mem_univ y)]

/-- Nonexpansivity of `stationaryOp H d` for any probability distribution `d`
(`eq:h nonexpansive`). -/
theorem stationaryOp_nonexpansive {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype Y] {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    {d : Y → ℝ} (hd : IsProbDist d) (x x' : E) :
    ‖stationaryOp H d x - stationaryOp H d x'‖ ≤ ‖x - x'‖ := by
  rw [stationaryOp_apply, stationaryOp_apply, ← Finset.sum_sub_distrib]
  calc ‖∑ y : Y, (d y • H x y - d y • H x' y)‖
      ≤ ∑ y : Y, ‖d y • H x y - d y • H x' y‖ := norm_sum_le _ _
    _ = ∑ y : Y, d y * ‖H x y - H x' y‖ := Finset.sum_congr rfl fun y _ ↦ by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hd.nonneg y)]
    _ ≤ ∑ y : Y, d y * ‖x - x'‖ :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hH x x' y) (hd.nonneg y)
    _ = ‖x - x'‖ := by rw [← Finset.sum_mul, hd.sum_eq_one, one_mul]

/-- `LipschitzWith 1` formulation of `stationaryOp_nonexpansive` (`eq:h nonexpansive`). -/
theorem lipschitzWith_one_stationaryOp {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype Y] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {d : Y → ℝ} (hd : IsProbDist d) :
    LipschitzWith 1 (stationaryOp H d) :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by
    simpa [dist_eq_norm] using stationaryOp_nonexpansive hH hd x x'

/-- Poisson equation `(1 - P) ν = H - h` for `ν = poissonLift H hU.deviationMatrix`
(`eq: Poisson decomp`). -/
theorem poissonLift_sub_markovLift {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype Y] [DecidableEq Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    (H : E → Y → E) (x : E) (y : Y) :
    poissonLift H hU.deviationMatrix x y -
        markovLift P (poissonLift H hU.deviationMatrix) x y =
      H x y - stationaryOp H hU.stationary x := by
  rw [poissonLift_apply, markovLift_apply, stationaryOp_apply]
  simp_rw [poissonLift_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [← Finset.sum_sub_distrib]
  have hid : ∀ y' : Y,
      hU.deviationMatrix y y' - ∑ y₁ : Y, P y y₁ * hU.deviationMatrix y₁ y' =
        (if y = y' then (1 : ℝ) else 0) - hU.stationary y' := fun y' ↦ by
    have hmat := congrFun (congrFun hU.one_sub_mul_deviationMatrix y) y'
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Matrix.IsUnichain.stationaryMatrix_apply] at hmat
    simpa using hmat
  calc ∑ y' : Y, (hU.deviationMatrix y y' • H x y' -
          (∑ y₁ : Y, P y y₁ * hU.deviationMatrix y₁ y') • H x y')
      = ∑ y' : Y, (hU.deviationMatrix y y' -
          ∑ y₁ : Y, P y y₁ * hU.deviationMatrix y₁ y') • H x y' :=
          Finset.sum_congr rfl fun y' _ ↦ (sub_smul _ _ _).symm
    _ = ∑ y' : Y, ((if y = y' then (1 : ℝ) else 0) - hU.stationary y') • H x y' :=
          Finset.sum_congr rfl fun y' _ ↦ by rw [hid y']
    _ = ∑ y' : Y, ((if y = y' then (1 : ℝ) else 0) • H x y' -
          hU.stationary y' • H x y') :=
          Finset.sum_congr rfl fun y' _ ↦ sub_smul _ _ _
    _ = (∑ y' : Y, (if y = y' then (1 : ℝ) else 0) • H x y') -
          ∑ y' : Y, hU.stationary y' • H x y' := by rw [Finset.sum_sub_distrib]
    _ = H x y - ∑ y' : Y, hU.stationary y' • H x y' := by simp [ite_smul]

/-- Markovian noise decomposition `H(x_n, Y_{n+1}) - h(x_n) = M_{n+1} + ε^{(2)}_{n+1} +
ε^{(3)}_{n+1}` (`eq poisson noise representation`). -/
theorem poissonNoiseDecomp {E Y Ω : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype Y] [DecidableEq Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    (H : E → Y → E) (x : ℕ → Ω → E) (Y_seq : ℕ → Ω → Y) (n : ℕ) (ω : Ω) :
    H (x n ω) (Y_seq (n + 1) ω) - stationaryOp H hU.stationary (x n ω) =
      poissonMartingale P (poissonLift H hU.deviationMatrix) x Y_seq (n + 1) ω +
        poissonErr2 (poissonLift H hU.deviationMatrix) x Y_seq (n + 1) ω +
        poissonErr3 (poissonLift H hU.deviationMatrix) x Y_seq (n + 1) ω := by
  have hp := poissonLift_sub_markovLift hU H (x n ω) (Y_seq (n + 1) ω)
  simp only [poissonMartingale_succ, poissonErr2_succ, poissonErr3_succ]
  rw [← hp]; abel

/-- Explicit Lipschitz bound for `poissonLift H hU.deviationMatrix` with constant
`‖hU.deviationMatrix‖_∞ := max_y ∑ y', |hU.deviationMatrix y y'|` (`lem:v Lipschitz`). -/
theorem lipschitz_poissonLift {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    (x x' : E) (y : Y) :
    ‖poissonLift H hU.deviationMatrix x y - poissonLift H hU.deviationMatrix x' y‖ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|) * ‖x - x'‖ := by
  rw [poissonLift_apply, poissonLift_apply, ← Finset.sum_sub_distrib]
  calc ‖∑ y' : Y, (hU.deviationMatrix y y' • H x y' - hU.deviationMatrix y y' • H x' y')‖
      ≤ ∑ y' : Y, ‖hU.deviationMatrix y y' • H x y' - hU.deviationMatrix y y' • H x' y'‖ :=
          norm_sum_le _ _
    _ = ∑ y' : Y, |hU.deviationMatrix y y'| * ‖H x y' - H x' y'‖ :=
          Finset.sum_congr rfl fun y' _ ↦ by rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ y' : Y, |hU.deviationMatrix y y'| * ‖x - x'‖ :=
          Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (hH x x' y') (abs_nonneg _)
    _ = (∑ y' : Y, |hU.deviationMatrix y y'|) * ‖x - x'‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|) * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|)
              (Finset.mem_univ y))
            (norm_nonneg _)

/-- Explicit linear growth bound for `poissonLift H hU.deviationMatrix` (`lem:v Lipschitz`). -/
theorem norm_poissonLift_le_add {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (x : E) (y : Y) :
    ‖poissonLift H hU.deviationMatrix x y‖ ≤
      Finset.univ.sup' Finset.univ_nonempty
          (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|) *
        (Finset.univ.sup' Finset.univ_nonempty (fun y' : Y ↦ ‖H 0 y'‖) + ‖x‖) := by
  rw [poissonLift_apply]
  calc ‖∑ y' : Y, hU.deviationMatrix y y' • H x y'‖
      ≤ ∑ y' : Y, ‖hU.deviationMatrix y y' • H x y'‖ := norm_sum_le _ _
    _ = ∑ y' : Y, |hU.deviationMatrix y y'| * ‖H x y'‖ :=
          Finset.sum_congr rfl fun y' _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ y' : Y, |hU.deviationMatrix y y'| *
          (Finset.univ.sup' Finset.univ_nonempty (fun y₀ : Y ↦ ‖H 0 y₀‖) + ‖x‖) :=
          Finset.sum_le_sum fun y' _ ↦
            mul_le_mul_of_nonneg_left (norm_H_le_const_add hH x y') (abs_nonneg _)
    _ = (∑ y' : Y, |hU.deviationMatrix y y'|) *
          (Finset.univ.sup' Finset.univ_nonempty (fun y₀ : Y ↦ ‖H 0 y₀‖) + ‖x‖) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|)
            (Finset.mem_univ y))
          (add_nonneg (zero_le_sup'_norm_H_zero H) (norm_nonneg x))

/-- Combined Lipschitz and linear-growth constants for `poissonLift H hU.deviationMatrix`
(`lem:v Lipschitz`). -/
theorem norm_poissonLift_le {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) :
    ∃ C > 0, ∃ C' ≥ 0,
      (∀ x x' y, ‖poissonLift H hU.deviationMatrix x y -
          poissonLift H hU.deviationMatrix x' y‖ ≤ C * ‖x - x'‖) ∧
      (∀ x y, ‖poissonLift H hU.deviationMatrix x y‖ ≤ C * (C' + ‖x‖)) := by
  set Cν : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|)
  set CH : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y' : Y ↦ ‖H 0 y'‖)
  refine ⟨max 1 Cν, lt_of_lt_of_le zero_lt_one (le_max_left _ _), CH,
    zero_le_sup'_norm_H_zero H, fun x x' y ↦ ?_, fun x y ↦ ?_⟩
  · exact (lipschitz_poissonLift hU hH x x' y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact (norm_poissonLift_le_add hU hH x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (zero_le_sup'_norm_H_zero H) (norm_nonneg _)))

end DeterministicBounds

/-! ### Pathwise Iterate Growth (`lem:xn_norm`) -/

section IterateBounds

private lemma Icc_one_succ_pb (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma one_add_tauClock_le_mul_tauClock {b : ℝ} (hb0 : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    1 + tauClock (skmStep b) n ≤
      ((tauClock (skmStep b) 1)⁻¹ + 1) * tauClock (skmStep b) n := by
  have hτ1_pos : 0 < tauClock (skmStep b) 1 :=
    tauClock_pos (fun k hk ↦ skmStep_pos b (by omega))
      (fun k _ ↦ skmStep_lt_one hb0 k) le_rfl
  have h1τ : 1 ≤ (tauClock (skmStep b) 1)⁻¹ * tauClock (skmStep b) n := by
    have hmono := tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb0.le) hn
    exact (inv_mul_cancel₀ hτ1_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hτ1_pos.le))
  linarith

private lemma tauClock_one_inv_add_one_nonneg {b : ℝ} (hb0 : 0 < b) :
    0 ≤ (tauClock (skmStep b) 1)⁻¹ + 1 :=
  add_nonneg (inv_nonneg.mpr (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 1))
    zero_le_one

private lemma sup'_norm_H_zero_mul_inv_nonneg {E Y : Type*} [SeminormedAddCommGroup E]
    [Fintype Y] [Nonempty Y] (H : E → Y → E) {b : ℝ} (hb0 : 0 < b) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖) *
      (1 - (2 : ℝ) ^ (-b))⁻¹ :=
  mul_nonneg (zero_le_sup'_norm_H_zero H)
    (inv_nonneg.mpr (sub_pos.mpr (by simpa [skmStep_succ] using skmStep_lt_one hb0 1)).le)

/-- Pathwise norm bound for `skmIterate` in terms of step sums (`lem:xn_norm`, first inequality). -/
theorem norm_skmIterate_le_sum {E Y Ω : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype Y] [Nonempty Y] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖)
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) (n : ℕ) (ω : Ω) :
    ‖skmIterate H α Y_seq e₁ x₀ n ω‖ ≤ ‖x₀ ω‖ +
      (Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖)) *
        ∑ k ∈ Finset.Icc 1 n, α k +
      ∑ k ∈ Finset.Icc 1 n, α k * ‖e₁ k ω‖ := by
  set CH : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ‖skmIterate H α Y_seq e₁ x₀ (n + 1) ω‖ ≤
        ‖skmIterate H α Y_seq e₁ x₀ n ω‖ + α (n + 1) * CH +
          α (n + 1) * ‖e₁ (n + 1) ω‖ := by
      rw [skmIterate_succ_eq_convex]
      have h1a : 0 ≤ 1 - α (n + 1) := sub_nonneg.mpr (hα1 (n + 1))
      have ha : 0 ≤ α (n + 1) := hα0 (n + 1)
      calc ‖(1 - α (n + 1)) • skmIterate H α Y_seq e₁ x₀ n ω +
              α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) +
                e₁ (n + 1) ω)‖
          ≤ ‖(1 - α (n + 1)) • skmIterate H α Y_seq e₁ x₀ n ω‖ +
              ‖α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) +
                e₁ (n + 1) ω)‖ := norm_add_le _ _
        _ = (1 - α (n + 1)) * ‖skmIterate H α Y_seq e₁ x₀ n ω‖ +
              α (n + 1) * ‖H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) +
                e₁ (n + 1) ω‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1a, Real.norm_of_nonneg ha]
        _ ≤ (1 - α (n + 1)) * ‖skmIterate H α Y_seq e₁ x₀ n ω‖ +
              α (n + 1) * (CH + ‖skmIterate H α Y_seq e₁ x₀ n ω‖ + ‖e₁ (n + 1) ω‖) := by
              gcongr
              exact (norm_add_le _ _).trans
                (add_le_add (norm_H_le_const_add hH _ _) le_rfl)
        _ = ‖skmIterate H α Y_seq e₁ x₀ n ω‖ + α (n + 1) * CH +
              α (n + 1) * ‖e₁ (n + 1) ω‖ := by ring
    rw [Icc_one_succ_pb, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_add]
    linarith

/-- Explicit `τ_n` norm bound for `skmIterate` with polynomial step sizes `skmStep b` (`b > 0`),
valid for all `n : ℕ` (`lem:xn_norm`). -/
theorem norm_skmIterate_le_add_tauClock {E Y Ω : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype Y] [Nonempty Y] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) (n : ℕ) (ω : Ω) :
    ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω‖ ≤ ‖x₀ ω‖ +
      Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖) *
        (1 - (2 : ℝ) ^ (-b))⁻¹ * tauClock (skmStep b) n +
      ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ := by
  have h1 := norm_skmIterate_le_sum hH (skmStep_nonneg b) (skmStep_le_one hb0.le)
    Y_seq e₁ x₀ n ω
  have h2 := mul_le_mul_of_nonneg_left (sum_skmStep_le_inv_one_sub_mul_tauClock hb0 n)
    (zero_le_sup'_norm_H_zero H)
  linarith

/-- Pathwise `1 + τ_n` norm bound for `skmIterate`, valid for all `n : ℕ` (`lem:xn_norm`). -/
theorem norm_skmIterate_le_one_add_tauClock {E Y Ω : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite Y] [Nonempty Y] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) (ω : Ω) :
    ∃ ζ ≥ 0, ∀ n : ℕ, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω‖ ≤
      ζ * (1 + tauClock (skmStep b) n) +
        ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ := by
  have : Fintype Y := Fintype.ofFinite Y
  set C₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖) *
    (1 - (2 : ℝ) ^ (-b))⁻¹
  have hC₁ : 0 ≤ C₁ := sup'_norm_H_zero_mul_inv_nonneg H hb0
  refine ⟨max ‖x₀ ω‖ C₁, le_trans (norm_nonneg _) (le_max_left _ _), fun n ↦ ?_⟩
  have hτ : 0 ≤ tauClock (skmStep b) n :=
    tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n
  have hbase := norm_skmIterate_le_add_tauClock hH hb0 Y_seq e₁ x₀ n ω
  have h1 : ‖x₀ ω‖ ≤ max ‖x₀ ω‖ C₁ := le_max_left _ _
  have h2 : C₁ * tauClock (skmStep b) n ≤ max ‖x₀ ω‖ C₁ * tauClock (skmStep b) n :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hτ
  linarith

/-- Pathwise `τ_n` norm bound for `skmIterate` for `n ≥ 1` (`lem:xn_norm`). -/
theorem norm_skmIterate_le_tauClock {E Y Ω : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite Y] [Nonempty Y] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) (ω : Ω) :
    ∃ ζ ≥ 0, ∀ n ≥ 1, ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω‖ ≤
      ζ * tauClock (skmStep b) n +
        ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ := by
  obtain ⟨ζ₀, hζ₀, hbound⟩ := norm_skmIterate_le_one_add_tauClock hH hb0 Y_seq e₁ x₀ ω
  refine ⟨ζ₀ * ((tauClock (skmStep b) 1)⁻¹ + 1),
    mul_nonneg hζ₀ (tauClock_one_inv_add_one_nonneg hb0), fun n hn ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_left (one_add_tauClock_le_mul_tauClock hb0 hn) hζ₀
  linarith [hbound n]

end IterateBounds

/-! ### Measurability, $L^2$ Closure, and Martingale-Difference Structure -/

section MeasurabilityAndMartingale

private lemma lipschitzWith_H_first {E Y : Type*} [SeminormedAddCommGroup E] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (y : Y) :
    LipschitzWith 1 (fun x ↦ H x y) :=
  LipschitzWith.of_dist_le_mul fun x x' ↦ by simpa [dist_eq_norm] using hH x x' y

private lemma continuous_poissonLift_first {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (y : Y) :
    Continuous (fun x ↦ poissonLift H hU.deviationMatrix x y) := by
  set Cν : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|)
  have hCν : 0 ≤ Cν := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact (Finset.sum_nonneg fun y' _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|)
        (Finset.mem_univ y₀))
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Cν) fun x x' ↦ ?_).continuous
  rw [Real.coe_toNNReal Cν hCν, dist_eq_norm, dist_eq_norm]
  exact lipschitz_poissonLift hU hH x x' y

private lemma continuous_markovLift_poissonLift_first {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (y : Y) :
    Continuous (fun x ↦ markovLift P (poissonLift H hU.deviationMatrix) x y) := by
  set Cν : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|)
  have hCν : 0 ≤ Cν := by
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact (Finset.sum_nonneg fun y' _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun y₀ : Y ↦ ∑ y' : Y, |hU.deviationMatrix y₀ y'|)
        (Finset.mem_univ y₀))
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Cν) fun x x' ↦ ?_).continuous
  rw [Real.coe_toNNReal Cν hCν, dist_eq_norm, dist_eq_norm, markovLift_apply, markovLift_apply,
    ← Finset.sum_sub_distrib]
  calc ‖∑ y' : Y, (P y y' • poissonLift H hU.deviationMatrix x y' -
          P y y' • poissonLift H hU.deviationMatrix x' y')‖
      ≤ ∑ y' : Y, ‖P y y' • poissonLift H hU.deviationMatrix x y' -
          P y y' • poissonLift H hU.deviationMatrix x' y'‖ := norm_sum_le _ _
    _ = ∑ y' : Y, P y y' * ‖poissonLift H hU.deviationMatrix x y' -
          poissonLift H hU.deviationMatrix x' y'‖ :=
          Finset.sum_congr rfl fun y' _ ↦ by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hU.isStochasticMatrix.nonneg y y')]
    _ ≤ ∑ y' : Y, P y y' * (Cν * ‖x - x'‖) :=
          Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
            (lipschitz_poissonLift hU hH x x' y') (hU.isStochasticMatrix.nonneg y y')
    _ = Cν * ‖x - x'‖ := by
          rw [← Finset.sum_mul, hU.isStochasticMatrix.row_sum y, one_mul]

private lemma indicator_sum_eval {E Y : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype Y] (f : E → Y → E) (x : E) (y₀ : Y) :
    f x y₀ = ∑ y : Y, ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) y₀ • f x y := by
  classical
  have hterm : ∀ y : Y, ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) y₀ • f x y =
      if y = y₀ then f x y else 0 := fun y ↦ by
    by_cases hy : y = y₀
    · simp [hy]
    · have hmem : y₀ ∉ ({y} : Set Y) := fun h ↦ hy (Set.mem_singleton_iff.mp h).symm
      simp [Set.indicator_of_notMem hmem, hy]
  simp_rw [hterm]
  simp

private lemma stronglyMeasurable_eval_of_continuous {E Y Ω : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E]
    [ContinuousAdd E] [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : E → Y → E} (hf_cont : ∀ y, Continuous (fun x ↦ f x y))
    {X : Ω → E} (hX : StronglyMeasurable[m] X) {Z : Ω → Y} (hZ : Measurable[m] Z) :
    StronglyMeasurable[m] (fun ω ↦ f (X ω) (Z ω)) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have heq : (fun ω ↦ f (X ω) (Z ω)) =
      ∑ y : Y, fun ω ↦ (Z ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω • f (X ω) y := by
    ext ω
    simp only [Finset.sum_apply]
    exact indicator_sum_eval f (X ω) (Z ω)
  rw [heq]
  refine Finset.stronglyMeasurable_sum Finset.univ fun y _ ↦ ?_
  have hind : StronglyMeasurable[m] (fun ω ↦ (Z ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω) :=
    stronglyMeasurable_const.indicator (hZ (measurableSet_singleton y))
  exact hind.smul ((hf_cont y).comp_stronglyMeasurable hX)

private lemma aestronglyMeasurable_eval_of_continuous {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousSMul ℝ E] [ContinuousAdd E] [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : E → Y → E} (hf_cont : ∀ y, Continuous (fun x ↦ f x y))
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) {Z : Ω → Y} (hZ : AEMeasurable Z μ) :
    AEStronglyMeasurable (fun ω ↦ f (X ω) (Z ω)) μ := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have heq : (fun ω ↦ f (X ω) (Z ω)) =
      ∑ y : Y, fun ω ↦ ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) (Z ω) • f (X ω) y := by
    ext ω
    simp only [Finset.sum_apply]
    exact indicator_sum_eval f (X ω) (Z ω)
  rw [heq]
  refine Finset.aestronglyMeasurable_sum Finset.univ fun y _ ↦ ?_
  have hind : AEStronglyMeasurable (fun ω ↦ ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) (Z ω)) μ :=
    (((measurable_const (a := (1 : ℝ))).indicator
      (measurableSet_singleton y)).comp_aemeasurable hZ).aestronglyMeasurable
  exact hind.smul ((hf_cont y).comp_aestronglyMeasurable hX)

/-- Strong `𝒢 n`-measurability of the `n`-th SKM iterate `skmIterate H α Y_seq e₁ x₀ n`. -/
theorem stronglyMeasurable_skmIterate {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {𝒢 : Filtration ℕ mΩ}
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀)
    (hY_meas : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω))
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1))) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (skmIterate H α Y_seq e₁ x₀ n) := by
  induction n with
  | zero => simpa using hx₀_meas
  | succ n ih =>
    have hH_meas : StronglyMeasurable[𝒢 n]
        (fun ω ↦ H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω)) :=
      stronglyMeasurable_eval_of_continuous
        (fun y ↦ (lipschitzWith_H_first hH y).continuous) ih (hY_meas n)
    have hstep_meas : StronglyMeasurable[𝒢 n] (skmIterate H α Y_seq e₁ x₀ (n + 1)) := by
      have hfn : skmIterate H α Y_seq e₁ x₀ (n + 1) =
          fun ω ↦ skmIterate H α Y_seq e₁ x₀ n ω +
            α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) -
              skmIterate H α Y_seq e₁ x₀ n ω + e₁ (n + 1) ω) :=
        funext (skmIterate_succ H α Y_seq e₁ x₀ n)
      rw [hfn]
      exact ih.add (((hH_meas.sub ih).add (he₁_meas n)).const_smul (α (n + 1)))
    exact hstep_meas.mono (𝒢.mono (Nat.le_succ n))

/-- Strong `𝒢 m`-measurability of `ω ↦ ν (x n ω) (Y_seq (k + 1) ω)` whenever `n ≤ m` and `k ≤ m`.
-/
theorem stronglyMeasurable_poissonLift_skmIterate {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {𝒢 : Filtration ℕ mΩ}
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀)
    (hY_meas : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω))
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    {n k m : ℕ} (hnm : n ≤ m) (hkm : k ≤ m) :
    StronglyMeasurable[𝒢 m] (fun ω ↦
      poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω)
        (Y_seq (k + 1) ω)) := by
  have : Nonempty Y := hU.nonempty
  exact stronglyMeasurable_eval_of_continuous (continuous_poissonLift_first hU hH)
    ((stronglyMeasurable_skmIterate hH α hx₀_meas hY_meas he₁_meas n).mono (𝒢.mono hnm))
    ((hY_meas k).mono (𝒢.mono hkm) le_rfl)

/-- Strong `𝒢 (n + 1)`-measurability of `poissonMartingale P ν x Y_seq (n + 1)`. -/
theorem stronglyMeasurable_poissonMartingale {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {𝒢 : Filtration ℕ mΩ}
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀)
    (hY_meas : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω))
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1))) (n : ℕ) :
    StronglyMeasurable[𝒢 (n + 1)]
      (poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1)) := by
  have : Nonempty Y := hU.nonempty
  have h1 := stronglyMeasurable_poissonLift_skmIterate hU hH α hx₀_meas hY_meas he₁_meas
    (Nat.le_succ n) le_rfl
  have h2 := stronglyMeasurable_eval_of_continuous (continuous_markovLift_poissonLift_first hU hH)
    ((stronglyMeasurable_skmIterate hH α hx₀_meas hY_meas he₁_meas n).mono
      (𝒢.mono (Nat.le_succ n)))
    ((hY_meas n).mono (𝒢.mono (Nat.le_succ n)) le_rfl)
  have hfn : poissonMartingale P (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) =
      fun ω ↦ poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω)
          (Y_seq (n + 2) ω) -
        markovLift P (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) :=
    funext (poissonMartingale_succ P (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq n)
  rw [hfn]
  exact h1.sub h2

/-- $L^2(\mu)$ membership of `skmIterate H α Y_seq e₁ x₀ n` for every `n : ℕ`. -/
theorem memLp_skmIterate {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) :
    MemLp (skmIterate H α Y_seq e₁ x₀ n) 2 μ := by
  have : Fintype Y := Fintype.ofFinite Y
  induction n with
  | zero => simpa using hx₀_L2
  | succ n ih =>
    have hH_ae : AEStronglyMeasurable
        (fun ω ↦ H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω)) μ :=
      aestronglyMeasurable_eval_of_continuous
        (fun y ↦ (lipschitzWith_H_first hH y).continuous) ih.aestronglyMeasurable (hY_ae n)
    have hstep_ae : AEStronglyMeasurable (skmIterate H α Y_seq e₁ x₀ (n + 1)) μ := by
      have hfn : skmIterate H α Y_seq e₁ x₀ (n + 1) =
          fun ω ↦ skmIterate H α Y_seq e₁ x₀ n ω +
            α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) -
              skmIterate H α Y_seq e₁ x₀ n ω + e₁ (n + 1) ω) :=
        funext (skmIterate_succ H α Y_seq e₁ x₀ n)
      rw [hfn]
      exact ih.aestronglyMeasurable.add
        (((hH_ae.sub ih.aestronglyMeasurable).add
          (he₁_L2 (n + 1) (Nat.succ_pos n)).aestronglyMeasurable).const_smul (α (n + 1)))
    set CH : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖)
    have hg : MemLp (fun ω ↦
        (1 + 2 * |α (n + 1)|) * ‖skmIterate H α Y_seq e₁ x₀ n ω‖ +
          |α (n + 1)| * CH + |α (n + 1)| * ‖e₁ (n + 1) ω‖) 2 μ :=
      ((ih.norm.const_mul (1 + 2 * |α (n + 1)|)).add
        (memLp_const (|α (n + 1)| * CH))).add
        ((he₁_L2 (n + 1) (Nat.succ_pos n)).norm.const_mul |α (n + 1)|)
    refine hg.mono' hstep_ae (Eventually.of_forall fun ω ↦ ?_)
    rw [skmIterate_succ]
    have h1 := norm_add_le (skmIterate H α Y_seq e₁ x₀ n ω)
      (α (n + 1) • (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) -
        skmIterate H α Y_seq e₁ x₀ n ω + e₁ (n + 1) ω))
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : ‖H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) -
        skmIterate H α Y_seq e₁ x₀ n ω + e₁ (n + 1) ω‖ ≤
        CH + 2 * ‖skmIterate H α Y_seq e₁ x₀ n ω‖ + ‖e₁ (n + 1) ω‖ := by
      have h3 := norm_add_le (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) -
        skmIterate H α Y_seq e₁ x₀ n ω) (e₁ (n + 1) ω)
      have h4 := norm_sub_le (H (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω))
        (skmIterate H α Y_seq e₁ x₀ n ω)
      linarith [norm_H_le_const_add hH (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω)]
    have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (α (n + 1)))
    linarith

/-- $L^2(\mu)$ membership of `ω ↦ poissonLift H hU.deviationMatrix (x n ω) (Y_seq (k + 1) ω)`. -/
theorem memLp_poissonLift_skmIterate {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n k : ℕ) :
    MemLp (fun ω ↦
      poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω)
        (Y_seq (k + 1) ω)) 2 μ := by
  have : Nonempty Y := hU.nonempty
  have hx_L2 := memLp_skmIterate hH α hx₀_L2 hY_ae he₁_L2 n
  have hν_ae := aestronglyMeasurable_eval_of_continuous (continuous_poissonLift_first hU hH)
    hx_L2.aestronglyMeasurable (hY_ae k)
  obtain ⟨C, hC, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  have hg : MemLp (fun ω ↦ C * C' + C * ‖skmIterate H α Y_seq e₁ x₀ n ω‖) 2 μ :=
    (memLp_const (C * C')).add (hx_L2.norm.const_mul C)
  refine hg.mono' hν_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (hgrowth (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (k + 1) ω)).trans_eq (by ring)

/-- $L^2(\mu)$ membership of the telescoping remainder `ε^{(2)}_{n+1}`. -/
theorem memLp_poissonErr2 {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) :
    MemLp (poissonErr2 (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1)) 2 μ := by
  have hfn : poissonErr2 (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) =
      fun ω ↦ poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω)
          (Y_seq (n + 1) ω) -
        poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ (n + 1) ω)
          (Y_seq (n + 2) ω) :=
    funext (poissonErr2_succ _ _ Y_seq n)
  rw [hfn]
  exact (memLp_poissonLift_skmIterate hU hH α hx₀_L2 hY_ae he₁_L2 n n).sub
    (memLp_poissonLift_skmIterate hU hH α hx₀_L2 hY_ae he₁_L2 (n + 1) (n + 1))

/-- $L^2(\mu)$ membership of the smoothness remainder `ε^{(3)}_{n+1}`. -/
theorem memLp_poissonErr3 {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) :
    MemLp (poissonErr3 (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1)) 2 μ := by
  have hfn : poissonErr3 (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) =
      fun ω ↦ poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ (n + 1) ω)
          (Y_seq (n + 2) ω) -
        poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω)
          (Y_seq (n + 2) ω) :=
    funext (poissonErr3_succ _ _ Y_seq n)
  rw [hfn]
  exact (memLp_poissonLift_skmIterate hU hH α hx₀_L2 hY_ae he₁_L2 (n + 1) (n + 1)).sub
    (memLp_poissonLift_skmIterate hU hH α hx₀_L2 hY_ae he₁_L2 n (n + 1))

/-- $L^2(\mu)$ membership of `poissonMartingale P ν x Y_seq (n + 1)`. -/
theorem memLp_poissonMartingale {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) :
    MemLp (poissonMartingale P (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1)) 2 μ := by
  have : Nonempty Y := hU.nonempty
  have hx_L2 := memLp_skmIterate hH α hx₀_L2 hY_ae he₁_L2 n
  have hν_L2 := memLp_poissonLift_skmIterate hU hH α hx₀_L2 hY_ae he₁_L2 n (n + 1)
  have hmarkov_ae := aestronglyMeasurable_eval_of_continuous
    (continuous_markovLift_poissonLift_first hU hH) hx_L2.aestronglyMeasurable (hY_ae n)
  obtain ⟨C, hC, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  have hg : MemLp (fun ω ↦ C * C' + C * ‖skmIterate H α Y_seq e₁ x₀ n ω‖) 2 μ :=
    (memLp_const (C * C')).add (hx_L2.norm.const_mul C)
  have hmarkov_L2 : MemLp (fun ω ↦ markovLift P (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω)) 2 μ := by
    refine hg.mono' hmarkov_ae (Eventually.of_forall fun ω ↦ ?_)
    rw [markovLift_apply]
    calc ‖∑ y' : Y, P (Y_seq (n + 1) ω) y' •
            poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω) y'‖
        ≤ ∑ y' : Y, ‖P (Y_seq (n + 1) ω) y' •
            poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω) y'‖ :=
            norm_sum_le _ _
      _ = ∑ y' : Y, P (Y_seq (n + 1) ω) y' *
            ‖poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω) y'‖ :=
            Finset.sum_congr rfl fun y' _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hU.isStochasticMatrix.nonneg _ _)]
      _ ≤ ∑ y' : Y, P (Y_seq (n + 1) ω) y' *
            (C * (C' + ‖skmIterate H α Y_seq e₁ x₀ n ω‖)) :=
            Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
              (hgrowth (skmIterate H α Y_seq e₁ x₀ n ω) y')
              (hU.isStochasticMatrix.nonneg _ _)
      _ = C * C' + C * ‖skmIterate H α Y_seq e₁ x₀ n ω‖ := by
            rw [← Finset.sum_mul, hU.isStochasticMatrix.row_sum _, one_mul]; ring
  have hfn : poissonMartingale P (poissonLift H hU.deviationMatrix)
      (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) =
      fun ω ↦ poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω)
          (Y_seq (n + 2) ω) -
        markovLift P (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) :=
    funext (poissonMartingale_succ _ _ _ Y_seq n)
  rw [hfn]
  exact hν_L2.sub hmarkov_L2

/-- Conditional expectation of `ν(x_n, Y_{n+2})` given `𝒢 n` equals `(P ν)(x_n, Y_{n+1})` a.e. -/
theorem condExp_poissonLift_eq_markovLift {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ)
    (n : ℕ) :
    μ[fun ω ↦ poissonLift H hU.deviationMatrix (skmIterate H α Y_seq e₁ x₀ n ω)
        (Y_seq (n + 2) ω) | 𝒢 n] =ᵐ[μ]
      fun ω ↦ markovLift P (poissonLift H hU.deviationMatrix)
        (skmIterate H α Y_seq e₁ x₀ n ω) (Y_seq (n + 1) ω) := by
  have : Nonempty Y := hU.nonempty
  set x := skmIterate H α Y_seq e₁ x₀
  set ν := poissonLift H hU.deviationMatrix
  have hx_meas : StronglyMeasurable[𝒢 n] (x n) :=
    stronglyMeasurable_skmIterate hH α hx₀_meas hMC.adapted he₁_meas n
  have hx_L2 : MemLp (x n) 2 μ :=
    memLp_skmIterate hH α hx₀_L2
      (fun m ↦ ((hMC.adapted m).mono (𝒢.le m) le_rfl).aemeasurable) he₁_L2 n
  obtain ⟨C, hC, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  have hY_n2_meas : Measurable (Y_seq (n + 2)) := (hMC.adapted (n + 1)).mono (𝒢.le (n + 1)) le_rfl
  let ind : Y → Ω → ℝ := fun y ω ↦ (Y_seq (n + 2) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) ω
  let term : Y → Ω → E := fun y ω ↦ ind y ω • ν (x n ω) y
  have hind_int : ∀ y : Y, Integrable (ind y) μ := fun y ↦
    (integrable_const (1 : ℝ)).indicator (hY_n2_meas (measurableSet_singleton y))
  have hνy_meas : ∀ y : Y, StronglyMeasurable[𝒢 n] (fun ω ↦ ν (x n ω) y) := fun y ↦
    (continuous_poissonLift_first hU hH y).comp_stronglyMeasurable hx_meas
  have hνy_int : ∀ y : Y, Integrable (fun ω ↦ ν (x n ω) y) μ := fun y ↦ by
    have hL2 : MemLp (fun ω ↦ ν (x n ω) y) 2 μ :=
      ((memLp_const (C * C')).add (hx_L2.norm.const_mul C)).mono'
        ((hνy_meas y).mono (𝒢.le n)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          simpa only [Pi.add_apply] using (hgrowth (x n ω) y).trans_eq (by ring))
    exact hL2.integrable one_le_two
  have hterm_int : ∀ y : Y, Integrable (term y) μ := fun y ↦
    (hνy_int y).bdd_smul 1 (hind_int y).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      dsimp only [ind]; rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ Y_seq (n + 2) ⁻¹' {y} <;> simp [hω])
  have hsplit : (fun ω ↦ ν (x n ω) (Y_seq (n + 2) ω)) = ∑ y : Y, term y := by
    ext ω; simp only [Finset.sum_apply, term, ind]
    exact indicator_sum_eval ν (x n ω) (Y_seq (n + 2) ω)
  have hsum_cond : μ[fun ω ↦ ν (x n ω) (Y_seq (n + 2) ω) | 𝒢 n] =ᵐ[μ]
      ∑ y : Y, μ[term y | 𝒢 n] := by
    rw [hsplit]; exact condExp_finsetSum (fun y _ ↦ hterm_int y) (𝒢 n)
  have hterm_cond : ∀ y : Y, μ[term y | 𝒢 n] =ᵐ[μ]
      fun ω ↦ P (Y_seq (n + 1) ω) y • ν (x n ω) y := fun y ↦ by
    have hpull : μ[term y | 𝒢 n] =ᵐ[μ] fun ω ↦ μ[ind y | 𝒢 n] ω • ν (x n ω) y := by
      simpa only [term, ContinuousLinearMap.lsmul_apply] using
        condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.lsmul ℝ ℝ)
          (hνy_meas y) (hterm_int y) (hind_int y)
    have hmc := hMC.condExp_indicator_add n 1 (measurableSet_singleton y)
    have hmc' : μ[ind y | 𝒢 n] =ᵐ[μ] fun ω ↦ P (Y_seq (n + 1) ω) y :=
      hmc.mono fun ω hω ↦ by
        simpa [ind, Matrix.rowStochastic.toKernel_apply_singleton, Measure.real_def,
          IsStochasticMatrix.coe_toRowStochastic_apply] using hω
    filter_upwards [hpull, hmc'] with ω hp hm
    rw [hp, hm]
  filter_upwards [hsum_cond, ae_all_iff.mpr hterm_cond] with ω hs ht
  rw [hs, Finset.sum_apply, markovLift_apply]
  exact Finset.sum_congr rfl fun y _ ↦ ht y

/-- The Poisson martingale difference sequence `n ↦ M_{n+1}` is an `IsMartingaleDifference`
with respect to `(𝒢, μ)`. -/
theorem isMartingaleDifference_poissonMartingale {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    IsMartingaleDifference (fun n ω ↦
      poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) ω) 𝒢 μ := by
  have : Nonempty Y := hU.nonempty
  set x := skmIterate H α Y_seq e₁ x₀
  set ν := poissonLift H hU.deviationMatrix
  have hY_ae : ∀ m, AEMeasurable (Y_seq (m + 1)) μ := fun m ↦
    ((hMC.adapted m).mono (𝒢.le m) le_rfl).aemeasurable
  refine isMartingaleDifference_iff.mpr ⟨?_, ?_, fun n ↦ ?_⟩
  · exact fun n ↦ stronglyMeasurable_poissonMartingale hU hH α hx₀_meas hMC.adapted he₁_meas n
  · exact fun n ↦
      (memLp_poissonMartingale hU hH α hx₀_L2 hY_ae he₁_L2 n).integrable one_le_two
  · have hν_int : Integrable (fun ω ↦ ν (x n ω) (Y_seq (n + 2) ω)) μ :=
      (memLp_poissonLift_skmIterate hU hH α hx₀_L2 hY_ae he₁_L2 n (n + 1)).integrable one_le_two
    have hmarkov_meas : StronglyMeasurable[𝒢 n]
        (fun ω ↦ markovLift P ν (x n ω) (Y_seq (n + 1) ω)) :=
      stronglyMeasurable_eval_of_continuous (continuous_markovLift_poissonLift_first hU hH)
        (stronglyMeasurable_skmIterate hH α hx₀_meas hMC.adapted he₁_meas n) (hMC.adapted n)
    have hmarkov_int : Integrable (fun ω ↦ markovLift P ν (x n ω) (Y_seq (n + 1) ω)) μ := by
      have hM_int := (memLp_poissonMartingale hU hH α hx₀_L2 hY_ae he₁_L2 n).integrable one_le_two
      have heq : (fun ω ↦ markovLift P ν (x n ω) (Y_seq (n + 1) ω)) =
          (fun ω ↦ ν (x n ω) (Y_seq (n + 2) ω)) -
            poissonMartingale P ν x Y_seq (n + 1) := by
        ext ω; simp [poissonMartingale_succ]
      rw [heq]; exact hν_int.sub hM_int
    have hsub : (fun ω ↦ poissonMartingale P ν x Y_seq (n + 1) ω) =
        (fun ω ↦ ν (x n ω) (Y_seq (n + 2) ω)) -
          fun ω ↦ markovLift P ν (x n ω) (Y_seq (n + 1) ω) := by
      ext ω; exact poissonMartingale_succ P ν x Y_seq n ω
    rw [hsub]
    filter_upwards [condExp_sub hν_int hmarkov_int (𝒢 n),
      condExp_poissonLift_eq_markovLift hU hH α hx₀_meas hx₀_L2 he₁_meas he₁_L2 hMC n,
      (condExp_of_stronglyMeasurable (𝒢.le n) hmarkov_meas hmarkov_int).eventuallyEq] with
      ω hcs hce hcm
    simp only [Pi.sub_apply, Pi.zero_apply] at hcs hce hcm ⊢
    rw [hcs, hce, hcm, sub_self]

/-- Mapping any `IsMartingaleDifference` sequence by a continuous linear map preserves
`IsMartingaleDifference`. -/
theorem isMartingaleDifference_comp_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {d : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hd : IsMartingaleDifference d ℱ μ) (T : E →L[ℝ] F) :
    IsMartingaleDifference (fun n ω ↦ T (d n ω)) ℱ μ := by
  refine isMartingaleDifference_iff.mpr
    ⟨fun n ↦ T.continuous.comp_stronglyMeasurable (hd.stronglyMeasurable_succ n),
      fun n ↦ T.integrable_comp (hd.integrable n), fun n ↦ ?_⟩
  filter_upwards [T.comp_condExp_comm (hd.integrable n), hd.condExp_ae_eq_zero n]
    with ω hcomm hzero
  change μ[T ∘ d n | ℱ n] ω = 0
  rw [← hcomm]
  simp only [Function.comp_apply, Pi.zero_apply] at hzero ⊢
  rw [hzero, map_zero]

/-- The Euclidean-coordinate image `n ↦ toEuclidean E (M_{n+1})` is an `L²` martingale
difference sequence. -/
theorem isMartingaleDifference_toEuclidean_poissonMartingale {E Y Ω : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (hMC : IsMarkovChain 𝒢 (fun n ω ↦ Y_seq (n + 1) ω)
      (Matrix.rowStochastic.toKernel hU.isStochasticMatrix.toRowStochastic) μ) :
    IsMartingaleDifference (fun n ω ↦ toEuclidean E (poissonMartingale P
      (poissonLift H hU.deviationMatrix) (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) ω))
      𝒢 μ :=
  isMartingaleDifference_comp_clm
    (isMartingaleDifference_poissonMartingale hU hH α hx₀_meas hx₀_L2 he₁_meas he₁_L2 hMC)
    (toEuclidean E).toContinuousLinearMap

end MeasurabilityAndMartingale

/-! ### Pathwise and Moment Bounds for `ν(x_n, y)` and `M_{n+1}` -/

section PathwiseAndMomentBounds

/-- Pointwise sample-path bound for `‖ν(x_n(ω), y)‖` whenever `∑ α_k ‖e₁_k(ω)‖ < ∞`
(`lem:v_norm`). -/
theorem norm_poissonLift_skmIterate_le_of_summable {E Y Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {ω : Ω}
    (hsum : Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∃ ζ ≥ 0,
      (∀ n : ℕ, ∀ y : Y, ‖poissonLift H hU.deviationMatrix
          (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖ ≤
        ζ * (1 + tauClock (skmStep b) n)) ∧
      (∀ n ≥ 1, ∀ y : Y, ‖poissonLift H hU.deviationMatrix
          (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖ ≤
        ζ * tauClock (skmStep b) n) := by
  have : Nonempty Y := hU.nonempty
  obtain ⟨C, hC, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  obtain ⟨ζ₁, hζ₁, hx_bd⟩ := norm_skmIterate_le_one_add_tauClock hH hb0 Y_seq e₁ x₀ ω
  set S : ℝ := ∑' k : ℕ, skmStep b k * ‖e₁ k ω‖
  have hS : 0 ≤ S := tsum_nonneg fun k ↦ mul_nonneg (skmStep_nonneg b k) (norm_nonneg _)
  set ζ₀ : ℝ := C * (C' + ζ₁ + S)
  have hζ₀ : 0 ≤ ζ₀ := mul_nonneg hC.le (add_nonneg (add_nonneg hC' hζ₁) hS)
  have hmain : ∀ n : ℕ, ∀ y : Y, ‖poissonLift H hU.deviationMatrix
      (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖ ≤
      ζ₀ * (1 + tauClock (skmStep b) n) := fun n y ↦ by
    have hτ : 0 ≤ tauClock (skmStep b) n :=
      tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n
    have hsum_n : ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ ≤ S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun _ _ _ ↦
          mul_nonneg (skmStep_nonneg b _) (norm_nonneg _)).trans
        (hsum.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦
          mul_nonneg (skmStep_nonneg b _) (norm_nonneg _))
    have hinner : C' + ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω‖ ≤
        (C' + ζ₁ + S) * (1 + tauClock (skmStep b) n) := by
      have hsub : C' + (ζ₁ * (1 + tauClock (skmStep b) n) + S) ≤
          (C' + ζ₁ + S) * (1 + tauClock (skmStep b) n) := by nlinarith
      linarith [hx_bd n, hsum_n]
    exact (hgrowth _ y).trans
      ((mul_le_mul_of_nonneg_left hinner hC.le).trans_eq (by dsimp only [ζ₀]; ring))
  refine ⟨ζ₀ * ((tauClock (skmStep b) 1)⁻¹ + 1),
    mul_nonneg hζ₀ (tauClock_one_inv_add_one_nonneg hb0), fun n y ↦ ?_, fun n hn y ↦ ?_⟩
  · have hτ1_ge : 1 ≤ (tauClock (skmStep b) 1)⁻¹ + 1 :=
      le_add_of_nonneg_left
        (inv_nonneg.mpr (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) 1))
    have hτ_nn : 0 ≤ 1 + tauClock (skmStep b) n :=
      add_nonneg zero_le_one (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n)
    have hmul : ζ₀ ≤ ζ₀ * ((tauClock (skmStep b) 1)⁻¹ + 1) :=
      le_mul_of_one_le_right hζ₀ hτ1_ge
    exact (hmain n y).trans (mul_le_mul_of_nonneg_right hmul hτ_nn)
  · have hle : ζ₀ * (1 + tauClock (skmStep b) n) ≤
        ζ₀ * ((tauClock (skmStep b) 1)⁻¹ + 1) * tauClock (skmStep b) n :=
      (mul_le_mul_of_nonneg_left (one_add_tauClock_le_mul_tauClock hb0 hn) hζ₀).trans_eq
        (by ring)
    exact (hmain n y).trans hle

/-- Almost-sure pathwise `1 + τ_n` bound for `‖ν(x_n, y)‖` for all `n : ℕ` (`lem:v_norm`). -/
theorem norm_poissonLift_skmIterate_le_one_add_tauClock_ae {E Y Ω : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y]
    [DecidableEq Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∀ᵐ ω ∂μ, ∃ ζ ≥ 0, ∀ n : ℕ, ∀ y : Y,
      ‖poissonLift H hU.deviationMatrix (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖ ≤
        ζ * (1 + tauClock (skmStep b) n) := by
  filter_upwards [he₁_ae] with ω hω
  obtain ⟨ζ, hζ, h1, _⟩ := norm_poissonLift_skmIterate_le_of_summable hU hH hb0 Y_seq e₁ x₀ hω
  exact ⟨ζ, hζ, h1⟩

/-- Almost-sure pathwise `τ_n` bound for `‖ν(x_n, y)‖` for `n ≥ 1` (`lem:v_norm`). -/
theorem norm_poissonLift_skmIterate_le_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∀ᵐ ω ∂μ, ∃ ζ ≥ 0, ∀ n ≥ 1, ∀ y : Y,
      ‖poissonLift H hU.deviationMatrix (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖ ≤
        ζ * tauClock (skmStep b) n := by
  filter_upwards [he₁_ae] with ω hω
  obtain ⟨ζ, hζ, _, h2⟩ := norm_poissonLift_skmIterate_le_of_summable hU hH hb0 Y_seq e₁ x₀ hω
  exact ⟨ζ, hζ, h2⟩

private lemma integrable_poissonLift_skmIterate_at {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) (n : ℕ) (y : Y) :
    Integrable (fun ω ↦ ‖poissonLift H hU.deviationMatrix
      (skmIterate H α Y_seq e₁ x₀ n ω) y‖) μ := by
  have : Nonempty Y := hU.nonempty
  have hx_L2 := memLp_skmIterate hH α hx₀_L2 hY_ae he₁_L2 n
  have hν_ae := (continuous_poissonLift_first hU hH y).comp_aestronglyMeasurable
    hx_L2.aestronglyMeasurable
  obtain ⟨C, hC, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  have hL2 : MemLp (fun ω ↦ poissonLift H hU.deviationMatrix
      (skmIterate H α Y_seq e₁ x₀ n ω) y) 2 μ :=
    ((memLp_const (C * C')).add (hx_L2.norm.const_mul C)).mono' hν_ae
      (Eventually.of_forall fun ω ↦ by
        simpa only [Pi.add_apply] using (hgrowth _ y).trans_eq (by ring))
  exact (hL2.integrable one_le_two).norm

/-- Deterministic `1 + τ_n` expectation bound for `E[‖ν(x_n, y)‖]` for all `n : ℕ` (`lem:v_norm`).
-/
theorem integral_norm_poissonLift_skmIterate_le_one_add_tauClock {E Y Ω : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y]
    [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n : ℕ, ∀ y : Y,
      ∫ ω, ‖poissonLift H hU.deviationMatrix
          (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖ ∂μ ≤
        C * (1 + tauClock (skmStep b) n) := by
  have : Nonempty Y := hU.nonempty
  have hb0 : 0 < b := by linarith
  obtain ⟨Cν, hCν, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  obtain ⟨B, hB, hB_bd⟩ := bdd_sum_skmStep_mul_integral_norm_e1 hb45 he₁_L2 he₁_sq
  set C₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖) *
    (1 - (2 : ℝ) ^ (-b))⁻¹
  have hC₁ : 0 ≤ C₁ := sup'_norm_H_zero_mul_inv_nonneg H hb0
  set Ix₀ : ℝ := ∫ ω, ‖x₀ ω‖ ∂μ
  have hIx₀ : 0 ≤ Ix₀ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨Cν * (C' + Ix₀ + C₁ + B),
    mul_nonneg hCν.le (add_nonneg (add_nonneg (add_nonneg hC' hIx₀) hC₁) hB), fun n y ↦ ?_⟩
  have hx₀_int : Integrable (fun ω ↦ ‖x₀ ω‖) μ := (hx₀_L2.integrable one_le_two).norm
  have he_int : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ skmStep b k * ‖e₁ k ω‖) μ :=
    fun k hk ↦ ((he₁_L2 k (Finset.mem_Icc.mp hk).1).integrable one_le_two).norm.const_mul _
  have hrhs_int : Integrable (fun ω ↦ Cν * ((C' + C₁ * tauClock (skmStep b) n) +
      (‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖))) μ :=
    ((integrable_const _).add (hx₀_int.add (integrable_finsetSum _ he_int))).const_mul Cν
  have hint_mono := integral_mono
    (integrable_poissonLift_skmIterate_at hU hH (skmStep b) hx₀_L2 hY_ae he₁_L2 n y) hrhs_int
    fun ω ↦ (hgrowth _ y).trans (mul_le_mul_of_nonneg_left (by
      have := norm_skmIterate_le_add_tauClock hH hb0 Y_seq e₁ x₀ n ω
      dsimp only [C₁]; linarith) hCν.le)
  have hsum_int : ∫ ω, (‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ∂μ =
      Ix₀ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ := by
    rw [integral_add hx₀_int (integrable_finsetSum _ he_int), integral_finsetSum _ he_int]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hrhs_eq : ∫ ω, Cν * ((C' + C₁ * tauClock (skmStep b) n) +
        (‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖)) ∂μ =
      Cν * ((C' + C₁ * tauClock (skmStep b) n) +
        (Ix₀ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ)) := by
    rw [integral_const_mul,
      integral_add (f := fun _ ↦ C' + C₁ * tauClock (skmStep b) n)
        (g := fun ω ↦ ‖x₀ ω‖ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖)
        (integrable_const _) (hx₀_int.add (integrable_finsetSum _ he_int)),
      integral_const, probReal_univ, one_smul, hsum_int]
  have hτ : 0 ≤ tauClock (skmStep b) n :=
    tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n
  have hbound : C' + C₁ * tauClock (skmStep b) n +
        (Ix₀ + ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ∂μ) ≤
      (C' + Ix₀ + C₁ + B) * (1 + tauClock (skmStep b) n) := by
    have hle := hB_bd n; nlinarith
  exact (hint_mono.trans_eq hrhs_eq).trans
    ((mul_le_mul_of_nonneg_left hbound hCν.le).trans_eq (by ring))

/-- Deterministic `τ_n` expectation bound for `E[‖ν(x_n, y)‖]` for `n ≥ 1` (`lem:v_norm`). -/
theorem integral_norm_poissonLift_skmIterate_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n ≥ 1, ∀ y : Y,
      ∫ ω, ‖poissonLift H hU.deviationMatrix
          (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖ ∂μ ≤
        C * tauClock (skmStep b) n := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := integral_norm_poissonLift_skmIterate_le_one_add_tauClock
    hU hH hb45 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  refine ⟨C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1),
    mul_nonneg hC₀ (tauClock_one_inv_add_one_nonneg hb0), fun n hn y ↦ ?_⟩
  exact (hbd n y).trans ((mul_le_mul_of_nonneg_left
    (one_add_tauClock_le_mul_tauClock hb0 hn) hC₀).trans_eq (by ring))

/-- Pointwise bound `‖M_{n+1}‖ ≤ 2 * max_y ‖ν(x_n, y)‖` (`eq:M intermediate`). -/
theorem norm_poissonMartingale_succ_le {E Y Ω : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype Y] [Nonempty Y] {P : Matrix Y Y ℝ}
    (hStoch : IsStochasticMatrix P) (ν : E → Y → E) (x : ℕ → Ω → E)
    (Y_seq : ℕ → Ω → Y) (n : ℕ) (ω : Ω) :
    ‖poissonMartingale P ν x Y_seq (n + 1) ω‖ ≤
      2 * Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖ν (x n ω) y‖) := by
  rw [poissonMartingale_succ]
  have h1 : ‖ν (x n ω) (Y_seq (n + 2) ω)‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖ν (x n ω) y‖) :=
    Finset.le_sup' (fun y : Y ↦ ‖ν (x n ω) y‖) (Finset.mem_univ _)
  have h2 : ‖markovLift P ν (x n ω) (Y_seq (n + 1) ω)‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖ν (x n ω) y‖) := by
    rw [markovLift_apply]
    calc ‖∑ y' : Y, P (Y_seq (n + 1) ω) y' • ν (x n ω) y'‖
        ≤ ∑ y' : Y, ‖P (Y_seq (n + 1) ω) y' • ν (x n ω) y'‖ := norm_sum_le _ _
      _ = ∑ y' : Y, P (Y_seq (n + 1) ω) y' * ‖ν (x n ω) y'‖ :=
          Finset.sum_congr rfl fun y' _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hStoch.nonneg _ _)]
      _ ≤ ∑ y' : Y, P (Y_seq (n + 1) ω) y' *
            Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖ν (x n ω) y‖) :=
          Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun y : Y ↦ ‖ν (x n ω) y‖) (Finset.mem_univ y'))
            (hStoch.nonneg _ _)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖ν (x n ω) y‖) := by
          rw [← Finset.sum_mul, hStoch.row_sum _, one_mul]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Almost-sure pathwise `1 + τ_n` bound for `‖M_{n+1}‖` for all `n : ℕ` (`lem:M_norm_bound`). -/
theorem norm_poissonMartingale_le_one_add_tauClock_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∀ᵐ ω ∂μ, ∃ ζ ≥ 0, ∀ n : ℕ,
      ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω‖ ≤
        ζ * (1 + tauClock (skmStep b) n) := by
  have : Nonempty Y := hU.nonempty
  filter_upwards [norm_poissonLift_skmIterate_le_one_add_tauClock_ae
    hU hH hb0 Y_seq e₁ x₀ he₁_ae] with ω ⟨ζ, hζ, hbd⟩
  refine ⟨2 * ζ, mul_nonneg (by norm_num) hζ, fun n ↦ ?_⟩
  have h1 := norm_poissonMartingale_succ_le hU.isStochasticMatrix
    (poissonLift H hU.deviationMatrix) (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq n ω
  have hsup := Finset.sup'_le Finset.univ_nonempty
    (fun y : Y ↦ ‖poissonLift H hU.deviationMatrix
      (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖) fun y _ ↦ hbd n y
  linarith

/-- Almost-sure pathwise `τ_n` bound for `‖M_{n+1}‖` for `n ≥ 1` (`lem:M_norm_bound`). -/
theorem norm_poissonMartingale_le_ae {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb0 : 0 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω}
    (he₁_ae : ∀ᵐ ω ∂μ, Summable (fun k ↦ skmStep b k * ‖e₁ k ω‖)) :
    ∀ᵐ ω ∂μ, ∃ ζ ≥ 0, ∀ n ≥ 1,
      ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω‖ ≤
        ζ * tauClock (skmStep b) n := by
  have : Nonempty Y := hU.nonempty
  filter_upwards [norm_poissonLift_skmIterate_le_ae
    hU hH hb0 Y_seq e₁ x₀ he₁_ae] with ω ⟨ζ, hζ, hbd⟩
  refine ⟨2 * ζ, mul_nonneg (by norm_num) hζ, fun n hn ↦ ?_⟩
  have h1 := norm_poissonMartingale_succ_le hU.isStochasticMatrix
    (poissonLift H hU.deviationMatrix) (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq n ω
  have hsup := Finset.sup'_le Finset.univ_nonempty
    (fun y : Y ↦ ‖poissonLift H hU.deviationMatrix
      (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖) fun y _ ↦ hbd n hn y
  linarith

/-- Conditional second-moment linear growth bound
`μ[‖M_{n+1}‖^2 | 𝒢 n] ≤ᵐ[μ] C' * (1 + ‖x_n‖^2)` (`eq: Mn squared growth`). -/
theorem condExp_norm_poissonMartingale_sq_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) (α : ℕ → ℝ)
    {Y_seq : ℕ → Ω → Y} {e₁ : ℕ → Ω → E} {x₀ : Ω → E} {𝒢 : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hx₀_meas : StronglyMeasurable[𝒢 0] x₀) (hx₀_L2 : MemLp x₀ 2 μ)
    (hY_meas : Adapted 𝒢 (fun n ω ↦ Y_seq (n + 1) ω))
    (he₁_meas : ∀ n, StronglyMeasurable[𝒢 n] (e₁ (n + 1)))
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ) :
    ∃ C' > 0, ∀ n : ℕ,
      μ[fun ω' ↦ ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) ω'‖ ^ 2 | 𝒢 n] ≤ᵐ[μ]
        fun ω ↦ C' * (1 + ‖skmIterate H α Y_seq e₁ x₀ n ω‖ ^ 2) := by
  have : Nonempty Y := hU.nonempty
  obtain ⟨C, hC, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  set K : ℝ := max 1 (8 * C ^ 2 * max (C' ^ 2) 1)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  have hY_ae : ∀ m, AEMeasurable (Y_seq (m + 1)) μ := fun m ↦
    ((hY_meas m).mono (𝒢.le m) le_rfl).aemeasurable
  have hM_sq_int := (memLp_poissonMartingale hU hH α hx₀_L2 hY_ae he₁_L2 n).integrable_norm_pow
    (by norm_num)
  have hx_L2 := memLp_skmIterate hH α hx₀_L2 hY_ae he₁_L2 n
  have hx_meas := stronglyMeasurable_skmIterate hH α hx₀_meas hY_meas he₁_meas n
  have hrhs_meas : StronglyMeasurable[𝒢 n]
      (fun ω ↦ K * (1 + ‖skmIterate H α Y_seq e₁ x₀ n ω‖ ^ 2)) :=
    (stronglyMeasurable_const.add (hx_meas.norm.pow 2)).const_mul K
  have hrhs_int : Integrable (fun ω ↦ K * (1 + ‖skmIterate H α Y_seq e₁ x₀ n ω‖ ^ 2)) μ :=
    ((integrable_const (1 : ℝ)).add (hx_L2.integrable_norm_pow (by norm_num))).const_mul K
  have hpt : (fun ω' ↦ ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) ω'‖ ^ 2) ≤ᵐ[μ]
      fun ω' ↦ K * (1 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2) :=
    Eventually.of_forall fun ω' ↦ by
      have hM := norm_poissonMartingale_succ_le hU.isStochasticMatrix
        (poissonLift H hU.deviationMatrix) (skmIterate H α Y_seq e₁ x₀) Y_seq n ω'
      have hsup := Finset.sup'_le Finset.univ_nonempty
        (fun y : Y ↦ ‖poissonLift H hU.deviationMatrix
          (skmIterate H α Y_seq e₁ x₀ n ω') y‖) fun y _ ↦ hgrowth _ y
      have hM_bd : ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) ω'‖ ≤
          2 * C * (C' + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖) := by linarith
      have hab : (C' + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖) ^ 2 ≤
          2 * (C' ^ 2 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2) := by
        nlinarith [sq_nonneg (C' - ‖skmIterate H α Y_seq e₁ x₀ n ω'‖)]
      have hmax : C' ^ 2 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2 ≤
          max (C' ^ 2) 1 * (1 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2) := by
        nlinarith [le_max_left (C' ^ 2) 1, le_max_right (C' ^ 2) 1,
          sq_nonneg ‖skmIterate H α Y_seq e₁ x₀ n ω'‖]
      calc ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
              (skmIterate H α Y_seq e₁ x₀) Y_seq (n + 1) ω'‖ ^ 2
          ≤ (2 * C * (C' + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hM_bd 2
        _ = 4 * C ^ 2 * (C' + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖) ^ 2 := by ring
        _ ≤ 4 * C ^ 2 * (2 * (C' ^ 2 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hab (by positivity)
        _ = 8 * C ^ 2 * (C' ^ 2 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2) := by ring
        _ ≤ 8 * C ^ 2 * (max (C' ^ 2) 1 * (1 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hmax (by positivity)
        _ ≤ K * (1 + ‖skmIterate H α Y_seq e₁ x₀ n ω'‖ ^ 2) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hfixed := condExp_of_stronglyMeasurable (𝒢.le n) hrhs_meas hrhs_int
  simpa only [hfixed] using condExp_mono hM_sq_int hrhs_int hpt (m := 𝒢 n)

private lemma sum_skmStep_mul_norm_e1_sq_integral_le {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {b : ℝ} (hb45 : 4 / 5 < b)
    (e₁ : ℕ → Ω → E) {μ : Measure Ω}
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ B₁ ≥ 0, ∀ n : ℕ,
      ∫ ω, (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2 ∂μ ≤
        B₁ * tauClock (skmStep b) n := by
  have hb0 : 0 < b := by linarith
  obtain ⟨B, hB, hB_bd⟩ := bdd_sum_skmStep_mul_integral_norm_sq_e1 hb45 he₁_sq
  have hc2 : 0 < 1 - (2 : ℝ) ^ (-b) :=
    sub_pos.mpr (by simpa [skmStep_succ] using skmStep_lt_one hb0 1)
  refine ⟨(1 - (2 : ℝ) ^ (-b))⁻¹ * B, mul_nonneg (inv_nonneg.mpr hc2.le) hB, fun n ↦ ?_⟩
  have hcs : ∀ ω : Ω, (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2 ≤
      (∑ k ∈ Finset.Icc 1 n, skmStep b k) *
        (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ ^ 2) := fun ω ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n)
      (fun k ↦ Real.sqrt (skmStep b k)) (fun k ↦ Real.sqrt (skmStep b k) * ‖e₁ k ω‖)
    have h1 : ∑ k ∈ Finset.Icc 1 n, Real.sqrt (skmStep b k) *
        (Real.sqrt (skmStep b k) * ‖e₁ k ω‖) = ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (skmStep_nonneg b k)]
    have h2 : ∑ k ∈ Finset.Icc 1 n, Real.sqrt (skmStep b k) ^ 2 =
        ∑ k ∈ Finset.Icc 1 n, skmStep b k :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (skmStep_nonneg b k)
    have h3 : ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (skmStep b k) * ‖e₁ k ω‖) ^ 2 =
        ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (skmStep_nonneg b k)]
    rwa [h1, h2, h3] at h
  have hS_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) 2 μ :=
    memLp_finsetSum (Finset.Icc 1 n) fun k hk ↦
      (he₁_L2 k (Finset.mem_Icc.mp hk).1).norm.const_mul _
  have hS_sq_int : Integrable (fun ω ↦ (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2) μ := by
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (skmStep_nonneg b k) (norm_nonneg _))] using
      hS_L2.integrable_norm_pow (by norm_num)
  have he_sq_int : ∀ k ∈ Finset.Icc 1 n, Integrable (fun ω ↦ skmStep b k * ‖e₁ k ω‖ ^ 2) μ :=
    fun k hk ↦ ((he₁_L2 k (Finset.mem_Icc.mp hk).1).integrable_norm_pow (by norm_num)).const_mul _
  have hrhs_int : Integrable (fun ω ↦ (∑ k ∈ Finset.Icc 1 n, skmStep b k) *
      ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖ ^ 2) μ :=
    (integrable_finsetSum _ he_sq_int).const_mul _
  have hint : ∫ ω, (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2 ∂μ ≤
      (∑ k ∈ Finset.Icc 1 n, skmStep b k) *
        ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ^ 2 ∂μ := by
    refine (integral_mono hS_sq_int hrhs_int hcs).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ he_sq_int]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, skmStep b k :=
    Finset.sum_nonneg fun k _ ↦ skmStep_nonneg b k
  exact hint.trans (by
    calc (∑ k ∈ Finset.Icc 1 n, skmStep b k) *
          ∑ k ∈ Finset.Icc 1 n, skmStep b k * ∫ ω, ‖e₁ k ω‖ ^ 2 ∂μ
        ≤ (∑ k ∈ Finset.Icc 1 n, skmStep b k) * B := mul_le_mul_of_nonneg_left (hB_bd n) hsum_nn
      _ ≤ ((1 - (2 : ℝ) ^ (-b))⁻¹ * tauClock (skmStep b) n) * B :=
          mul_le_mul_of_nonneg_right (sum_skmStep_le_inv_one_sub_mul_tauClock hb0 n) hB
      _ = (1 - (2 : ℝ) ^ (-b))⁻¹ * B * tauClock (skmStep b) n := by ring)

/-- Second-moment `1 + τ_n` bound `E[‖M_{n+1}‖^2] ≤ C^2 (1 + τ_n)^2` for all `n : ℕ`
(`eq: M second moment bound`). -/
theorem integral_norm_poissonMartingale_sq_le_one_add_tauClock {E Y Ω : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y]
    [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω‖ ^ 2 ∂μ ≤
        C ^ 2 * (1 + tauClock (skmStep b) n) ^ 2 := by
  have : Nonempty Y := hU.nonempty
  have hb0 : 0 < b := by linarith
  obtain ⟨Cν, hCν, C', hC', _, hgrowth⟩ := norm_poissonLift_le hU hH
  obtain ⟨B₁, hB₁, hB₁_bd⟩ := sum_skmStep_mul_norm_e1_sq_integral_le hb45 e₁ he₁_L2 he₁_sq
  set C₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ ‖H 0 y‖) *
    (1 - (2 : ℝ) ^ (-b))⁻¹
  have hC₁ : 0 ≤ C₁ := sup'_norm_H_zero_mul_inv_nonneg H hb0
  set I₀ : ℝ := ∫ ω, ‖x₀ ω‖ ^ 2 ∂μ
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  set K₀ : ℝ := (C' + C₁) ^ 2 + I₀ + C₁ ^ 2 + B₁
  have hK₀ : 0 ≤ K₀ := add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) hI₀) (sq_nonneg _)) hB₁
  refine ⟨4 * Cν * Real.sqrt K₀, mul_nonneg (mul_nonneg (by norm_num) hCν.le) (Real.sqrt_nonneg _),
    fun n ↦ ?_⟩
  have hM_sq_int :=
    (memLp_poissonMartingale hU hH (skmStep b) hx₀_L2 hY_ae he₁_L2 n).integrable_norm_pow
      (by norm_num)
  have hx₀_sq_int : Integrable (fun ω ↦ ‖x₀ ω‖ ^ 2) μ := hx₀_L2.integrable_norm_pow (by norm_num)
  have hS_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) 2 μ :=
    memLp_finsetSum (Finset.Icc 1 n) fun k hk ↦
      (he₁_L2 k (Finset.mem_Icc.mp hk).1).norm.const_mul _
  have hS_sq_int : Integrable (fun ω ↦ (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2) μ := by
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (skmStep_nonneg b k) (norm_nonneg _))] using
      hS_L2.integrable_norm_pow (by norm_num)
  set A : ℝ := C' + C₁ * tauClock (skmStep b) n
  have hrhs_int : Integrable (fun ω ↦
      16 * Cν ^ 2 * (A ^ 2 + ‖x₀ ω‖ ^ 2 +
        (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2)) μ :=
    (((integrable_const _).add hx₀_sq_int).add hS_sq_int).const_mul _
  have hint_mono := integral_mono hM_sq_int hrhs_int fun ω ↦ by
    have hM := norm_poissonMartingale_succ_le hU.isStochasticMatrix
      (poissonLift H hU.deviationMatrix) (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq n ω
    have hsup := Finset.sup'_le Finset.univ_nonempty
      (fun y : Y ↦ ‖poissonLift H hU.deviationMatrix
        (skmIterate H (skmStep b) Y_seq e₁ x₀ n ω) y‖) fun y _ ↦ hgrowth _ y
    have hx_bd := norm_skmIterate_le_add_tauClock hH hb0 Y_seq e₁ x₀ n ω
    set D : ℝ := ∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖
    have hsum_le : C' + ‖skmIterate H (skmStep b) Y_seq e₁ x₀ n ω‖ ≤ A + ‖x₀ ω‖ + D := by
      dsimp only [A, D, C₁]; linarith
    have hM_bd : ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω‖ ≤
        2 * Cν * (A + ‖x₀ ω‖ + D) :=
      hM.trans ((mul_le_mul_of_nonneg_left
        (hsup.trans (mul_le_mul_of_nonneg_left hsum_le hCν.le)) (by norm_num)).trans_eq
        (by ring))
    have hsq2 : (A + ‖x₀ ω‖ + D) ^ 2 ≤ 4 * (A ^ 2 + ‖x₀ ω‖ ^ 2 + D ^ 2) := by
      nlinarith [sq_nonneg (A - ‖x₀ ω‖), sq_nonneg (A - D), sq_nonneg (‖x₀ ω‖ - D)]
    calc ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
            (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω‖ ^ 2
        ≤ (2 * Cν * (A + ‖x₀ ω‖ + D)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM_bd 2
      _ = 4 * Cν ^ 2 * (A + ‖x₀ ω‖ + D) ^ 2 := by ring
      _ ≤ 4 * Cν ^ 2 * (4 * (A ^ 2 + ‖x₀ ω‖ ^ 2 + D ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = 16 * Cν ^ 2 * (A ^ 2 + ‖x₀ ω‖ ^ 2 + D ^ 2) := by ring
  have hrhs_eq : ∫ ω, 16 * Cν ^ 2 * (A ^ 2 + ‖x₀ ω‖ ^ 2 +
        (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2) ∂μ =
      16 * Cν ^ 2 * (A ^ 2 + I₀ +
        ∫ ω, (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2 ∂μ) := by
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ A ^ 2 + ‖x₀ ω‖ ^ 2)
        ((integrable_const (A ^ 2)).add hx₀_sq_int) hS_sq_int,
      integral_add (f := fun _ ↦ A ^ 2) (integrable_const (A ^ 2)) hx₀_sq_int,
      integral_const, probReal_univ, one_smul]
  have hτ : 0 ≤ tauClock (skmStep b) n :=
    tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n
  have hsum_bd : A ^ 2 + I₀ + ∫ ω, (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2 ∂μ ≤
      K₀ * (1 + tauClock (skmStep b) n) ^ 2 := by
    have hAsq : A ^ 2 ≤ (C' + C₁) ^ 2 * (1 + tauClock (skmStep b) n) ^ 2 := by
      have hAnn : 0 ≤ A := add_nonneg hC' (mul_nonneg hC₁ hτ)
      have hA : A ≤ (C' + C₁) * (1 + tauClock (skmStep b) n) := by dsimp only [A]; nlinarith
      simpa only [mul_pow] using pow_le_pow_left₀ hAnn hA 2
    have h1τ : 1 ≤ (1 + tauClock (skmStep b) n) ^ 2 := by nlinarith
    have hτ_le : tauClock (skmStep b) n ≤ (1 + tauClock (skmStep b) n) ^ 2 := by nlinarith
    have hB_le : ∫ ω, (∑ k ∈ Finset.Icc 1 n, skmStep b k * ‖e₁ k ω‖) ^ 2 ∂μ ≤
        B₁ * (1 + tauClock (skmStep b) n) ^ 2 :=
      (hB₁_bd n).trans (mul_le_mul_of_nonneg_left hτ_le hB₁)
    dsimp only [K₀]; nlinarith
  have hC_sq : (4 * Cν * Real.sqrt K₀) ^ 2 = 16 * Cν ^ 2 * K₀ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK₀]; ring
  rw [hC_sq]
  exact (hint_mono.trans_eq hrhs_eq).trans
    ((mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring))

/-- Second-moment `τ_n^2` bound `E[‖M_{n+1}‖^2] ≤ C^2 τ_n^2` for `n ≥ 1`
(`eq: M second moment bound`). -/
theorem integral_norm_poissonMartingale_sq_le {E Y Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Matrix Y Y ℝ} (hU : P.IsUnichain)
    {H : E → Y → E} (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n ≥ 1,
      ∫ ω, ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω‖ ^ 2 ∂μ ≤
        C ^ 2 * tauClock (skmStep b) n ^ 2 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := integral_norm_poissonMartingale_sq_le_one_add_tauClock
    hU hH hb45 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  refine ⟨C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1),
    mul_nonneg hC₀ (tauClock_one_inv_add_one_nonneg hb0), fun n hn ↦ ?_⟩
  have hτ : 0 ≤ tauClock (skmStep b) n :=
    tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n
  have hle : C₀ * (1 + tauClock (skmStep b) n) ≤
      C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1) * tauClock (skmStep b) n :=
    (mul_le_mul_of_nonneg_left (one_add_tauClock_le_mul_tauClock hb0 hn) hC₀).trans_eq (by ring)
  have hsq : C₀ ^ 2 * (1 + tauClock (skmStep b) n) ^ 2 ≤
      (C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1)) ^ 2 * tauClock (skmStep b) n ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hC₀ (by linarith)) hle 2
  exact (hbd n).trans hsq

/-- Euclidean `ℓ₂` second-moment `1 + τ_n` bound `E[‖toEuclidean E (M_{n+1})‖^2] ≤ C^2 (1 +
τ_n)^2` for all `n : ℕ` (`eq: M second moment bound`). -/
theorem integral_toEuclidean_norm_poissonMartingale_sq_le_one_add_tauClock {E Y Ω : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ∫ ω, ‖toEuclidean E (poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω)‖ ^ 2 ∂μ ≤
        C ^ 2 * (1 + tauClock (skmStep b) n) ^ 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := integral_norm_poissonMartingale_sq_le_one_add_tauClock
    hU hH hb45 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  set T := (toEuclidean E).toContinuousLinearMap
  refine ⟨‖T‖ * C₀, mul_nonneg (norm_nonneg T) hC₀, fun n ↦ ?_⟩
  have hM_L2 := memLp_poissonMartingale hU hH (skmStep b) hx₀_L2 hY_ae he₁_L2 n
  have hM_sq_int := hM_L2.integrable_norm_pow (by norm_num)
  have hTM_sq_int := (T.comp_memLp' hM_L2).integrable_norm_pow (by norm_num)
  have hint_mono : ∫ ω, ‖toEuclidean E (poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω)‖ ^ 2 ∂μ ≤
      ‖T‖ ^ 2 * ∫ ω, ‖poissonMartingale P (poissonLift H hU.deviationMatrix)
        (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hTM_sq_int (hM_sq_int.const_mul (‖T‖ ^ 2)) fun ω ↦ ?_
    have hle := T.le_opNorm (poissonMartingale P (poissonLift H hU.deviationMatrix)
      (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω)
    simpa only [T, ContinuousLinearEquiv.coe_coe, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact hint_mono.trans ((mul_le_mul_of_nonneg_left (hbd n) (sq_nonneg _)).trans_eq (by ring))

/-- Euclidean `ℓ₂` second-moment `τ_n^2` bound `E[‖toEuclidean E (M_{n+1})‖^2] ≤ C^2 τ_n^2`
for `n ≥ 1` (`eq: M second moment bound`). -/
theorem integral_toEuclidean_norm_poissonMartingale_sq_le {E Y Ω : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Matrix Y Y ℝ} (hU : P.IsUnichain) {H : E → Y → E}
    (hH : ∀ x x' y, ‖H x y - H x' y‖ ≤ ‖x - x'‖) {b : ℝ} (hb45 : 4 / 5 < b)
    (Y_seq : ℕ → Ω → Y) (e₁ : ℕ → Ω → E) (x₀ : Ω → E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx₀_L2 : MemLp x₀ 2 μ) (hY_ae : ∀ n, AEMeasurable (Y_seq (n + 1)) μ)
    (he₁_L2 : ∀ n ≥ 1, MemLp (e₁ n) 2 μ)
    (he₁_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖e₁ n ω‖ ^ 2 ∂μ ≤ C / (n : ℝ)) :
    ∃ C ≥ 0, ∀ n ≥ 1,
      ∫ ω, ‖toEuclidean E (poissonMartingale P (poissonLift H hU.deviationMatrix)
          (skmIterate H (skmStep b) Y_seq e₁ x₀) Y_seq (n + 1) ω)‖ ^ 2 ∂μ ≤
        C ^ 2 * tauClock (skmStep b) n ^ 2 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := integral_toEuclidean_norm_poissonMartingale_sq_le_one_add_tauClock
    hU hH hb45 Y_seq e₁ x₀ hx₀_L2 hY_ae he₁_L2 he₁_sq
  refine ⟨C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1),
    mul_nonneg hC₀ (tauClock_one_inv_add_one_nonneg hb0), fun n hn ↦ ?_⟩
  have hτ : 0 ≤ tauClock (skmStep b) n :=
    tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one hb0.le) n
  have hle : C₀ * (1 + tauClock (skmStep b) n) ≤
      C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1) * tauClock (skmStep b) n :=
    (mul_le_mul_of_nonneg_left (one_add_tauClock_le_mul_tauClock hb0 hn) hC₀).trans_eq (by ring)
  have hsq : C₀ ^ 2 * (1 + tauClock (skmStep b) n) ^ 2 ≤
      (C₀ * ((tauClock (skmStep b) 1)⁻¹ + 1)) ^ 2 * tauClock (skmStep b) n ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hC₀ (by linarith)) hle 2
  exact (hbd n).trans hsq

end PathwiseAndMomentBounds

end Papers.arxiv_2409_19546

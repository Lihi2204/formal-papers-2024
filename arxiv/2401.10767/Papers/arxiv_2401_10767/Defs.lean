module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v1,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definitions for Nonautonomous Linear Delay Difference Equations

Core phase space `DelayPhaseSpace`, solution segments, linear delay operators `delayFunctional`,
forward recursion `solveDelayFrom`, two-parameter evolution operators `delayEvolOp`, shadowing
(`IsDelayShadowable`), exponential dichotomy (`HasDelayExponentialDichotomy`), and stable
subspaces `delayStableSubspace` for nonautonomous linear difference equations with finite delays
(Section 2 of Backes, Dragičević, and Pituk, `arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».DelayIndex`: discrete delay window `[-r, 0] ∩ ℤ`.
* `Papers.«arxiv-2401.10767».DelayPhaseSpace`: Banach space `ℬ_r` of functions `[-r, 0] ∩ ℤ → X`
  with supremum norm.
* `Papers.«arxiv-2401.10767».delaySegment`: solution segment `x_n ∈ ℬ_r`.
* `Papers.«arxiv-2401.10767».delayFunctional`: bounded linear operator `L_n : ℬ_r →L[𝕜] X`.
* `Papers.«arxiv-2401.10767».IsDelaySol`, `Papers.«arxiv-2401.10767».IsNonhomDelaySol`:
  homogeneous and nonhomogeneous delay difference equations.
* `Papers.«arxiv-2401.10767».solveDelayFrom`, `Papers.«arxiv-2401.10767».delayEvolOp`: unique
  forward solution and two-parameter evolution operator `T(n, m)`.
* `Papers.«arxiv-2401.10767».IsDelayShadowable`: positive shadowing property on `ℤ⁺₀`.
* `Papers.«arxiv-2401.10767».HasDelayExponentialDichotomy`: exponential dichotomy on `ℤ⁺₀`.
* `Papers.«arxiv-2401.10767».delayStableSubspace`: stable subspace `𝒮(m)` at time `m`.

## Source correspondence

* `main.tex` (Section 2, `\label{nefd}`):
  - Eq. `\eqref{nef}`, `\eqref{LDE}`: `delayFunctional`, `IsDelaySol`.
  - Eq. `\eqref{unibdd}`, `\eqref{funibdd}`: `HasUniformCoeffBound`, `norm_delayFunctional_le`.
  - Eq. `\eqref{ev1}`, `\eqref{ev2}`, `\eqref{ev3}`: `delayEvolOp_self`, `delayEvolOp_comp`,
    `norm_delayEvolOp_le`.
  - Definition `\ref{shadow}`: `IsDelayShadowable`.
  - Definition `\ref{ed}`: `HasDelayExponentialDichotomy`.
  - Stable subspace `𝒮(m)`: `delayStableSubspace`.
-/

public section

open Filter Set

namespace Papers.arxiv_2401_10767

/-- Discrete delay index set `[-r, 0] ∩ ℤ` for maximum delay `r : ℕ`. -/
abbrev DelayIndex (r : ℕ) : Type := Set.Icc (-(r : ℤ)) 0

/-- Embed `j : Fin (r + 1)` as `-j ∈ [-r, 0] ∩ ℤ`. -/
def negDelayIdx {r : ℕ} (j : Fin (r + 1)) : DelayIndex r :=
  ⟨-(j : ℤ), by omega, by omega⟩

@[simp]
lemma negDelayIdx_coe {r : ℕ} (j : Fin (r + 1)) :
    (negDelayIdx j : ℤ) = -(j : ℤ) := by
  unfold negDelayIdx
  rfl

/-- Zero delay index `0 ∈ [-r, 0] ∩ ℤ`. -/
def zeroDelayIdx (r : ℕ) : DelayIndex r := ⟨0, by omega, le_rfl⟩

@[simp]
lemma zeroDelayIdx_coe (r : ℕ) : (zeroDelayIdx r : ℤ) = 0 := by
  unfold zeroDelayIdx
  rfl

/-- Phase space `ℬ_r` of functions `[-r, 0] ∩ ℤ → X` endowed with the maximum norm. -/
abbrev DelayPhaseSpace (X : Type*) (r : ℕ) : Type _ := DelayIndex r → X

/-- Solution segment `x_n ∈ ℬ_r` defined by `x_n(θ) = x(n + θ)` for `θ ∈ [-r, 0] ∩ ℤ`. -/
def delaySegment {X : Type*} (r : ℕ) (x : ℤ → X) (n : ℕ) : DelayPhaseSpace X r :=
  fun θ => x ((n : ℤ) + θ.1)

@[simp]
lemma delaySegment_apply {X : Type*} (r : ℕ) (x : ℤ → X) (n : ℕ) (θ : DelayIndex r) :
    delaySegment r x n θ = x ((n : ℤ) + θ.1) := by
  unfold delaySegment
  rfl

lemma delaySegment_zero_idx {X : Type*} (r : ℕ) (x : ℤ → X) (n : ℕ) :
    delaySegment r x n (zeroDelayIdx r) = x n := by
  simp [delaySegment_apply]

lemma delaySegment_zero_func {X : Type*} [Zero X] (r n : ℕ) :
    delaySegment r (fun _ : ℤ => (0 : X)) n = 0 := by
  ext θ
  rfl

lemma delaySegment_add {X : Type*} [Add X] (r : ℕ) (x y : ℤ → X) (n : ℕ) :
    delaySegment r (x + y) n = delaySegment r x n + delaySegment r y n := by
  ext θ
  rfl

lemma delaySegment_sub {X : Type*} [Sub X] (r : ℕ) (x y : ℤ → X) (n : ℕ) :
    delaySegment r (x - y) n = delaySegment r x n - delaySegment r y n := by
  ext θ
  rfl

lemma delaySegment_smul {𝕜 X : Type*} [SMul 𝕜 X] (r : ℕ) (c : 𝕜) (x : ℤ → X) (n : ℕ) :
    delaySegment r (c • x) n = c • delaySegment r x n := by
  ext θ
  rfl

lemma delaySegment_neg {X : Type*} [Neg X] (r : ℕ) (x : ℤ → X) (n : ℕ) :
    delaySegment r (-x) n = -delaySegment r x n := by
  ext θ
  rfl

section Normed

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma norm_apply_le_norm_delaySegment (r : ℕ) (x : ℤ → X) (n : ℕ) (θ : DelayIndex r) :
    ‖x ((n : ℤ) + θ.1)‖ ≤ ‖delaySegment r x n‖ :=
  norm_le_pi_norm (delaySegment r x n) θ

lemma norm_le_norm_delaySegment (r : ℕ) (x : ℤ → X) (n : ℕ) :
    ‖x n‖ ≤ ‖delaySegment r x n‖ := by
  simpa using norm_apply_le_norm_delaySegment r x n (zeroDelayIdx r)

lemma norm_delaySegment_le {r : ℕ} {x : ℤ → X} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ θ : DelayIndex r, ‖x ((n : ℤ) + θ.1)‖ ≤ C) :
    ‖delaySegment r x n‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).mpr h

/-- Linear evaluation functional `L_n(φ) = ∑_{j=0}^r A_j(n) φ(-j)` on `ℬ_r`. -/
def delayFunctional {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (n : ℕ) :
    DelayPhaseSpace X r →L[𝕜] X :=
  ∑ j : Fin (r + 1), (A j n).comp (ContinuousLinearMap.proj (negDelayIdx j))

@[simp]
lemma delayFunctional_apply {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (n : ℕ)
    (φ : DelayPhaseSpace X r) :
    delayFunctional A n φ = ∑ j : Fin (r + 1), A j n (φ (negDelayIdx j)) := by
  simp [delayFunctional]

/-- Uniform operator bound `‖A_j(n)‖ ≤ K` with `1 ≤ K` for all `0 ≤ j ≤ r` and `n : ℕ`. -/
def HasUniformCoeffBound {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (j : Fin (r + 1)) (n : ℕ), ‖A j n‖ ≤ K

lemma hasUniformCoeffBound_def {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (K : ℝ) :
    HasUniformCoeffBound A K = (1 ≤ K ∧ ∀ (j : Fin (r + 1)) (n : ℕ), ‖A j n‖ ≤ K) := by
  unfold HasUniformCoeffBound
  rfl

lemma hasUniformCoeffBound_iff {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ} :
    HasUniformCoeffBound A K ↔ 1 ≤ K ∧ ∀ (j : Fin (r + 1)) (n : ℕ), ‖A j n‖ ≤ K :=
  Iff.rfl

/-- Norm bound `‖L_n‖ ≤ (r + 1) K` under uniform coefficient bounds. -/
theorem norm_delayFunctional_le {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) (n : ℕ) :
    ‖delayFunctional A n‖ ≤ ((r + 1 : ℕ) : ℝ) * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hA.1]) fun φ => ?_
  rw [delayFunctional_apply]
  calc ‖∑ j : Fin (r + 1), A j n (φ (negDelayIdx j))‖
      ≤ ∑ j : Fin (r + 1), ‖A j n (φ (negDelayIdx j))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (r + 1), K * ‖φ‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc ‖A j n (φ (negDelayIdx j))‖
            ≤ ‖A j n‖ * ‖φ (negDelayIdx j)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * ‖φ‖ :=
              mul_le_mul (hA.2 j n) (norm_le_pi_norm φ (negDelayIdx j))
                (norm_nonneg _) (by linarith [hA.1])
    _ = ((r + 1 : ℕ) : ℝ) * K * ‖φ‖ := by simp [Finset.sum_const, mul_assoc]

/-- Homogeneous delay difference equation `x(n + 1) = L_n(x_n)` for `n ≥ m`. -/
def IsDelaySol {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) (x : ℤ → X) : Prop :=
  ∀ n : ℕ, m ≤ n → x ((n : ℤ) + 1) = delayFunctional A n (delaySegment r x n)

lemma isDelaySol_def {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) (x : ℤ → X) :
    IsDelaySol A m x =
      (∀ n : ℕ, m ≤ n → x ((n : ℤ) + 1) = delayFunctional A n (delaySegment r x n)) := by
  unfold IsDelaySol
  rfl

lemma isDelaySol_iff {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {m : ℕ} {x : ℤ → X} :
    IsDelaySol A m x ↔
      ∀ n : ℕ, m ≤ n → x ((n : ℤ) + 1) = delayFunctional A n (delaySegment r x n) :=
  Iff.rfl

/-- Nonhomogeneous delay difference equation `x(n + 1) = L_n(x_n) + z(n)` for `n ≥ m`. -/
def IsNonhomDelaySol {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (z : ℕ → X)
    (m : ℕ) (x : ℤ → X) : Prop :=
  ∀ n : ℕ, m ≤ n → x ((n : ℤ) + 1) = delayFunctional A n (delaySegment r x n) + z n

lemma isNonhomDelaySol_def {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (z : ℕ → X)
    (m : ℕ) (x : ℤ → X) :
    IsNonhomDelaySol A z m x =
      (∀ n : ℕ, m ≤ n → x ((n : ℤ) + 1) = delayFunctional A n (delaySegment r x n) + z n) := by
  unfold IsNonhomDelaySol
  rfl

lemma isNonhomDelaySol_iff {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {z : ℕ → X}
    {m : ℕ} {x : ℤ → X} :
    IsNonhomDelaySol A z m x ↔
      ∀ n : ℕ, m ≤ n → x ((n : ℤ) + 1) = delayFunctional A n (delaySegment r x n) + z n :=
  Iff.rfl

lemma isDelaySol_iff_isNonhomDelaySol_zero {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X))
    (m : ℕ) (x : ℤ → X) :
    IsDelaySol A m x ↔ IsNonhomDelaySol A (fun _ => 0) m x := by
  simp [IsDelaySol, IsNonhomDelaySol]

/-- Linear solution operator `φ ↦ x(m + k)` for `k : ℕ`, built by simple recursion on `k`. -/
private def solveDelayStepCLM {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) :
    ℕ → (DelayPhaseSpace X r →L[𝕜] X)
  | 0 => ContinuousLinearMap.proj (zeroDelayIdx r)
  | k + 1 =>
      (delayFunctional A (m + k)).comp
        (ContinuousLinearMap.pi fun θ : DelayIndex r =>
          if h : (k : ℤ) + θ.1 ≤ 0 then
            ContinuousLinearMap.proj ⟨(k : ℤ) + θ.1, by have := θ.2.1; omega, h⟩
          else
            solveDelayStepCLM A m (((k : ℤ) + θ.1).toNat))
termination_by k => k
decreasing_by
  have hθ := θ.2.2
  omega

/-- Continuous linear map `φ ↦ x(idx)` for `idx : ℤ` (zero for `idx < m - r`). -/
private def solveDelayEvalCLM {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) (idx : ℤ) :
    DelayPhaseSpace X r →L[𝕜] X :=
  if hlt : idx < (m : ℤ) - (r : ℤ) then 0
  else if hle : idx ≤ (m : ℤ) then
    ContinuousLinearMap.proj ⟨idx - (m : ℤ), by omega, by omega⟩
  else
    solveDelayStepCLM A m ((idx - (m : ℤ)).toNat)

/-- Unique forward solution starting at `x_m = φ` (extended by `0` below `m - r`). -/
def solveDelayFrom {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ)
    (φ : DelayPhaseSpace X r) (idx : ℤ) : X :=
  solveDelayEvalCLM A m idx φ

lemma solveDelayFrom_initial {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ)
    (φ : DelayPhaseSpace X r) (θ : DelayIndex r) :
    solveDelayFrom A m φ ((m : ℤ) + θ.1) = φ θ := by
  have h1 : ¬ ((m : ℤ) + θ.1 < (m : ℤ) - (r : ℤ)) := by have := θ.2.1; omega
  have h2 : (m : ℤ) + θ.1 ≤ (m : ℤ) := by have := θ.2.2; omega
  unfold solveDelayFrom solveDelayEvalCLM
  rw [dite_eq_right h1, dite_eq_left h2]
  simp

@[simp]
lemma delaySegment_solveDelayFrom_self {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ)
    (φ : DelayPhaseSpace X r) :
    delaySegment r (solveDelayFrom A m φ) m = φ := by
  ext θ
  exact solveDelayFrom_initial A m φ θ

theorem solveDelayFrom_succ {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m n : ℕ)
    (hmn : m ≤ n) (φ : DelayPhaseSpace X r) :
    solveDelayFrom A m φ ((n : ℤ) + 1) =
      delayFunctional A n (delaySegment r (solveDelayFrom A m φ) n) := by
  have h1 : ¬ ((n : ℤ) + 1 < (m : ℤ) - (r : ℤ)) := by omega
  have h2 : ¬ ((n : ℤ) + 1 ≤ (m : ℤ)) := by omega
  have htoNat : ((n : ℤ) + 1 - (m : ℤ)).toNat = (n - m) + 1 := by omega
  have hmk : m + (n - m) = n := by omega
  unfold solveDelayFrom solveDelayEvalCLM
  rw [dite_eq_right h1, dite_eq_right h2, htoNat, solveDelayStepCLM, hmk]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  ext θ
  simp only [ContinuousLinearMap.pi_apply, delaySegment_apply]
  have hθ1 := θ.2.1
  have hθ2 := θ.2.2
  have h1' : ¬ ((n : ℤ) + θ.1 < (m : ℤ) - (r : ℤ)) := by omega
  rw [dite_eq_right h1']
  by_cases hle' : ((n - m : ℕ) : ℤ) + θ.1 ≤ 0
  · have h2' : (n : ℤ) + θ.1 ≤ (m : ℤ) := by omega
    rw [dite_eq_left hle', dite_eq_left h2']
    simp only [ContinuousLinearMap.proj_apply]
    congr 1
    ext
    simp only
    omega
  · have h2' : ¬ ((n : ℤ) + θ.1 ≤ (m : ℤ)) := by omega
    rw [dite_eq_right hle', dite_eq_right h2']
    have hidx_eq : (((n - m : ℕ) : ℤ) + θ.1).toNat = ((n : ℤ) + θ.1 - (m : ℤ)).toNat := by omega
    rw [hidx_eq]

theorem isDelaySol_solveDelayFrom {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ)
    (φ : DelayPhaseSpace X r) :
    IsDelaySol A m (solveDelayFrom A m φ) :=
  fun n hmn => solveDelayFrom_succ A m n hmn φ

theorem eq_solveDelayFrom_of_isDelaySol {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {m : ℕ}
    {x : ℤ → X} (hx : IsDelaySol A m x) {idx : ℤ} (hidx : (m : ℤ) - (r : ℤ) ≤ idx) :
    x idx = solveDelayFrom A m (delaySegment r x m) idx := by
  by_cases hle : idx ≤ (m : ℤ)
  · have hθ : idx - (m : ℤ) ∈ Set.Icc (-(r : ℤ)) 0 := ⟨by omega, by omega⟩
    have hidx' : idx = (m : ℤ) + (⟨idx - (m : ℤ), hθ⟩ : DelayIndex r).1 := by simp
    rw [hidx', solveDelayFrom_initial, delaySegment_apply]
  · push Not at hle
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, idx = (m : ℤ) + (k + 1 : ℕ) :=
      ⟨(idx - (m : ℤ) - 1).toNat, by omega⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk : (m : ℤ) + (k + 1 : ℕ) = ((m + k : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hk, hx (m + k) (by omega), solveDelayFrom_succ A m (m + k) (by omega)]
      congr 1
      ext θ
      simp only [delaySegment_apply]
      have hθ1 := θ.2.1
      have hθ2 := θ.2.2
      by_cases hle' : ((m + k : ℕ) : ℤ) + θ.1 ≤ (m : ℤ)
      · have hθ' : ((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ) ∈ Set.Icc (-(r : ℤ)) 0 :=
          ⟨by omega, by omega⟩
        have hrew : ((m + k : ℕ) : ℤ) + θ.1 =
            (m : ℤ) + (⟨((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ), hθ'⟩ : DelayIndex r).1 := by simp
        rw [hrew, solveDelayFrom_initial, delaySegment_apply]
      · push Not at hle'
        obtain ⟨j, hjlt, hj⟩ :
            ∃ j : ℕ, j < k ∧ ((m + k : ℕ) : ℤ) + θ.1 = (m : ℤ) + (j + 1 : ℕ) :=
          ⟨(((m + k : ℕ) : ℤ) + θ.1 - (m : ℤ) - 1).toNat, by omega, by omega⟩
        rw [hj]
        exact ih j hjlt (by omega) (by omega)

/-- Two-parameter evolution operator `T(n, m) : ℬ_r →L[𝕜] ℬ_r` mapping `φ ↦ x_n`, where `x` is
the forward solution starting at `x_m = φ` (when `n < m`, returns the segment of `solveDelayFrom`
at `n`, zero-padded below `m - r`). -/
def delayEvolOp {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (n m : ℕ) :
    DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r :=
  ContinuousLinearMap.pi fun θ : DelayIndex r => solveDelayEvalCLM A m ((n : ℤ) + θ.1)

lemma delayEvolOp_apply {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (n m : ℕ)
    (φ : DelayPhaseSpace X r) :
    delayEvolOp A n m φ = delaySegment r (solveDelayFrom A m φ) n := by
  ext θ
  rfl

/-- Identity property `T(m, m) = I`. -/
@[simp]
theorem delayEvolOp_self {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) :
    delayEvolOp A m m = ContinuousLinearMap.id 𝕜 (DelayPhaseSpace X r) := by
  ext φ θ
  rw [delayEvolOp_apply]
  exact solveDelayFrom_initial A m φ θ

/-- Semigroup/cocycle composition `T(n, m) = T(n, k) ∘ T(k, m)` for `m ≤ k ≤ n`. -/
theorem delayEvolOp_comp {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) {n k m : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (delayEvolOp A n k).comp (delayEvolOp A k m) = delayEvolOp A n m := by
  ext φ θ
  simp only [ContinuousLinearMap.comp_apply, delayEvolOp_apply, delaySegment_apply]
  have hsol : IsDelaySol A k (solveDelayFrom A m φ) :=
    fun j hjk => solveDelayFrom_succ A m j (hmk.trans hjk) φ
  have hθ := θ.2.1
  exact (eq_solveDelayFrom_of_isDelaySol hsol (by omega)).symm

lemma delayEvolOp_comp_apply {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) {n k m : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) (φ : DelayPhaseSpace X r) :
    delayEvolOp A n k (delayEvolOp A k m φ) = delayEvolOp A n m φ :=
  DFunLike.congr_fun (delayEvolOp_comp A hmk hkn) φ

theorem delayEvolOp_apply_of_isDelaySol {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {m n : ℕ}
    (hmn : m ≤ n) {x : ℤ → X} (hx : IsDelaySol A m x) :
    delayEvolOp A n m (delaySegment r x m) = delaySegment r x n := by
  ext θ
  simp only [delayEvolOp_apply, delaySegment_apply]
  have hθ := θ.2.1
  exact (eq_solveDelayFrom_of_isDelaySol hx (by omega)).symm

/-- Exponential growth bound `‖T(n, m)‖ ≤ exp(ω (n - m))` with `ω = log(M (1 + r))` for
`m ≤ n`. -/
theorem norm_delayEvolOp_le {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {K : ℝ}
    (hA : HasUniformCoeffBound A K) {n m : ℕ} (hmn : m ≤ n) :
    ‖delayEvolOp A n m‖ ≤
      Real.exp (Real.log (((r + 1 : ℕ) : ℝ) * K * (1 + (r : ℝ))) * ((n - m : ℕ) : ℝ)) := by
  set M : ℝ := ((r + 1 : ℕ) : ℝ) * K
  have hM1 : 1 ≤ M := by
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    nlinarith [hA.1]
  have hM0 : 0 ≤ M := by linarith
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hbase_pos : 0 < M * (1 + (r : ℝ)) := by positivity
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hbase_pos]
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hbase_pos.le _) fun φ => ?_
  have hstep : ∀ k : ℕ, ‖delayEvolOp A (m + k) m φ‖ ≤ M ^ k * ‖φ‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [delayEvolOp_apply]
      refine norm_delaySegment_le (mul_nonneg (pow_nonneg hM0 _) (norm_nonneg φ)) ?_
      intro θ
      have hθ1 := θ.2.1
      have hθ2 := θ.2.2
      by_cases h0 : θ.1 = 0
      · have hidx : ((m + (k + 1) : ℕ) : ℤ) + θ.1 = ((m + k : ℕ) : ℤ) + 1 := by push_cast; omega
        rw [hidx, solveDelayFrom_succ A m (m + k) (by omega) φ]
        calc ‖delayFunctional A (m + k) (delayEvolOp A (m + k) m φ)‖
            ≤ ‖delayFunctional A (m + k)‖ * ‖delayEvolOp A (m + k) m φ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * (M ^ k * ‖φ‖) :=
              mul_le_mul (norm_delayFunctional_le hA (m + k)) ih (norm_nonneg _) (by linarith)
          _ = M ^ (k + 1) * ‖φ‖ := by ring
      · have hθ' : θ.1 + 1 ∈ Set.Icc (-(r : ℤ)) 0 := ⟨by omega, by omega⟩
        have hidx : ((m + (k + 1) : ℕ) : ℤ) + θ.1 =
            ((m + k : ℕ) : ℤ) + (⟨θ.1 + 1, hθ'⟩ : DelayIndex r).1 := by push_cast; ring
        rw [hidx]
        calc ‖solveDelayFrom A m φ (((m + k : ℕ) : ℤ) + (⟨θ.1 + 1, hθ'⟩ : DelayIndex r).1)‖
            ≤ ‖delayEvolOp A (m + k) m φ‖ :=
              norm_apply_le_norm_delaySegment r (solveDelayFrom A m φ) (m + k) ⟨θ.1 + 1, hθ'⟩
          _ ≤ M ^ k * ‖φ‖ := ih
          _ = 1 * (M ^ k * ‖φ‖) := (one_mul _).symm
          _ ≤ M * (M ^ k * ‖φ‖) := mul_le_mul_of_nonneg_right hM1
              (mul_nonneg (pow_nonneg hM0 _) (norm_nonneg φ))
          _ = M ^ (k + 1) * ‖φ‖ := by ring
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨n - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  calc ‖delayEvolOp A (m + k) m φ‖
      ≤ M ^ k * ‖φ‖ := hstep k
    _ ≤ (M * (1 + (r : ℝ))) ^ k * ‖φ‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg φ)
        exact pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) (by linarith)) k

/-- Positive shadowing property on `ℤ⁺₀` for the nonautonomous finite-delay linear difference
equation. -/
def IsDelayShadowable {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℤ → X,
      (∀ n : ℕ, ‖y ((n : ℤ) + 1) - delayFunctional A n (delaySegment r y n)‖ ≤ δ) →
      ∃ x : ℤ → X, IsDelaySol A 0 x ∧
        ∀ n : ℕ, ‖delaySegment r x n - delaySegment r y n‖ ≤ ε

lemma isDelayShadowable_def {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) :
    IsDelayShadowable A =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℤ → X,
          (∀ n : ℕ, ‖y ((n : ℤ) + 1) - delayFunctional A n (delaySegment r y n)‖ ≤ δ) →
          ∃ x : ℤ → X, IsDelaySol A 0 x ∧
            ∀ n : ℕ, ‖delaySegment r x n - delaySegment r y n‖ ≤ ε) := by
  unfold IsDelayShadowable
  rfl

lemma isDelayShadowable_iff {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} :
    IsDelayShadowable A ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℤ → X,
          (∀ n : ℕ, ‖y ((n : ℤ) + 1) - delayFunctional A n (delaySegment r y n)‖ ≤ δ) →
          ∃ x : ℤ → X, IsDelaySol A 0 x ∧
            ∀ n : ℕ, ‖delaySegment r x n - delaySegment r y n‖ ≤ ε :=
  Iff.rfl

/-- Exponential dichotomy on `ℤ⁺₀` for the nonautonomous finite-delay linear difference
equation. -/
def HasDelayExponentialDichotomy {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) : Prop :=
  ∃ (P : ℕ → (DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r))
    (Uinv : ℕ → ℕ → (DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r))
    (D lam : ℝ),
    0 < D ∧ 0 < lam ∧
    (∀ n : ℕ, P n * P n = P n) ∧
    (∀ n m : ℕ, m ≤ n → P n * delayEvolOp A n m = delayEvolOp A n m * P m) ∧
    (∀ n m : ℕ, m ≤ n →
      Set.BijOn (delayEvolOp A n m)
        (LinearMap.ker (P m).toLinearMap)
        (LinearMap.ker (P n).toLinearMap)) ∧
    (∀ n m : ℕ, n ≤ m → ∀ φ : DelayPhaseSpace X r,
      Uinv n m φ ∈ LinearMap.ker (P n).toLinearMap ∧
      delayEvolOp A m n (Uinv n m φ) = (1 - P m) φ ∧
      (φ ∈ LinearMap.ker (P n).toLinearMap → Uinv n m (delayEvolOp A m n φ) = φ)) ∧
    (∀ n m : ℕ, m ≤ n → ‖delayEvolOp A n m * P m‖ ≤ D * Real.exp (-lam * ((n - m : ℕ) : ℝ))) ∧
    (∀ n m : ℕ, n ≤ m → ‖Uinv n m * (1 - P m)‖ ≤ D * Real.exp (-lam * ((m - n : ℕ) : ℝ)))

lemma hasDelayExponentialDichotomy_def {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) :
    HasDelayExponentialDichotomy A =
      (∃ (P : ℕ → (DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r))
        (Uinv : ℕ → ℕ → (DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r))
        (D lam : ℝ),
        0 < D ∧ 0 < lam ∧
        (∀ n : ℕ, P n * P n = P n) ∧
        (∀ n m : ℕ, m ≤ n → P n * delayEvolOp A n m = delayEvolOp A n m * P m) ∧
        (∀ n m : ℕ, m ≤ n →
          Set.BijOn (delayEvolOp A n m)
            (LinearMap.ker (P m).toLinearMap)
            (LinearMap.ker (P n).toLinearMap)) ∧
        (∀ n m : ℕ, n ≤ m → ∀ φ : DelayPhaseSpace X r,
          Uinv n m φ ∈ LinearMap.ker (P n).toLinearMap ∧
          delayEvolOp A m n (Uinv n m φ) = (1 - P m) φ ∧
          (φ ∈ LinearMap.ker (P n).toLinearMap → Uinv n m (delayEvolOp A m n φ) = φ)) ∧
        (∀ n m : ℕ, m ≤ n → ‖delayEvolOp A n m * P m‖ ≤ D * Real.exp (-lam * ((n - m : ℕ) : ℝ))) ∧
        (∀ n m : ℕ, n ≤ m →
          ‖Uinv n m * (1 - P m)‖ ≤ D * Real.exp (-lam * ((m - n : ℕ) : ℝ)))) := by
  unfold HasDelayExponentialDichotomy
  rfl

lemma hasDelayExponentialDichotomy_iff {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} :
    HasDelayExponentialDichotomy A ↔
      ∃ (P : ℕ → (DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r))
        (Uinv : ℕ → ℕ → (DelayPhaseSpace X r →L[𝕜] DelayPhaseSpace X r))
        (D lam : ℝ),
        0 < D ∧ 0 < lam ∧
        (∀ n : ℕ, P n * P n = P n) ∧
        (∀ n m : ℕ, m ≤ n → P n * delayEvolOp A n m = delayEvolOp A n m * P m) ∧
        (∀ n m : ℕ, m ≤ n →
          Set.BijOn (delayEvolOp A n m)
            (LinearMap.ker (P m).toLinearMap)
            (LinearMap.ker (P n).toLinearMap)) ∧
        (∀ n m : ℕ, n ≤ m → ∀ φ : DelayPhaseSpace X r,
          Uinv n m φ ∈ LinearMap.ker (P n).toLinearMap ∧
          delayEvolOp A m n (Uinv n m φ) = (1 - P m) φ ∧
          (φ ∈ LinearMap.ker (P n).toLinearMap → Uinv n m (delayEvolOp A m n φ) = φ)) ∧
        (∀ n m : ℕ, m ≤ n → ‖delayEvolOp A n m * P m‖ ≤ D * Real.exp (-lam * ((n - m : ℕ) : ℝ))) ∧
        (∀ n m : ℕ, n ≤ m →
          ‖Uinv n m * (1 - P m)‖ ≤ D * Real.exp (-lam * ((m - n : ℕ) : ℝ))) :=
  Iff.rfl

/-- Stable subspace `𝒮(m) = { φ ∈ ℬ_r : sup_{n ≥ m} ‖T(n, m) φ‖ < ∞ }` at time `m ∈ ℤ⁺₀`. -/
def delayStableSubspace {r : ℕ} (A : Fin (r + 1) → ℕ → (X →L[𝕜] X)) (m : ℕ) :
    Submodule 𝕜 (DelayPhaseSpace X r) where
  carrier := { φ | BddAbove (Set.range fun k : ℕ => ‖delayEvolOp A (m + k) m φ‖) }
  zero_mem' := ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩
  add_mem' := by
    rintro φ ψ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [map_add]
    exact (norm_add_le _ _).trans
      (add_le_add (hC₁ ⟨k, rfl⟩) (hC₂ ⟨k, rfl⟩))
  smul_mem' := by
    rintro c φ ⟨C, hC⟩
    refine ⟨‖c‖ * C, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (norm_nonneg c)

lemma mem_delayStableSubspace_iff {r : ℕ} {A : Fin (r + 1) → ℕ → (X →L[𝕜] X)} {m : ℕ}
    {φ : DelayPhaseSpace X r} :
    φ ∈ delayStableSubspace A m ↔
      BddAbove (Set.range fun k : ℕ => ‖delayEvolOp A (m + k) m φ‖) := Iff.rfl

end Normed

end Papers.arxiv_2401_10767

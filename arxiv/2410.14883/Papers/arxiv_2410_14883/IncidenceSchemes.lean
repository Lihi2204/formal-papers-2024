module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jesús Lopez-Herrero, Diana Taipe,
   "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", arXiv:2410.14883 (v3),
   https://arxiv.org/abs/2410.14883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14883.GeneratorBlocks
public import Papers.arxiv_2410_14883.OutbreakProcess
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Outbreak Incidence Schemes, Total Incidence, and Uniformization Invariance

Formalization of the block-matrix first-step linear systems, recursive computational schemes for
outbreak tail probabilities and factorial moments, total outbreak incidence descriptors (`E[L]`,
`Var[L]`, `SD[L]`), and uniformization clock-rate invariance from Section 3 of María Jesús
Lopez-Herrero and Diana Taipe, *Disease Incidence in a Stochastic SVIRS Model with Waning Immunity*
(`arXiv:2410.14883v3`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.14883».outbreakTailLevelVec`,
  `Papers.«arxiv-2410.14883».outbreakMomentLevelVec`,
  `Papers.«arxiv-2410.14883».outbreakTailLevelVec_firstStep_eq`,
  `Papers.«arxiv-2410.14883».outbreakMomentLevelVec_firstStep_eq`: infectious-level restriction
  vectors `x_i^k` and `m_i^k`, boundary identities on `k = 0` and `i = 0`, and block-matrix
  first-step systems `(\ref{pr3})` and `(\ref{momat})`.
* `Papers.«arxiv-2410.14883».tailForcingVec`, `Papers.«arxiv-2410.14883».tailProdAux`,
  `Papers.«arxiv-2410.14883».tailProd`, `Papers.«arxiv-2410.14883».tailProbScheme`,
  `Papers.«arxiv-2410.14883».outbreakTailLevelVec_succ_eq_unrolled`,
  `Papers.«arxiv-2410.14883».outbreakTailLevelVec_eq_tailProbScheme`,
  `Papers.«arxiv-2410.14883».outbreakTailProb_eq_tailProbScheme`,
  `Papers.«arxiv-2410.14883».outbreakTailLevelVec_nonneg_scheme`,
  `Papers.«arxiv-2410.14883».outbreakTailProb_eq_of_lt`: repaired recursive scheme for tail
  probabilities (repaired Theorem `\label{Teor1}`), M-matrix nonnegativity preservation, and
  uniformization-rate invariance of `outbreakTailProb` and `outbreakMassProb`.
* `Papers.«arxiv-2410.14883».momentForcingVec`, `Papers.«arxiv-2410.14883».momentElimVecAux`,
  `Papers.«arxiv-2410.14883».momentElimVec`, `Papers.«arxiv-2410.14883».factorialMomentStepAux`,
  `Papers.«arxiv-2410.14883».factorialMomentScheme`,
  `Papers.«arxiv-2410.14883».outbreakMomentLevelVec_forward_elim`,
  `Papers.«arxiv-2410.14883».outbreakMomentLevelVec_top_eq`,
  `Papers.«arxiv-2410.14883».outbreakMomentLevelVec_succ_eq`,
  `Papers.«arxiv-2410.14883».outbreakMomentLevelVec_eq_factorialMomentScheme`,
  `Papers.«arxiv-2410.14883».outbreakFactorialMoment_eq_factorialMomentScheme`,
  `Papers.«arxiv-2410.14883».outbreakFactorialMoment_eq_of_lt`,
  `Papers.«arxiv-2410.14883».outbreakPGF_eq_of_lt`: repaired Thomas / Schur-complement recursive
  scheme for factorial moments (repaired Theorem `\label{Tmo}`) and uniformization-rate invariance
  of `outbreakFactorialMoment` and `outbreakPGF` (for `‖z‖ ≤ 1`).
* `Papers.«arxiv-2410.14883».totalOutbreakInfections`,
  `Papers.«arxiv-2410.14883».totalOutbreakTailProb`,
  `Papers.«arxiv-2410.14883».totalOutbreakMassProb`,
  `Papers.«arxiv-2410.14883».totalOutbreakMean`,
  `Papers.«arxiv-2410.14883».totalOutbreakVar`, `Papers.«arxiv-2410.14883».totalOutbreakSD`,
  `Papers.«arxiv-2410.14883».benchmark_incidenceSchemes_witness`: total outbreak incidence
  `L = 1 + L_{(1,s₀,v₀)}` (`\ref{L1}`), expectation `E[L] = 1 + m_{x₀}^1`, variance
  `Var[L] = m_{x₀}^2 + m_{x₀}^1 - (m_{x₀}^1)^2`, uniformization invariance, and benchmark
  verification on `(2, default)` and `(100, benchmarkRates)`.

## Source correspondence

* `Eurocast24LH_DT.tex` (`arXiv:2410.14883v3`), Section 3:
  - Total outbreak incidence `L = 1 + L_{(1,s₀,v₀)}` and tail relation `(\ref{L1})`:
    `totalOutbreakInfections`, `totalOutbreakTailProb`, `totalOutbreakTailProb_eq`,
    `totalOutbreakMassProb`, `totalOutbreakMassProb_eq`, `totalOutbreakMean`,
    `totalOutbreakMean_eq_one_add`, `totalOutbreakVar`, `totalOutbreakVar_eq`, `totalOutbreakSD`.
  - Repaired Theorem `\label{Teor1}` (`(\ref{T1a})`–`(\ref{T1c})`, `(\ref{pr3})`):
    `outbreakTailLevelVec`, `outbreakTailLevelVec_firstStep_eq`, `tailForcingVec`, `tailProd`,
    `tailProbScheme`, `outbreakTailLevelVec_eq_tailProbScheme`,
    `outbreakTailProb_eq_tailProbScheme`.
  - Repaired Theorem `\label{Tmo}` (`(\ref{m0})`–`(\ref{mik})`, `(\ref{momat})`):
    `outbreakMomentLevelVec`, `outbreakMomentLevelVec_firstStep_eq`, `momentForcingVec`,
    `momentElimVec`, `factorialMomentScheme`, `outbreakMomentLevelVec_forward_elim`,
    `outbreakMomentLevelVec_top_eq`, `outbreakMomentLevelVec_succ_eq`,
    `outbreakMomentLevelVec_eq_factorialMomentScheme`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_14883

/-! ### 1. Level Vectors and Block-Matrix First-Step Systems -/

/-- Restriction of the outbreak tail probability `x_{(i,s,v)}^k` to infectious level `i`. -/
noncomputable def outbreakTailLevelVec (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (i : Fin (N + 1)) (k : ℕ) :
    SVIRSLevel N i → ℝ :=
  fun y ↦ outbreakTailProb N rates Λ hbound (levelToState i y) k

/-- Definitional expansion of `outbreakTailLevelVec`. -/
theorem outbreakTailLevelVec_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (i : Fin (N + 1)) (k : ℕ) :
    outbreakTailLevelVec N rates Λ hbound i k =
      fun y ↦ outbreakTailProb N rates Λ hbound (levelToState i y) k := rfl

/-- Coordinate evaluation of `outbreakTailLevelVec`. -/
@[simp, grind =]
theorem outbreakTailLevelVec_apply (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (k : ℕ) (y : SVIRSLevel N i) :
    outbreakTailLevelVec N rates Λ hbound i k y =
      outbreakTailProb N rates Λ hbound (levelToState i y) k := rfl

/-- Restriction of the outbreak factorial moment `m_{(i,s,v)}^k` to infectious level `i`. -/
noncomputable def outbreakMomentLevelVec (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (i : Fin (N + 1)) (k : ℕ) :
    SVIRSLevel N i → ℝ :=
  fun y ↦ outbreakFactorialMoment N rates Λ hbound (levelToState i y) k

/-- Definitional expansion of `outbreakMomentLevelVec`. -/
theorem outbreakMomentLevelVec_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (i : Fin (N + 1)) (k : ℕ) :
    outbreakMomentLevelVec N rates Λ hbound i k =
      fun y ↦ outbreakFactorialMoment N rates Λ hbound (levelToState i y) k := rfl

/-- Coordinate evaluation of `outbreakMomentLevelVec`. -/
@[simp, grind =]
theorem outbreakMomentLevelVec_apply (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (k : ℕ) (y : SVIRSLevel N i) :
    outbreakMomentLevelVec N rates Λ hbound i k y =
      outbreakFactorialMoment N rates Λ hbound (levelToState i y) k := rfl

/-- Order-zero tail probability level vector equals the all-ones vector. -/
theorem outbreakTailLevelVec_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (i : Fin (N + 1)) :
    outbreakTailLevelVec N rates Λ hbound i 0 = fun _ ↦ 1 := by
  ext y; rw [outbreakTailLevelVec_apply, outbreakTailProb_zero]

/-- Disease-free level `0` has zero tail probability vector for every positive order `k`. -/
theorem outbreakTailLevelVec_level_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {k : ℕ} (hk : 0 < k) :
    outbreakTailLevelVec N rates Λ hbound ⟨0, Nat.zero_lt_succ N⟩ k = 0 := by
  ext y; rw [outbreakTailLevelVec_apply, Pi.zero_apply]
  exact outbreakTailProb_of_i_eq_zero N rates Λ hbound (levelToState_i _ y) hk

/-- Order-zero factorial moment level vector equals the all-ones vector. -/
theorem outbreakMomentLevelVec_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (i : Fin (N + 1)) :
    outbreakMomentLevelVec N rates Λ hbound i 0 = fun _ ↦ 1 := by
  ext y; rw [outbreakMomentLevelVec_apply, outbreakFactorialMoment_zero]

/-- Disease-free level `0` has zero factorial moment vector for every positive order `k`. -/
theorem outbreakMomentLevelVec_level_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {k : ℕ} (hk : 0 < k) :
    outbreakMomentLevelVec N rates Λ hbound ⟨0, Nat.zero_lt_succ N⟩ k = 0 := by
  ext y; rw [outbreakMomentLevelVec_apply, Pi.zero_apply]
  exact outbreakFactorialMoment_of_i_eq_zero N rates Λ hbound (levelToState_i _ y) hk

private lemma dite_eq_dite_of_iff {α : Type*} [Zero α] {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) {f : P → α} {g : Q → α} (hfg : ∀ (hp : P) (hq : Q), f hp = g hq) :
    (if hp : P then f hp else 0) = (if hq : Q then g hq else 0) := by
  by_cases hp : P
  · have hq := h.mp hp; simp only [hp, ↓reduceDIte, hq, hfg hp hq]
  · have hq : ¬ Q := fun hq ↦ hp (h.mpr hq); simp only [hp, ↓reduceDIte, hq]

private lemma levelVec_firstStep_of_coord {N : ℕ} (rates : SVIRSRates)
    (i : Fin (N + 1)) (hi : 0 < i.1) (f g : SVIRSState N → ℝ)
    (hcoord : ∀ x : SVIRSState N, x.i = i.1 →
      -(rates.γ * x.i) * f ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ -
        (if hs : 0 < x.s then
          rates.ρ * x.s * f ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else 0) +
        sojournRate rates x * f x -
        (if hv : 0 < x.v then
          rates.θ * x.v * f ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else 0) -
        (if hr : x.i + x.s + x.v < N then
          rates.ε * x.r * f ⟨x.i, x.s + 1, x.v, by omega⟩ else 0) =
        (if hs : 0 < x.s then
          rates.β * x.i * x.s * g ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ else 0) +
        (if hv : 0 < x.v then
          rates.h * rates.β * x.i * x.v *
            g ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ else 0)) :
    -(levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ
        (fun y ↦ f (levelToState ⟨i.1 - 1, by omega⟩ y))) -
      levelBlock N rates i i *ᵥ (fun y ↦ f (levelToState i y)) =
      if hiN : i.1 < N then
        levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          (fun y ↦ g (levelToState ⟨i.1 + 1, by omega⟩ y))
      else 0 := by
  ext y
  let x := levelToState i y
  have hx_eq := hcoord x (levelToState_i i y)
  have hlow : (levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ
      (fun z ↦ f (levelToState ⟨i.1 - 1, by omega⟩ z))) y =
      (rates.γ * x.i) * f ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ := by
    rw [levelBlock_lower_mulVec_apply rates i hi]; congr 1
  have hdiag : (levelBlock N rates i i *ᵥ (fun z ↦ f (levelToState i z))) y =
      -sojournRate rates x * f x +
        (if hs : 0 < x.s then
          rates.ρ * x.s * f ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else 0) +
        (if hv : 0 < x.v then
          rates.θ * x.v * f ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else 0) +
        (if hr : x.i + x.s + x.v < N then
          rates.ε * x.r * f ⟨x.i, x.s + 1, x.v, by omega⟩ else 0) := by
    rw [levelBlock_diag_mulVec_apply rates i]
    have hiff : y.s + y.v < N - i.1 ↔ x.i + x.s + x.v < N := by
      simp only [x, levelToState_i, levelToState_s, levelToState_v]; omega
    have h1 : (if hs : 0 < y.s then (rates.ρ * y.s) *
        f (levelToState i ⟨y.s - 1, y.v + 1, by have := y.sum_le; omega⟩) else 0) =
        if hs : 0 < x.s then
          rates.ρ * x.s * f ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else 0 :=
      dite_eq_dite_of_iff Iff.rfl fun _ _ ↦ by
        congr 1
    have h2 : (if hv : 0 < y.v then (rates.θ * y.v) *
        f (levelToState i ⟨y.s + 1, y.v - 1, by have := y.sum_le; omega⟩) else 0) =
        if hv : 0 < x.v then
          rates.θ * x.v * f ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else 0 :=
      dite_eq_dite_of_iff Iff.rfl fun _ _ ↦ by
        congr 1
    have h3 : (if hr : y.s + y.v < N - i.1 then (rates.ε * (levelToState i y).r) *
        f (levelToState i ⟨y.s + 1, y.v, by omega⟩) else 0) =
        if hr : x.i + x.s + x.v < N then
          rates.ε * x.r * f ⟨x.i, x.s + 1, x.v, by omega⟩ else 0 :=
      dite_eq_dite_of_iff hiff fun _ _ ↦ by
        congr 1
    rw [h1, h2, h3]
  simp only [Pi.sub_apply, Pi.neg_apply, hlow, hdiag]
  by_cases hiN : i.1 < N
  · simp only [hiN, ↓reduceDIte]
    rw [levelBlock_upper_mulVec_apply rates i hiN]
    have ha : (if hs : 0 < y.s then (rates.β * i.1 * y.s) *
        g (levelToState ⟨i.1 + 1, by omega⟩ ⟨y.s - 1, y.v, by have := y.sum_le; dsimp only; omega⟩)
        else 0) =
        if hs : 0 < x.s then
          rates.β * x.i * x.s * g ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ else 0 :=
      dite_eq_dite_of_iff Iff.rfl fun _ _ ↦ by
        congr 1
    have hb : (if hv : 0 < y.v then (rates.h * rates.β * i.1 * y.v) *
        g (levelToState ⟨i.1 + 1, by omega⟩ ⟨y.s, y.v - 1, by have := y.sum_le; dsimp only; omega⟩)
        else 0) =
        if hv : 0 < x.v then
          rates.h * rates.β * x.i * x.v *
            g ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ else 0 :=
      dite_eq_dite_of_iff Iff.rfl fun _ _ ↦ by
        congr 1
    rw [ha, hb]; linarith
  · have hy0 : y.s = 0 ∧ y.v = 0 := by have := y.sum_le; have hi2 := i.2; omega
    have hxs : ¬ (0 < x.s) := by simp [x, hy0.1]
    have hxv : ¬ (0 < x.v) := by simp [x, hy0.2]
    have hxr : ¬ (x.i + x.s + x.v < N) := by simp [x]; omega
    simp only [dite_eq_right hxs, dite_eq_right hxv, dite_eq_right hxr, dite_eq_right hiN,
      add_zero, sub_zero, Pi.zero_apply] at hx_eq ⊢
    linarith

/-- Block-matrix first-step linear system for outbreak tail probabilities (`0 < i` and `1 ≤ k`).
-/
theorem outbreakTailLevelVec_firstStep_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (hi : 0 < i.1) {k : ℕ} (hk : 1 ≤ k) :
    -(levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ
        outbreakTailLevelVec N rates Λ hbound ⟨i.1 - 1, by omega⟩ k) -
      levelBlock N rates i i *ᵥ outbreakTailLevelVec N rates Λ hbound i k =
      if hiN : i.1 < N then
        levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          outbreakTailLevelVec N rates Λ hbound ⟨i.1 + 1, by omega⟩ (k - 1)
      else 0 :=
  levelVec_firstStep_of_coord rates i hi
    (fun x ↦ outbreakTailProb N rates Λ hbound x k)
    (fun x ↦ outbreakTailProb N rates Λ hbound x (k - 1))
    fun x hx ↦ outbreakTailProb_firstStep N rates Λ hbound (x := x) (hx ▸ hi) hk

/-- Block-matrix first-step linear system for outbreak factorial moments (`0 < i` and `1 ≤ k`). -/
theorem outbreakMomentLevelVec_firstStep_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (hi : 0 < i.1) {k : ℕ} (hk : 1 ≤ k) :
    -(levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ
        outbreakMomentLevelVec N rates Λ hbound ⟨i.1 - 1, by omega⟩ k) -
      levelBlock N rates i i *ᵥ outbreakMomentLevelVec N rates Λ hbound i k -
      (if hiN : i.1 < N then
        levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          outbreakMomentLevelVec N rates Λ hbound ⟨i.1 + 1, by omega⟩ k
      else 0) =
      if hiN : i.1 < N then
        (k : ℝ) • (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          outbreakMomentLevelVec N rates Λ hbound ⟨i.1 + 1, by omega⟩ (k - 1))
      else 0 := by
  have hbase := levelVec_firstStep_of_coord rates i hi
    (fun x ↦ outbreakFactorialMoment N rates Λ hbound x k)
    (fun x ↦ outbreakFactorialMoment N rates Λ hbound x k +
      (k : ℝ) * outbreakFactorialMoment N rates Λ hbound x (k - 1))
    fun x hx ↦ outbreakFactorialMoment_firstStep N rates Λ hbound (x := x) (hx ▸ hi) hk
  by_cases hiN : i.1 < N
  · simp only [hiN, ↓reduceDIte] at hbase ⊢
    let iSucc : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩
    let iPred : Fin (N + 1) := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.isLt⟩
    have hsplit :
        (fun y ↦ outbreakFactorialMoment N rates Λ hbound (levelToState iSucc y) k +
          (k : ℝ) * outbreakFactorialMoment N rates Λ hbound (levelToState iSucc y) (k - 1)) =
          outbreakMomentLevelVec N rates Λ hbound iSucc k +
          (k : ℝ) • outbreakMomentLevelVec N rates Λ hbound iSucc (k - 1) := rfl
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul] at hbase
    have hbase' :
        -(levelBlock N rates i iPred *ᵥ outbreakMomentLevelVec N rates Λ hbound iPred k) -
          levelBlock N rates i i *ᵥ outbreakMomentLevelVec N rates Λ hbound i k =
          levelBlock N rates i iSucc *ᵥ outbreakMomentLevelVec N rates Λ hbound iSucc k +
          (k : ℝ) • (levelBlock N rates i iSucc *ᵥ
            outbreakMomentLevelVec N rates Λ hbound iSucc (k - 1)) := hbase
    ext y
    have hy := congrFun hbase' y
    change (-(levelBlock N rates i iPred *ᵥ outbreakMomentLevelVec N rates Λ hbound iPred k)) y -
        (levelBlock N rates i i *ᵥ outbreakMomentLevelVec N rates Λ hbound i k) y -
        (levelBlock N rates i iSucc *ᵥ outbreakMomentLevelVec N rates Λ hbound iSucc k) y =
      ((k : ℝ) • (levelBlock N rates i iSucc *ᵥ
        outbreakMomentLevelVec N rates Λ hbound iSucc (k - 1))) y
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hy ⊢
    linarith
  · simp only [hiN, ↓reduceDIte] at hbase ⊢
    simpa [outbreakMomentLevelVec_def] using hbase

/-! ### 2. Repaired Recursive Scheme for Tail Probabilities -/

/-- Repaired right-hand forcing vector `d_m^k = (1 - δ_{m,N}) A_{m,m+1} x_{m+1}^{k-1}` for the
tail-probability block system. -/
noncomputable def tailForcingVec (N : ℕ) (rates : SVIRSRates)
    (xPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (m : Fin (N + 1)) :
    SVIRSLevel N m → ℝ :=
  if hm : m.1 < N then
    levelBlock N rates m ⟨m.1 + 1, by omega⟩ *ᵥ xPrev ⟨m.1 + 1, by omega⟩
  else 0

/-- Definitional expansion of `tailForcingVec`. -/
theorem tailForcingVec_def (N : ℕ) (rates : SVIRSRates)
    (xPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (m : Fin (N + 1)) :
    tailForcingVec N rates xPrev m =
      if hm : m.1 < N then
        levelBlock N rates m ⟨m.1 + 1, by omega⟩ *ᵥ xPrev ⟨m.1 + 1, by omega⟩
      else 0 := rfl

/-- Structural recursion helper for the descending matrix product
`∏_{j=m}^{m+d-1} A_{j+1,j} (-A_{j,j})⁻¹`. -/
noncomputable def tailProdAux (N : ℕ) (rates : SVIRSRates) (m : ℕ) (hm : m < N + 1) :
    ∀ (d : ℕ) (hd : m + d < N + 1),
      Matrix (SVIRSLevel N ⟨m + d, hd⟩) (SVIRSLevel N ⟨m, hm⟩) ℝ
  | 0, _ => 1
  | d + 1, hd =>
      (levelBlock N rates ⟨m + (d + 1), hd⟩ ⟨m + d, by omega⟩ *
        (-levelBlock N rates ⟨m + d, by omega⟩ ⟨m + d, by omega⟩)⁻¹) *
        tailProdAux N rates m hm d (by omega)

/-- Left-to-right descending matrix product `∏_{j=m}^{i-1} A_{j+1,j} (-A_{j,j})⁻¹` for `m ≤ i`. -/
noncomputable def tailProd (N : ℕ) (rates : SVIRSRates) (m i : Fin (N + 1))
    (hmi : m.1 ≤ i.1) : Matrix (SVIRSLevel N i) (SVIRSLevel N m) ℝ :=
  have hi_eq : (⟨m.1 + (i.1 - m.1), by omega⟩ : Fin (N + 1)) = i :=
    Fin.ext (by dsimp; omega)
  hi_eq ▸ tailProdAux N rates m.1 m.2 (i.1 - m.1) (by omega)

/-- Definitional expansion of `tailProd`. -/
theorem tailProd_def (N : ℕ) (rates : SVIRSRates) (m i : Fin (N + 1))
    (hmi : m.1 ≤ i.1) :
    tailProd N rates m i hmi =
      (Fin.ext (by dsimp; omega) :
        (⟨m.1 + (i.1 - m.1), by omega⟩ : Fin (N + 1)) = i) ▸
        tailProdAux N rates m.1 m.2 (i.1 - m.1) (by omega) := rfl

private lemma tailProd_add (N : ℕ) (rates : SVIRSRates) (m : Fin (N + 1))
    (d : ℕ) (hd : m.1 + d < N + 1) :
    tailProd N rates m ⟨m.1 + d, hd⟩ (Nat.le_add_right m.1 d) =
      tailProdAux N rates m.1 m.2 d hd := by
  have hsub : (⟨m.1 + d, hd⟩ : Fin (N + 1)).1 - m.1 = d := Nat.add_sub_cancel_left m.1 d
  rw [tailProd_def]
  generalize_proofs h1 h2 h3
  revert h1 h2 h3
  rw [hsub]
  intro h1 h2 h3
  rfl

/-- Empty-product identity `tailProd N rates i i hii = 1`. -/
@[simp]
theorem tailProd_self (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1)) (hii : i.1 ≤ i.1) :
    tailProd N rates i i hii = 1 :=
  tailProd_add N rates i 0 i.2

private lemma tailProd_mulVec_of_eq (N : ℕ) (rates : SVIRSRates)
    {m i : Fin (N + 1)} (h : m = i) (hmi : m.1 ≤ i.1)
    (v : SVIRSLevel N m → ℝ) (w : SVIRSLevel N i → ℝ)
    (hvw : ∀ x, v x = w (h ▸ x)) :
    tailProd N rates m i hmi *ᵥ v = w := by
  subst h
  have hv : v = w := funext hvw
  rw [tailProd_self, Matrix.one_mulVec, hv]

/-- Left-multiplication recurrence for `tailProd` from `j` to `j + 1`. -/
theorem tailProd_succ (N : ℕ) (rates : SVIRSRates) (m : Fin (N + 1))
    (j : ℕ) (hmj : m.1 ≤ j) (hj : j + 1 < N + 1) :
    tailProd N rates m ⟨j + 1, hj⟩ (Nat.le_succ_of_le hmj) =
      (levelBlock N rates ⟨j + 1, hj⟩ ⟨j, by omega⟩ *
        (-levelBlock N rates ⟨j, by omega⟩ ⟨j, by omega⟩)⁻¹) *
        tailProd N rates m ⟨j, by omega⟩ hmj := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  have hL :
      tailProd N rates m ⟨m.1 + d + 1, hj⟩ (Nat.le_succ_of_le (Nat.le_add_right m.1 d)) =
        tailProdAux N rates m.1 m.2 (d + 1) hj :=
    tailProd_add N rates m (d + 1) hj
  have hR :
      tailProd N rates m ⟨m.1 + d, by omega⟩ (Nat.le_add_right m.1 d) =
        tailProdAux N rates m.1 m.2 d (by omega) :=
    tailProd_add N rates m d (by omega)
  rw [hL, hR]
  rfl

/-- Repaired recursive scheme computing the tail-probability level vectors `x_i^k` from `x^{k-1}`.
-/
noncomputable def tailProbScheme (N : ℕ) (rates : SVIRSRates) :
    ℕ → ∀ i : Fin (N + 1), SVIRSLevel N i → ℝ
  | 0, _ => fun _ ↦ 1
  | k + 1, i =>
      if i.1 = 0 then 0
      else
        (-levelBlock N rates i i)⁻¹ *ᵥ
          ∑ m : Fin i.1,
            tailProd N rates
              ⟨m.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) i.isLt⟩
              i (Nat.succ_le_of_lt m.isLt) *ᵥ
              tailForcingVec N rates (tailProbScheme N rates k)
                ⟨m.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) i.isLt⟩

/-- Zero-order evaluation of `tailProbScheme`. -/
@[simp]
theorem tailProbScheme_zero (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1)) :
    tailProbScheme N rates 0 i = fun _ ↦ 1 := rfl

/-- Disease-free level evaluation of `tailProbScheme` at order `k + 1`. -/
theorem tailProbScheme_succ_zero (N : ℕ) (rates : SVIRSRates) (k : ℕ) (h0 : 0 < N + 1) :
    tailProbScheme N rates (k + 1) ⟨0, h0⟩ = 0 := rfl

/-- Explicit formula for `tailProbScheme` at order `k + 1` and infectious level `0 < i`. -/
theorem tailProbScheme_succ_of_pos (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (i : Fin (N + 1)) (hi : 0 < i.1) :
    tailProbScheme N rates (k + 1) i =
      (-levelBlock N rates i i)⁻¹ *ᵥ
        ∑ m : Fin i.1,
          tailProd N rates
            ⟨m.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) i.isLt⟩
            i (Nat.succ_le_of_lt m.isLt) *ᵥ
            tailForcingVec N rates (tailProbScheme N rates k)
              ⟨m.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) i.isLt⟩ :=
  ite_eq_right (by omega)

private lemma tailProbScheme_succ_one (N : ℕ) (rates : SVIRSRates) (k : ℕ) (h1 : 1 < N + 1) :
    tailProbScheme N rates (k + 1) ⟨1, h1⟩ =
      (-levelBlock N rates ⟨1, h1⟩ ⟨1, h1⟩)⁻¹ *ᵥ
        tailForcingVec N rates (tailProbScheme N rates k) ⟨1, h1⟩ := by
  rw [tailProbScheme_succ_of_pos N rates k ⟨1, h1⟩ Nat.zero_lt_one, Fin.sum_univ_one]
  have hfin :
      (⟨(0 : Fin 1).1 + 1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (0 : Fin 1).isLt) h1⟩ : Fin (N + 1)) =
        ⟨1, h1⟩ := rfl
  congr 1
  exact tailProd_mulVec_of_eq N rates hfin _ _ _ fun _ ↦ rfl

private lemma tailProbScheme_succ_step (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (i : Fin (N + 1)) (hi : 0 < i.1) (hiN : i.1 < N) :
    tailProbScheme N rates (k + 1) ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ =
      (-levelBlock N rates ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩
          ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩)⁻¹ *ᵥ
        (levelBlock N rates ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩ i *ᵥ tailProbScheme N rates (k + 1) i +
          tailForcingVec N rates (tailProbScheme N rates k)
            ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩) := by
  let iSucc : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hiN⟩
  rw [tailProbScheme_succ_of_pos N rates k iSucc (by simp [iSucc]),
    tailProbScheme_succ_of_pos N rates k i hi]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast :
      tailProd N rates
          ⟨(Fin.last i.1).1 + 1,
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.last i.1).isLt) iSucc.isLt⟩
          iSucc (Nat.succ_le_of_lt (Fin.last i.1).isLt) *ᵥ
        tailForcingVec N rates (tailProbScheme N rates k)
          ⟨(Fin.last i.1).1 + 1,
            Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.last i.1).isLt) iSucc.isLt⟩ =
        tailForcingVec N rates (tailProbScheme N rates k) iSucc := by
    have hfin :
        (⟨(Fin.last i.1).1 + 1,
          Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.last i.1).isLt) iSucc.isLt⟩ :
          Fin (N + 1)) = iSucc :=
      Fin.ext (by simp [iSucc])
    exact tailProd_mulVec_of_eq N rates hfin _ _ _ fun _ ↦ rfl
  have hprefix :
      (∑ m : Fin i.1,
        tailProd N rates
          ⟨m.castSucc.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.castSucc.isLt) iSucc.isLt⟩
          iSucc (Nat.succ_le_of_lt m.castSucc.isLt) *ᵥ
          tailForcingVec N rates (tailProbScheme N rates k)
            ⟨m.castSucc.1 + 1,
              Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.castSucc.isLt) iSucc.isLt⟩) =
        levelBlock N rates iSucc i *ᵥ
          ((-levelBlock N rates i i)⁻¹ *ᵥ
            ∑ m : Fin i.1,
              tailProd N rates
                ⟨m.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) i.isLt⟩
                i (Nat.succ_le_of_lt m.isLt) *ᵥ
                tailForcingVec N rates (tailProbScheme N rates k)
                  ⟨m.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) i.isLt⟩) := by
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_lt : m.1 + 1 < N + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) i.isLt
    have hsucc :
        tailProd N rates ⟨m.1 + 1, hm_lt⟩ iSucc (Nat.le_succ_of_le (Nat.succ_le_of_lt m.isLt)) =
          (levelBlock N rates iSucc i * (-levelBlock N rates i i)⁻¹) *
            tailProd N rates ⟨m.1 + 1, hm_lt⟩ i (Nat.succ_le_of_lt m.isLt) :=
      tailProd_succ N rates ⟨m.1 + 1, hm_lt⟩ i.1 (Nat.succ_le_of_lt m.isLt)
        (Nat.succ_lt_succ hiN)
    simp only [Fin.val_castSucc]
    rw [hsucc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hprefix, hlast]

private lemma eq_inv_mulVec_of_neg_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : IsUnit B) {u v : ι → ℝ} (h : -(B *ᵥ u) = v) :
    u = B⁻¹ *ᵥ (-v) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBu : B *ᵥ u = -v := neg_eq_iff_eq_neg.mp h
  calc u = (1 : Matrix ι ι ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
    _ = (B⁻¹ * B) *ᵥ u := by rw [Matrix.nonsing_inv_mul B hdet]
    _ = B⁻¹ *ᵥ (B *ᵥ u) := (Matrix.mulVec_mulVec u B⁻¹ B).symm
    _ = B⁻¹ *ᵥ (-v) := by rw [hBu]

private lemma eq_neg_inv_mulVec_of_neg_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : IsUnit B) {u v : ι → ℝ} (h : -(B *ᵥ u) = v) :
    u = -B⁻¹ *ᵥ v := by
  rw [eq_inv_mulVec_of_neg_mulVec_eq hB h, Matrix.mulVec_neg, Matrix.neg_mulVec]

/-- Direct one-step forward elimination identity for `outbreakTailLevelVec` (`0 < i` and `1 ≤ k`).
-/
theorem outbreakTailLevelVec_succ_eq_unrolled (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (hi : 0 < i.1) {k : ℕ} (hk : 1 ≤ k) :
    outbreakTailLevelVec N rates Λ hbound i k =
      (-levelBlock N rates i i)⁻¹ *ᵥ
        (levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ
          outbreakTailLevelVec N rates Λ hbound ⟨i.1 - 1, by omega⟩ k +
        tailForcingVec N rates
          (fun j ↦ outbreakTailLevelVec N rates Λ hbound j (k - 1)) i) := by
  have hstep := outbreakTailLevelVec_firstStep_eq N rates Λ hbound i hi hk
  rw [← tailForcingVec_def N rates (fun j ↦ outbreakTailLevelVec N rates Λ hbound j (k - 1)) i]
    at hstep
  have hneg :
      -((-levelBlock N rates i i) *ᵥ outbreakTailLevelVec N rates Λ hbound i k) =
        -(levelBlock N rates i ⟨i.1 - 1, by omega⟩ *ᵥ
          outbreakTailLevelVec N rates Λ hbound ⟨i.1 - 1, by omega⟩ k +
        tailForcingVec N rates
          (fun j ↦ outbreakTailLevelVec N rates Λ hbound j (k - 1)) i) := by
    rw [Matrix.neg_mulVec, neg_neg, ← hstep]
    ext y
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hres := eq_inv_mulVec_of_neg_mulVec_eq (isUnit_neg_levelBlock rates i hi) hneg
  rwa [neg_neg] at hres

/-- Repaired recursive scheme theorem for tail probabilities: `outbreakTailLevelVec` coincides
identically with `tailProbScheme` for all `k` and `i`. -/
theorem outbreakTailLevelVec_eq_tailProbScheme (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (k : ℕ) (i : Fin (N + 1)) :
    outbreakTailLevelVec N rates Λ hbound i k = tailProbScheme N rates k i := by
  induction k generalizing i with
  | zero =>
    rw [outbreakTailLevelVec_zero, tailProbScheme_zero]
  | succ k ih =>
    have hprev : (fun j ↦ outbreakTailLevelVec N rates Λ hbound j k) =
        tailProbScheme N rates k := funext ih
    rcases i with ⟨m, hm⟩
    induction m with
    | zero =>
      rw [outbreakTailLevelVec_level_zero N rates Λ hbound (Nat.zero_lt_succ k),
        tailProbScheme_succ_zero]
    | succ m ihm =>
      have hunroll := outbreakTailLevelVec_succ_eq_unrolled N rates Λ hbound
        ⟨m + 1, hm⟩ (Nat.zero_lt_succ m) (Nat.le_add_left 1 k)
      simp only [Nat.add_sub_cancel, hprev] at hunroll
      rcases m with _ | n
      · have h0 : outbreakTailLevelVec N rates Λ hbound ⟨0, Nat.zero_lt_succ N⟩ (k + 1) = 0 :=
          outbreakTailLevelVec_level_zero N rates Λ hbound (Nat.zero_lt_succ k)
        have hfin0 : (⟨(⟨0 + 1, hm⟩ : Fin (N + 1)).1 - 1, by omega⟩ : Fin (N + 1)) =
            ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext (by simp)
        rw [hfin0, h0, Matrix.mulVec_zero,
          zero_add (tailForcingVec N rates (tailProbScheme N rates k) ⟨0 + 1, hm⟩)] at hunroll
        rw [hunroll, tailProbScheme_succ_one]
      · let iCurr : Fin (N + 1) := ⟨n + 2, hm⟩
        let iPrev : Fin (N + 1) := ⟨n + 1, Nat.lt_of_succ_lt hm⟩
        have hstep := tailProbScheme_succ_step N rates k iPrev
          (Nat.zero_lt_succ n) (by dsimp [iPrev]; omega)
        have hi_pred : (⟨iCurr.1 - 1, by omega⟩ : Fin (N + 1)) = iPrev := rfl
        have hi_succ : (⟨iPrev.1 + 1, by omega⟩ : Fin (N + 1)) = iCurr := rfl
        change outbreakTailLevelVec N rates Λ hbound iCurr (k + 1) =
          tailProbScheme N rates (k + 1) iCurr
        rw [hi_pred] at hunroll
        rw [hi_succ] at hstep
        rw [hunroll, ihm (Nat.lt_of_succ_lt hm), hstep]

/-- Pointwise recursive scheme identity for `outbreakTailProb` at any state `x : SVIRSState N`
and order `k : ℕ`. -/
theorem outbreakTailProb_eq_tailProbScheme (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (x : SVIRSState N) (k : ℕ) :
    outbreakTailProb N rates Λ hbound x k =
      tailProbScheme N rates k ⟨x.i, by have := x.sum_le; omega⟩
        ⟨x.s, x.v, by have := x.sum_le; dsimp only; omega⟩ := by
  have hx : x = levelToState ⟨x.i, by have := x.sum_le; omega⟩
      ⟨x.s, x.v, by have := x.sum_le; dsimp only; omega⟩ := SVIRSState.ext rfl rfl rfl
  conv_lhs => rw [hx, ← outbreakTailLevelVec_apply]
  rw [outbreakTailLevelVec_eq_tailProbScheme]

private lemma mulVec_nonneg_of_nonneg {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} (hM : M.IsEntrywiseNonneg) {v : n → ℝ} (hv : ∀ j, 0 ≤ v j)
    (a : m) : 0 ≤ (M *ᵥ v) a :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM a j) (hv j)

private lemma isEntrywiseNonneg_tailProdAux (N : ℕ) (rates : SVIRSRates)
    (m : ℕ) (hm0 : 0 < m) (hm : m < N + 1) :
    ∀ (d : ℕ) (hd : m + d < N + 1), (tailProdAux N rates m hm d hd).IsEntrywiseNonneg
  | 0, _ => fun a b ↦ by
      change 0 ≤ (1 : Matrix _ _ ℝ) a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
  | d + 1, hd => by
      let j : Fin (N + 1) := ⟨m + d, by omega⟩
      have h1 : (levelBlock N rates ⟨m + (d + 1), hd⟩ j).IsEntrywiseNonneg :=
        isEntrywiseNonneg_levelBlock_of_ne rates (Fin.ne_of_val_ne (by dsimp [j]; omega))
      have h2 : (-(levelBlock N rates j j))⁻¹.IsEntrywiseNonneg :=
        isEntrywiseNonneg_inv_neg_levelBlock rates j (by dsimp [j]; omega)
      have h3 := isEntrywiseNonneg_tailProdAux N rates m hm0 hm d (by omega)
      exact (h1.mul h2).mul h3

private lemma isEntrywiseNonneg_tailProd (N : ℕ) (rates : SVIRSRates)
    (m i : Fin (N + 1)) (hm0 : 0 < m.1) (hmi : m.1 ≤ i.1) :
    (tailProd N rates m i hmi).IsEntrywiseNonneg := by
  rcases i with ⟨iVal, hiVal⟩
  dsimp at hmi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmi
  rw [tailProd_add]
  exact isEntrywiseNonneg_tailProdAux N rates m.1 hm0 m.2 d hiVal

/-- Entrywise nonnegativity of `tailProbScheme` via M-matrix inverse nonnegativity of `(-A_{i,i})⁻¹`
and nonnegativity of off-diagonal blocks `A_{j+1,j}` and `A_{m,m+1}`. -/
theorem tailProbScheme_nonneg (N : ℕ) (rates : SVIRSRates)
    (k : ℕ) (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    0 ≤ tailProbScheme N rates k i y := by
  induction k generalizing i y with
  | zero =>
    rw [tailProbScheme_zero]; exact zero_le_one
  | succ k ih =>
    rcases i with ⟨_ | iVal, hiVal⟩
    · rw [tailProbScheme_succ_zero]; exact le_rfl
    · let iPos : Fin (N + 1) := ⟨iVal + 1, hiVal⟩
      have hipos : 0 < iPos.1 := Nat.zero_lt_succ iVal
      rw [tailProbScheme_succ_of_pos N rates k iPos hipos]
      refine mulVec_nonneg_of_nonneg
        (isEntrywiseNonneg_inv_neg_levelBlock rates iPos hipos) ?_ y
      intro z
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun m _ ↦ ?_
      have hm_lt : m.1 + 1 < N + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt m.isLt) iPos.isLt
      refine mulVec_nonneg_of_nonneg
        (isEntrywiseNonneg_tailProd N rates ⟨m.1 + 1, hm_lt⟩ iPos
          (Nat.zero_lt_succ m.1) (Nat.succ_le_of_lt m.isLt))
        ?_ z
      intro w
      rw [tailForcingVec_def]
      split_ifs with hm
      · exact mulVec_nonneg_of_nonneg
          (isEntrywiseNonneg_levelBlock_of_ne rates (Fin.ne_of_val_ne (by dsimp only; omega)))
          (ih ⟨m.1 + 2, by dsimp only at hm; omega⟩) w
      · exact le_rfl

/-- Scheme-level nonnegativity of `outbreakTailLevelVec`. -/
theorem outbreakTailLevelVec_nonneg_scheme (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (k : ℕ) (y : SVIRSLevel N i) :
    0 ≤ outbreakTailLevelVec N rates Λ hbound i k y := by
  rw [outbreakTailLevelVec_eq_tailProbScheme]
  exact tailProbScheme_nonneg N rates k i y

/-- Invariance of `outbreakTailProb` with respect to the uniformization clock rate `Λ`. -/
theorem outbreakTailProb_eq_of_lt (N : ℕ) (rates : SVIRSRates) (Λ₁ Λ₂ : ℝ)
    (hbound₁ : ∀ x : SVIRSState N, sojournRate rates x < Λ₁)
    (hbound₂ : ∀ x : SVIRSState N, sojournRate rates x < Λ₂)
    (x : SVIRSState N) (k : ℕ) :
    outbreakTailProb N rates Λ₁ hbound₁ x k = outbreakTailProb N rates Λ₂ hbound₂ x k := by
  rw [outbreakTailProb_eq_tailProbScheme N rates Λ₁ hbound₁ x k,
    outbreakTailProb_eq_tailProbScheme N rates Λ₂ hbound₂ x k]

/-- Invariance of `outbreakMassProb` with respect to the uniformization clock rate `Λ`. -/
theorem outbreakMassProb_eq_of_lt (N : ℕ) (rates : SVIRSRates) (Λ₁ Λ₂ : ℝ)
    (hbound₁ : ∀ x : SVIRSState N, sojournRate rates x < Λ₁)
    (hbound₂ : ∀ x : SVIRSState N, sojournRate rates x < Λ₂)
    (x : SVIRSState N) (j : ℕ) :
    outbreakMassProb N rates Λ₁ hbound₁ x j = outbreakMassProb N rates Λ₂ hbound₂ x j := by
  rw [outbreakTailProb_succ_eq_sub, outbreakTailProb_succ_eq_sub,
    outbreakTailProb_eq_of_lt N rates Λ₁ Λ₂ hbound₁ hbound₂ x j,
    outbreakTailProb_eq_of_lt N rates Λ₁ Λ₂ hbound₁ hbound₂ x (j + 1)]

/-! ### 3. Repaired Thomas / Schur-Complement Scheme for Factorial Moments -/

/-- Right-hand forcing vector `D_i^k = (1 - δ_{i,N}) k A_{i,i+1} m_{i+1}^{k-1}` for the
factorial-moment block system. -/
noncomputable def momentForcingVec (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (mPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (i : Fin (N + 1)) :
    SVIRSLevel N i → ℝ :=
  if hiN : i.1 < N then
    (k : ℝ) • (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ mPrev ⟨i.1 + 1, by omega⟩)
  else 0

/-- Definitional expansion of `momentForcingVec`. -/
theorem momentForcingVec_def (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (mPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (i : Fin (N + 1)) :
    momentForcingVec N rates k mPrev i =
      if hiN : i.1 < N then
        (k : ℝ) • (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ mPrev ⟨i.1 + 1, by omega⟩)
      else 0 := rfl

/-- Structural recursion helper for the forward-elimination right-hand vector `C_i^k`. -/
noncomputable def momentElimVecAux (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (mPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) :
    ∀ m : ℕ, ∀ hm : m < N + 1, SVIRSLevel N ⟨m, hm⟩ → ℝ
  | 0, _ => 0
  | 1, hm => momentForcingVec N rates k mPrev ⟨1, hm⟩
  | m + 2, hm =>
      let iCurr : Fin (N + 1) := ⟨m + 2, hm⟩
      let iPrev : Fin (N + 1) := ⟨m + 1, Nat.lt_of_succ_lt hm⟩
      momentForcingVec N rates k mPrev iCurr -
        levelBlock N rates iCurr iPrev *ᵥ
          ((schurDiagBlock N rates iPrev)⁻¹ *ᵥ
            momentElimVecAux N rates k mPrev (m + 1) (Nat.lt_of_succ_lt hm))

/-- Forward-elimination right-hand vector `C_i^k` satisfying `C_1^k = D_1^k` and
`C_i^k = D_i^k - A_{i,i-1} (B_{i-1,i-1}⁻¹ C_{i-1}^k)` for `2 ≤ i`. -/
noncomputable def momentElimVec (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (mPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (i : Fin (N + 1)) :
    SVIRSLevel N i → ℝ :=
  momentElimVecAux N rates k mPrev i.1 i.2

/-- Definitional expansion of `momentElimVec`. -/
theorem momentElimVec_def (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (mPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (i : Fin (N + 1)) :
    momentElimVec N rates k mPrev i = momentElimVecAux N rates k mPrev i.1 i.2 := rfl

/-- Base evaluation of `momentElimVec` at level `1`: `C_1^k = D_1^k`. -/
@[simp]
theorem momentElimVec_one (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (mPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (hi : 1 < N + 1) :
    momentElimVec N rates k mPrev ⟨1, hi⟩ = momentForcingVec N rates k mPrev ⟨1, hi⟩ := rfl

/-- Step evaluation of `momentElimVec` at level `m + 2`. -/
@[simp]
theorem momentElimVec_add_two (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (mPrev : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) (m : ℕ) (hi : m + 2 < N + 1) :
    momentElimVec N rates k mPrev ⟨m + 2, hi⟩ =
      momentForcingVec N rates k mPrev ⟨m + 2, hi⟩ -
        levelBlock N rates ⟨m + 2, hi⟩ ⟨m + 1, by omega⟩ *ᵥ
          ((schurDiagBlock N rates ⟨m + 1, by omega⟩)⁻¹ *ᵥ
            momentElimVec N rates k mPrev ⟨m + 1, by omega⟩) := rfl

/-- Backward-substitution helper computing `m_i^k` from `C^k` at distance `d = N - i` from `N`.
-/
noncomputable def factorialMomentStepAux (N : ℕ) (rates : SVIRSRates)
    (C : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ) :
    ∀ (d : ℕ) (i : Fin (N + 1)), 0 < i.1 → i.1 + d = N → SVIRSLevel N i → ℝ
  | 0, i, _, _ => -(schurDiagBlock N rates i)⁻¹ *ᵥ C i
  | d + 1, i, _, hd =>
      -(schurDiagBlock N rates i)⁻¹ *ᵥ
        (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          factorialMomentStepAux N rates C d ⟨i.1 + 1, by omega⟩
            (Nat.zero_lt_succ i.1) (by dsimp; omega) +
          C i)

private lemma factorialMomentStepAux_congr (N : ℕ) (rates : SVIRSRates)
    (C : ∀ j : Fin (N + 1), SVIRSLevel N j → ℝ)
    {d₁ d₂ : ℕ} (hd_eq : d₁ = d₂) (i : Fin (N + 1)) (hi : 0 < i.1)
    (hd₁ : i.1 + d₁ = N) (hd₂ : i.1 + d₂ = N) :
    factorialMomentStepAux N rates C d₁ i hi hd₁ =
      factorialMomentStepAux N rates C d₂ i hi hd₂ := by
  subst hd_eq
  rfl

/-- Repaired Thomas / Schur-complement recursive scheme computing the factorial-moment level
vectors `m_i^k` from `m^{k-1}`. -/
noncomputable def factorialMomentScheme (N : ℕ) (rates : SVIRSRates) :
    ℕ → ∀ i : Fin (N + 1), SVIRSLevel N i → ℝ
  | 0, _ => fun _ ↦ 1
  | k + 1, i =>
      if hi : i.1 = 0 then 0
      else
        let C := momentElimVec N rates (k + 1) (factorialMomentScheme N rates k)
        factorialMomentStepAux N rates C (N - i.1) i (by omega) (by have := i.2; omega)

/-- Zero-order evaluation of `factorialMomentScheme`. -/
@[simp]
theorem factorialMomentScheme_zero (N : ℕ) (rates : SVIRSRates) (i : Fin (N + 1)) :
    factorialMomentScheme N rates 0 i = fun _ ↦ 1 := rfl

/-- Disease-free level evaluation of `factorialMomentScheme` at order `k + 1`. -/
theorem factorialMomentScheme_succ_zero (N : ℕ) (rates : SVIRSRates) (k : ℕ) :
    factorialMomentScheme N rates (k + 1) ⟨0, Nat.zero_lt_succ N⟩ = 0 := rfl

/-- Top-level evaluation of `factorialMomentScheme` at order `k + 1` for `0 < N`:
`m_N^{k+1} = -B_{N,N}⁻¹ C_N^{k+1}`. -/
theorem factorialMomentScheme_succ_top (N : ℕ) (rates : SVIRSRates) (hN : 0 < N) (k : ℕ) :
    factorialMomentScheme N rates (k + 1) ⟨N, Nat.lt_succ_self N⟩ =
      -(schurDiagBlock N rates ⟨N, Nat.lt_succ_self N⟩)⁻¹ *ᵥ
        momentElimVec N rates (k + 1) (factorialMomentScheme N rates k)
          ⟨N, Nat.lt_succ_self N⟩ := by
  change (if hi : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).1 = 0 then 0
    else factorialMomentStepAux N rates
      (momentElimVec N rates (k + 1) (factorialMomentScheme N rates k))
      (N - (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).1) ⟨N, Nat.lt_succ_self N⟩ hN
      (by dsimp; omega)) = _
  rw [dite_eq_right hN.ne',
    factorialMomentStepAux_congr N rates _ (Nat.sub_self N) ⟨N, Nat.lt_succ_self N⟩ hN _
      (Nat.add_zero N)]
  rfl

/-- Backward-substitution evaluation of `factorialMomentScheme` at order `k + 1` for `0 < i < N`:
`m_i^{k+1} = -B_{i,i}⁻¹ (A_{i,i+1} m_{i+1}^{k+1} + C_i^{k+1})`. -/
theorem factorialMomentScheme_succ_of_lt (N : ℕ) (rates : SVIRSRates) (k : ℕ)
    (i : Fin (N + 1)) (hi : 0 < i.1) (hiN : i.1 < N) :
    factorialMomentScheme N rates (k + 1) i =
      -(schurDiagBlock N rates i)⁻¹ *ᵥ
        (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          factorialMomentScheme N rates (k + 1) ⟨i.1 + 1, by omega⟩ +
        momentElimVec N rates (k + 1) (factorialMomentScheme N rates k) i) := by
  let C := momentElimVec N rates (k + 1) (factorialMomentScheme N rates k)
  let iNext : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
  have hL : factorialMomentScheme N rates (k + 1) i =
      factorialMomentStepAux N rates C (N - i.1) i hi (by omega) :=
    dite_eq_right (by omega)
  have hR : factorialMomentScheme N rates (k + 1) iNext =
      factorialMomentStepAux N rates C (N - iNext.1) iNext (Nat.zero_lt_succ i.1)
        (by dsimp [iNext]; omega) :=
    dite_eq_right (by simp [iNext])
  have hd : N - i.1 = (N - iNext.1) + 1 := by dsimp [iNext]; omega
  rw [hL, hR,
    factorialMomentStepAux_congr N rates C hd i hi _ (by dsimp [iNext]; omega)]
  rfl

/-- Forward-elimination invariant for the Thomas scheme:
`-B_{i,i} m_i^k - (1 - δ_{i,N}) A_{i,i+1} m_{i+1}^k = C_i^k` for `0 < i` and `1 ≤ k`. -/
theorem outbreakMomentLevelVec_forward_elim (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (hi : 0 < i.1) {k : ℕ} (hk : 1 ≤ k) :
    -(schurDiagBlock N rates i *ᵥ outbreakMomentLevelVec N rates Λ hbound i k) -
      (if hiN : i.1 < N then
        levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          outbreakMomentLevelVec N rates Λ hbound ⟨i.1 + 1, by omega⟩ k
      else 0) =
      momentElimVec N rates k
        (fun j ↦ outbreakMomentLevelVec N rates Λ hbound j (k - 1)) i := by
  let mPrev := fun j ↦ outbreakMomentLevelVec N rates Λ hbound j (k - 1)
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => dsimp at hi; omega
  | succ m ihm =>
    rcases m with _ | n
    · have hstep := outbreakMomentLevelVec_firstStep_eq N rates Λ hbound ⟨1, hm⟩ hi hk
      have hm0 : outbreakMomentLevelVec N rates Λ hbound ⟨0, Nat.zero_lt_succ N⟩ k = 0 :=
        outbreakMomentLevelVec_level_zero N rates Λ hbound hk
      have hfin0 : (⟨(⟨1, hm⟩ : Fin (N + 1)).1 - 1, by omega⟩ : Fin (N + 1)) =
          ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext (by simp)
      rw [hfin0, hm0, Matrix.mulVec_zero, neg_zero, zero_sub] at hstep
      rw [schurDiagBlock_one, momentElimVec_one, momentForcingVec_def]
      exact hstep
    · let iCurr : Fin (N + 1) := ⟨n + 2, hm⟩
      let iPrev : Fin (N + 1) := ⟨n + 1, Nat.lt_of_succ_lt hm⟩
      have hiPrev_pos : 0 < iPrev.1 := Nat.zero_lt_succ n
      have hiPrev_lt : iPrev.1 < N := by dsimp [iPrev]; omega
      have ih_prev := ihm (Nat.lt_of_succ_lt hm) hiPrev_pos
      rw [dite_eq_left hiPrev_lt] at ih_prev
      have hi_next : (⟨iPrev.1 + 1, by omega⟩ : Fin (N + 1)) = iCurr := rfl
      rw [hi_next] at ih_prev
      have hneg_prev :
          -(schurDiagBlock N rates iPrev *ᵥ outbreakMomentLevelVec N rates Λ hbound iPrev k) =
            levelBlock N rates iPrev iCurr *ᵥ outbreakMomentLevelVec N rates Λ hbound iCurr k +
            momentElimVec N rates k mPrev iPrev := by
        ext y
        have hy := congrFun ih_prev y
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hy ⊢
        linarith
      have hm_prev := eq_neg_inv_mulVec_of_neg_mulVec_eq
        (isUnit_schurDiagBlock N rates iPrev hiPrev_pos) hneg_prev
      have hterm :
          levelBlock N rates iCurr iPrev *ᵥ outbreakMomentLevelVec N rates Λ hbound iPrev k =
            -((levelBlock N rates iCurr iPrev * (schurDiagBlock N rates iPrev)⁻¹ *
                levelBlock N rates iPrev iCurr) *ᵥ
              outbreakMomentLevelVec N rates Λ hbound iCurr k) -
            levelBlock N rates iCurr iPrev *ᵥ
              ((schurDiagBlock N rates iPrev)⁻¹ *ᵥ momentElimVec N rates k mPrev iPrev) := by
        rw [hm_prev, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        ext y
        simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
        ring
      have hstep := outbreakMomentLevelVec_firstStep_eq N rates Λ hbound iCurr hi hk
      have hi_pred : (⟨iCurr.1 - 1, by omega⟩ : Fin (N + 1)) = iPrev := rfl
      rw [hi_pred, hterm] at hstep
      change -(schurDiagBlock N rates iCurr *ᵥ outbreakMomentLevelVec N rates Λ hbound iCurr k) -
          (if hiN : iCurr.1 < N then
            levelBlock N rates iCurr ⟨iCurr.1 + 1, by omega⟩ *ᵥ
              outbreakMomentLevelVec N rates Λ hbound ⟨iCurr.1 + 1, by omega⟩ k
          else 0) =
        momentElimVec N rates k mPrev iCurr
      rw [schurDiagBlock_add_two, momentElimVec_add_two, momentForcingVec_def,
        Matrix.sub_mulVec]
      have hfin_prev : (⟨n + 1, by omega⟩ : Fin (N + 1)) = iPrev := rfl
      rw [hfin_prev]
      ext y
      have hy := congrFun hstep y
      simp only [Pi.sub_apply, Pi.neg_apply] at hy ⊢
      linarith

/-- Top-level backward-substitution equation `m_N^k = -B_{N,N}⁻¹ C_N^k` for `0 < N` and `1 ≤ k`.
-/
theorem outbreakMomentLevelVec_top_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k) :
    outbreakMomentLevelVec N rates Λ hbound ⟨N, Nat.lt_succ_self N⟩ k =
      -(schurDiagBlock N rates ⟨N, Nat.lt_succ_self N⟩)⁻¹ *ᵥ
        momentElimVec N rates k
          (fun j ↦ outbreakMomentLevelVec N rates Λ hbound j (k - 1))
          ⟨N, Nat.lt_succ_self N⟩ := by
  have hfw := outbreakMomentLevelVec_forward_elim N rates Λ hbound
    ⟨N, Nat.lt_succ_self N⟩ hN hk
  rw [dite_eq_right (Nat.lt_irrefl N), sub_zero] at hfw
  exact eq_neg_inv_mulVec_of_neg_mulVec_eq
    (isUnit_schurDiagBlock N rates ⟨N, Nat.lt_succ_self N⟩ hN) hfw

/-- Backward-substitution equation `m_i^k = -B_{i,i}⁻¹ (A_{i,i+1} m_{i+1}^k + C_i^k)` for
`0 < i < N` and `1 ≤ k`. -/
theorem outbreakMomentLevelVec_succ_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (hi : 0 < i.1) (hiN : i.1 < N) {k : ℕ} (hk : 1 ≤ k) :
    outbreakMomentLevelVec N rates Λ hbound i k =
      -(schurDiagBlock N rates i)⁻¹ *ᵥ
        (levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          outbreakMomentLevelVec N rates Λ hbound ⟨i.1 + 1, by omega⟩ k +
        momentElimVec N rates k
          (fun j ↦ outbreakMomentLevelVec N rates Λ hbound j (k - 1)) i) := by
  have hfw := outbreakMomentLevelVec_forward_elim N rates Λ hbound i hi hk
  rw [dite_eq_left hiN] at hfw
  have hneg :
      -(schurDiagBlock N rates i *ᵥ outbreakMomentLevelVec N rates Λ hbound i k) =
        levelBlock N rates i ⟨i.1 + 1, by omega⟩ *ᵥ
          outbreakMomentLevelVec N rates Λ hbound ⟨i.1 + 1, by omega⟩ k +
        momentElimVec N rates k
          (fun j ↦ outbreakMomentLevelVec N rates Λ hbound j (k - 1)) i := by
    ext y
    have hy := congrFun hfw y
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hy ⊢
    linarith
  exact eq_neg_inv_mulVec_of_neg_mulVec_eq (isUnit_schurDiagBlock N rates i hi) hneg

/-- Repaired recursive scheme theorem for factorial moments: `outbreakMomentLevelVec` coincides
identically with `factorialMomentScheme` for all `k` and `i`. -/
theorem outbreakMomentLevelVec_eq_factorialMomentScheme (N : ℕ) (rates : SVIRSRates)
    (Λ : ℝ) (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (k : ℕ) (i : Fin (N + 1)) :
    outbreakMomentLevelVec N rates Λ hbound i k = factorialMomentScheme N rates k i := by
  induction k generalizing i with
  | zero =>
    rw [outbreakMomentLevelVec_zero, factorialMomentScheme_zero]
  | succ k ih =>
    have hprev : (fun j ↦ outbreakMomentLevelVec N rates Λ hbound j k) =
        factorialMomentScheme N rates k := funext ih
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hi0
      rw [hi_eq, outbreakMomentLevelVec_level_zero N rates Λ hbound (Nat.zero_lt_succ k),
        factorialMomentScheme_succ_zero]
    · have hN : 0 < N := by have := i.2; omega
      obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, i.1 + d = N := ⟨N - i.1, by have := i.2; omega⟩
      induction d generalizing i with
      | zero =>
        have hi_eq : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by omega)
        subst hi_eq
        have htop := outbreakMomentLevelVec_top_eq N rates Λ hbound hN (Nat.le_add_left 1 k)
        simp only [Nat.add_sub_cancel, hprev] at htop
        rw [htop, factorialMomentScheme_succ_top N rates hN k]
      | succ d ihd =>
        have hiN : i.1 < N := by omega
        have hsucc := outbreakMomentLevelVec_succ_eq N rates Λ hbound i hipos hiN
          (Nat.le_add_left 1 k)
        simp only [Nat.add_sub_cancel, hprev] at hsucc
        have ih_next := ihd ⟨i.1 + 1, by omega⟩ (Nat.zero_lt_succ i.1) (by dsimp; omega)
        rw [hsucc, ih_next, factorialMomentScheme_succ_of_lt N rates k i hipos hiN]

/-- Pointwise recursive scheme identity for `outbreakFactorialMoment` at any state
`x : SVIRSState N` and order `k : ℕ`. -/
theorem outbreakFactorialMoment_eq_factorialMomentScheme (N : ℕ) (rates : SVIRSRates)
    (Λ : ℝ) (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (x : SVIRSState N) (k : ℕ) :
    outbreakFactorialMoment N rates Λ hbound x k =
      factorialMomentScheme N rates k ⟨x.i, by have := x.sum_le; omega⟩
        ⟨x.s, x.v, by have := x.sum_le; dsimp only; omega⟩ := by
  have hx : x = levelToState ⟨x.i, by have := x.sum_le; omega⟩
      ⟨x.s, x.v, by have := x.sum_le; dsimp only; omega⟩ := SVIRSState.ext rfl rfl rfl
  conv_lhs => rw [hx, ← outbreakMomentLevelVec_apply]
  rw [outbreakMomentLevelVec_eq_factorialMomentScheme]

/-- Invariance of `outbreakFactorialMoment` with respect to the uniformization clock rate `Λ`. -/
theorem outbreakFactorialMoment_eq_of_lt (N : ℕ) (rates : SVIRSRates) (Λ₁ Λ₂ : ℝ)
    (hbound₁ : ∀ x : SVIRSState N, sojournRate rates x < Λ₁)
    (hbound₂ : ∀ x : SVIRSState N, sojournRate rates x < Λ₂)
    (x : SVIRSState N) (k : ℕ) :
    outbreakFactorialMoment N rates Λ₁ hbound₁ x k =
      outbreakFactorialMoment N rates Λ₂ hbound₂ x k := by
  rw [outbreakFactorialMoment_eq_factorialMomentScheme N rates Λ₁ hbound₁ x k,
    outbreakFactorialMoment_eq_factorialMomentScheme N rates Λ₂ hbound₂ x k]

private lemma infectiousSystemMatrix_mulVec_outbreakPGF (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (y : {y : SVIRSState N // 0 < y.i}) :
    (infectiousSystemMatrix N rates z *ᵥ
        (fun u : {u : SVIRSState N // 0 < u.i} ↦ outbreakPGF N rates Λ hbound u.1 z)) y =
      if y.1.i = 1 then (rates.γ : ℂ) else 0 := by
  have hstep := outbreakPGF_firstStep N rates Λ hbound y.2 hz
  rw [infectiousSystemMatrix_mulVec_apply]
  have hbr1 :
      (if hs : 0 < y.1.s then
        ((rates.β * y.1.i * y.1.s : ℝ) : ℂ) * z * outbreakPGF N rates Λ hbound
          ⟨y.1.i + 1, y.1.s - 1, y.1.v, by have := y.1.sum_le; omega⟩ z else 0) =
      if hs : 0 < y.1.s then
        z * (rates.β * y.1.i * y.1.s : ℂ) * outbreakPGF N rates Λ hbound
          ⟨y.1.i + 1, y.1.s - 1, y.1.v, by have := y.1.sum_le; omega⟩ z else 0 :=
    dite_eq_dite_of_iff Iff.rfl fun _ _ ↦ by push_cast; ring
  have hbr2 :
      (if hv : 0 < y.1.v then
        ((rates.h * rates.β * y.1.i * y.1.v : ℝ) : ℂ) * z * outbreakPGF N rates Λ hbound
          ⟨y.1.i + 1, y.1.s, y.1.v - 1, by have := y.1.sum_le; omega⟩ z else 0) =
      if hv : 0 < y.1.v then
        z * (rates.h * rates.β * y.1.i * y.1.v : ℂ) * outbreakPGF N rates Λ hbound
          ⟨y.1.i + 1, y.1.s, y.1.v - 1, by have := y.1.sum_le; omega⟩ z else 0 :=
    dite_eq_dite_of_iff Iff.rfl fun _ _ ↦ by push_cast; ring
  rw [hbr1, hbr2] at hstep
  push_cast at hstep ⊢
  by_cases hy1 : 1 < y.1.i
  · have hne : y.1.i ≠ 1 := by omega
    simp only [hy1, ↓reduceDIte, ite_eq_right hne]
    linear_combination hstep
  · have hy_eq : y.1.i = 1 := by have := y.2; omega
    have hy_sub : (⟨y.1.i - 1, y.1.s, y.1.v, by have := y.1.sum_le; omega⟩ : SVIRSState N).i = 0 :=
      by dsimp; omega
    rw [outbreakPGF_of_i_eq_zero N rates Λ hbound hy_sub z] at hstep
    have hγ : (rates.γ : ℂ) * (y.1.i : ℂ) = (rates.γ : ℂ) := by rw [hy_eq]; simp
    rw [hγ] at hstep
    simp only [hy1, ↓reduceDIte, ite_eq_left hy_eq]
    linear_combination hstep

/-- Invariance of `outbreakPGF` on the closed unit disk `‖z‖ ≤ 1` with respect to the
uniformization clock rate `Λ`, established via Taussky invertibility of `infectiousSystemMatrix`.
-/
theorem outbreakPGF_eq_of_lt (N : ℕ) (rates : SVIRSRates) (Λ₁ Λ₂ : ℝ)
    (hbound₁ : ∀ x : SVIRSState N, sojournRate rates x < Λ₁)
    (hbound₂ : ∀ x : SVIRSState N, sojournRate rates x < Λ₂)
    (x : SVIRSState N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    outbreakPGF N rates Λ₁ hbound₁ x z = outbreakPGF N rates Λ₂ hbound₂ x z := by
  rcases Nat.eq_zero_or_pos x.i with hx0 | hxpos
  · rw [outbreakPGF_of_i_eq_zero N rates Λ₁ hbound₁ hx0 z,
      outbreakPGF_of_i_eq_zero N rates Λ₂ hbound₂ hx0 z]
  · let M := infectiousSystemMatrix N rates z
    let φ₁ : {u : SVIRSState N // 0 < u.i} → ℂ :=
      fun u ↦ outbreakPGF N rates Λ₁ hbound₁ u.1 z
    let φ₂ : {u : SVIRSState N // 0 < u.i} → ℂ :=
      fun u ↦ outbreakPGF N rates Λ₂ hbound₂ u.1 z
    have hM₁ : M *ᵥ φ₁ = fun y ↦ if y.1.i = 1 then (rates.γ : ℂ) else 0 :=
      funext (infectiousSystemMatrix_mulVec_outbreakPGF N rates Λ₁ hbound₁ hz)
    have hM₂ : M *ᵥ φ₂ = fun y ↦ if y.1.i = 1 then (rates.γ : ℂ) else 0 :=
      funext (infectiousSystemMatrix_mulVec_outbreakPGF N rates Λ₂ hbound₂ hz)
    have hdiff : M *ᵥ (φ₁ - φ₂) = 0 := by
      rw [Matrix.mulVec_sub, hM₁, hM₂, sub_self]
    have hdet : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_infectiousSystemMatrix N rates hz)
    have hzero : φ₁ - φ₂ = 0 := by
      calc φ₁ - φ₂ = (1 : Matrix _ _ ℂ) *ᵥ (φ₁ - φ₂) := (Matrix.one_mulVec _).symm
        _ = (M⁻¹ * M) *ᵥ (φ₁ - φ₂) := by rw [Matrix.nonsing_inv_mul M hdet]
        _ = M⁻¹ *ᵥ (M *ᵥ (φ₁ - φ₂)) := (Matrix.mulVec_mulVec _ M⁻¹ M).symm
        _ = M⁻¹ *ᵥ 0 := by rw [hdiff]
        _ = 0 := Matrix.mulVec_zero M⁻¹
    exact sub_eq_zero.mp (congrFun hzero ⟨x, hxpos⟩)

/-! ### 4. Total Outbreak Incidence `L = 1 + L_{(1,s₀,v₀)}` -/

/-- Total number of infection cases `L = 1 + L_{(1,s₀,v₀)}` observed during an outbreak,
specifically for single-index initial states `(1, s₀, v₀)` (`(w 0).i = 1`), including the
single initial infective present at the start of the outbreak. -/
noncomputable def totalOutbreakInfections (N : ℕ) (w : ℕ → SVIRSState N) : ℕ :=
  1 + outbreakNewInfections N w

/-- Definitional expansion of `totalOutbreakInfections`. -/
theorem totalOutbreakInfections_def (N : ℕ) (w : ℕ → SVIRSState N) :
    totalOutbreakInfections N w = 1 + outbreakNewInfections N w := rfl

/-- Measurability of `totalOutbreakInfections N`. -/
theorem measurable_totalOutbreakInfections (N : ℕ) :
    Measurable (totalOutbreakInfections N) :=
  measurable_const.add (measurable_outbreakNewInfections N)

/-- Tail probability `P(L ≥ k)` of the total outbreak incidence started from state `x₀`. -/
noncomputable def totalOutbreakTailProb (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) (k : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac x₀)
    (svirsUnifKernel N rates Λ hbound)).real {w | k ≤ totalOutbreakInfections N w}

/-- Definitional expansion of `totalOutbreakTailProb`. -/
theorem totalOutbreakTailProb_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) (k : ℕ) :
    totalOutbreakTailProb N rates Λ hbound x₀ k =
      (markovChainLaw (Measure.dirac x₀)
        (svirsUnifKernel N rates Λ hbound)).real {w | k ≤ totalOutbreakInfections N w} := rfl

/-- Complete characterization of `P(L ≥ k)`: equals `1` for `k = 0` and `x_{x₀}^{k-1}` for `k ≥ 1`.
-/
theorem totalOutbreakTailProb_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) (k : ℕ) :
    totalOutbreakTailProb N rates Λ hbound x₀ k =
      if k = 0 then 1 else outbreakTailProb N rates Λ hbound x₀ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [ite_eq_left rfl, totalOutbreakTailProb_def,
      show {w : ℕ → SVIRSState N | 0 ≤ totalOutbreakInfections N w} = Set.univ
        from Set.eq_univ_of_forall fun _ ↦ Nat.zero_le _,
      MeasureTheory.probReal_univ]
  · rw [ite_eq_right hk.ne', totalOutbreakTailProb_def]
    simpa only [totalOutbreakInfections_def] using
      outbreakTailProb_totalIncidence N rates Λ hbound x₀ hk

/-- Probability mass function `P(L = j)` of the total outbreak incidence started from state `x₀`.
-/
noncomputable def totalOutbreakMassProb (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) (j : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac x₀)
    (svirsUnifKernel N rates Λ hbound)).real {w | totalOutbreakInfections N w = j}

/-- Definitional expansion of `totalOutbreakMassProb`. -/
theorem totalOutbreakMassProb_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) (j : ℕ) :
    totalOutbreakMassProb N rates Λ hbound x₀ j =
      (markovChainLaw (Measure.dirac x₀)
        (svirsUnifKernel N rates Λ hbound)).real {w | totalOutbreakInfections N w = j} := rfl

/-- Complete characterization of `P(L = j)`: equals `0` for `j = 0` and `y_{x₀}^{j-1}` for `j ≥ 1`.
-/
theorem totalOutbreakMassProb_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) (j : ℕ) :
    totalOutbreakMassProb N rates Λ hbound x₀ j =
      if j = 0 then 0 else outbreakMassProb N rates Λ hbound x₀ (j - 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hempty : {w : ℕ → SVIRSState N | totalOutbreakInfections N w = 0} = (∅ : Set _) := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]
      change ¬ (1 + outbreakNewInfections N w = 0); omega
    rw [ite_eq_left rfl, totalOutbreakMassProb_def, hempty, MeasureTheory.measureReal_empty]
  · rw [ite_eq_right hj.ne', totalOutbreakMassProb_def, outbreakMassProb_def]
    congr 1; ext w
    change 1 + outbreakNewInfections N w = j ↔ outbreakNewInfections N w = j - 1
    omega

/-- Expected total outbreak incidence `E[L]` started from state `x₀`. -/
noncomputable def totalOutbreakMean (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) : ℝ :=
  ∫ w, (totalOutbreakInfections N w : ℝ)
    ∂markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)

/-- Definitional expansion of `totalOutbreakMean`. -/
theorem totalOutbreakMean_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) :
    totalOutbreakMean N rates Λ hbound x₀ =
      ∫ w, (totalOutbreakInfections N w : ℝ)
        ∂markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound) := rfl

/-- Expectation identity `E[L] = 1 + m_{x₀}^1` for the total outbreak incidence. -/
theorem totalOutbreakMean_eq_one_add (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) :
    totalOutbreakMean N rates Λ hbound x₀ =
      1 + outbreakFactorialMoment N rates Λ hbound x₀ 1 := by
  have hint : Integrable (fun w ↦ (outbreakNewInfections N w : ℝ))
      (markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)) := by
    simpa only [pow_one] using integrable_pow_outbreakNewInfections N rates Λ hbound x₀ 1
  have hcast : (fun w ↦ (totalOutbreakInfections N w : ℝ)) =
      fun w ↦ (1 : ℝ) + (outbreakNewInfections N w : ℝ) := by
    funext w; simp only [totalOutbreakInfections_def]; push_cast; ring
  rw [totalOutbreakMean_def, hcast, integral_add (integrable_const 1) hint,
    integral_const, MeasureTheory.probReal_univ, one_smul,
    outbreakFactorialMoment_one_eq_integral]

private lemma nat_sq_eq_descFactorial_two_add_one (n : ℕ) :
    (n : ℝ) ^ 2 = ((n.descFactorial 2 : ℕ) : ℝ) + ((n.descFactorial 1 : ℕ) : ℝ) := by
  rcases n with _ | m
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    have hm : m + 1 - 1 = m := by omega
    rw [hm]; push_cast; ring

/-- Second-moment identity `E[L₀^2] = m_{x₀}^2 + m_{x₀}^1` for the new-infection count. -/
theorem integral_sq_outbreakNewInfections_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) :
    (∫ w, (outbreakNewInfections N w : ℝ) ^ 2
      ∂markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)) =
      outbreakFactorialMoment N rates Λ hbound x₀ 2 +
        outbreakFactorialMoment N rates Λ hbound x₀ 1 := by
  have hfun : (fun w ↦ (outbreakNewInfections N w : ℝ) ^ 2) =
      fun w ↦ ((outbreakNewInfections N w).descFactorial 2 : ℝ) +
        ((outbreakNewInfections N w).descFactorial 1 : ℝ) :=
    funext fun w ↦ nat_sq_eq_descFactorial_two_add_one (outbreakNewInfections N w)
  rw [hfun,
    integral_add (integrable_descFactorial_outbreakNewInfections N rates Λ hbound x₀ 2)
      (integrable_descFactorial_outbreakNewInfections N rates Λ hbound x₀ 1),
    outbreakFactorialMoment_def, outbreakFactorialMoment_def]

/-- Variance `Var[L]` of the total outbreak incidence started from state `x₀`. -/
noncomputable def totalOutbreakVar (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) : ℝ :=
  Var[fun w ↦ (totalOutbreakInfections N w : ℝ);
    markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)]

/-- Definitional expansion of `totalOutbreakVar`. -/
theorem totalOutbreakVar_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) :
    totalOutbreakVar N rates Λ hbound x₀ =
      Var[fun w ↦ (totalOutbreakInfections N w : ℝ);
        markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)] := rfl

/-- Variance of total outbreak incidence equals the variance of new infections `Var[L] = Var[L₀]`.
-/
theorem totalOutbreakVar_eq_newInfections (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) :
    totalOutbreakVar N rates Λ hbound x₀ =
      Var[fun w ↦ (outbreakNewInfections N w : ℝ);
        markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)] := by
  have hae : AEStronglyMeasurable (fun w ↦ (outbreakNewInfections N w : ℝ))
      (markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)) :=
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_outbreakNewInfections N)).aestronglyMeasurable
  have hcast : (fun w ↦ (totalOutbreakInfections N w : ℝ)) =
      fun w ↦ (1 : ℝ) + (outbreakNewInfections N w : ℝ) := by
    funext w; simp only [totalOutbreakInfections_def]; push_cast; ring
  rw [totalOutbreakVar_def, hcast, variance_const_add hae 1]

/-- Factorial-moment variance formula `Var[L] = m_{x₀}^2 + m_{x₀}^1 - (m_{x₀}^1)^2` and
`Var[L] = Var[L₀]`. -/
theorem totalOutbreakVar_eq (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) :
    totalOutbreakVar N rates Λ hbound x₀ =
      outbreakFactorialMoment N rates Λ hbound x₀ 2 +
        outbreakFactorialMoment N rates Λ hbound x₀ 1 -
        (outbreakFactorialMoment N rates Λ hbound x₀ 1) ^ 2 ∧
      totalOutbreakVar N rates Λ hbound x₀ =
        Var[fun w ↦ (outbreakNewInfections N w : ℝ);
          markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)] := by
  have hvar := totalOutbreakVar_eq_newInfections N rates Λ hbound x₀
  refine ⟨?_, hvar⟩
  let μ := markovChainLaw (Measure.dirac x₀) (svirsUnifKernel N rates Λ hbound)
  let X : (ℕ → SVIRSState N) → ℝ := fun w ↦ (outbreakNewInfections N w : ℝ)
  have hae : AEStronglyMeasurable X μ :=
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_outbreakNewInfections N)).aestronglyMeasurable
  have hmem : MemLp X 2 μ := by
    rw [memLp_two_iff_integrable_sq hae]
    exact integrable_pow_outbreakNewInfections N rates Λ hbound x₀ 2
  rw [hvar, variance_eq_sub hmem]
  have hsq : μ[X ^ 2] =
      outbreakFactorialMoment N rates Λ hbound x₀ 2 +
        outbreakFactorialMoment N rates Λ hbound x₀ 1 :=
    integral_sq_outbreakNewInfections_eq N rates Λ hbound x₀
  have hmean : μ[X] = outbreakFactorialMoment N rates Λ hbound x₀ 1 :=
    (outbreakFactorialMoment_one_eq_integral N rates Λ hbound x₀).symm
  rw [hsq, hmean]

/-- Standard deviation `SD[L] = √Var[L]` of the total outbreak incidence started from state `x₀`.
-/
noncomputable def totalOutbreakSD (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) : ℝ :=
  Real.sqrt (totalOutbreakVar N rates Λ hbound x₀)

/-- Definitional expansion of `totalOutbreakSD`. -/
theorem totalOutbreakSD_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (x₀ : SVIRSState N) :
    totalOutbreakSD N rates Λ hbound x₀ =
      Real.sqrt (totalOutbreakVar N rates Λ hbound x₀) := rfl

/-- Invariance of `totalOutbreakMean` with respect to the uniformization clock rate `Λ`. -/
theorem totalOutbreakMean_eq_of_lt (N : ℕ) (rates : SVIRSRates) (Λ₁ Λ₂ : ℝ)
    (hbound₁ : ∀ x : SVIRSState N, sojournRate rates x < Λ₁)
    (hbound₂ : ∀ x : SVIRSState N, sojournRate rates x < Λ₂)
    (x₀ : SVIRSState N) :
    totalOutbreakMean N rates Λ₁ hbound₁ x₀ = totalOutbreakMean N rates Λ₂ hbound₂ x₀ := by
  rw [totalOutbreakMean_eq_one_add N rates Λ₁ hbound₁ x₀,
    totalOutbreakMean_eq_one_add N rates Λ₂ hbound₂ x₀,
    outbreakFactorialMoment_eq_of_lt N rates Λ₁ Λ₂ hbound₁ hbound₂ x₀ 1]

/-- Invariance of `totalOutbreakVar` with respect to the uniformization clock rate `Λ`. -/
theorem totalOutbreakVar_eq_of_lt (N : ℕ) (rates : SVIRSRates) (Λ₁ Λ₂ : ℝ)
    (hbound₁ : ∀ x : SVIRSState N, sojournRate rates x < Λ₁)
    (hbound₂ : ∀ x : SVIRSState N, sojournRate rates x < Λ₂)
    (x₀ : SVIRSState N) :
    totalOutbreakVar N rates Λ₁ hbound₁ x₀ = totalOutbreakVar N rates Λ₂ hbound₂ x₀ := by
  rw [(totalOutbreakVar_eq N rates Λ₁ hbound₁ x₀).1,
    (totalOutbreakVar_eq N rates Λ₂ hbound₂ x₀).1,
    outbreakFactorialMoment_eq_of_lt N rates Λ₁ Λ₂ hbound₁ hbound₂ x₀ 2,
    outbreakFactorialMoment_eq_of_lt N rates Λ₁ Λ₂ hbound₁ hbound₂ x₀ 1]

/-! ### 5. Benchmark Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `(2, default)` and `(100, benchmarkRates)`: verifies the repaired
tail-probability and factorial-moment recursive schemes across all orders `k` and levels `i`,
together with total outbreak incidence descriptors on the benchmark initial state `(1, 66, 33)`.
-/
theorem benchmark_incidenceSchemes_witness :
    let Λ₂ : ℝ := 10
    have hbound₂ : ∀ x : SVIRSState 2, sojournRate default x < Λ₂ := fun x ↦ by
      change (1 : ℝ) * x.i * (x.s + 0 * x.v) + 1 * x.i + 1 * x.s + 1 * x.v + 1 * x.r < 10
      have hi : (x.i : ℝ) ≤ 2 := Nat.cast_le.mpr x.i_le
      have hs : (x.s : ℝ) ≤ 2 := Nat.cast_le.mpr x.s_le
      have hsum : (x.i : ℝ) + x.s + x.v + x.r = 2 := by exact_mod_cast x.sum_add_r
      simp only [zero_mul, add_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) x.i, Nat.cast_nonneg (α := ℝ) x.s]
    let x₀ : SVIRSState 100 := ⟨1, 66, 33, by omega⟩
    let Λ₁₀₀ := benchmarkUniformizationRate
    let hbound₁₀₀ := sojournRate_lt_benchmarkUniformizationRate
    (∀ (k : ℕ) (i₂ : Fin 3),
      outbreakTailLevelVec 2 default Λ₂ hbound₂ i₂ k = tailProbScheme 2 default k i₂ ∧
      outbreakMomentLevelVec 2 default Λ₂ hbound₂ i₂ k = factorialMomentScheme 2 default k i₂) ∧
    (∀ (k : ℕ) (i₁₀₀ : Fin 101),
      outbreakTailLevelVec 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ i₁₀₀ k =
        tailProbScheme 100 benchmarkRates k i₁₀₀ ∧
      outbreakMomentLevelVec 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ i₁₀₀ k =
        factorialMomentScheme 100 benchmarkRates k i₁₀₀) ∧
    totalOutbreakTailProb 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ x₀ 0 = 1 ∧
    totalOutbreakMassProb 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ x₀ 0 = 0 ∧
    totalOutbreakMean 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ x₀ =
      1 + outbreakFactorialMoment 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ x₀ 1 := by
  intro Λ₂ hbound₂ x₀ Λ₁₀₀ hbound₁₀₀
  refine ⟨fun k i₂ ↦ ⟨outbreakTailLevelVec_eq_tailProbScheme 2 default Λ₂ hbound₂ k i₂,
      outbreakMomentLevelVec_eq_factorialMomentScheme 2 default Λ₂ hbound₂ k i₂⟩,
    fun k i₁₀₀ ↦ ⟨outbreakTailLevelVec_eq_tailProbScheme 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ k i₁₀₀,
      outbreakMomentLevelVec_eq_factorialMomentScheme 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ k i₁₀₀⟩,
    by simp [totalOutbreakTailProb_eq],
    by simp [totalOutbreakMassProb_eq],
    totalOutbreakMean_eq_one_add 100 benchmarkRates Λ₁₀₀ hbound₁₀₀ x₀⟩

end Papers.arxiv_2410_14883

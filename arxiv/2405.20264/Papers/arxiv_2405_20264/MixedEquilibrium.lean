module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.TwoSpeciesTwoPathogens
public import Papers.arxiv_2405_20264.GlobalStability
public import Papers.arxiv_2405_20264.Pathogen2BoundaryReducible
public import Papers.arxiv_2405_20264.Pathogen1Endemic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Endemic Equilibrium and Pathogen-2 Extinction (Theorem 4 & Appendix D)

This module formalizes Section 4.1 Theorem 4 (`th:exist-mixed-EP`, `main.tex:1321-1326`) for
all `R_0^1 > 1` and `R_0^2 ≤ 1` (using `Pathogen2BoundaryReducible`), Appendix D
(`app:existence-mixed-EP`, `main.tex:1688-1835`), and concrete source-discrepancy witnesses
(`main.tex:1322, 1690, 1779, 1807`) for:

  Clotilde Djuikem & Julien Arino, "Transmission of multiple pathogens across species",
  `arXiv:2405.20264v2`, DOI `10.1007/s11538-025-01469-3`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open Topology Filter
open scoped Matrix

public section

/-! ### 1. Appendix D Equilibrium Reduction and Conic Geometry -/

section AppendixDReduction

/-- Pathogen-2-free state parameterized by `(x, y) = (I_{00}^*, I_{10}^*)` following `(35)-(37)`
(`main.tex:1695-1703`). -/
def mixedState (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    CompIdx (Fin 2) (Fin 2) → ℝ
  | CompIdx.S q =>
      if q = 0 then
        ((p.ε 0 0 + p.d 0) / (p.β 0 0 0 * x + p.β 0 1 0 * y)) *
          ((p.γ 0 0 + p.d 0) / p.ε 0 0 * x)
      else
        ((p.ε 1 0 + p.d 1) / (p.β 1 0 0 * x + p.β 1 1 0 * y)) *
          ((p.γ 1 0 + p.d 1) / p.ε 1 0 * y)
  | CompIdx.L q v =>
      if v = 1 then 0
      else if q = 0 then (p.γ 0 0 + p.d 0) / p.ε 0 0 * x
      else (p.γ 1 0 + p.d 1) / p.ε 1 0 * y
  | CompIdx.I q v => if v = 1 then 0 else if q = 0 then x else y
  | CompIdx.R q => if q = 0 then p.γ 0 0 / p.d 0 * x else p.γ 1 0 / p.d 1 * y

lemma mixedState_def (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ)
    (c : CompIdx (Fin 2) (Fin 2)) :
    mixedState p x y c = match c with
      | CompIdx.S q =>
          if q = 0 then ((p.ε 0 0 + p.d 0) / (p.β 0 0 0 * x + p.β 0 1 0 * y)) *
            ((p.γ 0 0 + p.d 0) / p.ε 0 0 * x)
          else ((p.ε 1 0 + p.d 1) / (p.β 1 0 0 * x + p.β 1 1 0 * y)) *
            ((p.γ 1 0 + p.d 1) / p.ε 1 0 * y)
      | CompIdx.L q v =>
          if v = 1 then 0 else if q = 0 then (p.γ 0 0 + p.d 0) / p.ε 0 0 * x
          else (p.γ 1 0 + p.d 1) / p.ε 1 0 * y
      | CompIdx.I q v => if v = 1 then 0 else if q = 0 then x else y
      | CompIdx.R q => if q = 0 then p.γ 0 0 / p.d 0 * x else p.γ 1 0 / p.d 1 * y := by
  cases c <;> rfl

@[simp] lemma mixedState_S0 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.S 0) = ((p.ε 0 0 + p.d 0) / (p.β 0 0 0 * x + p.β 0 1 0 * y)) *
      ((p.γ 0 0 + p.d 0) / p.ε 0 0 * x) := by rfl

@[simp] lemma mixedState_S1 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.S 1) = ((p.ε 1 0 + p.d 1) / (p.β 1 0 0 * x + p.β 1 1 0 * y)) *
      ((p.γ 1 0 + p.d 1) / p.ε 1 0 * y) := by rfl

@[simp] lemma mixedState_L00 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.L 0 0) = (p.γ 0 0 + p.d 0) / p.ε 0 0 * x := by rfl

@[simp] lemma mixedState_L10 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.L 1 0) = (p.γ 1 0 + p.d 1) / p.ε 1 0 * y := by rfl

@[simp] lemma mixedState_L_one (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) (q : Fin 2) :
    mixedState p x y (CompIdx.L q 1) = 0 := by rfl

@[simp] lemma mixedState_I00 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.I 0 0) = x := by rfl

@[simp] lemma mixedState_I10 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.I 1 0) = y := by rfl

@[simp] lemma mixedState_I_one (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) (q : Fin 2) :
    mixedState p x y (CompIdx.I q 1) = 0 := by rfl

@[simp] lemma mixedState_R0 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.R 0) = p.γ 0 0 / p.d 0 * x := by rfl

@[simp] lemma mixedState_R1 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    mixedState p x y (CompIdx.R 1) = p.γ 1 0 / p.d 1 * y := by rfl

/-- First equilibrium hyperbola `Γ₁(x, y)` (`(39a)` in `main.tex:1723-1727`). -/
def gamma1 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) : ℝ :=
  p.β 0 0 0 * x ^ 2 + p.β 0 1 0 * x * y - p.d 0 * (R0pv p 0 0 - 1) * x -
    p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0 * y

lemma gamma1_def (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma1 p x y = p.β 0 0 0 * x ^ 2 + p.β 0 1 0 * x * y - p.d 0 * (R0pv p 0 0 - 1) * x -
      p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0 * y := by rfl

@[simp] lemma gamma1_apply (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma1 p x y = p.β 0 0 0 * x ^ 2 + p.β 0 1 0 * x * y - p.d 0 * (R0pv p 0 0 - 1) * x -
      p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0 * y := by rfl

/-- Second equilibrium hyperbola `Γ₂(x, y)` (`(39b)` in `main.tex:1728-1734`). -/
def gamma2 (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) : ℝ :=
  p.β 1 0 0 * x * y + p.β 1 1 0 * y ^ 2 -
    p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 * x - p.d 1 * (R0pv p 1 0 - 1) * y

lemma gamma2_def (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma2 p x y = p.β 1 0 0 * x * y + p.β 1 1 0 * y ^ 2 -
      p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 * x - p.d 1 * (R0pv p 1 0 - 1) * y := by rfl

@[simp] lemma gamma2_apply (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma2 p x y = p.β 1 0 0 * x * y + p.β 1 1 0 * y ^ 2 -
      p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 * x - p.d 1 * (R0pv p 1 0 - 1) * y := by rfl

/-- Tangent vector `T₁(x, y)` to `Γ₁` (`main.tex:1797-1800`). -/
def gamma1Tangent (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) : ℝ × ℝ :=
  (p.β 0 1 0 * x - p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0,
    p.d 0 * (R0pv p 0 0 - 1) - 2 * p.β 0 0 0 * x - p.β 0 1 0 * y)

lemma gamma1Tangent_def (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma1Tangent p x y = (p.β 0 1 0 * x - p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0,
      p.d 0 * (R0pv p 0 0 - 1) - 2 * p.β 0 0 0 * x - p.β 0 1 0 * y) := by rfl

@[simp] lemma gamma1Tangent_apply (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma1Tangent p x y = (p.β 0 1 0 * x - p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0,
      p.d 0 * (R0pv p 0 0 - 1) - 2 * p.β 0 0 0 * x - p.β 0 1 0 * y) := by rfl

/-- Tangent vector `T₂(x, y)` to `Γ₂` (`main.tex:1801-1804`). -/
def gamma2Tangent (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) : ℝ × ℝ :=
  (2 * p.β 1 1 0 * y + p.β 1 0 0 * x - p.d 1 * (R0pv p 1 0 - 1),
    p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 - p.β 1 0 0 * y)

lemma gamma2Tangent_def (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma2Tangent p x y = (2 * p.β 1 1 0 * y + p.β 1 0 0 * x - p.d 1 * (R0pv p 1 0 - 1),
      p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 - p.β 1 0 0 * y) := by rfl

@[simp] lemma gamma2Tangent_apply (p : ModelParams (Fin 2) (Fin 2)) (x y : ℝ) :
    gamma2Tangent p x y = (2 * p.β 1 1 0 * y + p.β 1 0 0 * x - p.d 1 * (R0pv p 1 0 - 1),
      p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 - p.β 1 0 0 * y) := by rfl

/-- Hyperbola center `C₁` of `Γ₁` (`main.tex:1811`). -/
def gamma1Center (p : ModelParams (Fin 2) (Fin 2)) : ℝ × ℝ :=
  (p.d 0 * R0pv p 0 0 / p.β 0 0 0, -(p.d 0 * (R0pv p 0 0 + 1) / p.β 0 1 0))

lemma gamma1Center_def (p : ModelParams (Fin 2) (Fin 2)) :
    gamma1Center p =
      (p.d 0 * R0pv p 0 0 / p.β 0 0 0, -(p.d 0 * (R0pv p 0 0 + 1) / p.β 0 1 0)) := by rfl

@[simp] lemma gamma1Center_apply (p : ModelParams (Fin 2) (Fin 2)) :
    gamma1Center p =
      (p.d 0 * R0pv p 0 0 / p.β 0 0 0, -(p.d 0 * (R0pv p 0 0 + 1) / p.β 0 1 0)) := by rfl

/-- Hyperbola center `C₂` of `Γ₂` (`main.tex:1814`). -/
def gamma2Center (p : ModelParams (Fin 2) (Fin 2)) : ℝ × ℝ :=
  (-(p.d 1 * (R0pv p 1 0 + 1) / p.β 1 0 0), p.d 1 * R0pv p 1 0 / p.β 1 1 0)

lemma gamma2Center_def (p : ModelParams (Fin 2) (Fin 2)) :
    gamma2Center p =
      (-(p.d 1 * (R0pv p 1 0 + 1) / p.β 1 0 0), p.d 1 * R0pv p 1 0 / p.β 1 1 0) := by rfl

@[simp] lemma gamma2Center_apply (p : ModelParams (Fin 2) (Fin 2)) :
    gamma2Center p =
      (-(p.d 1 * (R0pv p 1 0 + 1) / p.β 1 0 0), p.d 1 * R0pv p 1 0 / p.β 1 1 0) := by rfl

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma R0pv_pos_of_pos (p : ModelParams (Fin 2) (Fin 2)) (q : Fin 2)
    (hβ : 0 < p.β q q 0) : 0 < R0pv p q 0 := by
  have := p.hε q 0; have := p.hγ q 0; have := p.hd q; have := S0_pos p q
  rw [R0pv_def]; positivity

private lemma slirVecField_mixedState_S0 (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    slirVecField p (mixedState p x y) (CompIdx.S 0) =
      -((p.ε 0 0 + p.d 0) * (p.γ 0 0 + p.d 0) /
        (p.ε 0 0 * (p.β 0 0 0 * x + p.β 0 1 0 * y))) * gamma1 p x y := by
  have hden := (add_pos (mul_pos (hβ 0 0) hx) (mul_pos (hβ 0 1) hy)).ne'
  rw [slirVecField_2p2v_S]; simp only [mixedState_I00, mixedState_I_one, mixedState_I10,
    mixedState_S0, mul_zero, add_zero, gamma1_apply, R0pv_def, S0_apply]
  field_simp [hden, (p.hε 0 0).ne', (p.hd 0).ne', (hβ 0 0).ne',
    (add_pos (p.hε 0 0) (p.hd 0)).ne', (add_pos (p.hγ 0 0) (p.hd 0)).ne']; ring

private lemma slirVecField_mixedState_S1 (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    slirVecField p (mixedState p x y) (CompIdx.S 1) =
      -((p.ε 1 0 + p.d 1) * (p.γ 1 0 + p.d 1) /
        (p.ε 1 0 * (p.β 1 0 0 * x + p.β 1 1 0 * y))) * gamma2 p x y := by
  have hden := (add_pos (mul_pos (hβ 1 0) hx) (mul_pos (hβ 1 1) hy)).ne'
  rw [slirVecField_2p2v_S]; simp only [mixedState_I00, mixedState_I_one, mixedState_I10,
    mixedState_S1, mul_zero, add_zero, gamma2_apply, R0pv_def, S0_apply]
  field_simp [hden, (p.hε 1 0).ne', (p.hd 1).ne', (hβ 1 1).ne',
    (add_pos (p.hε 1 0) (p.hd 1)).ne', (add_pos (p.hγ 1 0) (p.hd 1)).ne']; ring

private lemma slirVecField_mixedState_nonS (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∀ q v : Fin 2, slirVecField p (mixedState p x y) (CompIdx.L q v) = 0 ∧
      slirVecField p (mixedState p x y) (CompIdx.I q v) = 0) ∧
      ∀ q : Fin 2, slirVecField p (mixedState p x y) (CompIdx.R q) = 0 := by
  have hd0 := (add_pos (mul_pos (hβ 0 0) hx) (mul_pos (hβ 0 1) hy)).ne'
  have hd1 := (add_pos (mul_pos (hβ 1 0) hx) (mul_pos (hβ 1 1) hy)).ne'
  refine ⟨fun q v ↦ ?_, fun q ↦ ?_⟩
  · rcases fin2_cases q with rfl | rfl <;> rcases fin2_cases v with rfl | rfl
    · exact ⟨by rw [slirVecField_2p2v_L]; simp; field_simp [hd0, (p.hε 0 0).ne']; ring,
        by rw [slirVecField_2p2v_I]; simp; field_simp [(p.hε 0 0).ne']; ring⟩
    · simp
    · exact ⟨by rw [slirVecField_2p2v_L]; simp; field_simp [hd1, (p.hε 1 0).ne']; ring,
        by rw [slirVecField_2p2v_I]; simp; field_simp [(p.hε 1 0).ne']; ring⟩
    · simp
  · rcases fin2_cases q with rfl | rfl
    · rw [slirVecField_2p2v_R]; simp; field_simp [(p.hd 0).ne']; ring
    · rw [slirVecField_2p2v_R]; simp; field_simp [(p.hd 1).ne']; ring

/-- For `x, y > 0` and positive pathogen-1 transmission rates, `mixedState p x y` is an
equilibrium of `slirVecField p` iff `(x, y)` solves `Γ₁(x, y) = 0` and `Γ₂(x, y) = 0`. -/
theorem mixedState_slirVecField_eq_zero_iff (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    slirVecField p (mixedState p x y) = 0 ↔ gamma1 p x y = 0 ∧ gamma2 p x y = 0 := by
  have hnonS := slirVecField_mixedState_nonS p hβ hx hy
  have hfac0 : -((p.ε 0 0 + p.d 0) * (p.γ 0 0 + p.d 0) /
      (p.ε 0 0 * (p.β 0 0 0 * x + p.β 0 1 0 * y))) ≠ 0 :=
    neg_ne_zero.mpr (div_pos (mul_pos (add_pos (p.hε 0 0) (p.hd 0)) (add_pos (p.hγ 0 0) (p.hd 0)))
      (mul_pos (p.hε 0 0) (add_pos (mul_pos (hβ 0 0) hx) (mul_pos (hβ 0 1) hy)))).ne'
  have hfac1 : -((p.ε 1 0 + p.d 1) * (p.γ 1 0 + p.d 1) /
      (p.ε 1 0 * (p.β 1 0 0 * x + p.β 1 1 0 * y))) ≠ 0 :=
    neg_ne_zero.mpr (div_pos (mul_pos (add_pos (p.hε 1 0) (p.hd 1)) (add_pos (p.hγ 1 0) (p.hd 1)))
      (mul_pos (p.hε 1 0) (add_pos (mul_pos (hβ 1 0) hx) (mul_pos (hβ 1 1) hy)))).ne'
  constructor
  · intro heq
    have hS0 : slirVecField p (mixedState p x y) (CompIdx.S 0) = 0 := congrFun heq _
    have hS1 : slirVecField p (mixedState p x y) (CompIdx.S 1) = 0 := congrFun heq _
    rw [slirVecField_mixedState_S0 p hβ hx hy, mul_eq_zero] at hS0
    rw [slirVecField_mixedState_S1 p hβ hx hy, mul_eq_zero] at hS1
    exact ⟨hS0.resolve_left hfac0, hS1.resolve_left hfac1⟩
  · rintro ⟨hg1, hg2⟩; ext c; cases c with
    | S q =>
      rcases fin2_cases q with rfl | rfl
      · rw [Pi.zero_apply, slirVecField_mixedState_S0 p hβ hx hy, hg1, mul_zero]
      · rw [Pi.zero_apply, slirVecField_mixedState_S1 p hβ hx hy, hg2, mul_zero]
    | L q v => exact (hnonS.1 q v).1
    | I q v => exact (hnonS.1 q v).2
    | R q => exact hnonS.2 q

/-- Any positive solution `(x, y)` of `Γ₁ = Γ₂ = 0` yields a state `mixedState p x y ∈ omegaSet p`
with `totalPop = S0` and strictly positive `S_q, L_{q0}, I_{q0}, R_q` coordinates. -/
theorem mixedState_mem_omegaSet_of_eq_zero (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg1 : gamma1 p x y = 0) (hg2 : gamma2 p x y = 0) :
    mixedState p x y ∈ omegaSet p ∧
      (∀ q : Fin 2, 0 < mixedState p x y (CompIdx.S q) ∧
        0 < mixedState p x y (CompIdx.L q 0) ∧
        0 < mixedState p x y (CompIdx.I q 0) ∧
        0 < mixedState p x y (CompIdx.R q)) := by
  have heq := (mixedState_slirVecField_eq_zero_iff p hβ hx hy).mpr ⟨hg1, hg2⟩
  have hpos : ∀ q : Fin 2, 0 < mixedState p x y (CompIdx.S q) ∧
      0 < mixedState p x y (CompIdx.L q 0) ∧ 0 < mixedState p x y (CompIdx.I q 0) ∧
      0 < mixedState p x y (CompIdx.R q) := fun q ↦ by
    rcases fin2_cases q with rfl | rfl
    · have := add_pos (mul_pos (hβ 0 0) hx) (mul_pos (hβ 0 1) hy)
      have := p.hε 0 0; have := p.hγ 0 0; have := p.hd 0
      simp only [mixedState_S0, mixedState_L00, mixedState_I00, mixedState_R0]
      exact ⟨by positivity, by positivity, hx, by positivity⟩
    · have := add_pos (mul_pos (hβ 1 0) hx) (mul_pos (hβ 1 1) hy)
      have := p.hε 1 0; have := p.hγ 1 0; have := p.hd 1
      simp only [mixedState_S1, mixedState_L10, mixedState_I10, mixedState_R1]
      exact ⟨by positivity, by positivity, hy, by positivity⟩
  have hnn : ∀ c, 0 ≤ mixedState p x y c := fun c ↦ by
    cases c with
    | S q => exact (hpos q).1.le
    | L q v => rcases fin2_cases v with rfl | rfl <;> simp [(hpos q).2.1.le]
    | I q v => rcases fin2_cases v with rfl | rfl <;> simp [(hpos q).2.2.1.le]
    | R q => exact (hpos q).2.2.2.le
  have hpop : ∀ q : Fin 2, totalPop (mixedState p x y) q ≤ S0 p q := fun q ↦ by
    have hsum : slirVecField p (mixedState p x y) (CompIdx.S q) +
        (∑ v : Fin 2, slirVecField p (mixedState p x y) (CompIdx.L q v)) +
        (∑ v : Fin 2, slirVecField p (mixedState p x y) (CompIdx.I q v)) +
        slirVecField p (mixedState p x y) (CompIdx.R q) = 0 := by
      simp only [heq, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    have halg : slirVecField p (mixedState p x y) (CompIdx.S q) +
        (∑ v : Fin 2, slirVecField p (mixedState p x y) (CompIdx.L q v)) +
        (∑ v : Fin 2, slirVecField p (mixedState p x y) (CompIdx.I q v)) +
        slirVecField p (mixedState p x y) (CompIdx.R q) =
        p.b q - p.d q * totalPop (mixedState p x y) q := by
      simp only [slirVecField_S, slirVecField_L, slirVecField_I, slirVecField_R, totalPop_apply,
        Finset.sum_sub_distrib, add_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; ring
    rw [halg] at hsum; rw [S0_apply]; linarith [(by field_simp [(p.hd q).ne']; linarith :
      totalPop (mixedState p x y) q = p.b q / p.d q)]
  exact (mem_omegaSet_iff p _).mpr ⟨hnn, hpop⟩ |> fun hm ↦ ⟨hm, hpos⟩

private lemma hasFDerivAt_quad_zero (a₁ a₂ b c d : ℝ) (z₀ : ℝ × ℝ)
    (hx : 2 * a₁ * z₀.1 + b * z₀.2 - c = 0) (hy : b * z₀.1 + 2 * a₂ * z₀.2 - d = 0) :
    HasFDerivAt
      (fun z : ℝ × ℝ ↦ a₁ * z.1 ^ 2 + b * z.1 * z.2 + a₂ * z.2 ^ 2 - c * z.1 - d * z.2)
      (0 : ℝ × ℝ →L[ℝ] ℝ) z₀ := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z₀)
  have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z₀)
  have h1 := ((hf.mul hf).const_mul a₁).add ((hf.mul hg).const_mul b)
  have h2 := ((h1.add ((hg.mul hg).const_mul a₂)).sub (hf.const_mul c)).sub (hg.const_mul d)
  have hfn :
      (fun z : ℝ × ℝ ↦ a₁ * z.1 ^ 2 + b * z.1 * z.2 + a₂ * z.2 ^ 2 - c * z.1 - d * z.2) =
        ((((fun y ↦ a₁ * (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) *
              ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ)) y) +
            fun y ↦ b * (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) *
              ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) y) +
            fun y ↦ a₂ * (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) *
              ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) y) -
          fun y ↦ c * (ContinuousLinearMap.fst ℝ ℝ ℝ) y) -
          fun y ↦ d * (ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    ext z; simp [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; ring
  have hd0 :
      (0 : ℝ × ℝ →L[ℝ] ℝ) =
        a₁ • ((ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
            b • ((ContinuousLinearMap.fst ℝ ℝ ℝ) z₀ • ContinuousLinearMap.snd ℝ ℝ ℝ +
              (ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          a₂ • ((ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ • ContinuousLinearMap.snd ℝ ℝ ℝ +
            (ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) -
        c • ContinuousLinearMap.fst ℝ ℝ ℝ -
      d • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro v
    simp [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    linear_combination -(v.1 * hx + v.2 * hy)
  rw [hfn, hd0]; exact h2

/-- Algebraic and differential geometric properties of `Γ₁` and `Γ₂` (`main.tex:1736-1815`):
origin intersection, intercepts, negative discriminants, critical-point centers `C₁ ∈ Q₄`,
`C₂ ∈ Q₂`, and tangent signs at `(0, 0)` when `1 < R0pv p 0 0` and `R0pv p 1 0 < 1`. -/
theorem gamma1_gamma2_geometry (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) :
    (gamma1 p 0 0 = 0 ∧ gamma2 p 0 0 = 0) ∧
    (∀ x, gamma1 p x 0 = (p.β 0 0 0 * x - p.d 0 * (R0pv p 0 0 - 1)) * x) ∧
    (∀ y, gamma1 p 0 y = -(p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0) * y) ∧
    (∀ x, gamma2 p x 0 = -(p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0) * x) ∧
    (∀ y, gamma2 p 0 y = (p.β 1 1 0 * y - p.d 1 * (R0pv p 1 0 - 1)) * y) ∧
    (-(p.β 0 1 0) ^ 2 < 0 ∧ -(p.β 1 0 0) ^ 2 < 0) ∧
    (0 < (gamma1Center p).1 ∧ (gamma1Center p).2 < 0 ∧
      (gamma2Center p).1 < 0 ∧ 0 < (gamma2Center p).2) ∧
    HasFDerivAt (fun z : ℝ × ℝ ↦ gamma1 p z.1 z.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (gamma1Center p) ∧
    HasFDerivAt (fun z : ℝ × ℝ ↦ gamma2 p z.1 z.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (gamma2Center p) ∧
    (1 < R0pv p 0 0 → (gamma1Tangent p 0 0).1 < 0 ∧ 0 < (gamma1Tangent p 0 0).2) ∧
    (R0pv p 1 0 < 1 → 0 < (gamma2Tangent p 0 0).1 ∧ 0 < (gamma2Tangent p 0 0).2) := by
  have hR00 := R0pv_pos_of_pos p 0 (hβ 0 0); have hR10 := R0pv_pos_of_pos p 1 (hβ 1 1)
  have hβ00 := hβ 0 0; have hβ01 := hβ 0 1; have hβ10 := hβ 1 0; have hβ11 := hβ 1 1
  have hd0 := p.hd 0; have hd1 := p.hd 1
  refine ⟨⟨by simp, by simp⟩,
      fun _ ↦ by simp only [gamma1_apply]; ring,
      fun _ ↦ by simp only [gamma1_apply]; ring,
      fun _ ↦ by simp only [gamma2_apply]; ring,
      fun _ ↦ by simp only [gamma2_apply]; ring,
      ⟨neg_lt_zero.mpr (pow_pos hβ01 2), neg_lt_zero.mpr (pow_pos hβ10 2)⟩,
      ⟨by simp only [gamma1Center_apply]; positivity,
       by simp only [gamma1Center_apply]; exact neg_neg_of_pos (by positivity),
       by simp only [gamma2Center_apply]; exact neg_neg_of_pos (by positivity),
       by simp only [gamma2Center_apply]; positivity⟩, ?_, ?_, ?_, ?_⟩
  · have hq := hasFDerivAt_quad_zero (p.β 0 0 0) 0 (p.β 0 1 0) (p.d 0 * (R0pv p 0 0 - 1))
      (p.β 0 1 0 / p.β 0 0 0 * p.d 0 * R0pv p 0 0) (gamma1Center p)
      (by simp only [gamma1Center_apply]; field_simp [hβ00.ne', hβ01.ne']; ring)
      (by simp only [gamma1Center_apply]; field_simp [hβ00.ne', hβ01.ne']; ring)
    convert hq using 1; ext z; simp only [gamma1_apply]; ring
  · have hq := hasFDerivAt_quad_zero 0 (p.β 1 1 0) (p.β 1 0 0)
      (p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0) (p.d 1 * (R0pv p 1 0 - 1)) (gamma2Center p)
      (by simp only [gamma2Center_apply]; field_simp [hβ10.ne', hβ11.ne']; ring)
      (by simp only [gamma2Center_apply]; field_simp [hβ10.ne', hβ11.ne']; ring)
    convert hq using 1; ext z; simp only [gamma2_apply]; ring
  · intro h1; simp only [gamma1Tangent_apply, mul_zero, zero_sub, sub_zero]
    exact ⟨neg_neg_of_pos (by positivity), mul_pos hd0 (sub_pos.mpr h1)⟩
  · intro h2; simp only [gamma2Tangent_apply, mul_zero, add_zero, zero_sub, sub_zero]
    exact ⟨neg_pos.mpr (mul_neg_of_pos_of_neg hd1 (sub_neg.mpr h2)), by positivity⟩

end AppendixDReduction

/-! ### 2. Existence and Uniqueness of the Positive Intersection in `(40)` -/

section MixedEquilibriumExistence

private def gAux (d a b R x : ℝ) : ℝ := (d / (d * R / a - x) - a) / b
private def xMax (p : ModelParams (Fin 2) (Fin 2)) : ℝ := p.d 0 * R0pv p 0 0 / p.β 0 0 0
private def yMax (p : ModelParams (Fin 2) (Fin 2)) : ℝ := p.d 1 * R0pv p 1 0 / p.β 1 1 0
private def xMin (p : ModelParams (Fin 2) (Fin 2)) : ℝ :=
  max 0 (p.d 0 * (R0pv p 0 0 - 1) / p.β 0 0 0)
private def yMin (p : ModelParams (Fin 2) (Fin 2)) : ℝ :=
  max 0 (p.d 1 * (R0pv p 1 0 - 1) / p.β 1 1 0)
private def g1 (p : ModelParams (Fin 2) (Fin 2)) (x : ℝ) : ℝ :=
  gAux (p.d 0) (p.β 0 0 0) (p.β 0 1 0) (R0pv p 0 0) x
private def y1 (p : ModelParams (Fin 2) (Fin 2)) (x : ℝ) : ℝ := x * g1 p x
private def g2 (p : ModelParams (Fin 2) (Fin 2)) (y : ℝ) : ℝ :=
  gAux (p.d 1) (p.β 1 1 0) (p.β 1 0 0) (R0pv p 1 0) y
private def Hfun (p : ModelParams (Fin 2) (Fin 2)) (x : ℝ) : ℝ := g1 p x * g2 p (y1 p x)

private lemma xMin_lt_xMax {d a R : ℝ} (hd : 0 < d) (ha : 0 < a) (hR : 0 < R) :
    max 0 (d * (R - 1) / a) < d * R / a :=
  max_lt (by positivity)
    (by linarith [div_pos hd ha, show d * R / a - d * (R - 1) / a = d / a by ring])

private lemma gAux_at_intercept {d a b R : ℝ} (hd : 0 < d) (hb : 0 < b) :
    gAux d a b R (d * (R - 1) / a) = 0 := by
  have hden : d * R / a - d * (R - 1) / a = d / a := by ring
  simp only [gAux, hden]; field_simp [hd.ne', hb.ne']; ring

private lemma quad_eq_zero_iff_of_pos {d a b R x y : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    a * x ^ 2 + b * x * y - d * (R - 1) * x - b / a * d * R * y = 0 ↔
      x < d * R / a ∧ y = x * gAux d a b R x := by
  have hfac : a * x ^ 2 + b * x * y - d * (R - 1) * x - b / a * d * R * y =
      x * (d - a * (d * R / a - x)) - b * (d * R / a - x) * y := by
    field_simp [ha.ne']; ring
  rw [hfac]; constructor
  · intro h
    have hxM : x < d * R / a := by
      by_contra hge
      have hle : d * R / a - x ≤ 0 := sub_nonpos.mpr (not_lt.mp hge)
      have h1 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hb.le hle) hy.le
      have h2 : 0 < x * (d - a * (d * R / a - x)) := mul_pos hx (by nlinarith)
      linarith
    have hden := sub_ne_zero.mpr hxM.ne'
    have hden2 : d * R - x * a ≠ 0 := fun h0 ↦
      hden (by rw [sub_eq_zero, div_eq_iff ha.ne']; linarith)
    refine ⟨hxM, mul_left_cancel₀ (mul_pos hb (sub_pos.mpr hxM)).ne' ?_⟩
    simp only [gAux]
    calc b * (d * R / a - x) * y = x * (d - a * (d * R / a - x)) := by linarith
      _ = b * (d * R / a - x) * (x * ((d / (d * R / a - x) - a) / b)) := by
          rw [show d * R / a - x = (d * R - x * a) / a by field_simp [ha.ne']]
          field_simp [hden2, ha.ne', hb.ne']
  · rintro ⟨hxM, rfl⟩
    have hden := sub_ne_zero.mpr hxM.ne'
    have hden2 : d * R - x * a ≠ 0 := fun h0 ↦
      hden (by rw [sub_eq_zero, div_eq_iff ha.ne']; linarith)
    simp only [gAux]
    rw [show d * R / a - x = (d * R - x * a) / a by field_simp [ha.ne']]
    field_simp [hden2, ha.ne', hb.ne']; ring

private lemma gAux_nonneg {d a b R x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : d * (R - 1) / a ≤ x) (hhi : x < d * R / a) : 0 ≤ gAux d a b R x := by
  have hmul : a * (d * R / a - x) ≤ d := by
    have := (div_le_iff₀ ha).mp hlo; field_simp [ha.ne'] at this ⊢; linarith
  exact div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr hhi)).mpr hmul)) hb.le

private lemma gAux_pos {d a b R x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : d * (R - 1) / a < x) (hhi : x < d * R / a) : 0 < gAux d a b R x := by
  have hmul : a * (d * R / a - x) < d := by
    have := (div_lt_iff₀ ha).mp hlo; field_simp [ha.ne'] at this ⊢; linarith
  exact div_pos (sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr hhi)).mpr hmul)) hb

private lemma gAux_strictMonoOn {d a b R : ℝ} (hd : 0 < d) (hb : 0 < b) :
    StrictMonoOn (gAux d a b R) (Set.Iio (d * R / a)) := fun _ _ _ hc hac ↦
  div_lt_div_of_pos_right (sub_lt_sub_right
    (div_lt_div_of_pos_left hd (sub_pos.mpr hc) (by linarith)) _) hb

private lemma continuousOn_gAux {d a b R u v : ℝ} (hv : v < d * R / a) :
    ContinuousOn (gAux d a b R) (Set.Icc u v) :=
  ((continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun _ (hx : _ ∈ Set.Icc u v) ↦
    (sub_pos.mpr (hx.2.trans_lt hv)).ne').sub continuousOn_const).div_const _

private lemma y1_strictMonoOn (p : ModelParams (Fin 2) (Fin 2)) (hβ : ∀ q r, 0 < p.β q r 0) :
    StrictMonoOn (y1 p) (Set.Ico (xMin p) (xMax p)) := fun _ ha _ hb hab ↦ by
  have hga := gAux_nonneg (hβ 0 0) (hβ 0 1) (le_trans (le_max_right _ _) ha.1) ha.2
  have hlt := gAux_strictMonoOn (p.hd 0) (hβ 0 1) ha.2 hb.2 hab
  calc _ * g1 p _ ≤ _ * g1 p _ := mul_le_mul_of_nonneg_right hab.le hga
    _ < _ * g1 p _ := mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt ((le_max_left _ _).trans ha.1) hab)

private lemma Hfun_strictMonoOn (p : ModelParams (Fin 2) (Fin 2)) (hβ : ∀ q r, 0 < p.β q r 0) :
    StrictMonoOn (Hfun p)
      {x ∈ Set.Ico (xMin p) (xMax p) | yMin p ≤ y1 p x ∧ y1 p x < yMax p} :=
  fun a ha b hb hab ↦ by
    have hga := gAux_nonneg (hβ 0 0) (hβ 0 1) (le_trans (le_max_right _ _) ha.1.1) ha.1.2
    have hg1 := gAux_strictMonoOn (p.hd 0) (hβ 0 1) ha.1.2 hb.1.2 hab
    have hy_lt := y1_strictMonoOn p hβ ha.1 hb.1 hab
    have hg2 := gAux_strictMonoOn (p.hd 1) (hβ 1 0) ha.2.2 hb.2.2 hy_lt
    have hg2b := gAux_pos (hβ 1 1) (hβ 1 0) ((le_max_right _ _).trans_lt (ha.2.1.trans_lt hy_lt))
      hb.2.2
    calc g1 p a * g2 p (y1 p a) ≤ g1 p a * g2 p (y1 p b) := mul_le_mul_of_nonneg_left hg2.le hga
      _ < g1 p b * g2 p (y1 p b) := mul_lt_mul_of_pos_right hg1 hg2b

/-- Any positive solution `(x, y)` of `Γ₁(x, y) = 0` and `Γ₂(x, y) = 0` lies inside the
Appendix D box `(40)`. -/
theorem gamma1_gamma2_zero_mem_box (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hg1 : gamma1 p x y = 0) (hg2 : gamma2 p x y = 0) :
    p.d 0 * (R0pv p 0 0 - 1) / p.β 0 0 0 < x ∧ x < p.d 0 * R0pv p 0 0 / p.β 0 0 0 ∧
      p.d 1 * (R0pv p 1 0 - 1) / p.β 1 1 0 < y ∧ y < p.d 1 * R0pv p 1 0 / p.β 1 1 0 := by
  obtain ⟨hxM, rfl⟩ := (quad_eq_zero_iff_of_pos (p.hd 0) (hβ 0 0) (hβ 0 1) hx hy).mp hg1
  have hg2' : p.β 1 1 0 * y1 p x ^ 2 + p.β 1 0 0 * y1 p x * x -
      p.d 1 * (R0pv p 1 0 - 1) * y1 p x - p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 * x = 0 := by
    dsimp [y1, g1]; rw [gamma2_apply] at hg2; linear_combination hg2
  obtain ⟨hyM, hxy⟩ := (quad_eq_zero_iff_of_pos (p.hd 1) (hβ 1 1) (hβ 1 0) hy hx).mp hg2'
  have hg1p : 0 < g1 p x := pos_of_mul_pos_right hy hx.le
  have hg2p : 0 < g2 p (y1 p x) := pos_of_mul_pos_right (hxy ▸ hx) hy.le
  have hx_lo : p.d 0 * (R0pv p 0 0 - 1) / p.β 0 0 0 < x := by
    have hmul := (lt_div_iff₀ (sub_pos.mpr hxM)).mp
      (sub_pos.mp ((div_pos_iff_of_pos_right (hβ 0 1)).mp hg1p))
    rw [div_lt_iff₀ (hβ 0 0)]; field_simp [(hβ 0 0).ne'] at hmul ⊢; linarith
  have hy_lo : p.d 1 * (R0pv p 1 0 - 1) / p.β 1 1 0 < y1 p x := by
    have hmul := (lt_div_iff₀ (sub_pos.mpr hyM)).mp
      (sub_pos.mp ((div_pos_iff_of_pos_right (hβ 1 0)).mp hg2p))
    dsimp [y1, g1]; rw [div_lt_iff₀ (hβ 1 1)]; field_simp [(hβ 1 1).ne'] at hmul ⊢; linarith
  exact ⟨hx_lo, hxM, hy_lo, hyM⟩

private lemma Hfun_zero_lt_one (p : ModelParams (Fin 2) (Fin 2)) (hβ : ∀ q r, 0 < p.β q r 0)
    (hR0 : 1 < R0v p 0) (h0 : R0pv p 0 0 ≤ 1) (h1 : R0pv p 1 0 ≤ 1) : Hfun p 0 < 1 := by
  have hB01 : 0 < BvMatrix p 0 0 1 := by
    simp only [BvMatrix_apply]
    have := hβ 0 1; have := p.hε 1 0; have := p.hγ 1 0; have := p.hd 1; have := S0_pos p 0
    positivity
  have hB10 : 0 < BvMatrix p 0 1 0 := by
    simp only [BvMatrix_apply]
    have := hβ 1 0; have := p.hε 0 0; have := p.hγ 0 0; have := p.hd 0; have := S0_pos p 1
    positivity
  have hHeq : Hfun p 0 =
      (1 - R0pv p 0 0) * (1 - R0pv p 1 0) / (BvMatrix p 0 0 1 * BvMatrix p 0 1 0) := by
    simp only [Hfun, y1, zero_mul, g1, g2, gAux, sub_zero, BvMatrix_apply, R0pv_def, S0_apply]
    field_simp [(hβ 0 0).ne', (hβ 0 1).ne', (hβ 1 0).ne', (hβ 1 1).ne', (p.hb 0).ne',
      (p.hb 1).ne', (p.hd 0).ne', (p.hd 1).ne', (p.hε 0 0).ne', (p.hε 1 0).ne',
      (add_pos (p.hε 0 0) (p.hd 0)).ne', (add_pos (p.hγ 0 0) (p.hd 0)).ne',
      (add_pos (p.hε 1 0) (p.hd 1)).ne', (add_pos (p.hγ 1 0) (p.hd 1)).ne']
  rw [hHeq, div_lt_one (mul_pos hB01 hB10)]
  exact R0pv_lt_det_one_sub_BvMatrix p hR0 h0 h1

/-- Under positive pathogen-1 transmission rates `β_{qr0} > 0` and `R_0^1 > 1`, the system
`Γ₁(x, y) = 0, Γ₂(x, y) = 0` has a unique positive solution `(x, y) ∈ (0, ∞)²`. -/
theorem existsUnique_pos_gamma1_gamma2_zero (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) (hR0₁ : 1 < R0v p 0) :
    ∃! z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧ gamma1 p z.1 z.2 = 0 ∧ gamma2 p z.1 z.2 = 0 := by
  have hx0_lt : xMin p < xMax p := xMin_lt_xMax (p.hd 0) (hβ 0 0) (R0pv_pos_of_pos p 0 (hβ 0 0))
  have hy0_lt : yMin p < yMax p := xMin_lt_xMax (p.hd 1) (hβ 1 1) (R0pv_pos_of_pos p 1 (hβ 1 1))
  have hyMax_pos : 0 < yMax p := lt_of_le_of_lt (le_max_left 0 _) hy0_lt
  have hβ00 := hβ 0 0; have hβ01 := hβ 0 1; have hβ10 := hβ 1 0; have hβ11 := hβ 1 1
  have hd0 := p.hd 0; have hd1 := p.hd 1
  let z : ℝ := (xMin p + xMax p) / 2
  have hz_gt : xMin p < z := by dsimp [z]; linarith
  have hz_lt : z < xMax p := by dsimp [z]; linarith
  have hz_pos : 0 < z := lt_of_le_of_lt (le_max_left 0 _) hz_gt
  let δ₁ := min ((xMax p - z) / 2) (z * p.d 0 / (2 * (z * p.β 0 0 0 + p.β 0 1 0 * yMax p)))
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by positivity)
  let x₁ : ℝ := xMax p - δ₁
  have hx₁_gt : z < x₁ := by
    have := min_le_left ((xMax p - z) / 2) (z * p.d 0 / (2 * (z * p.β 0 0 0 + p.β 0 1 0 * yMax p)))
    dsimp [x₁]; linarith
  have hx₁_lt : x₁ < xMax p := by dsimp [x₁]; linarith
  have hy₁_gt : yMax p < y1 p x₁ := by
    have hmul : δ₁ * (2 * (z * p.β 0 0 0 + p.β 0 1 0 * yMax p)) ≤ z * p.d 0 :=
      (le_div_iff₀ (by positivity : 0 < 2 * (z * p.β 0 0 0 + p.β 0 1 0 * yMax p))).mp
        (min_le_right _ _)
    have hdiv : (z * p.β 0 0 0 + p.β 0 1 0 * yMax p) / z < p.d 0 / δ₁ := by
      rw [div_lt_div_iff₀ hz_pos hδ₁]; nlinarith
    have hsub : yMax p < z * g1 p x₁ := by
      simp only [g1, gAux,
        show p.d 0 * R0pv p 0 0 / p.β 0 0 0 - x₁ = δ₁ by dsimp [x₁, xMax]; ring]
      rw [← mul_div_assoc, lt_div_iff₀ hβ01]; linarith [(div_lt_iff₀ hz_pos).mp hdiv]
    exact hsub.trans (mul_lt_mul_of_pos_right hx₁_gt
      (gAux_pos hβ00 hβ01 ((le_max_right _ _).trans_lt (hz_gt.trans hx₁_gt)) hx₁_lt))
  have hyx₀ : y1 p (xMin p) = 0 := by
    by_cases hR1 : 1 < R0pv p 0 0
    · rw [y1, g1, xMin, max_eq_right (div_pos (mul_pos hd0 (sub_pos.mpr hR1)) hβ00).le,
        gAux_at_intercept hd0 hβ01, mul_zero]
    · rw [xMin, max_eq_left (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        hd0.le (sub_nonpos.mpr (not_lt.mp hR1))) hβ00.le), y1, zero_mul]
  obtain ⟨b, hb_mem, hby⟩ := intermediate_value_Icc (hz_gt.trans hx₁_gt).le
    (continuousOn_id.mul (continuousOn_gAux hx₁_lt))
    ⟨by change y1 p (xMin p) ≤ yMax p; rw [hyx₀]; exact hyMax_pos.le, hy₁_gt.le⟩
  change y1 p b = yMax p at hby
  have hb_gt : xMin p < b := lt_of_le_of_ne hb_mem.1 fun h ↦ by linarith [h ▸ hby, hyx₀]
  have hb_lt : b < xMax p := (lt_of_le_of_ne hb_mem.2 fun h ↦ by linarith [h ▸ hby]).trans hx₁_lt
  have ha_ex : ∃ a ∈ Set.Ico (xMin p) b, y1 p a = yMin p ∧ Hfun p a < 1 := by
    by_cases hR2 : 1 < R0pv p 1 0
    · have hy0_pos : 0 < yMin p :=
        lt_of_lt_of_le (div_pos (mul_pos hd1 (sub_pos.mpr hR2)) hβ11) (le_max_right _ _)
      obtain ⟨a, ha_mem, hay⟩ := intermediate_value_Icc hb_gt.le
        (continuousOn_id.mul (continuousOn_gAux hb_lt))
        ⟨by change y1 p (xMin p) ≤ yMin p; rw [hyx₀]; exact hy0_pos.le,
          by change yMin p ≤ y1 p b; rw [hby]; exact hy0_lt.le⟩
      change y1 p a = yMin p at hay
      have hg2z : g2 p (yMin p) = 0 := by
        rw [g2, yMin, max_eq_right (div_pos (mul_pos hd1 (sub_pos.mpr hR2)) hβ11).le,
          gAux_at_intercept hd1 hβ10]
      refine ⟨a, ⟨ha_mem.1, lt_of_le_of_ne ha_mem.2 fun h ↦ by linarith [h ▸ hay, hby, hy0_lt]⟩,
        hay, ?_⟩
      rw [Hfun, hay, hg2z, mul_zero]; exact zero_lt_one
    · have hy0z : yMin p = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hd1.le (sub_nonpos.mpr (not_lt.mp hR2))) hβ11.le)
      refine ⟨xMin p, ⟨le_rfl, hb_gt⟩, by rw [hyx₀, hy0z], ?_⟩
      by_cases hR1 : 1 < R0pv p 0 0
      · have hg1z : g1 p (xMin p) = 0 := by
          rw [g1, xMin, max_eq_right (div_pos (mul_pos hd0 (sub_pos.mpr hR1)) hβ00).le,
            gAux_at_intercept hd0 hβ01]
        simp only [Hfun, hg1z, zero_mul]; exact zero_lt_one
      · have hx0z : xMin p = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hd0.le (sub_nonpos.mpr (not_lt.mp hR1))) hβ00.le)
        exact hx0z ▸ Hfun_zero_lt_one p hβ hR0₁ (not_lt.mp hR1) (not_lt.mp hR2)
  obtain ⟨a, ⟨ha_ge, ha_lt⟩, hay, haH⟩ := ha_ex
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hgm : 0 < g1 p m :=
    gAux_pos hβ00 hβ01 ((le_max_right _ _).trans_lt (ha_ge.trans_lt ham)) (hmb.trans hb_lt)
  have hym_lt : y1 p m < yMax p :=
    hby ▸ y1_strictMonoOn p hβ ⟨ha_ge.trans ham.le, hmb.trans hb_lt⟩ ⟨hb_gt.le, hb_lt⟩ hmb
  let δ₂ := min ((yMax p - y1 p m) / 2) (p.d 1 / (2 * (p.β 1 1 0 + p.β 1 0 0 / g1 p m)))
  have hδ₂ : 0 < δ₂ := lt_min (by linarith) (by positivity)
  let y_t : ℝ := yMax p - δ₂
  have hyt_gt : y1 p m < y_t := by
    have := min_le_left ((yMax p - y1 p m) / 2) (p.d 1 / (2 * (p.β 1 1 0 + p.β 1 0 0 / g1 p m)))
    dsimp [y_t]; linarith
  have hyt_lt : y_t < yMax p := by dsimp [y_t]; linarith
  have hg2_gt : 1 / g1 p m < g2 p y_t := by
    have hmul : δ₂ * (2 * (p.β 1 1 0 + p.β 1 0 0 / g1 p m)) ≤ p.d 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * (p.β 1 1 0 + p.β 1 0 0 / g1 p m))).mp
        (min_le_right _ _)
    simp only [g2, gAux, show p.d 1 * R0pv p 1 0 / p.β 1 1 0 - y_t = δ₂ by
      dsimp [y_t, yMax]; ring]
    rw [lt_div_iff₀ hβ10, lt_sub_iff_add_lt, lt_div_iff₀ hδ₂]
    linarith [show (1 / g1 p m * p.β 1 0 0 + p.β 1 1 0) * δ₂ =
      (p.β 1 1 0 + p.β 1 0 0 / g1 p m) * δ₂ by ring]
  obtain ⟨x_hi, hxhi_mem, hxhi_y⟩ := intermediate_value_Icc hmb.le
    (continuousOn_id.mul (continuousOn_gAux hb_lt))
    ⟨hyt_gt.le, by change y_t ≤ y1 p b; rw [hby]; exact hyt_lt.le⟩
  change y1 p x_hi = y_t at hxhi_y
  have hxhi_gt : m < x_hi := lt_of_le_of_ne hxhi_mem.1 fun h ↦ by linarith [h ▸ hxhi_y, hyt_gt]
  have hxhi_lt : x_hi < b := lt_of_le_of_ne hxhi_mem.2 fun h ↦ by linarith [h ▸ hxhi_y, hby, hyt_lt]
  have hxhi_H : 1 < Hfun p x_hi := by
    have hg_lt := gAux_strictMonoOn hd0 hβ01 (hmb.trans hb_lt) (hxhi_lt.trans hb_lt) hxhi_gt
    rw [Hfun, hxhi_y]
    calc 1 = g1 p m * (1 / g1 p m) := (mul_one_div_cancel hgm.ne').symm
      _ < g1 p x_hi * (1 / g1 p m) := mul_lt_mul_of_pos_right hg_lt (one_div_pos.mpr hgm)
      _ < g1 p x_hi * g2 p y_t := mul_lt_mul_of_pos_left hg2_gt (hgm.trans hg_lt)
  have hH_cont : ContinuousOn (Hfun p) (Set.Icc a x_hi) := by
    refine (continuousOn_gAux (hxhi_lt.trans hb_lt)).mul
      ((continuousOn_gAux (u := 0) hyt_lt).comp
        (continuousOn_id.mul (continuousOn_gAux (hxhi_lt.trans hb_lt))) fun x hx ↦ ⟨?_, ?_⟩)
    · exact (le_max_left _ _).trans (hay ▸ (y1_strictMonoOn p hβ).monotoneOn
        ⟨ha_ge, ha_lt.trans hb_lt⟩ ⟨ha_ge.trans hx.1, hx.2.trans_lt (hxhi_lt.trans hb_lt)⟩ hx.1)
    · exact hxhi_y ▸ (y1_strictMonoOn p hβ).monotoneOn
        ⟨ha_ge.trans hx.1, hx.2.trans_lt (hxhi_lt.trans hb_lt)⟩
        ⟨ha_ge.trans (ham.trans hxhi_gt).le, hxhi_lt.trans hb_lt⟩ hx.2
  obtain ⟨x_s, hxs_mem, hxs_H⟩ := intermediate_value_Icc (ham.trans hxhi_gt).le hH_cont
    ⟨haH.le, hxhi_H.le⟩
  have hxs_gt : a < x_s := lt_of_le_of_ne hxs_mem.1 fun h ↦ by linarith [h ▸ hxs_H, haH]
  have hxs_hi : x_s < x_hi := lt_of_le_of_ne hxs_mem.2 fun h ↦ by linarith [h ▸ hxs_H, hxhi_H]
  have hxs_pos : 0 < x_s := lt_of_le_of_lt ((le_max_left _ _).trans ha_ge) hxs_gt
  have hxs_Max : x_s < xMax p := hxs_hi.trans (hxhi_lt.trans hb_lt)
  let y_s : ℝ := y1 p x_s
  have hys_pos : 0 < y_s := lt_of_le_of_lt (le_max_left _ _) (hay ▸ y1_strictMonoOn p hβ
    ⟨ha_ge, ha_lt.trans hb_lt⟩ ⟨ha_ge.trans hxs_gt.le, hxs_Max⟩ hxs_gt)
  have hys_Max : y_s < yMax p := by
    have hlt := y1_strictMonoOn p hβ ⟨ha_ge.trans hxs_gt.le, hxs_Max⟩
      ⟨ha_ge.trans (ham.trans hxhi_gt).le, hxhi_lt.trans hb_lt⟩ hxs_hi
    dsimp [y_s]; rw [hxhi_y] at hlt; exact hlt.trans hyt_lt
  have hg1_s : gamma1 p x_s y_s = 0 :=
    (quad_eq_zero_iff_of_pos hd0 hβ00 hβ01 hxs_pos hys_pos).mpr ⟨hxs_Max, rfl⟩
  have hg2_s : gamma2 p x_s y_s = 0 := by
    have h2 := (quad_eq_zero_iff_of_pos hd1 hβ11 hβ10 hys_pos hxs_pos).mpr ⟨hys_Max, by
      change x_s = y_s * g2 p y_s
      dsimp [y_s, y1]
      change g1 p x_s * g2 p (x_s * g1 p x_s) = 1 at hxs_H
      rw [mul_assoc, hxs_H, mul_one]⟩
    rw [gamma2_apply]; linear_combination h2
  refine ⟨(x_s, y_s), ⟨hxs_pos, hys_pos, hg1_s, hg2_s⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx', hy', hg1', hg2'⟩
  dsimp only at hx' hy' hg1' hg2'
  have hb1 := gamma1_gamma2_zero_mem_box p hβ hxs_pos hys_pos hg1_s hg2_s
  have hb2 := gamma1_gamma2_zero_mem_box p hβ hx' hy' hg1' hg2'
  obtain ⟨_, hy1_s⟩ := (quad_eq_zero_iff_of_pos hd0 hβ00 hβ01 hxs_pos hys_pos).mp hg1_s
  obtain ⟨_, hy1'⟩ := (quad_eq_zero_iff_of_pos hd0 hβ00 hβ01 hx' hy').mp hg1'
  have hg2'_q : p.β 1 1 0 * y' ^ 2 + p.β 1 0 0 * y' * x' -
      p.d 1 * (R0pv p 1 0 - 1) * y' - p.β 1 0 0 / p.β 1 1 0 * p.d 1 * R0pv p 1 0 * x' = 0 := by
    rw [gamma2_apply] at hg2'; linear_combination hg2'
  obtain ⟨_, hxy'⟩ := (quad_eq_zero_iff_of_pos hd1 hβ11 hβ10 hy' hx').mp hg2'_q
  change y_s = y1 p x_s at hy1_s
  change y' = y1 p x' at hy1'
  change x' = y' * g2 p y' at hxy'
  have hH₁ : Hfun p x' = 1 := mul_left_cancel₀ hx'.ne' (by
    dsimp [Hfun]
    calc x' * (g1 p x' * g2 p (y1 p x')) = (x' * g1 p x') * g2 p (y1 p x') := by ring
      _ = y1 p x' * g2 p (y1 p x') := rfl
      _ = y' * g2 p y' := by rw [← hy1']
      _ = x' := hxy'.symm
      _ = x' * 1 := (mul_one x').symm)
  have hm₁ : x' ∈ {x ∈ Set.Ico (xMin p) (xMax p) | yMin p ≤ y1 p x ∧ y1 p x < yMax p} :=
    ⟨⟨max_le hx'.le hb2.1.le, hb2.2.1⟩, hy1' ▸ max_le hy'.le hb2.2.2.1.le, hy1' ▸ hb2.2.2.2⟩
  have hm₂ : x_s ∈ {x ∈ Set.Ico (xMin p) (xMax p) | yMin p ≤ y1 p x ∧ y1 p x < yMax p} :=
    ⟨⟨max_le hxs_pos.le hb1.1.le, hxs_Max⟩, max_le hys_pos.le hb1.2.2.1.le, hys_Max⟩
  have hx_eq : x' = x_s := by
    rcases lt_trichotomy x' x_s with hlt | heq | hgt
    · exact absurd (Hfun_strictMonoOn p hβ hm₁ hm₂ hlt) (by linarith)
    · exact heq
    · exact absurd (Hfun_strictMonoOn p hβ hm₂ hm₁ hgt) (by linarith)
  exact Prod.ext hx_eq (by rw [hy1', hx_eq, ← hy1_s])

/-- Existence and uniqueness of the positive mixed equilibrium `mixedState p x y` inside the
Appendix D box `(40)` whenever `β_{qr0} > 0` and `R_0^1 > 1`. -/
theorem exists_mixedEquilibrium_2p2v (p : ModelParams (Fin 2) (Fin 2))
    (hβ : ∀ q r, 0 < p.β q r 0) (hR0₁ : 1 < R0v p 0) :
    ∃ x y : ℝ,
      x ∈ Set.Ioc 0 (p.d 0 * R0pv p 0 0 / p.β 0 0 0) ∧
      y ∈ Set.Ioc 0 (p.d 1 * R0pv p 1 0 / p.β 1 1 0) ∧
      mixedState p x y ∈ omegaSet p ∧
      slirVecField p (mixedState p x y) = 0 ∧
      (∀ q : Fin 2, 0 < mixedState p x y (CompIdx.S q) ∧
        0 < mixedState p x y (CompIdx.L q 0) ∧
        0 < mixedState p x y (CompIdx.I q 0) ∧
        0 < mixedState p x y (CompIdx.R q)) ∧
      (∀ x' y', 0 < x' → 0 < y' → slirVecField p (mixedState p x' y') = 0 →
        x' = x ∧ y' = y) := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hg1, hg2⟩, huniq⟩ := existsUnique_pos_gamma1_gamma2_zero p hβ hR0₁
  have hbox := gamma1_gamma2_zero_mem_box p hβ hx hy hg1 hg2
  obtain ⟨hmem, hpos⟩ := mixedState_mem_omegaSet_of_eq_zero p hβ hx hy hg1 hg2
  refine ⟨x, y, ⟨hx, hbox.2.1.le⟩, ⟨hy, hbox.2.2.2.le⟩, hmem,
    (mixedState_slirVecField_eq_zero_iff p hβ hx hy).mpr ⟨hg1, hg2⟩, hpos,
    fun x' y' hx' hy' heq' ↦ ?_⟩
  have hp := huniq (x', y') ⟨hx', hy', (mixedState_slirVecField_eq_zero_iff p hβ hx' hy').mp heq'⟩
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end MixedEquilibriumExistence

/-! ### 3. Theorem 4: Pathogen-2 Extinction and Mixed Equilibrium (`th:exist-mixed-EP`) -/

section Theorem4MixedEP

private lemma mem_omegaSet_S_le {σ ν : Type*} [Fintype ν] {p : ModelParams σ ν}
    {y : CompIdx σ ν → ℝ} (hy : y ∈ omegaSet p) (q : σ) : y (CompIdx.S q) ≤ S0 p q := by
  rw [mem_omegaSet_iff] at hy; have hpop := hy.2 q; rw [totalPop_apply] at hpop
  have hL := Finset.sum_nonneg (s := Finset.univ) fun (v : ν) _ ↦ hy.1 (CompIdx.L q v)
  have hI := Finset.sum_nonneg (s := Finset.univ) fun (v : ν) _ ↦ hy.1 (CompIdx.I q v)
  linarith [hy.1 (CompIdx.R q)]

private lemma coord_hasDerivWithinAt {x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ}
    {v : CompIdx (Fin 2) (Fin 2) → ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt x v s t) (c : CompIdx (Fin 2) (Fin 2)) :
    HasDerivWithinAt (fun τ ↦ x τ c) (v c) s t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CompIdx (Fin 2) (Fin 2) ↦ ℝ)
    c).hasFDerivAt.comp_hasDerivWithinAt t h

/-- The pathogen-2-free subset `{x ∈ Ω | L_{q1} = I_{q1} = 0}` is positively invariant under
`slirVecField p`. -/
theorem isPositivelyInvariant_pathogen2Free (p : ModelParams (Fin 2) (Fin 2)) :
    ODE.IsPositivelyInvariant (slirVecField p)
      {x ∈ omegaSet p | ∀ q : Fin 2, x (CompIdx.L q 1) = 0 ∧ x (CompIdx.I q 1) = 0} := by
  rw [ODE.isPositivelyInvariant_iff]; intro x hx hx₀ t ht
  have hx_om : ∀ s ≥ (0 : ℝ), x s ∈ omegaSet p :=
    fun s hs ↦ isPositivelyInvariant_omegaSet p x hx hx₀.1 s hs
  refine ⟨hx_om t ht, ?_⟩
  let y : ℝ → ℝ := fun s ↦ ∑ q : Fin 2, (x s (CompIdx.L q 1) + x s (CompIdx.I q 1))
  let y' : ℝ → ℝ := fun s ↦
    ∑ q : Fin 2, (slirVecField p (x s) (CompIdx.L q 1) + slirVecField p (x s) (CompIdx.I q 1))
  let K : ℝ := ∑ q : Fin 2, ∑ r : Fin 2, p.β q r 1 * S0 p q
  have hy_cont : ContinuousOn y (Set.Ici 0) := continuousOn_finsetSum _ fun q _ ↦
    ((continuous_apply (CompIdx.L q 1)).comp_continuousOn hx.continuousOn).add
      ((continuous_apply (CompIdx.I q 1)).comp_continuousOn hx.continuousOn)
  have hy_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Set.Ici s) s := fun s hs ↦
    HasDerivWithinAt.fun_sum fun q _ ↦
      (coord_hasDerivWithinAt (hx.hasDerivWithinAt_Ici hs) (CompIdx.L q 1)).add
        (coord_hasDerivWithinAt (hx.hasDerivWithinAt_Ici hs) (CompIdx.I q 1))
  have hy_le : ∀ s ∈ Set.Ici (0 : ℝ), y' s ≤ -(-K) * y s := fun s hs ↦ by
    have hx_nn := ((mem_omegaSet_iff p _).mp (hx_om s hs)).1
    have hS_le := mem_omegaSet_S_le (hx_om s hs)
    have hy'_le : y' s ≤ ∑ q : Fin 2, ∑ r : Fin 2, p.β q r 1 * S0 p q * x s (CompIdx.I r 1) := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [slirVecField_2p2v_L, slirVecField_2p2v_I]
      have h1 := mul_le_mul_of_nonneg_left (hS_le q)
        (add_nonneg (mul_nonneg (p.hβ q 0 1) (hx_nn (CompIdx.I 0 1)))
          (mul_nonneg (p.hβ q 1 1) (hx_nn (CompIdx.I 1 1))))
      have h2 := add_nonneg (mul_nonneg (p.hd q).le (hx_nn (CompIdx.L q 1)))
        (mul_nonneg (add_pos (p.hγ q 1) (p.hd q)).le (hx_nn (CompIdx.I q 1)))
      rw [Fin.sum_univ_two]; linarith
    have hI_le : ∀ r : Fin 2, x s (CompIdx.I r 1) ≤ y s := fun r ↦
      (le_add_of_nonneg_left (hx_nn (CompIdx.L r 1))).trans (Finset.single_le_sum
        (f := fun q ↦ x s (CompIdx.L q 1) + x s (CompIdx.I q 1))
        (fun q _ ↦ add_nonneg (hx_nn _) (hx_nn _)) (Finset.mem_univ r))
    calc y' s ≤ ∑ q : Fin 2, ∑ r : Fin 2, p.β q r 1 * S0 p q * x s (CompIdx.I r 1) := hy'_le
      _ ≤ ∑ q : Fin 2, ∑ r : Fin 2, p.β q r 1 * S0 p q * y s :=
          Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hI_le r) (mul_nonneg (p.hβ q r 1) (S0_pos p q).le)
      _ = -(-K) * y s := by simp only [K, Finset.sum_mul, neg_neg]
  have hy_bd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hy_cont hy_deriv hy_le ht
  have hy0 : y 0 = 0 := by simp [y, hx₀.2 0, hx₀.2 1]
  rw [hy0, zero_mul] at hy_bd
  have ht_nn := ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
  have hy_eq : y t = 0 :=
    le_antisymm hy_bd (Finset.sum_nonneg fun _ _ ↦ add_nonneg (ht_nn _) (ht_nn _))
  intro q
  have hterm := (Finset.single_le_sum (f := fun r ↦ x t (CompIdx.L r 1) + x t (CompIdx.I r 1))
    (fun _ _ ↦ add_nonneg (ht_nn _) (ht_nn _)) (Finset.mem_univ q)).trans hy_eq.le
  exact ⟨by linarith [ht_nn (CompIdx.L q 1), ht_nn (CompIdx.I q 1)],
    by linarith [ht_nn (CompIdx.L q 1), ht_nn (CompIdx.I q 1)]⟩

/-- When `R0v p 1 < 1`, the disease-free equilibrium is globally asymptotically stable in
`omegaSet (restrictPathogen p 1)` for the restricted pathogen-2 subsystem. -/
theorem pathogen2_subsystem_gas_of_R0v_lt_one (p : ModelParams (Fin 2) (Fin 2))
    (hR0₂ : R0v p 1 < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (slirVecField (restrictPathogen p 1))
      (omegaSet (restrictPathogen p 1)) (dfeState (restrictPathogen p 1)) :=
  theorem2_gas_R0 (restrictPathogen p 1) (by rwa [R0_restrictPathogen])

private def p2Lyap (ℓ : InfIdx (Fin 2) (Fin 1) → ℝ) (y : CompIdx (Fin 2) (Fin 2) → ℝ) : ℝ :=
  ∑ q : Fin 2, (ℓ (Sum.inl (q, 0)) * y (CompIdx.L q 1) + ℓ (Sum.inr (q, 0)) * y (CompIdx.I q 1))

private lemma pathogen2_weight_data (p : ModelParams (Fin 2) (Fin 2)) (hR0₂ : R0v p 1 < 1) :
    ∃ (ℓ : InfIdx (Fin 2) (Fin 1) → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < ℓ i) ∧
      ∀ i, ((GMatrix (restrictPathogen p 1) - WMatrix (restrictPathogen p 1))ᵀ *ᵥ ℓ) i ≤
        -c * ℓ i := by
  have hR2 : R0 (restrictPathogen p 1) < 1 := by rwa [R0_restrictPathogen]
  let ℓ := posLeftWeight (restrictPathogen p 1)
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : InfIdx (Fin 2) (Fin 1) ↦
      -((GMatrix (restrictPathogen p 1) - WMatrix (restrictPathogen p 1))ᵀ *ᵥ ℓ) i / ℓ i)
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos
    (neg_pos.mpr (G_sub_W_transpose_mulVec_posLeftWeight_neg (restrictPathogen p 1) hR2 i))
    (posLeftWeight_pos (restrictPathogen p 1) hR2 i)
  refine ⟨ℓ, c, hc, posLeftWeight_pos (restrictPathogen p 1) hR2, fun i ↦ ?_⟩
  linarith [(le_div_iff₀ (posLeftWeight_pos (restrictPathogen p 1) hR2 i)).mp
    (Finset.inf'_le (fun j : InfIdx (Fin 2) (Fin 1) ↦
      -((GMatrix (restrictPathogen p 1) - WMatrix (restrictPathogen p 1))ᵀ *ᵥ ℓ) j / ℓ j)
      (Finset.mem_univ i))]

private lemma pathogen2_V_exp_Icc (p : ModelParams (Fin 2) (Fin 2))
    {ℓ : InfIdx (Fin 2) (Fin 1) → ℝ} {c : ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (hℓ_ineq : ∀ i,
      ((GMatrix (restrictPathogen p 1) - WMatrix (restrictPathogen p 1))ᵀ *ᵥ ℓ) i ≤ -c * ℓ i)
    {T : ℝ} {x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ}
    (hx : ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x) (hx₀ : x 0 ∈ omegaSet p) :
    ∀ t ∈ Set.Icc 0 T, p2Lyap ℓ (x t) ≤ p2Lyap ℓ (x 0) * Real.exp (-c * t) := by
  let p₂ := restrictPathogen p 1
  let V : ℝ → ℝ := fun s ↦ p2Lyap ℓ (x s)
  let V' : ℝ → ℝ := fun s ↦ ∑ q : Fin 2,
    (ℓ (Sum.inl (q, 0)) * slirVecField p (x s) (CompIdx.L q 1) +
      ℓ (Sum.inr (q, 0)) * slirVecField p (x s) (CompIdx.I q 1))
  have hV_cont : ContinuousOn V (Set.Icc 0 T) := continuousOn_finsetSum _ fun q _ ↦
    (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn)).add
      (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn))
  have hV_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    HasDerivWithinAt.fun_sum fun q _ ↦
      ((coord_hasDerivWithinAt (hx.hasDerivWithinAt_Ici hs) (CompIdx.L q 1)).const_mul _).add
        ((coord_hasDerivWithinAt (hx.hasDerivWithinAt_Ici hs) (CompIdx.I q 1)).const_mul _)
  have hx_om := mem_omegaSet_of_isLocalForwardODESol p hx₀ hx
  have hV_le : ∀ s ∈ Set.Ico 0 T, V' s ≤ -c * V s := fun s hs ↦ by
    have hmem := hx_om s (Set.Ico_subset_Icc_self hs)
    have hx_nn := ((mem_omegaSet_iff p _).mp hmem).1
    have hS_le := mem_omegaSet_S_le hmem
    let xInf : InfIdx (Fin 2) (Fin 1) → ℝ :=
      Sum.elim (fun q0 ↦ x s (CompIdx.L q0.1 1)) (fun q0 ↦ x s (CompIdx.I q0.1 1))
    have hV_eq : V s = ℓ ⬝ᵥ xInf := by
      rw [dotProduct, sum_infIdx, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [xInf]
    have hV'_bound : V' s ≤ ℓ ⬝ᵥ ((GMatrix p₂ - WMatrix p₂) *ᵥ xInf) := by
      have hdot : ℓ ⬝ᵥ ((GMatrix p₂ - WMatrix p₂) *ᵥ xInf) = ∑ q : Fin 2,
          (ℓ (Sum.inl (q, 0)) * ((∑ r : Fin 2, S0 p q * p.β q r 1 * x s (CompIdx.I r 1)) -
            (p.ε q 1 + p.d q) * x s (CompIdx.L q 1)) +
          ℓ (Sum.inr (q, 0)) * (p.ε q 1 * x s (CompIdx.L q 1) -
            (p.γ q 1 + p.d q) * x s (CompIdx.I q 1))) := by
        rw [dotProduct, sum_infIdx, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Fin.sum_univ_one]; congr 2
        · rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp_rw [Matrix.mulVec, dotProduct, sum_infIdx, Fin.sum_univ_one, Fin.sum_univ_two]
          simp only [GMatrix_inl_inl, zero_mul, zero_add,
            GMatrix_inl_inr, G12Matrix_apply, WMatrix_inl_inr, p₂, S0_restrictPathogen,
            restrictPathogen_β, xInf]
          rcases fin2_cases q with rfl | rfl <;>
            simp [WMatrix_inl_inl, W11Matrix_apply, restrictPathogen_ε, restrictPathogen_d]
        · rw [Matrix.sub_mulVec, Pi.sub_apply]
          simp_rw [Matrix.mulVec, dotProduct, sum_infIdx, Fin.sum_univ_one]
          simp only [GMatrix_inr_inl, zero_mul, Finset.sum_const_zero, GMatrix_inr_inr, add_zero]
          rcases fin2_cases q with rfl | rfl <;>
            simp [WMatrix_inr_inl, W21Matrix_apply, WMatrix_inr_inr, W22Matrix_apply, p₂,
              restrictPathogen_ε, restrictPathogen_γ, restrictPathogen_d, xInf] <;> ring
      rw [hdot]
      refine Finset.sum_le_sum fun q _ ↦ add_le_add ?_ (by rw [slirVecField_2p2v_I])
      rw [slirVecField_2p2v_L]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (hℓ _).le
      have h1 := mul_le_mul_of_nonneg_left (hS_le q)
        (add_nonneg (mul_nonneg (p.hβ q 0 1) (hx_nn (CompIdx.I 0 1)))
          (mul_nonneg (p.hβ q 1 1) (hx_nn (CompIdx.I 1 1))))
      rw [Fin.sum_univ_two]; linarith
    have hdot_le : ℓ ⬝ᵥ ((GMatrix p₂ - WMatrix p₂) *ᵥ xInf) ≤ -c * V s := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hV_eq]
      simp_rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : 0 ≤ xInf i := by rcases i with ⟨q, _⟩ | ⟨q, _⟩ <;> exact hx_nn _
      nlinarith [hℓ_ineq i]
    exact hV'_bound.trans hdot_le
  intro t ht
  simpa only [sub_zero, neg_mul] using
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_deriv hV_le ht

private lemma p2Lyap_lower (ℓ : InfIdx (Fin 2) (Fin 1) → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {y : CompIdx (Fin 2) (Fin 2) → ℝ} (hy : ∀ c, 0 ≤ y c) (q : Fin 2) :
    Finset.univ.inf' Finset.univ_nonempty ℓ * y (CompIdx.L q 1) ≤ p2Lyap ℓ y ∧
      Finset.univ.inf' Finset.univ_nonempty ℓ * y (CompIdx.I q 1) ≤ p2Lyap ℓ y := by
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  change m * y (CompIdx.L q 1) ≤ p2Lyap ℓ y ∧ m * y (CompIdx.I q 1) ≤ p2Lyap ℓ y
  have hterm := Finset.single_le_sum
    (f := fun r ↦ ℓ (Sum.inl (r, 0)) * y (CompIdx.L r 1) + ℓ (Sum.inr (r, 0)) * y (CompIdx.I r 1))
    (fun r _ ↦ add_nonneg (mul_nonneg (hℓ _).le (hy _)) (mul_nonneg (hℓ _).le (hy _)))
    (Finset.mem_univ q)
  have hmL : m ≤ ℓ (Sum.inl (q, 0)) := Finset.inf'_le ℓ (Finset.mem_univ _)
  have hmI : m ≤ ℓ (Sum.inr (q, 0)) := Finset.inf'_le ℓ (Finset.mem_univ _)
  dsimp [p2Lyap]
  exact ⟨by nlinarith [hy (CompIdx.L q 1), hy (CompIdx.I q 1), hℓ (Sum.inr (q, 0))],
    by nlinarith [hy (CompIdx.L q 1), hy (CompIdx.I q 1), hℓ (Sum.inl (q, 0))]⟩

private lemma p2Lyap_upper (ℓ : InfIdx (Fin 2) (Fin 1) → ℝ)
    {y : CompIdx (Fin 2) (Fin 2) → ℝ} (hy : ∀ c, 0 ≤ y c) :
    p2Lyap ℓ y ≤ Finset.univ.sup' Finset.univ_nonempty ℓ *
      ∑ r : Fin 2, (y (CompIdx.L r 1) + y (CompIdx.I r 1)) := by
  let M := Finset.univ.sup' Finset.univ_nonempty ℓ
  rw [p2Lyap, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have h1 : ℓ (Sum.inl (r, 0)) ≤ M := Finset.le_sup' ℓ (Finset.mem_univ _)
  have h2 : ℓ (Sum.inr (r, 0)) ≤ M := Finset.le_sup' ℓ (Finset.mem_univ _)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (hy _)) (mul_le_mul_of_nonneg_right h2 (hy _))

/-- For `R0v p 1 < 1`, the pathogen-2 infected compartments `(L_{q1}, I_{q1})` are Lyapunov
stable around `0` inside `omegaSet p` for the full coupled two-pathogen ODE. -/
theorem pathogen2_lyapunovStable_omegaSet (p : ModelParams (Fin 2) (Fin 2)) (hR0₂ : R0v p 1 < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
      ∀ t ∈ Set.Icc 0 T, ∀ q : Fin 2,
        x t (CompIdx.L q 1) < ε ∧ x t (CompIdx.I q 1) < ε := by
  obtain ⟨ℓ, c, hc, hℓ, hℓ_ineq⟩ := pathogen2_weight_data p hR0₂
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  let M := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hℓ i
  have hM : 0 < M := lt_of_lt_of_le (hℓ (Sum.inl (0, 0))) (Finset.le_sup' ℓ (Finset.mem_univ _))
  intro ε hε
  refine ⟨ε * m / (4 * M + 1), by positivity, fun T _ x hx hx₀ hδ t ht q ↦ ?_⟩
  have hx₀_nn := ((mem_omegaSet_iff p _).mp hx₀).1
  have ht_nn := ((mem_omegaSet_iff p _).mp (mem_omegaSet_of_isLocalForwardODESol p hx₀ hx t ht)).1
  have hV_bd := pathogen2_V_exp_Icc p hℓ hℓ_ineq hx hx₀ t ht
  have hexp_le : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hV0_nn : 0 ≤ p2Lyap ℓ (x 0) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_nonneg (hℓ _).le (hx₀_nn _))
      (mul_nonneg (hℓ _).le (hx₀_nn _))
  have hsum_lt : (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) <
      4 * (ε * m / (4 * M + 1)) := by
    rw [Fin.sum_univ_two]; linarith [hδ 0, hδ 1]
  have hV0_lt : p2Lyap ℓ (x 0) < ε * m := by
    have h1 := (p2Lyap_upper ℓ hx₀_nn).trans_lt (mul_lt_mul_of_pos_left hsum_lt hM)
    have h2 : M * (4 * (ε * m / (4 * M + 1))) ≤ ε * m := by
      rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity : 0 < 4 * M + 1)]
      nlinarith [mul_pos hε hm]
    exact h1.trans_le h2
  have hVt_lt : p2Lyap ℓ (x t) < ε * m :=
    hV_bd.trans_lt ((mul_le_of_le_one_right hV0_nn hexp_le).trans_lt hV0_lt)
  have hlo := p2Lyap_lower ℓ hℓ ht_nn q
  exact ⟨(mul_lt_mul_iff_right₀ hm).mp (hlo.1.trans_lt (mul_comm ε m ▸ hVt_lt)),
    (mul_lt_mul_iff_right₀ hm).mp (hlo.2.trans_lt (mul_comm ε m ▸ hVt_lt))⟩

/-- For `R0v p 1 < 1`, pathogen-2 infected compartments `(L_{q1}, I_{q1})` decay exponentially
to `0` along every global forward ODE solution of the full system starting in `omegaSet p`. -/
theorem pathogen2_exp_decay_omegaSet (p : ModelParams (Fin 2) (Fin 2)) (hR0₂ : R0v p 1 < 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      (∀ t ≥ (0 : ℝ), ∀ q : Fin 2,
        x t (CompIdx.L q 1) ≤ C * (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) *
          Real.exp (-c * t) ∧
        x t (CompIdx.I q 1) ≤ C * (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) *
          Real.exp (-c * t)) ∧
      (∀ q : Fin 2,
        Filter.Tendsto (fun t ↦ x t (CompIdx.L q 1)) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun t ↦ x t (CompIdx.I q 1)) Filter.atTop (𝓝 0)) := by
  obtain ⟨ℓ, c, hc, hℓ, hℓ_ineq⟩ := pathogen2_weight_data p hR0₂
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  let M := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hℓ i
  have hM : 0 < M := lt_of_lt_of_le (hℓ (Sum.inl (0, 0))) (Finset.le_sup' ℓ (Finset.mem_univ _))
  refine ⟨c, hc, M / m, div_pos hM hm, fun x hx hx₀ ↦ ?_⟩
  have hbd : ∀ t ≥ (0 : ℝ), ∀ q : Fin 2,
      x t (CompIdx.L q 1) ≤ M / m * (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) *
        Real.exp (-c * t) ∧
      x t (CompIdx.I q 1) ≤ M / m * (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) *
        Real.exp (-c * t) := fun t ht q ↦ by
    have hV_bd := pathogen2_V_exp_Icc p hℓ hℓ_ineq (hx.restrict_Icc ht) hx₀ t ⟨ht, le_rfl⟩
    have ht_nn := ((mem_omegaSet_iff p _).mp (isPositivelyInvariant_omegaSet p x hx hx₀ t ht)).1
    have hlo := p2Lyap_lower ℓ hℓ ht_nn q
    change m * x t (CompIdx.L q 1) ≤ p2Lyap ℓ (x t) ∧
      m * x t (CompIdx.I q 1) ≤ p2Lyap ℓ (x t) at hlo
    have hV0 := mul_le_mul_of_nonneg_right
      (p2Lyap_upper ℓ ((mem_omegaSet_iff p _).mp hx₀).1) (Real.exp_pos (-c * t)).le
    change p2Lyap ℓ (x 0) * Real.exp (-c * t) ≤
      M * (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) * Real.exp (-c * t) at hV0
    have h1 := hlo.1.trans (hV_bd.trans hV0)
    have h2 := hlo.2.trans (hV_bd.trans hV0)
    constructor
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
  refine ⟨hbd, fun q ↦ ?_⟩
  have htop : Filter.Tendsto (fun t ↦ M / m *
      (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) * Real.exp (-c * t))
      Filter.atTop (𝓝 0) := by
    have hpow := Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hc) Filter.tendsto_id
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hpow).const_mul _
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ((mem_omegaSet_iff p _).mp
        (isPositivelyInvariant_omegaSet p x hx hx₀ t ht)).1 _⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht q).1⟩),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ((mem_omegaSet_iff p _).mp
        (isPositivelyInvariant_omegaSet p x hx hx₀ t ht)).1 _⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbd t ht q).2⟩)⟩

/-- **Theorem 4 (`th:exist-mixed-EP`, `main.tex:1321-1326`)**: unconditionally for all
`p : ModelParams (Fin 2) (Fin 2)` with `R_0^1 > 1` and `R_0^2 ≤ 1`, the DFE is unstable, there
exists a pathogen-1-endemic / pathogen-2-free equilibrium `e ∈ omegaSet p` (and under
`∀ q r, 0 < p.β q r 0`, it is uniquely realized by `mixedState p x y` inside the Appendix D box
`(40)`), the pathogen-2-free subset is positively invariant, the pathogen-2 subsystem DFE is
Lyapunov-stable and globally attractive inside `omegaSet` (and unconstrained
`ODE.IsGloballyAsymptoticallyStableIn` when `R_0^2 < 1`), and pathogen-2 compartments are
Lyapunov-stable around `0` and converge to `0` inside `omegaSet p` (exponentially when
`R_0^2 < 1`). -/
theorem theorem4_mixed_equilibrium (p : ModelParams (Fin 2) (Fin 2))
    (hR0₁ : 1 < R0v p 0) (hR0₂ : R0v p 1 ≤ 1) :
    ¬ ODE.IsLyapunovStable (slirVecField p) (dfeState p) ∧
    (∃ e ∈ omegaSet p, slirVecField p e = 0 ∧
      (∀ q : Fin 2, 0 < e (CompIdx.S q) ∧ e (CompIdx.L q 1) = 0 ∧ e (CompIdx.I q 1) = 0) ∧
      (∃ q : Fin 2, 0 < e (CompIdx.L q 0) ∧ 0 < e (CompIdx.I q 0) ∧ 0 < e (CompIdx.R q))) ∧
    ((∀ q r, 0 < p.β q r 0) →
      ∃ x y : ℝ,
        x ∈ Set.Ioc 0 (p.d 0 * R0pv p 0 0 / p.β 0 0 0) ∧
        y ∈ Set.Ioc 0 (p.d 1 * R0pv p 1 0 / p.β 1 1 0) ∧
        mixedState p x y ∈ omegaSet p ∧
        slirVecField p (mixedState p x y) = 0 ∧
        (∀ q : Fin 2, 0 < mixedState p x y (CompIdx.S q) ∧
          0 < mixedState p x y (CompIdx.L q 0) ∧
          0 < mixedState p x y (CompIdx.I q 0) ∧
          0 < mixedState p x y (CompIdx.R q)) ∧
        (∀ x' y', 0 < x' → 0 < y' → slirVecField p (mixedState p x' y') = 0 →
          x' = x ∧ y' = y)) ∧
    ODE.IsPositivelyInvariant (slirVecField p)
      {x ∈ omegaSet p | ∀ q : Fin 2, x (CompIdx.L q 1) = 0 ∧ x (CompIdx.I q 1) = 0} ∧
    ((∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 1) → ℝ,
        ODE.IsLocalForwardODESol (slirVecField (restrictPathogen p 1)) Set.univ (x 0) T x →
        x 0 ∈ omegaSet (restrictPathogen p 1) →
        ‖x 0 - dfeState (restrictPathogen p 1)‖ < δ →
        ∀ t ∈ Set.Icc 0 T, ‖x t - dfeState (restrictPathogen p 1)‖ < ε) ∧
      (∀ x : ℝ → CompIdx (Fin 2) (Fin 1) → ℝ,
        ODE.IsGlobalForwardODESol (slirVecField (restrictPathogen p 1)) Set.univ (x 0) x →
        x 0 ∈ omegaSet (restrictPathogen p 1) →
        Filter.Tendsto x Filter.atTop (𝓝 (dfeState (restrictPathogen p 1)))) ∧
      (R0v p 1 < 1 →
        ODE.IsGloballyAsymptoticallyStableIn (slirVecField (restrictPathogen p 1))
          (omegaSet (restrictPathogen p 1)) (dfeState (restrictPathogen p 1)))) ∧
    ((∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
        ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
        x 0 ∈ omegaSet p →
        (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
        ∀ t ∈ Set.Icc 0 T, ∀ q : Fin 2,
          x t (CompIdx.L q 1) < ε ∧ x t (CompIdx.I q 1) < ε) ∧
      (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
        ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
        x 0 ∈ omegaSet p →
        ∀ q : Fin 2,
          Filter.Tendsto (fun t ↦ x t (CompIdx.L q 1)) Filter.atTop (𝓝 0) ∧
          Filter.Tendsto (fun t ↦ x t (CompIdx.I q 1)) Filter.atTop (𝓝 0)) ∧
      (R0v p 1 < 1 →
        ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
          ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
          x 0 ∈ omegaSet p →
          ∀ t ≥ (0 : ℝ), ∀ q : Fin 2,
            x t (CompIdx.L q 1) ≤
              C * (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) *
                Real.exp (-c * t) ∧
            x t (CompIdx.I q 1) ≤
              C * (∑ r : Fin 2, (x 0 (CompIdx.L r 1) + x 0 (CompIdx.I r 1))) *
                Real.exp (-c * t))) := by
  have hsub := subsystem_2p1v_omegaSet_gas_of_le_one p hR0₂
  refine ⟨dfe_not_isLyapunovStable_of_one_lt_R0 p (hR0₁.trans_le (R0v_le_R0 p 0)),
    exists_pathogen1_endemic_equilibrium p hR0₁,
    fun hβ ↦ exists_mixedEquilibrium_2p2v p hβ hR0₁,
    isPositivelyInvariant_pathogen2Free p,
    ⟨hsub.1, hsub.2, fun hlt ↦ pathogen2_subsystem_gas_of_R0v_lt_one p hlt⟩,
    pathogen2_lyapunovStable_omegaSet_of_le_one p hR0₂,
    pathogen2_tendsto_zero_omegaSet_of_le_one p hR0₂, fun hlt ↦ ?_⟩
  obtain ⟨c, hc, C, hC, hdec⟩ := pathogen2_exp_decay_omegaSet p hlt
  exact ⟨c, hc, C, hC, fun x hx hx₀ ↦ (hdec x hx hx₀).1⟩

end Theorem4MixedEP

/-! ### 4. Concrete Source Discrepancy Witnesses (`main.tex:1322, 1690, 1779, 1807`) -/

section SourceErrata2P2V

/-- Witness refuting the literal hypothesis conflation in `main.tex:1322, 1690`:
even with `1 < R0pv p 0 0` and `R0pv p 1 0, R0pv p 0 1, R0pv p 1 1 < 1`, cross-species
coupling gives `1 < R0v p 1`, making the pathogen-2 subsystem DFE unstable. -/
theorem theorem4_subscript_conflation_witness :
    ∃ p : ModelParams (Fin 2) (Fin 2),
      (∀ q r v, 0 < p.β q r v) ∧
      1 < R0pv p 0 0 ∧ R0pv p 1 0 < 1 ∧ R0pv p 0 1 < 1 ∧ R0pv p 1 1 < 1 ∧
      1 < R0v p 1 ∧
      ¬ ODE.IsLyapunovStable (slirVecField (restrictPathogen p 1))
          (dfeState (restrictPathogen p 1)) := by
  let p : ModelParams (Fin 2) (Fin 2) :=
    { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1,
      β := fun q r v ↦
        if v = 0 then (if q = r then (if q = 0 then 8 else 2) else 1)
        else (if q = r then 2 else 4),
      hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one,
      hε := fun _ _ ↦ zero_lt_one, hγ := fun _ _ ↦ zero_lt_one,
      hβ := fun q r v ↦ by fin_cases q <;> fin_cases r <;> fin_cases v <;> norm_num }
  have hB : BvMatrix p 1 = !![(1 / 2 : ℝ), 1; 1, (1 / 2 : ℝ)] := by
    ext q r; fin_cases q <;> fin_cases r <;> simp [BvMatrix_apply, S0_apply, p] <;> norm_num
  have hR0₁ : 1 < R0v p 1 := by
    rw [R0v_twoSpeciesTwoPathogens_eq, hB, twoByTwoPerronFormula_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : Real.sqrt (((1 / 2 : ℝ) - 1 / 2) ^ 2 + 4 * 1 * 1) = 2 := by
      rw [show ((1 / 2 : ℝ) - 1 / 2) ^ 2 + 4 * 1 * 1 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  refine ⟨p, fun q r v ↦ by fin_cases q <;> fin_cases r <;> fin_cases v <;> simp [p],
    by simp [S0_apply, p]; norm_num, by simp [S0_apply, p]; norm_num,
    by simp [S0_apply, p]; norm_num, by simp [S0_apply, p]; norm_num, hR0₁,
    dfe_not_isLyapunovStable_of_one_lt_R0 (restrictPathogen p 1) (by rwa [R0_restrictPathogen])⟩

/-- Witness refuting the literal `Γ₂` intercept and `T₂(0, 0)` sign claims in
`main.tex:1779, 1807`: even under `R0v p 0 > 1` and `R0v p 1 < 1`, one can have `1 < R0pv p 1 0`,
giving `(gamma2Tangent p 0 0).1 < 0` and positive `y`-intercept while the unique mixed
equilibrium still exists. -/
theorem appendixD_tangent_sign_erratum_witness :
    ∃ p : ModelParams (Fin 2) (Fin 2),
      (∀ q r v, 0 < p.β q r v) ∧
      1 < R0v p 0 ∧ R0v p 1 < 1 ∧ 1 < R0pv p 1 0 ∧
      (gamma2Tangent p 0 0).1 < 0 ∧
      0 < p.d 1 * (R0pv p 1 0 - 1) / p.β 1 1 0 ∧
      (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ gamma1 p x y = 0 ∧ gamma2 p x y = 0 ∧
        mixedState p x y ∈ omegaSet p ∧ slirVecField p (mixedState p x y) = 0) := by
  let p : ModelParams (Fin 2) (Fin 2) :=
    { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1,
      β := fun q r v ↦ if v = 0 then (if q = r then 8 else 1) else 1,
      hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one,
      hε := fun _ _ ↦ zero_lt_one, hγ := fun _ _ ↦ zero_lt_one,
      hβ := fun q r v ↦ by fin_cases q <;> fin_cases r <;> fin_cases v <;> norm_num }
  have hβ0 : ∀ q r, 0 < p.β q r 0 := fun q r ↦ by
    fin_cases q <;> fin_cases r <;> simp [p]
  have hR00 : 1 < R0v p 0 :=
    lt_of_lt_of_le (by simp [S0_apply, p]; norm_num) (R0pv_le_R0v p 0 0)
  have hB : BvMatrix p 1 = !![(1 / 4 : ℝ), 1 / 4; 1 / 4, (1 / 4 : ℝ)] := by
    ext q r; fin_cases q <;> fin_cases r <;> simp [BvMatrix_apply, S0_apply, p] <;> norm_num
  have hR01 : R0v p 1 < 1 := by
    rw [R0v_twoSpeciesTwoPathogens_eq, hB, twoByTwoPerronFormula_apply]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : Real.sqrt (((1 / 4 : ℝ) - 1 / 4) ^ 2 + 4 * (1 / 4) * (1 / 4)) = 1 / 2 := by
      rw [show ((1 / 4 : ℝ) - 1 / 4) ^ 2 + 4 * (1 / 4) * (1 / 4) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hg1, hg2⟩, _⟩ := existsUnique_pos_gamma1_gamma2_zero p hβ0 hR00
  obtain ⟨hmem, _⟩ := mixedState_mem_omegaSet_of_eq_zero p hβ0 hx hy hg1 hg2
  refine ⟨p, fun q r v ↦ by fin_cases q <;> fin_cases r <;> fin_cases v <;> simp [p],
    hR00, hR01, by simp [S0_apply, p]; norm_num,
    by simp [gamma2Tangent_apply, S0_apply, p]; norm_num,
    by simp [S0_apply, p]; norm_num,
    ⟨x, y, hx, hy, hg1, hg2, hmem,
      (mixedState_slirVecField_eq_zero_iff p hβ0 hx hy).mpr ⟨hg1, hg2⟩⟩⟩

end SourceErrata2P2V

end

end Papers.arxiv_2405_20264

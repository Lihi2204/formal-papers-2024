module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_20264.Defs
public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Introduction Model from Endemic Species 1 (`arXiv:2405.20264v1`, Section 3.5)

This module formalizes Section 3.5 (`main.tex:1086-1245`) for `P = 2` species and `V = 1`
pathogen (`P₁⋆ → P₂`):

1. Species-1 endemic equilibrium `E_1⋆` (`eq:EEP_E1`), positivity, and population conservation.
2. Autonomous 4D introduction ODE system `sys:ode-p2` (`introModelVecField`) on `IntroIdx`,
   identification with the species-2 block of `slirVecField`, positive invariance of the
   nonnegative orthant and feasible simplex `introOmegaSet`, and global forward existence and
   uniqueness.
3. Uniqueness and positivity of the species-2 endemic equilibrium `E_2⋆` via `(20)-(21)`.

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms only.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

/-! ### 0. Index Type for the Introduction Model (Section 3.5) -/

@[expose] public section

/-- Compartment index `(S₂, L₂, I₂, R₂)` for the single-species introduction ODE `sys:ode-p2`. -/
inductive IntroIdx where
  /-- Susceptible individuals `S₂` in species 2. -/
  | S2
  /-- Latently infected individuals `L₂` in species 2. -/
  | L2
  /-- Infectious individuals `I₂` in species 2. -/
  | I2
  /-- Recovered individuals `R₂` in species 2. -/
  | R2
  deriving DecidableEq

/-- Equivalence between `IntroIdx` and `Fin 4`. -/
def introIdxEquiv : IntroIdx ≃ Fin 4 where
  toFun
    | IntroIdx.S2 => 0
    | IntroIdx.L2 => 1
    | IntroIdx.I2 => 2
    | IntroIdx.R2 => 3
  invFun
    | 0 => IntroIdx.S2
    | 1 => IntroIdx.L2
    | 2 => IntroIdx.I2
    | 3 => IntroIdx.R2
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeIntroIdx : Fintype IntroIdx :=
  Fintype.ofEquiv _ introIdxEquiv.symm

instance instNonemptyIntroIdx : Nonempty IntroIdx := ⟨IntroIdx.S2⟩

end

/-! ### 5. Section 3.5: Introduction from Endemic Species 1 (`P₁⋆ → P₂`) -/

public section

section IntroductionModel

/-- Decoupled species-1 endemic equilibrium `E_1⋆ = (S_1⋆, L_1⋆, I_1⋆, R_1⋆)` (`eq:EEP_E1`,
`main.tex:1139-1145`). -/
def endemicSpeciesOneE1 (p : ModelParams (Fin 2) (Fin 1)) : Fin 4 → ℝ
  | 0 => S0 p 0 / R0pv p 0 0
  | 1 => (R0pv p 0 0 - 1) * (p.γ 0 0 + p.d 0) * p.d 0 / (p.β 0 0 0 * p.ε 0 0)
  | 2 => (R0pv p 0 0 - 1) * p.d 0 / p.β 0 0 0
  | 3 => (R0pv p 0 0 - 1) * p.γ 0 0 / p.β 0 0 0

lemma endemicSpeciesOneE1_def (p : ModelParams (Fin 2) (Fin 1)) (i : Fin 4) :
    endemicSpeciesOneE1 p i = match i with
      | 0 => S0 p 0 / R0pv p 0 0
      | 1 => (R0pv p 0 0 - 1) * (p.γ 0 0 + p.d 0) * p.d 0 / (p.β 0 0 0 * p.ε 0 0)
      | 2 => (R0pv p 0 0 - 1) * p.d 0 / p.β 0 0 0
      | 3 => (R0pv p 0 0 - 1) * p.γ 0 0 / p.β 0 0 0 := by
  fin_cases i <;> rfl

@[simp] lemma endemicSpeciesOneE1_zero (p : ModelParams (Fin 2) (Fin 1)) :
    endemicSpeciesOneE1 p 0 = S0 p 0 / R0pv p 0 0 := by rfl

@[simp] lemma endemicSpeciesOneE1_one (p : ModelParams (Fin 2) (Fin 1)) :
    endemicSpeciesOneE1 p 1 =
      (R0pv p 0 0 - 1) * (p.γ 0 0 + p.d 0) * p.d 0 / (p.β 0 0 0 * p.ε 0 0) := by rfl

@[simp] lemma endemicSpeciesOneE1_two (p : ModelParams (Fin 2) (Fin 1)) :
    endemicSpeciesOneE1 p 2 = (R0pv p 0 0 - 1) * p.d 0 / p.β 0 0 0 := by rfl

@[simp] lemma endemicSpeciesOneE1_three (p : ModelParams (Fin 2) (Fin 1)) :
    endemicSpeciesOneE1 p 3 = (R0pv p 0 0 - 1) * p.γ 0 0 / p.β 0 0 0 := by rfl

private lemma beta00_pos_of_one_lt_R01 {p : ModelParams (Fin 2) (Fin 1)}
    (hr1 : 1 < R0pv p 0 0) : 0 < p.β 0 0 0 := by
  by_contra hle
  have hb0 : p.β 0 0 0 = 0 := le_antisymm (not_lt.mp hle) (p.hβ 0 0 0)
  have hr0 : R0pv p 0 0 = 0 := by rw [R0pv_def, hb0, zero_mul, zero_mul, zero_div]
  linarith

/-- Strict positivity of every coordinate of `E_1⋆` when `R_{01} > 1`. -/
theorem endemicSpeciesOneE1_pos {p : ModelParams (Fin 2) (Fin 1)}
    (hr1 : 1 < R0pv p 0 0) (i : Fin 4) : 0 < endemicSpeciesOneE1 p i := by
  have hb := beta00_pos_of_one_lt_R01 hr1
  have hr0 : 0 < R0pv p 0 0 := by linarith
  fin_cases i
  · exact div_pos (S0_pos p 0) hr0
  · exact div_pos (mul_pos (mul_pos (sub_pos.mpr hr1) (add_pos (p.hγ 0 0) (p.hd 0))) (p.hd 0))
      (mul_pos hb (p.hε 0 0))
  · exact div_pos (mul_pos (sub_pos.mpr hr1) (p.hd 0)) hb
  · exact div_pos (mul_pos (sub_pos.mpr hr1) (p.hγ 0 0)) hb

/-- Conservation of total species-1 population at `E_1⋆`: `S_1⋆ + L_1⋆ + I_1⋆ + R_1⋆ = S_1^0`. -/
theorem endemicSpeciesOneE1_sum_eq_S0 {p : ModelParams (Fin 2) (Fin 1)}
    (hr1 : 1 < R0pv p 0 0) : ∑ i : Fin 4, endemicSpeciesOneE1 p i = S0 p 0 := by
  have hb := (beta00_pos_of_one_lt_R01 hr1).ne'
  have he0d : p.ε 0 0 + p.d 0 ≠ 0 := (add_pos (p.hε 0 0) (p.hd 0)).ne'
  have hg0d : p.γ 0 0 + p.d 0 ≠ 0 := (add_pos (p.hγ 0 0) (p.hd 0)).ne'
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, endemicSpeciesOneE1_zero, endemicSpeciesOneE1_one,
    endemicSpeciesOneE1_two, endemicSpeciesOneE1_three, R0pv_def, S0_apply]
  field_simp [hb, (p.hb 0).ne', (p.hd 0).ne', (p.hε 0 0).ne', he0d, hg0d]; ring

/-- Embedding `E_1⋆` on species 1 and a species-2 state `y` into `CompIdx (Fin 2) (Fin 1)`. -/
def endemicSpeciesOneLift (p : ModelParams (Fin 2) (Fin 1)) (y : IntroIdx → ℝ) :
    CompIdx (Fin 2) (Fin 1) → ℝ
  | CompIdx.S 0 => endemicSpeciesOneE1 p 0
  | CompIdx.L 0 _ => endemicSpeciesOneE1 p 1
  | CompIdx.I 0 _ => endemicSpeciesOneE1 p 2
  | CompIdx.R 0 => endemicSpeciesOneE1 p 3
  | CompIdx.S 1 => y IntroIdx.S2
  | CompIdx.L 1 _ => y IntroIdx.L2
  | CompIdx.I 1 _ => y IntroIdx.I2
  | CompIdx.R 1 => y IntroIdx.R2

lemma endemicSpeciesOneLift_def (p : ModelParams (Fin 2) (Fin 1)) (y : IntroIdx → ℝ)
    (c : CompIdx (Fin 2) (Fin 1)) :
    endemicSpeciesOneLift p y c = match c with
      | CompIdx.S 0 => endemicSpeciesOneE1 p 0
      | CompIdx.L 0 _ => endemicSpeciesOneE1 p 1
      | CompIdx.I 0 _ => endemicSpeciesOneE1 p 2
      | CompIdx.R 0 => endemicSpeciesOneE1 p 3
      | CompIdx.S 1 => y IntroIdx.S2
      | CompIdx.L 1 _ => y IntroIdx.L2
      | CompIdx.I 1 _ => y IntroIdx.I2
      | CompIdx.R 1 => y IntroIdx.R2 := by
  rcases c with q | ⟨q, _⟩ | ⟨q, _⟩ | q <;> fin_cases q <;> rfl

/-- When species 1 is decoupled (`β 0 1 0 = 0`) and `R_{01} > 1`, `E_1⋆` is a zero of all four
species-1 equations of `slirVecField p` regardless of the species-2 state `y`. -/
theorem endemicSpeciesOneE1_eq {p : ModelParams (Fin 2) (Fin 1)}
    (hβ₁₂ : p.β 0 1 0 = 0) (hr1 : 1 < R0pv p 0 0) (y : IntroIdx → ℝ) :
    slirVecField p (endemicSpeciesOneLift p y) (CompIdx.S 0) = 0 ∧
    slirVecField p (endemicSpeciesOneLift p y) (CompIdx.L 0 0) = 0 ∧
    slirVecField p (endemicSpeciesOneLift p y) (CompIdx.I 0 0) = 0 ∧
    slirVecField p (endemicSpeciesOneLift p y) (CompIdx.R 0) = 0 := by
  have hb := (beta00_pos_of_one_lt_R01 hr1).ne'
  have he0d : p.ε 0 0 + p.d 0 ≠ 0 := (add_pos (p.hε 0 0) (p.hd 0)).ne'
  have hg0d : p.γ 0 0 + p.d 0 ≠ 0 := (add_pos (p.hγ 0 0) (p.hd 0)).ne'
  simp only [slirVecField_S, slirVecField_L, slirVecField_I, slirVecField_R,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
  change (p.b 0 - (p.β 0 0 0 * endemicSpeciesOneE1 p 2 +
      p.β 0 1 0 * y IntroIdx.I2 + p.d 0) * endemicSpeciesOneE1 p 0 = 0) ∧
    ((p.β 0 0 0 * endemicSpeciesOneE1 p 2 + p.β 0 1 0 * y IntroIdx.I2) *
      endemicSpeciesOneE1 p 0 - (p.ε 0 0 + p.d 0) * endemicSpeciesOneE1 p 1 = 0) ∧
    (p.ε 0 0 * endemicSpeciesOneE1 p 1 - (p.γ 0 0 + p.d 0) * endemicSpeciesOneE1 p 2 = 0) ∧
    (p.γ 0 0 * endemicSpeciesOneE1 p 2 - p.d 0 * endemicSpeciesOneE1 p 3 = 0)
  rw [hβ₁₂, zero_mul, add_zero]
  simp only [endemicSpeciesOneE1_zero, endemicSpeciesOneE1_one, endemicSpeciesOneE1_two,
    endemicSpeciesOneE1_three, R0pv_def, S0_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    field_simp [hb, (p.hd 0).ne', (p.hε 0 0).ne', he0d, hg0d, (p.hb 0).ne'] <;> ring

/-- Autonomous 4D ODE vector field for the species-2 introduction model `sys:ode-p2`
(`main.tex:1157-1162`) driven by constant endemic prevalence `I1star` in species 1. -/
def introModelVecField (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    (y : EuclideanSpace ℝ IntroIdx) : EuclideanSpace ℝ IntroIdx :=
  WithLp.toLp 2 fun c ↦ match c with
    | IntroIdx.S2 =>
        p.b 1 - p.β 1 0 0 * I1star * y IntroIdx.S2 -
          p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - p.d 1 * y IntroIdx.S2
    | IntroIdx.L2 =>
        p.β 1 0 0 * I1star * y IntroIdx.S2 +
          p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - (p.ε 1 0 + p.d 1) * y IntroIdx.L2
    | IntroIdx.I2 => p.ε 1 0 * y IntroIdx.L2 - (p.γ 1 0 + p.d 1) * y IntroIdx.I2
    | IntroIdx.R2 => p.γ 1 0 * y IntroIdx.I2 - p.d 1 * y IntroIdx.R2

lemma introModelVecField_def (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    (y : EuclideanSpace ℝ IntroIdx) :
    introModelVecField p I1star y = WithLp.toLp 2 fun c ↦ match c with
      | IntroIdx.S2 =>
          p.b 1 - p.β 1 0 0 * I1star * y IntroIdx.S2 -
            p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - p.d 1 * y IntroIdx.S2
      | IntroIdx.L2 =>
          p.β 1 0 0 * I1star * y IntroIdx.S2 +
            p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - (p.ε 1 0 + p.d 1) * y IntroIdx.L2
      | IntroIdx.I2 => p.ε 1 0 * y IntroIdx.L2 - (p.γ 1 0 + p.d 1) * y IntroIdx.I2
      | IntroIdx.R2 => p.γ 1 0 * y IntroIdx.I2 - p.d 1 * y IntroIdx.R2 := by rfl

@[simp] lemma introModelVecField_S2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    (y : EuclideanSpace ℝ IntroIdx) :
    introModelVecField p I1star y IntroIdx.S2 =
      p.b 1 - p.β 1 0 0 * I1star * y IntroIdx.S2 -
        p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - p.d 1 * y IntroIdx.S2 := by rfl

@[simp] lemma introModelVecField_L2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    (y : EuclideanSpace ℝ IntroIdx) :
    introModelVecField p I1star y IntroIdx.L2 =
      p.β 1 0 0 * I1star * y IntroIdx.S2 +
        p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - (p.ε 1 0 + p.d 1) * y IntroIdx.L2 := by rfl

@[simp] lemma introModelVecField_I2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    (y : EuclideanSpace ℝ IntroIdx) :
    introModelVecField p I1star y IntroIdx.I2 =
      p.ε 1 0 * y IntroIdx.L2 - (p.γ 1 0 + p.d 1) * y IntroIdx.I2 := by rfl

@[simp] lemma introModelVecField_R2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    (y : EuclideanSpace ℝ IntroIdx) :
    introModelVecField p I1star y IntroIdx.R2 =
      p.γ 1 0 * y IntroIdx.I2 - p.d 1 * y IntroIdx.R2 := by rfl

/-- Exact identification of `introModelVecField p (endemicSpeciesOneE1 p 2) y` with the species-2
coordinates of `slirVecField p (endemicSpeciesOneLift p y)`. -/
theorem introModelVecField_eq_slirVecField (p : ModelParams (Fin 2) (Fin 1))
    (y : EuclideanSpace ℝ IntroIdx) :
    introModelVecField p (endemicSpeciesOneE1 p 2) y IntroIdx.S2 =
      slirVecField p (endemicSpeciesOneLift p y) (CompIdx.S 1) ∧
    introModelVecField p (endemicSpeciesOneE1 p 2) y IntroIdx.L2 =
      slirVecField p (endemicSpeciesOneLift p y) (CompIdx.L 1 0) ∧
    introModelVecField p (endemicSpeciesOneE1 p 2) y IntroIdx.I2 =
      slirVecField p (endemicSpeciesOneLift p y) (CompIdx.I 1 0) ∧
    introModelVecField p (endemicSpeciesOneE1 p 2) y IntroIdx.R2 =
      slirVecField p (endemicSpeciesOneLift p y) (CompIdx.R 1) := by
  simp only [slirVecField_S, slirVecField_L, slirVecField_I, slirVecField_R,
    endemicSpeciesOneLift_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [introModelVecField_S2, introModelVecField_L2,
      introModelVecField_I2, introModelVecField_R2] <;> ring

/-- Biologically feasible compact invariant domain `Ω₂ = {y ≥ 0 | ∑ y ≤ S₂⁰}` for `sys:ode-p2`.
-/
def introOmegaSet (p : ModelParams (Fin 2) (Fin 1)) : Set (EuclideanSpace ℝ IntroIdx) :=
  {y | y ∈ ODE.nonnegOrthant IntroIdx ∧ ∑ c : IntroIdx, y c ≤ S0 p 1}

lemma introOmegaSet_def (p : ModelParams (Fin 2) (Fin 1)) :
    introOmegaSet p = {y | y ∈ ODE.nonnegOrthant IntroIdx ∧ ∑ c : IntroIdx, y c ≤ S0 p 1} := by
  rfl

@[simp] lemma mem_introOmegaSet_iff (p : ModelParams (Fin 2) (Fin 1))
    (y : EuclideanSpace ℝ IntroIdx) :
    y ∈ introOmegaSet p ↔ y ∈ ODE.nonnegOrthant IntroIdx ∧ ∑ c : IntroIdx, y c ≤ S0 p 1 :=
  Iff.rfl

private lemma sum_introIdx (f : IntroIdx → ℝ) :
    ∑ c : IntroIdx, f c = f IntroIdx.S2 + f IntroIdx.L2 + f IntroIdx.I2 + f IntroIdx.R2 := by
  have h := Fintype.sum_equiv introIdxEquiv f (fun i ↦ f (introIdxEquiv.symm i))
    (fun x ↦ by cases x <;> rfl)
  rw [h, Fin.sum_univ_four]; simp only [introIdxEquiv, Equiv.coe_fn_symm_mk]

private lemma introModelVecField_sum (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    (y : EuclideanSpace ℝ IntroIdx) :
    ∑ c : IntroIdx, introModelVecField p I1star y c = p.b 1 - p.d 1 * ∑ c : IntroIdx, y c := by
  rw [sum_introIdx, sum_introIdx]
  simp only [introModelVecField_S2, introModelVecField_L2, introModelVecField_I2,
    introModelVecField_R2]
  ring

/-- Smoothness (`C¹`) of the species-2 introduction vector field `introModelVecField`. -/
theorem introModel_contDiff (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    ContDiff ℝ 1 (introModelVecField p I1star) := by
  let e : (IntroIdx → ℝ) →L[ℝ] EuclideanSpace ℝ IntroIdx :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : IntroIdx ↦ ℝ)).symm.toContinuousLinearMap
  have he : introModelVecField p I1star = e ∘ (fun y (c : IntroIdx) ↦ match c with
      | IntroIdx.S2 => p.b 1 - p.β 1 0 0 * I1star * y IntroIdx.S2 -
          p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - p.d 1 * y IntroIdx.S2
      | IntroIdx.L2 => p.β 1 0 0 * I1star * y IntroIdx.S2 +
          p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - (p.ε 1 0 + p.d 1) * y IntroIdx.L2
      | IntroIdx.I2 => p.ε 1 0 * y IntroIdx.L2 - (p.γ 1 0 + p.d 1) * y IntroIdx.I2
      | IntroIdx.R2 => p.γ 1 0 * y IntroIdx.I2 - p.d 1 * y IntroIdx.R2) := by
    ext y c; cases c <;> rfl
  rw [he]
  refine e.contDiff.comp (contDiff_pi.mpr fun c ↦ ?_)
  have hS : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ IntroIdx ↦ y IntroIdx.S2) :=
    (EuclideanSpace.proj IntroIdx.S2 : EuclideanSpace ℝ IntroIdx →L[ℝ] ℝ).contDiff
  have hL : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ IntroIdx ↦ y IntroIdx.L2) :=
    (EuclideanSpace.proj IntroIdx.L2 : EuclideanSpace ℝ IntroIdx →L[ℝ] ℝ).contDiff
  have hI : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ IntroIdx ↦ y IntroIdx.I2) :=
    (EuclideanSpace.proj IntroIdx.I2 : EuclideanSpace ℝ IntroIdx →L[ℝ] ℝ).contDiff
  have hR : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ IntroIdx ↦ y IntroIdx.R2) :=
    (EuclideanSpace.proj IntroIdx.R2 : EuclideanSpace ℝ IntroIdx →L[ℝ] ℝ).contDiff
  cases c
  · exact (((contDiff_const.sub (contDiff_const.mul hS)).sub
      ((contDiff_const.mul hS).mul hI)).sub (contDiff_const.mul hS))
  · exact (((contDiff_const.mul hS).add ((contDiff_const.mul hS).mul hI)).sub
      (contDiff_const.mul hL))
  · exact ((contDiff_const.mul hL).sub (contDiff_const.mul hI))
  · exact ((contDiff_const.mul hI).sub (contDiff_const.mul hR))

private lemma norm_introModelVecField_sub_le (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ)
    {M : ℝ} (hM : 0 ≤ M) {y z : EuclideanSpace ℝ IntroIdx}
    (hy : y ∈ ODE.boxCube IntroIdx (-M) M) (hz : z ∈ ODE.boxCube IntroIdx (-M) M) :
    ‖introModelVecField p I1star y - introModelVecField p I1star z‖ ≤
      (2 * (p.β 1 0 0 * |I1star| + 2 * p.β 1 1 0 * M + p.d 1 + p.ε 1 0 + p.γ 1 0)) *
        ‖y - z‖ := by
  have hcoord (c : IntroIdx) : |y c - z c| ≤ ‖y - z‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - z) c
  have hquad : |y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2| ≤
      2 * M * ‖y - z‖ := by
    calc |y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2|
        = |y IntroIdx.S2 * (y IntroIdx.I2 - z IntroIdx.I2) +
            (y IntroIdx.S2 - z IntroIdx.S2) * z IntroIdx.I2| := congrArg abs (by ring)
      _ ≤ |y IntroIdx.S2 * (y IntroIdx.I2 - z IntroIdx.I2)| +
            |(y IntroIdx.S2 - z IntroIdx.S2) * z IntroIdx.I2| := abs_add_le _ _
      _ = |y IntroIdx.S2| * |y IntroIdx.I2 - z IntroIdx.I2| +
            |y IntroIdx.S2 - z IntroIdx.S2| * |z IntroIdx.I2| := by simp only [abs_mul]
      _ ≤ M * ‖y - z‖ + ‖y - z‖ * M := add_le_add
          (mul_le_mul (abs_le.mpr (hy IntroIdx.S2)) (hcoord IntroIdx.I2) (abs_nonneg _) hM)
          (mul_le_mul (hcoord IntroIdx.S2) (abs_le.mpr (hz IntroIdx.I2)) (abs_nonneg _)
            (norm_nonneg _))
      _ = 2 * M * ‖y - z‖ := by ring
  set K := p.β 1 0 0 * |I1star| + 2 * p.β 1 1 0 * M + p.d 1 + p.ε 1 0 + p.γ 1 0
  have hβ21 := p.hβ 1 0 0; have hβ22 := p.hβ 1 1 0
  have hd1 := (p.hd 1).le; have he1 := (p.hε 1 0).le; have hg1 := (p.hγ 1 0).le
  have hK : 0 ≤ K := by positivity
  have hbm : 0 ≤ p.β 1 0 0 * |I1star| := mul_nonneg hβ21 (abs_nonneg _)
  have h2m : 0 ≤ 2 * p.β 1 1 0 * M := by positivity
  have hcomp : ∀ c : IntroIdx,
      |(introModelVecField p I1star y - introModelVecField p I1star z) c| ≤ K * ‖y - z‖ := by
    intro c; rw [PiLp.sub_apply]
    cases c
    · simp only [introModelVecField_S2]
      calc |(p.b 1 - p.β 1 0 0 * I1star * y IntroIdx.S2 -
              p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - p.d 1 * y IntroIdx.S2) -
            (p.b 1 - p.β 1 0 0 * I1star * z IntroIdx.S2 -
              p.β 1 1 0 * z IntroIdx.S2 * z IntroIdx.I2 - p.d 1 * z IntroIdx.S2)|
        _ = |-(p.β 1 0 0 * I1star * (y IntroIdx.S2 - z IntroIdx.S2)) -
              p.β 1 1 0 * (y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2) -
              p.d 1 * (y IntroIdx.S2 - z IntroIdx.S2)| := congrArg abs (by ring)
        _ ≤ |-(p.β 1 0 0 * I1star * (y IntroIdx.S2 - z IntroIdx.S2))| +
              |p.β 1 1 0 * (y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2)| +
              |p.d 1 * (y IntroIdx.S2 - z IntroIdx.S2)| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = p.β 1 0 0 * |I1star| * |y IntroIdx.S2 - z IntroIdx.S2| +
              p.β 1 1 0 * |y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2| +
              p.d 1 * |y IntroIdx.S2 - z IntroIdx.S2| := by
            simp only [abs_neg, abs_mul, abs_of_nonneg hβ21, abs_of_nonneg hβ22, abs_of_nonneg hd1]
        _ ≤ p.β 1 0 0 * |I1star| * ‖y - z‖ + p.β 1 1 0 * (2 * M * ‖y - z‖) +
              p.d 1 * ‖y - z‖ := add_le_add (add_le_add
                (mul_le_mul_of_nonneg_left (hcoord _) hbm)
                (mul_le_mul_of_nonneg_left hquad hβ22))
                (mul_le_mul_of_nonneg_left (hcoord _) hd1)
        _ = (p.β 1 0 0 * |I1star| + 2 * p.β 1 1 0 * M + p.d 1) * ‖y - z‖ := by ring
        _ ≤ K * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
    · simp only [introModelVecField_L2]
      calc |(p.β 1 0 0 * I1star * y IntroIdx.S2 + p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 -
              (p.ε 1 0 + p.d 1) * y IntroIdx.L2) -
            (p.β 1 0 0 * I1star * z IntroIdx.S2 + p.β 1 1 0 * z IntroIdx.S2 * z IntroIdx.I2 -
              (p.ε 1 0 + p.d 1) * z IntroIdx.L2)|
        _ = |p.β 1 0 0 * I1star * (y IntroIdx.S2 - z IntroIdx.S2) +
              p.β 1 1 0 * (y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2) -
              (p.ε 1 0 + p.d 1) * (y IntroIdx.L2 - z IntroIdx.L2)| := congrArg abs (by ring)
        _ ≤ |p.β 1 0 0 * I1star * (y IntroIdx.S2 - z IntroIdx.S2)| +
              |p.β 1 1 0 * (y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2)| +
              |(p.ε 1 0 + p.d 1) * (y IntroIdx.L2 - z IntroIdx.L2)| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = p.β 1 0 0 * |I1star| * |y IntroIdx.S2 - z IntroIdx.S2| +
              p.β 1 1 0 * |y IntroIdx.S2 * y IntroIdx.I2 - z IntroIdx.S2 * z IntroIdx.I2| +
              (p.ε 1 0 + p.d 1) * |y IntroIdx.L2 - z IntroIdx.L2| := by
            simp only [abs_mul, abs_of_nonneg hβ21, abs_of_nonneg hβ22,
              abs_of_nonneg (add_nonneg he1 hd1)]
        _ ≤ p.β 1 0 0 * |I1star| * ‖y - z‖ + p.β 1 1 0 * (2 * M * ‖y - z‖) +
              (p.ε 1 0 + p.d 1) * ‖y - z‖ := add_le_add (add_le_add
                (mul_le_mul_of_nonneg_left (hcoord _) hbm)
                (mul_le_mul_of_nonneg_left hquad hβ22))
                (mul_le_mul_of_nonneg_left (hcoord _) (add_nonneg he1 hd1))
        _ = (p.β 1 0 0 * |I1star| + 2 * p.β 1 1 0 * M + p.ε 1 0 + p.d 1) * ‖y - z‖ := by ring
        _ ≤ K * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
    · simp only [introModelVecField_I2]
      calc |(p.ε 1 0 * y IntroIdx.L2 - (p.γ 1 0 + p.d 1) * y IntroIdx.I2) -
            (p.ε 1 0 * z IntroIdx.L2 - (p.γ 1 0 + p.d 1) * z IntroIdx.I2)|
        _ = |p.ε 1 0 * (y IntroIdx.L2 - z IntroIdx.L2) -
              (p.γ 1 0 + p.d 1) * (y IntroIdx.I2 - z IntroIdx.I2)| := congrArg abs (by ring)
        _ ≤ |p.ε 1 0 * (y IntroIdx.L2 - z IntroIdx.L2)| +
              |(p.γ 1 0 + p.d 1) * (y IntroIdx.I2 - z IntroIdx.I2)| := abs_sub _ _
        _ = p.ε 1 0 * |y IntroIdx.L2 - z IntroIdx.L2| +
              (p.γ 1 0 + p.d 1) * |y IntroIdx.I2 - z IntroIdx.I2| := by
            simp only [abs_mul, abs_of_nonneg he1, abs_of_nonneg (add_nonneg hg1 hd1)]
        _ ≤ p.ε 1 0 * ‖y - z‖ + (p.γ 1 0 + p.d 1) * ‖y - z‖ := by
            gcongr <;> exact hcoord _
        _ = (p.ε 1 0 + p.γ 1 0 + p.d 1) * ‖y - z‖ := by ring
        _ ≤ K * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
    · simp only [introModelVecField_R2]
      calc |(p.γ 1 0 * y IntroIdx.I2 - p.d 1 * y IntroIdx.R2) -
            (p.γ 1 0 * z IntroIdx.I2 - p.d 1 * z IntroIdx.R2)|
        _ = |p.γ 1 0 * (y IntroIdx.I2 - z IntroIdx.I2) -
              p.d 1 * (y IntroIdx.R2 - z IntroIdx.R2)| := congrArg abs (by ring)
        _ ≤ |p.γ 1 0 * (y IntroIdx.I2 - z IntroIdx.I2)| +
              |p.d 1 * (y IntroIdx.R2 - z IntroIdx.R2)| := abs_sub _ _
        _ = p.γ 1 0 * |y IntroIdx.I2 - z IntroIdx.I2| +
              p.d 1 * |y IntroIdx.R2 - z IntroIdx.R2| := by
            simp only [abs_mul, abs_of_nonneg hg1, abs_of_nonneg hd1]
        _ ≤ p.γ 1 0 * ‖y - z‖ + p.d 1 * ‖y - z‖ := by gcongr <;> exact hcoord _
        _ = (p.γ 1 0 + p.d 1) * ‖y - z‖ := by ring
        _ ≤ K * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
  have hsq : ‖introModelVecField p I1star y - introModelVecField p I1star z‖ ^ 2 ≤
      (2 * K * ‖y - z‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ c : IntroIdx, ((introModelVecField p I1star y - introModelVecField p I1star z) c) ^ 2
      _ ≤ ∑ _c : IntroIdx, (K * ‖y - z‖) ^ 2 := Finset.sum_le_sum fun c _ ↦ by
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (norm_nonneg _))).mpr (hcomp c)
      _ = 4 * (K * ‖y - z‖) ^ 2 := by simp [Fintype.card_eq.mpr ⟨introIdxEquiv⟩]
      _ = (2 * K * ‖y - z‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hK) (norm_nonneg _))).mp hsq

private lemma mem_nonnegOrthant_Icc_of_localSol {p : ModelParams (Fin 2) (Fin 1)}
    {I1star : ℝ} (hI : 0 ≤ I1star) {T : ℝ} {x : ℝ → EuclideanSpace ℝ IntroIdx}
    (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (introModelVecField p I1star (x t)) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant IntroIdx) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.nonnegOrthant IntroIdx := by
  by_cases hT : 0 ≤ T
  · obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn hx_cont.norm).bddAbove
    set M := max M0 0
    have hM : 0 ≤ M := le_max_right M0 0
    have hMM : -M ≤ M := by linarith
    have hx_box : ∀ t ∈ Set.Icc 0 T, x t ∈ ODE.boxCube IntroIdx (-M) M := fun t ht c ↦
      abs_le.mp (((by simpa using PiLp.norm_apply_le (x t) c : |x t c| ≤ ‖x t‖).trans
        (hM0 ⟨t, ht, rfl⟩)).trans (le_max_left _ _))
    let vMod : ℝ → EuclideanSpace ℝ IntroIdx → EuclideanSpace ℝ IntroIdx :=
      fun _ y ↦ introModelVecField p I1star (ODE.clampCube hMM y)
    have hv_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (vMod t (x t)) t := fun t ht ↦ by
      dsimp only [vMod]
      rw [ODE.clampCube_eq_self hMM (hx_box t (Set.Ioo_subset_Icc_self ht))]
      exact hx_deriv t ht
    let L := 2 * (p.β 1 0 0 * |I1star| + 2 * p.β 1 1 0 * M + p.d 1 + p.ε 1 0 + p.γ 1 0)
    have hL : 0 ≤ L := by
      have := p.hβ 1 0 0; have := p.hβ 1 1 0; have := p.hd 1; have := p.hε 1 0; have := p.hγ 1 0
      positivity
    have hv_lip : ∀ t ∈ Set.Ioo 0 T, ∀ y z, ‖vMod t y - vMod t z‖ ≤ L * ‖y - z‖ := by
      intro _ _ y z
      have h1 := norm_introModelVecField_sub_le p I1star hM
        (ODE.clampCube_mem_boxCube hMM y) (ODE.clampCube_mem_boxCube hMM z)
      have h2 : ‖ODE.clampCube hMM y - ODE.clampCube hMM z‖ ≤ ‖y - z‖ := by
        simpa [dist_eq_norm, NNReal.coe_one, one_mul] using
          (ODE.lipschitzWith_one_clampCube (ι := IntroIdx) hMM).dist_le_mul y z
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL)
    have hv_inward : ∀ t ∈ Set.Ioo 0 T, ∀ y ∈ ODE.nonnegOrthant IntroIdx, ∀ c,
        y c = 0 → 0 ≤ vMod t y c := by
      intro _ _ y hy c hcy
      let y' := ODE.clampCube hMM y
      have hy'_nn (j : IntroIdx) : 0 ≤ y' j := by
        rw [ODE.clampCube_apply]
        rcases le_or_gt (y j) M with hle | hgt
        · rw [Set.projIcc_of_mem hMM ⟨by linarith [hy j], hle⟩]; exact hy j
        · rw [Set.projIcc_of_right_le hMM hgt.le]; exact hM
      have hy'_c : y' c = 0 := by
        rw [ODE.clampCube_apply, hcy, Set.projIcc_of_mem hMM ⟨by linarith, hM⟩]
      dsimp only [vMod]
      cases c
      · simp only [introModelVecField_S2]; change 0 ≤ _ - _ - _ - _; rw [hy'_c]; linarith [p.hb 1]
      · simp only [introModelVecField_L2]; change 0 ≤ _ + _ - _; rw [hy'_c, mul_zero, sub_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg (p.hβ 1 0 0) hI) (hy'_nn IntroIdx.S2))
          (mul_nonneg (mul_nonneg (p.hβ 1 1 0) (hy'_nn IntroIdx.S2)) (hy'_nn IntroIdx.I2))
      · simp only [introModelVecField_I2]; change 0 ≤ _ - _; rw [hy'_c, mul_zero, sub_zero]
        exact mul_nonneg (p.hε 1 0).le (hy'_nn IntroIdx.L2)
      · simp only [introModelVecField_R2]; change 0 ≤ _ - _; rw [hy'_c, mul_zero, sub_zero]
        exact mul_nonneg (p.hγ 1 0).le (hy'_nn IntroIdx.I2)
    exact ODE.mem_nonnegOrthant_of_inward hx_cont hv_deriv hx0 hv_lip hv_inward
  · exact fun _ ht ↦ False.elim (hT (ht.1.trans ht.2))

/-- Positive invariance of the nonnegative orthant under `introModelVecField` (`sys:ode-p2`)
when `I₁⋆ ≥ 0`. -/
theorem introModel_isPositivelyInvariant {p : ModelParams (Fin 2) (Fin 1)}
    {I1star : ℝ} (hI : 0 ≤ I1star) :
    ODE.IsPositivelyInvariant (introModelVecField p I1star) (ODE.nonnegOrthant IntroIdx) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  exact mem_nonnegOrthant_Icc_of_localSol hI (hx.continuousOn.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ hx.hasDerivAt hs.1) hx0 t ⟨ht, le_rfl⟩

private lemma totalIntroPop_le_max_of_Ico {p : ModelParams (Fin 2) (Fin 1)}
    {I1star T : ℝ} {x : ℝ → EuclideanSpace ℝ IntroIdx} (_hT : 0 < T)
    (hx : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (introModelVecField p I1star (x t))
      (Set.Ici 0) t) :
    ∀ t ∈ Set.Ico 0 T, ∑ c : IntroIdx, x t c ≤ max (∑ c : IntroIdx, x 0 c) (S0 p 1) := by
  let N2 : ℝ → ℝ := fun t ↦ ∑ c : IntroIdx, x t c
  have hxc : ContinuousOn x (Set.Ico 0 T) := fun t ht ↦
    (hx t ht).continuousWithinAt.mono Set.Ico_subset_Ici_self
  have hcoord (c : IntroIdx) : ContinuousOn (fun t ↦ x t c) (Set.Ico 0 T) :=
    (EuclideanSpace.proj c : EuclideanSpace ℝ IntroIdx →L[ℝ] ℝ).continuous.comp_continuousOn hxc
  have hN2_cont : ContinuousOn N2 (Set.Ico 0 T) := by
    change ContinuousOn (fun t ↦ ∑ c : IntroIdx, x t c) (Set.Ico 0 T); fun_prop
  have hN2_deriv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt N2 (p.b 1 - p.d 1 * N2 s) (Set.Ici s) s := fun s hs ↦ by
    have hxs := (hx s hs).mono (Set.Ici_subset_Ici.mpr hs.1)
    have hd : HasDerivWithinAt N2 (∑ c : IntroIdx, introModelVecField p I1star (x s) c)
        (Set.Ici s) s :=
      HasDerivWithinAt.fun_sum fun c _ ↦
        (EuclideanSpace.proj c :
          EuclideanSpace ℝ IntroIdx →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
    rwa [introModelVecField_sum] at hd
  exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt hN2_cont hN2_deriv (le_max_left _ _)
    fun s _ hsB ↦ by
      have hsS : S0 p 1 < N2 s := (le_max_right _ _).trans_lt hsB
      rw [S0_apply] at hsS
      have hmul : p.b 1 < p.d 1 * N2 s := by
        calc p.b 1 = p.d 1 * (p.b 1 / p.d 1) := by field_simp [(p.hd 1).ne']
        _ < p.d 1 * N2 s := mul_lt_mul_of_pos_left hsS (p.hd 1)
      linarith

/-- Positive invariance of the compact feasible simplex `introOmegaSet p` under
`introModelVecField` (`sys:ode-p2`). -/
theorem introModel_isPositivelyInvariant_omega {p : ModelParams (Fin 2) (Fin 1)}
    {I1star : ℝ} (hI : 0 ≤ I1star) :
    ODE.IsPositivelyInvariant (introModelVecField p I1star) (introOmegaSet p) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  refine ⟨introModel_isPositivelyInvariant hI x hx hx0.1 t ht, ?_⟩
  have hle := totalIntroPop_le_max_of_Ico (T := t + 1) (by linarith)
    (fun s hs ↦ hx.hasDerivWithinAt hs.1) t ⟨ht, by linarith⟩
  rwa [max_eq_right hx0.2] at hle

/-- Global forward existence and uniqueness of `sys:ode-p2` solutions on `[0, ∞)` from any
nonnegative initial condition `y₀ ∈ nonnegOrthant IntroIdx`. -/
theorem introModel_existsUnique_globalForward {p : ModelParams (Fin 2) (Fin 1)}
    {I1star : ℝ} (hI : 0 ≤ I1star) {y₀ : EuclideanSpace ℝ IntroIdx}
    (hy₀ : y₀ ∈ ODE.nonnegOrthant IntroIdx) :
    ∃ y : ℝ → EuclideanSpace ℝ IntroIdx, y 0 = y₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), y t ∈ ODE.nonnegOrthant IntroIdx ∧
        HasDerivAt y (introModelVecField p I1star (y t)) t) ∧
      ∀ z : ℝ → EuclideanSpace ℝ IntroIdx, z 0 = y₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt z (introModelVecField p I1star (z t)) (Set.Ici 0) t) →
        Set.EqOn z y (Set.Ici 0) := by
  let B := max (∑ c : IntroIdx, y₀ c) (S0 p 1)
  let K : Set (EuclideanSpace ℝ IntroIdx) :=
    {y | y ∈ ODE.nonnegOrthant IntroIdx ∧ ∑ c : IntroIdx, y c ≤ B}
  have hK_sub : K ⊆ ODE.boxCube IntroIdx 0 B := fun y hy c ↦
    ⟨hy.1 c, (Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ c)).trans hy.2⟩
  have hbox_cpt : IsCompact (ODE.boxCube IntroIdx 0 B) := by
    have heq : ODE.boxCube IntroIdx 0 B =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : IntroIdx ↦ ℝ)).symm ''
          (Set.pi Set.univ fun _ : IntroIdx ↦ Set.Icc 0 B) := by
      ext y
      simp only [ODE.mem_boxCube_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun hy ↦ ⟨fun c ↦ y c, hy, by ext c; rfl⟩, fun ⟨f, hf, heq⟩ c ↦ heq ▸ hf c⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : IntroIdx ↦ ℝ)).symm.continuous
  have hK_closed : IsClosed K := by
    change IsClosed (ODE.nonnegOrthant IntroIdx ∩ {y | ∑ c : IntroIdx, y c ≤ B})
    refine (ODE.isClosed_nonnegOrthant IntroIdx).inter (isClosed_le ?_ continuous_const)
    exact continuous_finsetSum _ fun c _ ↦
      (EuclideanSpace.proj c : EuclideanSpace ℝ IntroIdx →L[ℝ] ℝ).continuous
  have hK_cpt : IsCompact K := hbox_cpt.of_isClosed_subset hK_closed hK_sub
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ IntroIdx), 0 < T → γ 0 = y₀ →
      (∀ t ∈ Set.Ico 0 T, γ t ∈ Set.univ ∧
        HasDerivWithinAt γ (introModelVecField p I1star (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ K := fun T γ hT hγ0 hγ t ht ↦ by
    have hsum := totalIntroPop_le_max_of_Ico hT (fun s hs ↦ (hγ s hs).2) t ht
    rw [hγ0] at hsum
    have hcont : ContinuousOn γ (Set.Icc 0 t) := fun s hs ↦
      (hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hder : ∀ s ∈ Set.Ioo 0 t, HasDerivAt γ (introModelVecField p I1star (γ s)) s :=
      fun s hs ↦ (hγ s ⟨hs.1.le, hs.2.trans ht.2⟩).2.hasDerivAt (Ici_mem_nhds hs.1)
    exact ⟨mem_nonnegOrthant_Icc_of_localSol hI hcont hder (hγ0 ▸ hy₀) t ⟨ht.1, le_rfl⟩, hsum⟩
  obtain ⟨y, hy0_eq, hy_sol, hy_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (introModel_contDiff p I1star).contDiffOn (Set.mem_univ y₀) hK_cpt
    (Set.subset_univ K) htrap
  exact ⟨y, hy0_eq, fun t ht ↦ ⟨(hy_sol t ht).2.1.1, (hy_sol t ht).2.2⟩,
    fun z hz0 hz ↦ hy_uniq z hz0 fun t ht ↦ ⟨Set.mem_univ _, hz t ht⟩⟩

/-- Unique positive equilibrium infectious level `I_2⋆` of `sys:ode-p2`
(`(21)`, `main.tex:1186-1187`) when `β 1 1 0 > 0`. -/
def speciesTwoEndemicI2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) : ℝ :=
  ((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star +
    Real.sqrt (((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star) ^ 2 +
      4 * R0pv p 1 0 * p.d 1 * p.β 1 0 0 * I1star)) / (2 * p.β 1 1 0)

lemma speciesTwoEndemicI2_def (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    speciesTwoEndemicI2 p I1star =
      ((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star +
        Real.sqrt (((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star) ^ 2 +
          4 * R0pv p 1 0 * p.d 1 * p.β 1 0 0 * I1star)) / (2 * p.β 1 1 0) := by rfl

@[simp] lemma speciesTwoEndemicI2_apply (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    speciesTwoEndemicI2 p I1star =
      ((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star +
        Real.sqrt (((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star) ^ 2 +
          4 * R0pv p 1 0 * p.d 1 * p.β 1 0 0 * I1star)) / (2 * p.β 1 1 0) := by rfl

/-- Species-2 endemic equilibrium `E_2⋆ = (S_2⋆, L_2⋆, I_2⋆, R_2⋆)` (`main.tex:1174-1177`). -/
def speciesTwoEndemicE2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    EuclideanSpace ℝ IntroIdx :=
  let I2 := speciesTwoEndemicI2 p I1star
  let L2 := (p.γ 1 0 + p.d 1) / p.ε 1 0 * I2
  let S2 := (p.ε 1 0 + p.d 1) / (p.β 1 0 0 * I1star + p.β 1 1 0 * I2) * L2
  let R2 := p.γ 1 0 * I2 / p.d 1
  WithLp.toLp 2 fun c ↦ match c with
    | IntroIdx.S2 => S2 | IntroIdx.L2 => L2 | IntroIdx.I2 => I2 | IntroIdx.R2 => R2

lemma speciesTwoEndemicE2_def (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    speciesTwoEndemicE2 p I1star =
      (let I2 := speciesTwoEndemicI2 p I1star
       let L2 := (p.γ 1 0 + p.d 1) / p.ε 1 0 * I2
       let S2 := (p.ε 1 0 + p.d 1) / (p.β 1 0 0 * I1star + p.β 1 1 0 * I2) * L2
       let R2 := p.γ 1 0 * I2 / p.d 1
       WithLp.toLp 2 fun c ↦ match c with
         | IntroIdx.S2 => S2 | IntroIdx.L2 => L2 | IntroIdx.I2 => I2 | IntroIdx.R2 => R2) := by
  rfl

@[simp] lemma speciesTwoEndemicE2_I2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    speciesTwoEndemicE2 p I1star IntroIdx.I2 = speciesTwoEndemicI2 p I1star := by rfl

@[simp] lemma speciesTwoEndemicE2_L2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    speciesTwoEndemicE2 p I1star IntroIdx.L2 =
      (p.γ 1 0 + p.d 1) / p.ε 1 0 * speciesTwoEndemicI2 p I1star := by rfl

@[simp] lemma speciesTwoEndemicE2_S2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    speciesTwoEndemicE2 p I1star IntroIdx.S2 =
      (p.ε 1 0 + p.d 1) / (p.β 1 0 0 * I1star + p.β 1 1 0 * speciesTwoEndemicI2 p I1star) *
        ((p.γ 1 0 + p.d 1) / p.ε 1 0 * speciesTwoEndemicI2 p I1star) := by rfl

@[simp] lemma speciesTwoEndemicE2_R2 (p : ModelParams (Fin 2) (Fin 1)) (I1star : ℝ) :
    speciesTwoEndemicE2 p I1star IntroIdx.R2 =
      p.γ 1 0 * speciesTwoEndemicI2 p I1star / p.d 1 := by rfl

private lemma R0pv_one_pos_of_beta22 {p : ModelParams (Fin 2) (Fin 1)}
    (hβ₂₂ : 0 < p.β 1 1 0) : 0 < R0pv p 1 0 := by
  rw [R0pv_def]
  exact div_pos (mul_pos (mul_pos hβ₂₂ (p.hε 1 0)) (S0_pos p 1))
    (mul_pos (add_pos (p.hε 1 0) (p.hd 1)) (add_pos (p.hγ 1 0) (p.hd 1)))

/-- Strict positivity `I_2⋆ > 0` when `I_1⋆ > 0`, `β_{21} > 0`, and `β_{22} > 0`. -/
theorem speciesTwoEndemicI2_pos {p : ModelParams (Fin 2) (Fin 1)} {I1star : ℝ}
    (hI : 0 < I1star) (hβ₂₁ : 0 < p.β 1 0 0) (hβ₂₂ : 0 < p.β 1 1 0) :
    0 < speciesTwoEndemicI2 p I1star := by
  have hr2 := R0pv_one_pos_of_beta22 hβ₂₂
  have hd1 := p.hd 1
  have hterm : 0 < 4 * R0pv p 1 0 * p.d 1 * p.β 1 0 0 * I1star := by positivity
  set b := (R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star
  have hsqrt : |b| < Real.sqrt (b ^ 2 + 4 * R0pv p 1 0 * p.d 1 * p.β 1 0 0 * I1star) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have hneg := neg_le_abs b
  rw [speciesTwoEndemicI2_apply]
  exact div_pos (by linarith) (by linarith)

/-- `I_2⋆` is the unique positive root of the quadratic `(20)` (`eq:poly_I2`, `main.tex:1180`). -/
theorem speciesTwoEndemicI2_isUniquePosRoot {p : ModelParams (Fin 2) (Fin 1)} {I1star : ℝ}
    (hI : 0 < I1star) (hβ₂₁ : 0 < p.β 1 0 0) (hβ₂₂ : 0 < p.β 1 1 0) :
    ∀ x : ℝ, 0 < x →
      (p.β 1 1 0 * x ^ 2 - ((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star) * x -
          p.β 1 0 0 * p.d 1 * I1star * R0pv p 1 0 / p.β 1 1 0 = 0 ↔
        x = speciesTwoEndemicI2 p I1star) := by
  have hr2 := R0pv_one_pos_of_beta22 hβ₂₂
  set b := (R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star
  set D := b ^ 2 + 4 * R0pv p 1 0 * p.d 1 * p.β 1 0 0 * I1star
  have hDnn : 0 ≤ D := by have := (p.hd 1).le; positivity
  have hDsq := Real.sq_sqrt hDnn
  have hfac (x : ℝ) :
      p.β 1 1 0 * x ^ 2 - b * x - p.β 1 0 0 * p.d 1 * I1star * R0pv p 1 0 / p.β 1 1 0 =
        p.β 1 1 0 * (x - (b + Real.sqrt D) / (2 * p.β 1 1 0)) *
          (x - (b - Real.sqrt D) / (2 * p.β 1 1 0)) := by
    calc p.β 1 1 0 * x ^ 2 - b * x - p.β 1 0 0 * p.d 1 * I1star * R0pv p 1 0 / p.β 1 1 0
      _ = (4 * p.β 1 1 0 ^ 2 * x ^ 2 - 4 * p.β 1 1 0 * b * x + (b ^ 2 - D)) /
            (4 * p.β 1 1 0) := by dsimp only [D]; field_simp [hβ₂₂.ne']; ring
      _ = (4 * p.β 1 1 0 ^ 2 * x ^ 2 - 4 * p.β 1 1 0 * b * x + (b ^ 2 - Real.sqrt D ^ 2)) /
            (4 * p.β 1 1 0) := by rw [hDsq]
      _ = p.β 1 1 0 * (x - (b + Real.sqrt D) / (2 * p.β 1 1 0)) *
            (x - (b - Real.sqrt D) / (2 * p.β 1 1 0)) := by field_simp [hβ₂₂.ne']; ring
  intro x hx
  have hneg_root : (b - Real.sqrt D) / (2 * p.β 1 1 0) < 0 := by
    have hlt : |b| ^ 2 < D := by
      rw [sq_abs]; dsimp only [D]; nlinarith [mul_pos hr2 (p.hd 1), mul_pos hβ₂₁ hI]
    have hsqrt := (le_abs_self b).trans_lt (Real.lt_sqrt_of_sq_lt hlt)
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [hfac x, speciesTwoEndemicI2_apply]
  change p.β 1 1 0 * (x - (b + Real.sqrt D) / (2 * p.β 1 1 0)) *
      (x - (b - Real.sqrt D) / (2 * p.β 1 1 0)) = 0 ↔ x = (b + Real.sqrt D) / (2 * p.β 1 1 0)
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact ((mul_eq_zero.mp h1).resolve_left hβ₂₂.ne') |> sub_eq_zero.mp
    · exact False.elim (by linarith [sub_eq_zero.mp h2])
  · intro heq; rw [heq, sub_self, mul_zero, zero_mul]

/-- Strict positivity of all four coordinates of `E_2⋆` when `I_1⋆, β_{21}, β_{22} > 0`. -/
theorem speciesTwoEndemicE2_pos {p : ModelParams (Fin 2) (Fin 1)} {I1star : ℝ}
    (hI : 0 < I1star) (hβ₂₁ : 0 < p.β 1 0 0) (hβ₂₂ : 0 < p.β 1 1 0) (c : IntroIdx) :
    0 < speciesTwoEndemicE2 p I1star c := by
  have hI2 := speciesTwoEndemicI2_pos hI hβ₂₁ hβ₂₂
  cases c
  · simp only [speciesTwoEndemicE2_S2]
    exact mul_pos (div_pos (add_pos (p.hε 1 0) (p.hd 1))
      (add_pos (mul_pos hβ₂₁ hI) (mul_pos hβ₂₂ hI2)))
      (mul_pos (div_pos (add_pos (p.hγ 1 0) (p.hd 1)) (p.hε 1 0)) hI2)
  · simp only [speciesTwoEndemicE2_L2]
    exact mul_pos (div_pos (add_pos (p.hγ 1 0) (p.hd 1)) (p.hε 1 0)) hI2
  · exact hI2
  · simp only [speciesTwoEndemicE2_R2]; exact div_pos (mul_pos (p.hγ 1 0) hI2) (p.hd 1)

private lemma speciesTwoEndemicE2_isZero {p : ModelParams (Fin 2) (Fin 1)} {I1star : ℝ}
    (hI : 0 < I1star) (hβ₂₁ : 0 < p.β 1 0 0) (hβ₂₂ : 0 < p.β 1 1 0) :
    introModelVecField p I1star (speciesTwoEndemicE2 p I1star) = 0 := by
  have hI2 := speciesTwoEndemicI2_pos hI hβ₂₁ hβ₂₂
  have hpoly := (speciesTwoEndemicI2_isUniquePosRoot hI hβ₂₁ hβ₂₂ _ hI2).mpr rfl
  rw [R0pv_def, S0_apply] at hpoly
  have he1 := (p.hε 1 0).ne'; have hd1 := (p.hd 1).ne'
  have he1d : p.ε 1 0 + p.d 1 ≠ 0 := (add_pos (p.hε 1 0) (p.hd 1)).ne'
  have hg1d : p.γ 1 0 + p.d 1 ≠ 0 := (add_pos (p.hγ 1 0) (p.hd 1)).ne'
  have hden : p.β 1 0 0 * I1star + p.β 1 1 0 * speciesTwoEndemicI2 p I1star ≠ 0 :=
    (add_pos (mul_pos hβ₂₁ hI) (mul_pos hβ₂₂ hI2)).ne'
  ext c
  cases c
  · simp only [introModelVecField_S2, speciesTwoEndemicE2_S2, speciesTwoEndemicE2_I2,
      PiLp.zero_apply]
    field_simp [he1, hd1, he1d, hg1d, hden, hβ₂₂.ne'] at hpoly ⊢; nlinarith
  · simp only [introModelVecField_L2, speciesTwoEndemicE2_S2, speciesTwoEndemicE2_L2,
      speciesTwoEndemicE2_I2, PiLp.zero_apply]
    field_simp [he1, he1d, hg1d, hden]; ring
  · simp only [introModelVecField_I2, speciesTwoEndemicE2_L2, speciesTwoEndemicE2_I2,
      PiLp.zero_apply]
    field_simp [he1]; ring
  · simp only [introModelVecField_R2, speciesTwoEndemicE2_I2, speciesTwoEndemicE2_R2,
      PiLp.zero_apply]
    field_simp [hd1]; ring

/-- The endemic equilibrium `E_2⋆` lies in `introOmegaSet p` with total population `S_2^0`. -/
theorem speciesTwoEndemicE2_mem_omega {p : ModelParams (Fin 2) (Fin 1)} {I1star : ℝ}
    (hI : 0 < I1star) (hβ₂₁ : 0 < p.β 1 0 0) (hβ₂₂ : 0 < p.β 1 1 0) :
    speciesTwoEndemicE2 p I1star ∈ introOmegaSet p ∧
      ∑ c : IntroIdx, speciesTwoEndemicE2 p I1star c = S0 p 1 := by
  have hsum : ∑ c : IntroIdx, speciesTwoEndemicE2 p I1star c = S0 p 1 := by
    have hz := congrArg (fun v : EuclideanSpace ℝ IntroIdx ↦ ∑ c : IntroIdx, v c)
      (speciesTwoEndemicE2_isZero hI hβ₂₁ hβ₂₂)
    rw [introModelVecField_sum] at hz
    simp only [PiLp.zero_apply, Finset.sum_const_zero] at hz
    rw [S0_apply]; field_simp [(p.hd 1).ne']; linarith
  exact ⟨⟨fun c ↦ (speciesTwoEndemicE2_pos hI hβ₂₁ hβ₂₂ c).le, hsum.le⟩, hsum⟩

/-- Uniqueness of the equilibrium `E_2⋆` of `sys:ode-p2` in the nonnegative orthant
(`main.tex:1174-1188`) when `I_1⋆ > 0`, `β_{21} > 0`, and `β_{22} > 0`. -/
theorem introModel_unique_equilibrium {p : ModelParams (Fin 2) (Fin 1)} {I1star : ℝ}
    (hI : 0 < I1star) (hβ₂₁ : 0 < p.β 1 0 0) (hβ₂₂ : 0 < p.β 1 1 0) :
    ∀ y ∈ ODE.nonnegOrthant IntroIdx,
      introModelVecField p I1star y = 0 ↔ y = speciesTwoEndemicE2 p I1star := by
  intro y hy
  refine ⟨fun hy0 ↦ ?_, fun heq ↦ heq ▸ speciesTwoEndemicE2_isZero hI hβ₂₁ hβ₂₂⟩
  have hS : p.b 1 - p.β 1 0 0 * I1star * y IntroIdx.S2 -
      p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - p.d 1 * y IntroIdx.S2 = 0 := by
    simpa [introModelVecField_S2] using congrFun (congrArg (fun v c ↦ v c) hy0) IntroIdx.S2
  have hL : p.β 1 0 0 * I1star * y IntroIdx.S2 +
      p.β 1 1 0 * y IntroIdx.S2 * y IntroIdx.I2 - (p.ε 1 0 + p.d 1) * y IntroIdx.L2 = 0 := by
    simpa [introModelVecField_L2] using congrFun (congrArg (fun v c ↦ v c) hy0) IntroIdx.L2
  have hI2eq : p.ε 1 0 * y IntroIdx.L2 - (p.γ 1 0 + p.d 1) * y IntroIdx.I2 = 0 := by
    simpa [introModelVecField_I2] using congrFun (congrArg (fun v c ↦ v c) hy0) IntroIdx.I2
  have hR : p.γ 1 0 * y IntroIdx.I2 - p.d 1 * y IntroIdx.R2 = 0 := by
    simpa [introModelVecField_R2] using congrFun (congrArg (fun v c ↦ v c) hy0) IntroIdx.R2
  have he1 := (p.hε 1 0).ne'; have hd1 := (p.hd 1).ne'
  have hyL : y IntroIdx.L2 = (p.γ 1 0 + p.d 1) / p.ε 1 0 * y IntroIdx.I2 := by
    field_simp [he1]; linarith
  have hyR : y IntroIdx.R2 = p.γ 1 0 * y IntroIdx.I2 / p.d 1 := by field_simp [hd1]; linarith
  have hyI_pos : 0 < y IntroIdx.I2 := by
    by_contra hle
    have hI0 := le_antisymm (not_lt.mp hle) (hy IntroIdx.I2)
    have hL0 : y IntroIdx.L2 = 0 := by rw [hyL, hI0, mul_zero]
    rw [hI0, hL0, mul_zero, add_zero, mul_zero, sub_zero] at hL
    have hS0 := (mul_eq_zero.mp hL).resolve_left (mul_pos hβ₂₁ hI).ne'
    rw [hS0, hI0] at hS; linarith [p.hb 1]
  have hyS_den : p.β 1 0 0 * I1star + p.β 1 1 0 * y IntroIdx.I2 ≠ 0 :=
    (add_pos (mul_pos hβ₂₁ hI) (mul_pos hβ₂₂ hyI_pos)).ne'
  have hyS : y IntroIdx.S2 = (p.ε 1 0 + p.d 1) /
      (p.β 1 0 0 * I1star + p.β 1 1 0 * y IntroIdx.I2) * y IntroIdx.L2 := by
    field_simp [hyS_den]; linarith
  have hpoly : p.β 1 1 0 * y IntroIdx.I2 ^ 2 -
      ((R0pv p 1 0 - 1) * p.d 1 - p.β 1 0 0 * I1star) * y IntroIdx.I2 -
      p.β 1 0 0 * p.d 1 * I1star * R0pv p 1 0 / p.β 1 1 0 = 0 := by
    have hsum : p.b 1 - p.d 1 * y IntroIdx.S2 - (p.ε 1 0 + p.d 1) * y IntroIdx.L2 = 0 := by linarith
    have he1d : p.ε 1 0 + p.d 1 ≠ 0 := (add_pos (p.hε 1 0) (p.hd 1)).ne'
    have hg1d : p.γ 1 0 + p.d 1 ≠ 0 := (add_pos (p.hγ 1 0) (p.hd 1)).ne'
    rw [R0pv_def, S0_apply]; rw [hyS, hyL] at hsum
    field_simp [hβ₂₂.ne', he1, hd1, he1d, hg1d, hyS_den] at hsum ⊢; linarith
  have heqI2 := (speciesTwoEndemicI2_isUniquePosRoot hI hβ₂₁ hβ₂₂ _ hyI_pos).mp hpoly
  ext c; cases c <;> simp [hyS, hyL, hyR, heqI2]

end IntroductionModel

end

end Papers.arxiv_2405_20264

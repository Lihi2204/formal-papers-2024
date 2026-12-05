module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02108.ModelAndStokes
public import Papers.arxiv_2407_02108.CharacteristicsAndGluing

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases

/-!
# Integral Representation of the Fresnel Interface Moment Kernel (Section 7.1)

Formalization of Section 7.1 ("Implementation" of the moment kernel `Z^{k,i-1}` and boundary
vector `\boldsymbol{\alpha}^k`) of Olivier Pironneau, *"Numerical Simulation of Polarized Light
and Temperature with a Refractive Interface"* (`arXiv:2407.02108`), using standard Lean axioms:

1. Piecewise-constant refractive index `pcRefractiveIndex`, repaired moment kernel
   `fresnelMomentKernel` (using `snellCos` and exponent `p = i - 1`), boundary vector
   `fresnelBoundaryMoment`, direct boundary contribution `directBoundaryMoment`, general jump
   `pcJumpGeneral`, and the Fubini moment-reduction theorem `integral_moment_delta_eq`.
2. Unpolarized blackbody boundary specialization (`alphaEK`, `alphaSK`, `alphaPolEK`,
   `alphaPolSK`) including the nonvanishing polarization component `Q`.
-/

public section

namespace Papers.arxiv_2407_02108
noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology Interval

/-! ### 1. Section 7.1: Moment Kernel, Boundary Vector, and General Jump -/

/-- Piecewise-constant refractive index: `nMinus` for `y < Y` and `nPlus` for `Y ≤ y`. -/
def pcRefractiveIndex (nMinus nPlus Y y : ℝ) : ℝ :=
  if y < Y then nMinus else nPlus

/-- Definitional unfolding of `pcRefractiveIndex`. -/
theorem pcRefractiveIndex_def : pcRefractiveIndex = fun nMinus nPlus Y y ↦
    if y < Y then nMinus else nPlus := (rfl)

/-- Evaluation formula for `pcRefractiveIndex`. -/
@[simp, grind =] theorem pcRefractiveIndex_apply (nMinus nPlus Y y : ℝ) :
    pcRefractiveIndex nMinus nPlus Y y = if y < Y then nMinus else nPlus := (rfl)

/-- Value of `pcRefractiveIndex` below the interface (`y < Y`). -/
theorem pcRefractiveIndex_lt {nMinus nPlus Y y : ℝ} (hy : y < Y) :
    pcRefractiveIndex nMinus nPlus Y y = nMinus := by
  rw [pcRefractiveIndex_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Value of `pcRefractiveIndex` above the interface (`Y < y`). -/
theorem pcRefractiveIndex_gt {nMinus nPlus Y y : ℝ} (hy : Y < y) :
    pcRefractiveIndex nMinus nPlus Y y = nPlus := by
  rw [pcRefractiveIndex_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy.not_gt]

/-- Repaired $2 \times 2$ Fresnel moment kernel $\mathbf{Z}^{k,p}(z, z')$ (`\eqref{ZZ}`,
L729-L746), using `snellCos` and exponent `p = i - 1` (`p = -1` for $\mathbf{S}_0$, `p = 1`
for $\mathbf{S}_2$) guarded by `0 < η`. -/
def fresnelMomentKernel (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (Y _Z : ℝ) (k : ℕ) (p : ℤ) (z z' : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if Y < z then
    if Y < z' then ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
      Real.exp (-∫ y in Y..z', κ y / μ) * μ ^ p * Xpm μ i j
    else if z' < Y then ∫ μ in (0 : ℝ)..1, let η := snellCos (nPlus / nMinus) μ
      μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in z'..Y, κ y / η) *
        (if 0 < η then η ^ p else 0) * (Ypm μ - 1) i j else 0
  else if z < Y then
    if z' < Y then ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
      Real.exp (-∫ y in z'..Y, κ y / μ) * μ ^ p * Xmp μ i j
    else if Y < z' then ∫ μ in (0 : ℝ)..1, let η := snellCos (nMinus / nPlus) μ
      μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) * Real.exp (-∫ y in Y..z', κ y / η) *
        (if 0 < η then η ^ p else 0) * (Ymp μ - 1) i j else 0
  else 0

/-- Definitional unfolding of `fresnelMomentKernel`. -/
theorem fresnelMomentKernel_def : fresnelMomentKernel = fun Xpm Ypm Xmp Ymp nMinus nPlus κ Y _Z
    k p z z' ↦ Matrix.of fun i j ↦ if Y < z then
      if Y < z' then ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
        Real.exp (-∫ y in Y..z', κ y / μ) * μ ^ p * Xpm μ i j
      else if z' < Y then ∫ μ in (0 : ℝ)..1, let η := snellCos (nPlus / nMinus) μ
        μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in z'..Y, κ y / η) *
          (if 0 < η then η ^ p else 0) * (Ypm μ - 1) i j else 0
    else if z < Y then
      if z' < Y then ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
        Real.exp (-∫ y in z'..Y, κ y / μ) * μ ^ p * Xmp μ i j
      else if Y < z' then ∫ μ in (0 : ℝ)..1, let η := snellCos (nMinus / nPlus) μ
        μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) * Real.exp (-∫ y in Y..z', κ y / η) *
          (if 0 < η then η ^ p else 0) * (Ymp μ - 1) i j else 0
    else 0 := (rfl)

/-- Entrywise evaluation formula for `fresnelMomentKernel`. -/
@[simp, grind =] theorem fresnelMomentKernel_apply
    (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (Y _Z : ℝ) (k : ℕ) (p : ℤ) (z z' : ℝ) (i j : Fin 2) :
    fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y _Z k p z z' i j = if Y < z then
      if Y < z' then ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
        Real.exp (-∫ y in Y..z', κ y / μ) * μ ^ p * Xpm μ i j
      else if z' < Y then ∫ μ in (0 : ℝ)..1, let η := snellCos (nPlus / nMinus) μ
        μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in z'..Y, κ y / η) *
          (if 0 < η then η ^ p else 0) * (Ypm μ - 1) i j else 0
    else if z < Y then
      if z' < Y then ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
        Real.exp (-∫ y in z'..Y, κ y / μ) * μ ^ p * Xmp μ i j
      else if Y < z' then ∫ μ in (0 : ℝ)..1, let η := snellCos (nMinus / nPlus) μ
        μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) * Real.exp (-∫ y in Y..z', κ y / η) *
          (if 0 < η then η ^ p else 0) * (Ymp μ - 1) i j else 0
    else 0 := (rfl)

/-- Off-diagonal entries of `fresnelMomentKernel` vanish when the Fresnel matrices are
diagonal. -/
theorem fresnelMomentKernel_diag_off_diag {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hXpm : ∀ μ, ∀ ⦃i j : Fin 2⦄, i ≠ j → Xpm μ i j = 0)
    (hYpm : ∀ μ, ∀ ⦃i j : Fin 2⦄, i ≠ j → Ypm μ i j = 0)
    (hXmp : ∀ μ, ∀ ⦃i j : Fin 2⦄, i ≠ j → Xmp μ i j = 0)
    (hYmp : ∀ μ, ∀ ⦃i j : Fin 2⦄, i ≠ j → Ymp μ i j = 0)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (Y Z : ℝ) (k : ℕ) (p : ℤ) (z z' : ℝ)
    {i j : Fin 2} (hij : i ≠ j) :
    fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k p z z' i j = 0 := by
  rw [fresnelMomentKernel_apply]
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := Matrix.one_apply_ne hij
  split_ifs <;> simp [hXpm _ hij, hYpm _ hij, hXmp _ hij, hYmp _ hij, hone]

/-- Repaired Fresnel boundary moment vector $\boldsymbol{\alpha}^k(z)$ (L749-L765). -/
def fresnelBoundaryMoment (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ) (Y Z : ℝ) (k : ℕ)
    (z : ℝ) : Fin 2 → ℝ :=
  if Y < z then ∫ μ in (0 : ℝ)..1, μ ^ k • (Real.exp (-∫ y in Y..z, κ y / μ) •
    (Xpm μ *ᵥ (Real.exp (-∫ y in Y..Z, κ y / μ) • IZ (-μ)) + (Ypm μ - 1) *ᵥ
      (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) •
        I0 (snellCos (nPlus / nMinus) μ))))
  else if z < Y then ∫ μ in (0 : ℝ)..1, μ ^ k • (Real.exp (-∫ y in z..Y, κ y / μ) •
    (Xmp μ *ᵥ (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) • I0 μ) + (Ymp μ - 1) *ᵥ
      (Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) •
        IZ (-snellCos (nMinus / nPlus) μ)))) else 0

/-- Definitional unfolding of `fresnelBoundaryMoment`. -/
theorem fresnelBoundaryMoment_def : fresnelBoundaryMoment = fun Xpm Ypm Xmp Ymp nMinus nPlus κ I0
    IZ Y Z k z ↦ if Y < z then ∫ μ in (0 : ℝ)..1, μ ^ k • (Real.exp (-∫ y in Y..z, κ y / μ) •
      (Xpm μ *ᵥ (Real.exp (-∫ y in Y..Z, κ y / μ) • IZ (-μ)) + (Ypm μ - 1) *ᵥ
        (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) •
          I0 (snellCos (nPlus / nMinus) μ))))
    else if z < Y then ∫ μ in (0 : ℝ)..1, μ ^ k • (Real.exp (-∫ y in z..Y, κ y / μ) •
      (Xmp μ *ᵥ (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) • I0 μ) + (Ymp μ - 1) *ᵥ
        (Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) •
          IZ (-snellCos (nMinus / nPlus) μ)))) else 0 := (rfl)

/-- Evaluation formula for `fresnelBoundaryMoment`. -/
@[simp, grind =] theorem fresnelBoundaryMoment_apply
    (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (Y Z : ℝ) (k : ℕ) (z : ℝ) :
    fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z =
      if Y < z then ∫ μ in (0 : ℝ)..1, μ ^ k • (Real.exp (-∫ y in Y..z, κ y / μ) •
        (Xpm μ *ᵥ (Real.exp (-∫ y in Y..Z, κ y / μ) • IZ (-μ)) + (Ypm μ - 1) *ᵥ
          (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) •
            I0 (snellCos (nPlus / nMinus) μ))))
      else if z < Y then ∫ μ in (0 : ℝ)..1, μ ^ k • (Real.exp (-∫ y in z..Y, κ y / μ) •
        (Xmp μ *ᵥ (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) • I0 μ) + (Ymp μ - 1) *ᵥ
          (Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) •
            IZ (-snellCos (nMinus / nPlus) μ)))) else 0 := (rfl)

/-- Direct boundary moment contribution from `gensolCombined` (missing from `\eqref{J0}` and
`\eqref{JKp}` in L866-L887 and L929-L945). -/
def directBoundaryMoment (κ n : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ) (Z : ℝ) (k : ℕ) (z : ℝ) :
    Fin 2 → ℝ :=
  ∫ μ in (0 : ℝ)..1, μ ^ k • (attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
    attenuation κ n z μ z Z • IZ (charAngle n z (-μ) Z))

/-- Definitional unfolding of `directBoundaryMoment`. -/
theorem directBoundaryMoment_def : directBoundaryMoment = fun κ n I0 IZ Z k z ↦
    ∫ μ in (0 : ℝ)..1, μ ^ k • (attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
      attenuation κ n z μ z Z • IZ (charAngle n z (-μ) Z)) := (rfl)

/-- Evaluation formula for `directBoundaryMoment`. -/
@[simp, grind =] theorem directBoundaryMoment_apply (κ n : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ)
    (Z : ℝ) (k : ℕ) (z : ℝ) : directBoundaryMoment κ n I0 IZ Z k z =
      ∫ μ in (0 : ℝ)..1, μ ^ k • (attenuation κ n z μ 0 z • I0 (charAngle n z μ 0) +
        attenuation κ n z μ z Z • IZ (charAngle n z (-μ) Z)) := (rfl)

/-- Piecewise-constant Fresnel interface jump `Δ` for general $2 \times 2$ reflection and
transmission matrices `(Xpm, Ypm)` and `(Xmp, Ymp)`. -/
def pcJumpGeneral (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (κ : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ)
    (nMinus nPlus Y Z μ : ℝ) : Fin 2 → ℝ :=
  if 0 < μ then Xpm μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
    (Ypm μ - 1) *ᵥ pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
  else if μ < 0 then -(Xmp (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
    (Ymp (-μ) - 1) *ᵥ pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))) else 0

/-- Definitional unfolding of `pcJumpGeneral`. -/
theorem pcJumpGeneral_def : pcJumpGeneral = fun Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z μ ↦
    if 0 < μ then Xpm μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
      (Ypm μ - 1) *ᵥ pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
    else if μ < 0 then -(Xmp (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
      (Ymp (-μ) - 1) *ᵥ pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))) else 0 :=
  (rfl)

/-- Evaluation formula for `pcJumpGeneral`. -/
@[simp, grind =] theorem pcJumpGeneral_apply (Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (κ : ℝ → ℝ) (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ)
    (nMinus nPlus Y Z μ : ℝ) :
    pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z μ =
      if 0 < μ then Xpm μ *ᵥ pcBranchBackward κ IZ S Y Z μ +
        (Ypm μ - 1) *ᵥ pcBranchForward κ I0 S 0 Y (snellCos (nPlus / nMinus) μ)
      else if μ < 0 then -(Xmp (-μ) *ᵥ pcBranchForward κ I0 S 0 Y (-μ) +
        (Ymp (-μ) - 1) *ᵥ pcBranchBackward κ IZ S Y Z (snellCos (nMinus / nPlus) (-μ))) else 0 :=
  (rfl)

/-- Instantiating `pcJumpGeneral` with `fresnelXDiag` and `fresnelYDiag` recovers
`fresnelJumpIlIr`. -/
theorem pcJumpGeneral_diag_eq_fresnelJumpIlIr (nMinus nPlus : ℝ) (κ : ℝ → ℝ)
    (I0 IZ : ℝ → Fin 2 → ℝ) (S : ℝ → ℝ → Fin 2 → ℝ) (Y Z z μ : ℝ) :
    pcJumpGeneral (fresnelXDiag (nPlus / nMinus)) (fresnelYDiag (nPlus / nMinus))
        (fresnelXDiag (nMinus / nPlus)) (fresnelYDiag (nMinus / nPlus))
        κ I0 IZ S nMinus nPlus Y Z μ =
      fresnelJumpIlIr nMinus nPlus κ I0 IZ S Y Z z μ := by
  rw [pcJumpGeneral_apply, fresnelJumpIlIr_apply]
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  · simp
  · simp only [hpos, ↓reduceIte, Matrix.sub_mulVec, Matrix.one_mulVec]; abel

/-! ### 2. Exponential Bounds and Tonelli/Fubini Infrastructure -/

private lemma eval_intervalIntegral_fin2 {f : ℝ → Fin 2 → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin 2) :
    (∫ x in a..b, f x) i = ∫ x in a..b, f x i := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  simpa [p] using (p.intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_fin2_iff {f : ℝ → Fin 2 → ℝ} {a b : ℝ} :
    IntervalIntegrable f volume a b ↔
      ∀ i : Fin 2, IntervalIntegrable (fun x ↦ f x i) volume a b := by
  simp only [intervalIntegrable_iff]; exact integrable_pi_iff

private lemma mono_Icc_kappa {κ : ℝ → ℝ} {a b p q : ℝ} (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    IntervalIntegrable κ volume p q :=
  hκ.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab]))

private lemma continuousOn_kappa_seg {κ : ℝ → ℝ} {a b : ℝ} (left? : Bool) (hab : a ≤ b)
    (hκ : IntervalIntegrable κ volume a b) :
    ContinuousOn (fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y)
      (Set.Icc a b) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval' hκ
    (by rw [Set.uIcc_of_le hab]; exact Set.left_mem_Icc.mpr hab)
  rw [Set.uIcc_of_le hab] at hprim
  cases left?
  · refine ((continuousOn_const (c := ∫ y in a..b, κ y)).sub hprim).congr fun z' hz' ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (mono_Icc_kappa hab hκ (Set.left_mem_Icc.mpr hab) hz')
      (mono_Icc_kappa hab hκ hz' (Set.right_mem_Icc.mpr hab))
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]; linarith
  · exact hprim.congr fun z' _ ↦ by simp

private lemma nonneg_kappa_seg {κ : ℝ → ℝ} {a b : ℝ} (left? : Bool)
    (hκ : ∀ y ∈ Set.Icc a b, 0 ≤ κ y) {z' : ℝ} (hz' : z' ∈ Set.Icc a b) :
    0 ≤ (if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) := by
  cases left?
  · simpa using intervalIntegral.integral_nonneg hz'.2 fun y hy ↦ hκ y ⟨hz'.1.trans hy.1, hy.2⟩
  · simpa using intervalIntegral.integral_nonneg hz'.1 fun y hy ↦ hκ y ⟨hy.1, hy.2.trans hz'.2⟩

private lemma integral_exp_neg_div_le {κ : ℝ → ℝ} {a b η κ₀ : ℝ} (left? : Bool) (hab : a ≤ b)
    (hη : 0 < η) (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume a b) :
    ∫ z' in a..b, Real.exp (-(if left? then ∫ y in a..z', κ y / η else ∫ y in z'..b, κ y / η))
      * η⁻¹ ≤ κ₀⁻¹ := by
  let Kη : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y / η else ∫ y in z'..b, κ y / η
  let L : ℝ → ℝ := fun z' ↦ if left? then z' - a else b - z'
  have hle : ∀ z' ∈ Set.Icc a b,
      Real.exp (-Kη z') * η⁻¹ ≤ Real.exp (-(L z' * (κ₀ / η))) * η⁻¹ := fun z' hz' ↦ by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (inv_nonneg.mpr hη.le)
    cases left?
    · simpa [Kη, L, intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
        intervalIntegral.integral_mono_on hz'.2 intervalIntegrable_const
          ((mono_Icc_kappa hab hκ_int hz' (Set.right_mem_Icc.mpr hab)).div_const η)
          fun y hy ↦ div_le_div_of_nonneg_right (hκ_lb y ⟨hz'.1.trans hy.1, hy.2⟩) hη.le
    · simpa [Kη, L, intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
        intervalIntegral.integral_mono_on hz'.1 intervalIntegrable_const
          ((mono_Icc_kappa hab hκ_int (Set.left_mem_Icc.mpr hab) hz').div_const η)
          fun y hy ↦ div_le_div_of_nonneg_right (hκ_lb y ⟨hy.1, hy.2.trans hz'.2⟩) hη.le
  have hc1 : ContinuousOn (fun z' ↦ Real.exp (-Kη z') * η⁻¹) (Set.Icc a b) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_kappa_seg left? hab (hκ_int.div_const η)).neg).mul_const _
  have hc2 : ContinuousOn (fun z' ↦ Real.exp (-(L z' * (κ₀ / η))) * η⁻¹) (Set.Icc a b) := by
    cases left? <;> dsimp [L] <;> fun_prop
  have hd : ∀ z' ∈ Set.uIcc a b, HasDerivAt
      (fun t ↦ (if left? then -κ₀⁻¹ else κ₀⁻¹) * Real.exp (-(L t * (κ₀ / η))))
      (Real.exp (-(L z' * (κ₀ / η))) * η⁻¹) z' := fun z' _ ↦ by
    cases left? <;> dsimp [L]
    · have h1 : HasDerivAt (fun t ↦ -((b - t) * (κ₀ / η))) (κ₀ / η) z' := by
        simpa [Pi.neg_def] using
          ((((hasDerivAt_id z').const_sub b).mul_const (κ₀ / η)).neg).congr_deriv (by ring)
      refine (h1.exp.const_mul κ₀⁻¹).congr_deriv ?_; field_simp [hκ₀.ne', hη.ne']
    · have h1 : HasDerivAt (fun t ↦ -((t - a) * (κ₀ / η))) (-(κ₀ / η)) z' := by
        simpa [Pi.neg_def] using (((hasDerivAt_id z').sub_const a).mul_const (κ₀ / η)).neg
      refine (h1.exp.const_mul (-κ₀⁻¹)).congr_deriv ?_; field_simp [hκ₀.ne', hη.ne']
  have hmono := intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable_of_Icc
    (μ := volume) hab) (hc2.intervalIntegrable_of_Icc (μ := volume) hab) hle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc2.intervalIntegrable_of_Icc (μ := volume) hab)] at hmono
  refine hmono.trans ?_; cases left? <;> simp [L] <;>
    nlinarith [inv_pos.mpr hκ₀, Real.exp_pos (-((b - a) * (κ₀ / η)))]

private lemma snellCos_mem_Icc_zero_one {r μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    snellCos r μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨snellCos_nonneg r μ, ?_⟩; rw [snellCos_apply, Real.sqrt_le_one]
  nlinarith [sq_nonneg r, show 0 ≤ 1 - μ ^ 2 by nlinarith [hμ.1, hμ.2] ]

private lemma aesm_intervalIntegrable_of_bdd {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Ioc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  have hio := Measure.integrableOn_of_bounded (μ := volume.restrict (Set.Ioc a b)) (s := Set.univ)
    (by simp [Real.volume_Ioc]) hm (M := C) (by
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]; exact hb x hx)
  rw [IntegrableOn, Measure.restrict_univ] at hio
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hio

private lemma intervalIntegrable_fin2_of_bounded {f : ℝ → Fin 2 → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hm : ∀ i, AEStronglyMeasurable (fun x ↦ f x i) (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Ioc a b, ∀ i, |f x i| ≤ C) : IntervalIntegrable f volume a b :=
  intervalIntegrable_fin2_iff.mpr fun i ↦
    aesm_intervalIntegrable_of_bdd hab (hm i) fun x hx ↦ hb x hx i

private lemma exp_src_intervalIntegrable {κ : ℝ → ℝ} {S : ℝ → ℝ → Fin 2 → ℝ}
    {S0 S2 : ℝ → Fin 2 → ℝ} {a b η CS : ℝ} (left? : Bool) (hab : a ≤ b)
    (hK_cont : ContinuousOn (fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y)
      (Set.Icc a b))
    (hK_nn : ∀ z' ∈ Set.Icc a b,
      0 ≤ (if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y))
    (hS : ∀ z' ∈ Set.Icc a b, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc a b)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc a b)))
    (hS_bdd : ∀ z' ∈ Set.Ioc a b, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    IntervalIntegrable (fun z' ↦
      Real.exp (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η) •
        (if 0 < η then η⁻¹ • S z' η else 0)) volume a b := by
  by_cases hη0 : 0 < η
  · refine intervalIntegrable_fin2_of_bounded hab (C := η⁻¹ * (CS + η ^ 2 * CS))
      (fun j ↦ ?_) (fun z' hz' j ↦ ?_)
    · have hexp_m : AEStronglyMeasurable (fun z' ↦ Real.exp
          (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η))
          (volume.restrict (Set.Ioc a b)) :=
        ((Real.continuous_exp.comp_continuousOn (hK_cont.neg.div_const η)).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      refine (hexp_m.mul (((hS0_m j).const_mul η⁻¹).add
        (((hS2_m j).const_mul (η ^ 2)).const_mul η⁻¹))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
      simp [hη0, hS z' (Set.Ioc_subset_Icc_self hz') η, mul_add]
    · have hexp1 : Real.exp
          (-(if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y) / η) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hK_nn z' (Set.Ioc_subset_Icc_self hz'))) hη0.le)
      simp only [hη0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hS z' (Set.Ioc_subset_Icc_self hz'),
        Pi.add_apply, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hη0)]
      have habs : |S0 z' j + η ^ 2 * S2 z' j| ≤ CS + η ^ 2 * CS := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
        exact add_le_add (hS_bdd z' hz' j).1
          (mul_le_mul_of_nonneg_left (hS_bdd z' hz' j).2 (sq_nonneg _)))
      exact (mul_le_mul hexp1 (mul_le_mul_of_nonneg_left habs (inv_pos.mpr hη0).le)
        (by positivity) zero_le_one).trans_eq (one_mul _)
  · simp [hη0]

private lemma swap_exp_kernel_integral {κ η f g : ℝ → ℝ} {a b κ₀ Cf Cg : ℝ} (p : ℤ)
    (left? : Bool) (hab : a ≤ b) (hκ₀ : 0 < κ₀) (hp : p = -1 ∨ p = 1)
    (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume a b)
    (hη_cont : Continuous η) (hη_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hf_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |f μ| ≤ Cf) (hCf : 0 ≤ Cf)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
    (hg_bdd : ∀ z' ∈ Set.Ioc a b, |g z'| ≤ Cg) (hCg : 0 ≤ Cg) :
    let K : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y
    let F : ℝ → ℝ → ℝ := fun μ z' ↦
      f μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * g z'
    IntervalIntegrable (fun μ ↦ ∫ z' in a..b, F μ z') volume 0 1 ∧
      IntervalIntegrable (fun z' ↦ (∫ μ in (0 : ℝ)..1,
        f μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0)) * g z') volume a b ∧
      ∫ μ in (0 : ℝ)..1, ∫ z' in a..b, F μ z' = ∫ z' in a..b, (∫ μ in (0 : ℝ)..1,
        f μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0)) * g z' := by
  intro K F
  set μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  set μ₂ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hK_cont := continuousOn_kappa_seg left? hab hκ_int
  have hκ_nn : ∀ y ∈ Set.Icc a b, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hK_meas : AEStronglyMeasurable K μ₂ :=
    (hK_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_prod_meas : AEStronglyMeasurable F.uncurry (μ₁.prod μ₂) := by
    have hc : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) := fun x hx ↦
      (continuousAt_zpow₀ x p (Or.inl (Set.mem_Ioi.mp hx).ne')).continuousWithinAt
    have hpow := (((hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      measurableSet_Ioi).comp hη_cont.measurable).aestronglyMeasurable (μ := μ₁)).comp_fst
      (ν := μ₂)
    have hexp := Real.continuous_exp.comp_aestronglyMeasurable
      (hK_meas.comp_snd.aemeasurable.neg.div
        (hη_cont.aestronglyMeasurable (μ := μ₁) |>.comp_fst).aemeasurable).aestronglyMeasurable
    refine ((hf_meas.comp_fst.mul (hpow.mul hexp)).mul hg_meas.comp_snd).congr
      (ae_of_all _ fun q ↦ ?_)
    dsimp [F, Function.uncurry]; by_cases h : 0 < η q.1
    · simp only [h, ↓reduceIte, Set.piecewise, Set.mem_Ioi]; ring
    · simp [h, Set.piecewise, Set.mem_Ioi]
  have hprod_int : Integrable F.uncurry (μ₁.prod μ₂) := by
    rw [integrable_prod_iff h_prod_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [h_prod_meas.prodMk_left] with μ hslice
      refine integrableOn_univ.mp (Measure.integrableOn_of_bounded (s := Set.univ)
        (by simp [μ₂, Real.volume_Ioc]) hslice
        (M := |f μ| * (if 0 < η μ then η μ ^ p else 0) * Cg) ?_)
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
      by_cases hη0 : 0 < η μ
      · have h1 : Real.exp (-K z' / η μ) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
            (nonneg_kappa_seg left? hκ_nn (Set.Ioc_subset_Icc_self hz'))) hη0.le)
        simp only [Function.uncurry, F, Real.norm_eq_abs, hη0, ↓reduceIte, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (zpow_pos hη0 p)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
          (zpow_nonneg hη0.le p)) (abs_nonneg _)) (hg_bdd z' hz') (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      · simp [Function.uncurry, F, hη0]
    · refine integrableOn_univ.mp (Measure.integrableOn_of_bounded (s := Set.univ)
        (by simp [μ₁, Real.volume_Ioc]) h_prod_meas.norm.integral_prod_right'
        (M := Cf * Cg * (κ₀⁻¹ + (b - a))) ?_)
      rw [Measure.restrict_univ]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hη0 : 0 < η μ
      · have hp_le : η μ ^ p ≤ (η μ)⁻¹ := by
          rcases hp with rfl | rfl
          · simp
          · simpa only [zpow_one] using
              (hη_mem μ hμ).2.trans ((one_le_inv₀ hη0).mpr (hη_mem μ hμ).2)
        have hint_exp : Integrable (fun z' ↦ Cf * Cg * (Real.exp (-K z' / η μ) * (η μ)⁻¹)) μ₂ :=
          ((continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
            (hK_cont.neg.div_const (η μ))).mul_const _)).intervalIntegrable_of_Icc (μ := volume)
              hab).1.mono_set Set.Subset.rfl
        have hmono := integral_mono_of_nonneg (f := fun z' ↦ ‖F μ z'‖)
          (ae_of_all _ fun _ ↦ norm_nonneg _) hint_exp (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with z' hz'
            simp only [F, Real.norm_eq_abs, hη0, ↓reduceIte, abs_mul,
              abs_of_pos (Real.exp_pos _), abs_of_pos (zpow_pos hη0 p)]
            calc |f μ| * (Real.exp (-K z' / η μ) * η μ ^ p) * |g z'|
                ≤ Cf * (Real.exp (-K z' / η μ) * (η μ)⁻¹) * Cg := by
                  gcongr; exacts [hf_bdd μ hμ, hg_bdd z' hz']
              _ = Cf * Cg * (Real.exp (-K z' / η μ) * (η μ)⁻¹) := by ring)
        dsimp only [μ₂] at hmono ⊢
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
          ← intervalIntegral.integral_of_le hab] at hmono
        have hcongr : ∫ z' in a..b, Real.exp (-K z' / η μ) * (η μ)⁻¹ = ∫ z' in a..b, Real.exp
            (-(if left? then ∫ y in a..z', κ y / η μ else ∫ y in z'..b, κ y / η μ)) * (η μ)⁻¹ :=
          intervalIntegral.integral_congr fun z' _ ↦ by
            cases left? <;> simp [K, intervalIntegral.integral_div, neg_div]
        rw [← intervalIntegral.integral_of_le hab]
        refine hmono.trans (le_trans (mul_le_mul_of_nonneg_left (hcongr ▸
          integral_exp_neg_div_le left? hab hη0 hκ₀ hκ_lb hκ_int) (mul_nonneg hCf hCg)) ?_)
        gcongr; linarith [sub_nonneg.mpr hab]
      · simp only [Function.uncurry, F, hη0, ↓reduceIte, mul_zero, zero_mul, norm_zero,
          integral_zero]
        exact mul_nonneg (mul_nonneg hCf hCg)
          (add_nonneg (inv_nonneg.mpr hκ₀.le) (sub_nonneg.mpr hab))
  have hprod : IntegrableOn F.uncurry (Set.uIoc (0 : ℝ) 1 ×ˢ Set.uIoc a b) := by
    rwa [Set.uIoc_of_le zero_le_one, Set.uIoc_of_le hab, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
  refine ⟨?_, ?_, ?_⟩
  · have hi := hprod_int.integral_prod_left; dsimp only [μ₁, μ₂] at hi
    simp_rw [← intervalIntegral.integral_of_le hab] at hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  · have hi := hprod_int.integral_prod_right; dsimp only [μ₁, μ₂] at hi
    simp_rw [← intervalIntegral.integral_of_le zero_le_one] at hi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.congr (ae_of_all _
      fun z' ↦ by dsimp [F]; rw [← intervalIntegral.integral_mul_const]))
  · rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hprod]
    exact intervalIntegral.integral_congr fun z' _ ↦ by
      dsimp [F]; rw [← intervalIntegral.integral_mul_const]

private lemma aesm_pow_mul_exp {κ : ℝ → ℝ} (k : ℕ) (c d : ℝ) :
    AEStronglyMeasurable (fun μ : ℝ ↦ μ ^ k * Real.exp (-∫ y in c..d, κ y / μ))
      (volume.restrict (Set.Ioc 0 1)) := by
  rw [show (fun μ : ℝ ↦ μ ^ k * Real.exp (-∫ y in c..d, κ y / μ)) =
      fun μ : ℝ ↦ μ ^ k * Real.exp (-(∫ y in c..d, κ y) / μ) from
    funext fun μ ↦ by rw [intervalIntegral.integral_div, neg_div] ]
  exact ContinuousOn.aestronglyMeasurable (s := Set.Ioc 0 1) (fun μ hμ ↦
    ((continuousAt_id.pow k).mul (Real.continuous_exp.continuousAt.comp
      ((continuousAt_const (x := μ)).div continuousAt_id hμ.1.ne'))).continuousWithinAt)
    measurableSet_Ioc

private lemma abs_pow_mul_exp_le_one {κ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hκ : ∀ y ∈ Set.Icc c d, 0 ≤ κ y) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) :
    |μ ^ k * Real.exp (-∫ y in c..d, κ y / μ)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hμ.1.le k), abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-∫ y in c..d, κ y / μ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg hcd fun y hy ↦ div_nonneg (hκ y hy) hμ.1.le))
  exact (mul_le_mul (pow_le_one₀ hμ.1.le hμ.2) hexp (Real.exp_pos _).le zero_le_one).trans_eq
    (one_mul 1)

private lemma swap_branch_kernel {κ η φ : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {S0 S2 : ℝ → Fin 2 → ℝ} {a b κ₀ Cφ CM CS : ℝ} (left? : Bool)
    (hab : a ≤ b) (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc a b, κ₀ ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume a b) (hη_cont : Continuous η)
    (hη_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η μ ∈ Set.Icc (0 : ℝ) 1)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 1)))
    (hφ_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |φ μ| ≤ Cφ) (hCφ : 0 ≤ Cφ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ M μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hM_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M μ i j| ≤ CM) (hCM : 0 ≤ CM)
    (hS : ∀ z' ∈ Set.Icc a b, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc a b)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc a b)))
    (hS_bdd : ∀ z' ∈ Set.Ioc a b, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) (hCS : 0 ≤ CS) :
    let K : ℝ → ℝ := fun z' ↦ if left? then ∫ y in a..z', κ y else ∫ y in z'..b, κ y
    let km : ℤ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p z' ↦ Matrix.of fun i j ↦
      ∫ μ in (0 : ℝ)..1, φ μ * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * M μ i j
    let lhs : ℝ → Fin 2 → ℝ := fun μ ↦ φ μ • (M μ *ᵥ ∫ z' in a..b,
      Real.exp (-K z' / η μ) • (if 0 < η μ then (η μ)⁻¹ • S z' (η μ) else 0))
    let rhs : ℝ → Fin 2 → ℝ := fun z' ↦ km (-1) z' *ᵥ S0 z' + km 1 z' *ᵥ S2 z'
    IntervalIntegrable lhs volume 0 1 ∧ IntervalIntegrable rhs volume a b ∧
      ∫ μ in (0 : ℝ)..1, lhs μ = ∫ z' in a..b, rhs z' := by
  intro K km lhs rhs
  have hK_cont := continuousOn_kappa_seg left? hab hκ_int
  have hK_nn : ∀ z' ∈ Set.Icc a b, 0 ≤ K z' := fun z' hz' ↦
    nonneg_kappa_seg left? (fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)) hz'
  let T (p : ℤ) (g : ℝ → ℝ) (i j : Fin 2) (μ z' : ℝ) : ℝ :=
    (φ μ * M μ i j) * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * g z'
  have hterm (i j : Fin 2) (p : ℤ) (g : ℝ → ℝ) (hp : p = -1 ∨ p = 1)
      (hm : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
      (hb : ∀ z' ∈ Set.Ioc a b, |g z'| ≤ CS) :=
    swap_exp_kernel_integral (f := fun μ ↦ φ μ * M μ i j) (Cf := Cφ * CM) (Cg := CS) p left? hab
      hκ₀ hp hκ_lb hκ_int hη_cont hη_mem
      ((hφ_meas.mul (hM_meas i j)).congr (ae_of_all _ fun _ ↦ rfl))
      (fun μ hμ ↦ (abs_mul _ _).trans_le
        (mul_le_mul (hφ_bdd μ hμ) (hM_bdd μ hμ i j) (abs_nonneg _) hCφ))
      (mul_nonneg hCφ hCM) hm hb hCS
  have ht0 (i j : Fin 2) := hterm i j (-1) (fun z' ↦ S0 z' j) (Or.inl rfl) (hS0_meas j)
    fun z' hz' ↦ (hS_bdd z' hz' j).1
  have ht1 (i j : Fin 2) := hterm i j 1 (fun z' ↦ S2 z' j) (Or.inr rfl) (hS2_meas j)
    fun z' hz' ↦ (hS_bdd z' hz' j).2
  have ha_int (μ : ℝ) (i j : Fin 2) (p : ℤ) (g : ℝ → ℝ)
      (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)))
      (hgb : ∀ z' ∈ Set.Ioc a b, |g z'| ≤ CS) :
      IntervalIntegrable (fun z' ↦ T p g i j μ z') volume a b := by
    by_cases hη0 : 0 < η μ
    · have hm : AEStronglyMeasurable (fun z' ↦ (φ μ * M μ i j) *
          (Real.exp (-K z' / η μ) * η μ ^ p) * g z') (volume.restrict (Set.Ioc a b)) :=
        (((Real.continuous_exp.comp_continuousOn (hK_cont.neg.div_const (η μ))).mono
          Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc |>.const_mul
            ((φ μ * M μ i j) * η μ ^ p)).mul hgm).congr (ae_of_all _ fun _ ↦ by
          simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply, K]; ring)
      refine (aesm_intervalIntegrable_of_bdd hab hm (C := |φ μ| * |M μ i j| * η μ ^ p * CS)
        fun z' hz' ↦ ?_).congr_uIoo fun _ _ ↦ by simp [T, hη0]
      have h1 : Real.exp (-K z' / η μ) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (hK_nn z' (Set.Ioc_subset_Icc_self hz'))) hη0.le)
      simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (zpow_nonneg hη0.le p)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
        (zpow_nonneg hη0.le p)) (by positivity)) (hgb z' hz') (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    · simp [T, hη0]
  have hs_int (μ : ℝ) : IntervalIntegrable (fun z' ↦ Real.exp (-K z' / η μ) •
      (if 0 < η μ then (η μ)⁻¹ • S z' (η μ) else 0)) volume a b := by
    simpa only [K, neg_div] using
      exp_src_intervalIntegrable left? hab hK_cont hK_nn hS hS0_meas hS2_meas hS_bdd (η := η μ)
  have hlhs_decomp (μ : ℝ) (i : Fin 2) : lhs μ i =
      ((∫ z' in a..b, T (-1) (fun z' ↦ S0 z' 0) i 0 μ z') +
       (∫ z' in a..b, T 1 (fun z' ↦ S2 z' 0) i 0 μ z')) +
      ((∫ z' in a..b, T (-1) (fun z' ↦ S0 z' 1) i 1 μ z') +
       (∫ z' in a..b, T 1 (fun z' ↦ S2 z' 1) i 1 μ z')) := by
    simp only [lhs, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_add]
    rw [eval_intervalIntegral_fin2 (hs_int μ) 0, eval_intervalIntegral_fin2 (hs_int μ) 1]
    congr 1 <;>
    · rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (ha_int μ i _ (-1) _ (hS0_meas _) fun z' hz' ↦ (hS_bdd z' hz' _).1)
        (ha_int μ i _ 1 _ (hS2_meas _) fun z' hz' ↦ (hS_bdd z' hz' _).2)]
      refine intervalIntegral.integral_congr fun z' hz' ↦ ?_; rw [Set.uIcc_of_le hab] at hz'
      by_cases hη0 : 0 < η μ
      · simp only [T, Pi.smul_apply, smul_eq_mul, hη0, ↓reduceIte, hS z' hz', Pi.add_apply,
          _root_.zpow_neg_one, zpow_one]; field_simp [hη0.ne']
      · simp [T, hη0]
  let R (p : ℤ) (g : ℝ → ℝ) (i j : Fin 2) (z' : ℝ) : ℝ := (∫ μ in (0 : ℝ)..1,
    (φ μ * M μ i j) * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0)) * g z'
  have hrhs_decomp (z' : ℝ) (i : Fin 2) : rhs z' i =
      (R (-1) (fun z' ↦ S0 z' 0) i 0 z' + R 1 (fun z' ↦ S2 z' 0) i 0 z') +
      (R (-1) (fun z' ↦ S0 z' 1) i 1 z' + R 1 (fun z' ↦ S2 z' 1) i 1 z') := by
    simp only [rhs, km, R, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply]
    have hm (j : Fin 2) (p : ℤ) : (∫ μ in (0 : ℝ)..1, φ μ *
        (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) * M μ i j) = ∫ μ in (0 : ℝ)..1,
        (φ μ * M μ i j) * (if 0 < η μ then Real.exp (-K z' / η μ) * η μ ^ p else 0) :=
      intervalIntegral.integral_congr fun μ _ ↦ by ring
    rw [hm 0 (-1), hm 1 (-1), hm 0 1, hm 1 1]; ring
  have hl_int : IntervalIntegrable lhs volume 0 1 := intervalIntegrable_fin2_iff.mpr fun i ↦
    (intervalIntegrable_congr fun μ _ ↦ hlhs_decomp μ i).mpr
      (((ht0 i 0).1.add (ht1 i 0).1).add ((ht0 i 1).1.add (ht1 i 1).1))
  have hr_int : IntervalIntegrable rhs volume a b := intervalIntegrable_fin2_iff.mpr fun i ↦
    (intervalIntegrable_congr fun z' _ ↦ hrhs_decomp z' i).mpr
      (((ht0 i 0).2.1.add (ht1 i 0).2.1).add ((ht0 i 1).2.1.add (ht1 i 1).2.1))
  refine ⟨hl_int, hr_int, ?_⟩
  ext i; rw [eval_intervalIntegral_fin2 hl_int i, eval_intervalIntegral_fin2 hr_int i]
  simp_rw [fun μ ↦ hlhs_decomp μ i, fun z' ↦ hrhs_decomp z' i]
  rw [intervalIntegral.integral_add ((ht0 i 0).1.add (ht1 i 0).1) ((ht0 i 1).1.add (ht1 i 1).1),
    intervalIntegral.integral_add (ht0 i 0).1 (ht1 i 0).1,
    intervalIntegral.integral_add (ht0 i 1).1 (ht1 i 1).1,
    intervalIntegral.integral_add ((ht0 i 0).2.1.add (ht1 i 0).2.1)
      ((ht0 i 1).2.1.add (ht1 i 1).2.1),
    intervalIntegral.integral_add (ht0 i 0).2.1 (ht1 i 0).2.1,
    intervalIntegral.integral_add (ht0 i 1).2.1 (ht1 i 1).2.1,
    (ht0 i 0).2.2, (ht1 i 0).2.2, (ht0 i 1).2.2, (ht1 i 1).2.2]

private lemma continuous_snellCos (r : ℝ) : Continuous (snellCos r) := by
  rw [show snellCos r = fun μ ↦ Real.sqrt (1 - r ^ 2 * (1 - μ ^ 2)) from
    funext (snellCos_apply r)]
  fun_prop

private lemma aesm_exp_div_fn {κ η : ℝ → ℝ} (c d : ℝ) (hη : Measurable η) :
    AEStronglyMeasurable (fun μ : ℝ ↦ Real.exp (-∫ y in c..d, κ y / η μ))
      (volume.restrict (Set.Ioc 0 1)) := by
  rw [show (fun μ : ℝ ↦ Real.exp (-∫ y in c..d, κ y / η μ)) =
      fun μ : ℝ ↦ Real.exp (-(∫ y in c..d, κ y) / η μ) from
    funext fun μ ↦ by rw [intervalIntegral.integral_div, neg_div] ]
  exact (Real.continuous_exp.measurable.comp (measurable_const.div hη)).aestronglyMeasurable

private lemma abs_exp_div_fn_le_one {κ : ℝ → ℝ} {c d η : ℝ} (hcd : c ≤ d)
    (hκ : ∀ y ∈ Set.Icc c d, 0 ≤ κ y) (hη : 0 ≤ η) :
    |Real.exp (-∫ y in c..d, κ y / η)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hcd fun y hy ↦ div_nonneg (hκ y hy) hη

private lemma integral_congr_Ioc_zero_one {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, f μ = g μ) :
    ∫ μ in (0 : ℝ)..1, f μ = ∫ μ in (0 : ℝ)..1, g μ := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc h

private lemma integral_split_symm_fin2 {f : ℝ → Fin 2 → ℝ}
    (h1 : IntervalIntegrable (fun μ ↦ f (-μ)) volume 0 1)
    (h2 : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable f volume (-1) 1 ∧
      ∫ μ in (-1 : ℝ)..1, f μ = (∫ μ in (0 : ℝ)..1, f (-μ)) + ∫ μ in (0 : ℝ)..1, f μ := by
  have hneg : IntervalIntegrable f volume (-1) 0 := (IntervalIntegrable.iff_comp_neg (f := f)).mpr
    (by simpa only [neg_neg, neg_zero] using h1.symm)
  refine ⟨hneg.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg h2]
  congr 1
  have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ)) f).symm
  simpa only [neg_zero] using hc

private lemma attenuation_pc_lt_Y {κ n : ℝ → ℝ} {nMinus nPlus Y z μ a b : ℝ}
    (hnMinus : nMinus ≠ 0) (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hz : z < Y) (hab : a ≤ b) (hbY : b ≤ Y) (hμ : 0 < μ) :
    attenuation κ n z μ a b = Real.exp (-∫ y in a..b, κ y / μ) := by
  rw [attenuation_apply]; congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun y hy ↦ ?_
  rw [charSnellCos_eq_abs_of_eq ((hn.1 y (hy.2.trans_le hbY)).trans (hn.1 z hz).symm)
    (by rw [hn.1 z hz]; exact hnMinus), abs_of_pos hμ]

private lemma attenuation_pc_gt_Y {κ n : ℝ → ℝ} {nMinus nPlus Y z μ a b : ℝ}
    (hnPlus : nPlus ≠ 0) (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hz : Y < z) (hab : a ≤ b) (hYa : Y ≤ a) (hμ : 0 < μ) :
    attenuation κ n z μ a b = Real.exp (-∫ y in a..b, κ y / μ) := by
  rw [attenuation_apply]; congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun y hy ↦ ?_
  rw [charSnellCos_eq_abs_of_eq ((hn.2 y (hYa.trans_lt hy.1)).trans (hn.2 z hz).symm)
    (by rw [hn.2 z hz]; exact hnPlus), abs_of_pos hμ]

private lemma attenuation_pc_cross_lt {κ n : ℝ → ℝ} {nMinus nPlus Y z μ a b : ℝ}
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hz : z < Y) (hab : a ≤ b) (hYa : Y ≤ a) :
    attenuation κ n z μ a b = Real.exp (-∫ y in a..b, κ y / snellCos (nMinus / nPlus) μ) := by
  rw [attenuation_apply]; congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun y hy ↦ ?_
  rw [charSnellCos_apply, hn.1 z hz, hn.2 y (hYa.trans_lt hy.1)]

private lemma attenuation_pc_cross_gt {κ n : ℝ → ℝ} {nMinus nPlus Y z μ a b : ℝ}
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hz : Y < z) (hab : a ≤ b) (hbY : b ≤ Y) :
    attenuation κ n z μ a b = Real.exp (-∫ y in a..b, κ y / snellCos (nPlus / nMinus) μ) := by
  rw [attenuation_apply]; congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun y hy ↦ ?_
  rw [charSnellCos_apply, hn.2 z hz, hn.1 y (hy.2.trans_le hbY)]

private lemma bd_term_integrable {e1 e2 η : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {v : ℝ → Fin 2 → ℝ} {CM CB : ℝ} (k : ℕ)
    (he1m : AEStronglyMeasurable e1 (volume.restrict (Set.Ioc 0 1)))
    (he2m : AEStronglyMeasurable e2 (volume.restrict (Set.Ioc 0 1)))
    (he1b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e1 μ| ≤ 1)
    (he2b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e2 μ| ≤ 1)
    (hMm : ∀ i j, AEStronglyMeasurable (fun μ ↦ M μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hMb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M μ i j| ≤ CM)
    (hηc : Continuous η) (hηr : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |v (η μ) 0| ≤ CB ∧ |v (η μ) 1| ≤ CB)
    (hvm : ∀ j, Measurable (fun x ↦ v x j)) :
    IntervalIntegrable (fun μ ↦ μ ^ k • (e1 μ • (M μ *ᵥ (e2 μ • v (η μ))))) volume 0 1 := by
  refine intervalIntegrable_fin2_of_bounded zero_le_one (C := 2 * CM * CB) (fun i ↦ ?_)
    fun μ hμ i ↦ ?_
  · have hm : AEStronglyMeasurable (fun μ ↦ M μ i 0 * (e2 μ * v (η μ) 0) +
        M μ i 1 * (e2 μ * v (η μ) 1)) (volume.restrict (Set.Ioc 0 1)) :=
      ((hMm i 0).mul (he2m.mul ((hvm 0).comp hηc.measurable).aestronglyMeasurable)).add
        ((hMm i 1).mul (he2m.mul ((hvm 1).comp hηc.measurable).aestronglyMeasurable))
    exact ((continuous_pow k).aestronglyMeasurable.mul (he1m.mul hm)).congr (ae_of_all _ fun _ ↦
      by simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hpow1 : |μ ^ k| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hμ.1.le k)]; exact pow_le_one₀ hμ.1.le hμ.2
    have h0 := hηr μ hμ; have hCM : 0 ≤ CM := (abs_nonneg _).trans (hMb μ hμ 0 0)
    have hmv : |M μ i 0 * (e2 μ * v (η μ) 0) + M μ i 1 * (e2 μ * v (η μ) 1)| ≤ 2 * CM * CB :=
      (abs_add_le _ _).trans (by
        simp only [abs_mul]
        have t0 : |M μ i 0| * (|e2 μ| * |v (η μ) 0|) ≤ CM * (1 * CB) := by
          gcongr; exacts [hMb μ hμ i 0, he2b μ hμ, h0.1]
        have t1 : |M μ i 1| * (|e2 μ| * |v (η μ) 1|) ≤ CM * (1 * CB) := by
          gcongr; exacts [hMb μ hμ i 1, he2b μ hμ, h0.2]
        linarith)
    rw [abs_mul, abs_mul]
    exact (mul_le_mul hpow1 (mul_le_mul (he1b μ hμ) hmv (abs_nonneg _) zero_le_one)
      (by positivity) zero_le_one).trans_eq (by ring)

private lemma sub_one_meas {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, AEStronglyMeasurable (fun μ ↦ M μ i j) (volume.restrict (Set.Ioc 0 1))) :
    ∀ i j, AEStronglyMeasurable (fun μ ↦ (M μ - 1) i j) (volume.restrict (Set.Ioc 0 1)) :=
  fun i j ↦ (hM i j).sub aestronglyMeasurable_const

private lemma sub_one_bdd {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {CM : ℝ}
    (hM : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M μ i j| ≤ CM) :
    ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |(M μ - 1) i j| ≤ CM + 1 := fun μ hμ i j ↦ by
  simp only [Matrix.sub_apply, Matrix.one_apply]
  exact (abs_sub (M μ i j) _).trans (add_le_add (hM μ hμ i j) (by split_ifs <;> norm_num))

private lemma integral_moment_branch_core {Y Z κ₀ CM' CB CS : ℝ} {κ e_z η1 η2 : ℝ → ℝ}
    {M1 M2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {k : ℕ} (hY : 0 < Y) (hYZ : Y < Z) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (he_meas : AEStronglyMeasurable (fun μ ↦ μ ^ k * e_z μ) (volume.restrict (Set.Ioc 0 1)))
    (he_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |μ ^ k * e_z μ| ≤ 1)
    (hez_meas : AEStronglyMeasurable e_z (volume.restrict (Set.Ioc 0 1)))
    (hez_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e_z μ| ≤ 1) (hη1_cont : Continuous η1)
    (hη2_cont : Continuous η2) (hη1_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η1 μ ∈ Set.Icc (0 : ℝ) 1)
    (hη2_mem : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η2 μ ∈ Set.Icc (0 : ℝ) 1)
    (hM1_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ M1 μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hM2_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ M2 μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hM1_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M1 μ i j| ≤ CM')
    (hM2_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M2 μ i j| ≤ CM') (hCM' : 0 ≤ CM')
    (hI0_meas : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_meas : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_bdd : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_bdd : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_bdd : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let full : ℝ → Fin 2 → ℝ := fun μ ↦ μ ^ k • (e_z μ •
      (M1 μ *ᵥ pcBranchForward κ I0 S 0 Y (η1 μ) + M2 μ *ᵥ pcBranchBackward κ IZ S Y Z (η2 μ)))
    let bd : ℝ → Fin 2 → ℝ := fun μ ↦ μ ^ k • (e_z μ •
      (M1 μ *ᵥ (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / η1 μ) • I0 (η1 μ)) +
       M2 μ *ᵥ (Real.exp (-∫ y in Y..Z, κ y / η2 μ) • IZ (-η2 μ))))
    let km1 : ℤ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p z' ↦ Matrix.of fun i j ↦
      ∫ μ in (0 : ℝ)..1, (μ ^ k * e_z μ) * (if 0 < η1 μ then
        Real.exp (-∫ y in z'..Y, κ y / η1 μ) * η1 μ ^ p else 0) * M1 μ i j
    let km2 : ℤ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p z' ↦ Matrix.of fun i j ↦
      ∫ μ in (0 : ℝ)..1, (μ ^ k * e_z μ) * (if 0 < η2 μ then
        Real.exp (-∫ y in Y..z', κ y / η2 μ) * η2 μ ^ p else 0) * M2 μ i j
    IntervalIntegrable full volume 0 1 ∧
      IntervalIntegrable (fun z' ↦ km1 (-1) z' *ᵥ S0 z' + km1 1 z' *ᵥ S2 z') volume 0 Y ∧
      IntervalIntegrable (fun z' ↦ km2 (-1) z' *ᵥ S0 z' + km2 1 z' *ᵥ S2 z') volume Y Z ∧
      ∫ μ in (0 : ℝ)..1, full μ = (∫ μ in (0 : ℝ)..1, bd μ) +
        (∫ z' in (0 : ℝ)..Y, (km1 (-1) z' *ᵥ S0 z' + km1 1 z' *ᵥ S2 z')) +
        (∫ z' in Y..Z, (km2 (-1) z' *ᵥ S0 z' + km2 1 z' *ᵥ S2 z')) := by
  intro full bd km1 km2
  have h0Z : (0 : ℝ) ≤ Z := (hY.trans hYZ).le
  have hCS : 0 ≤ CS := (abs_nonneg _).trans (hS_bdd Y ⟨hY, hYZ.le⟩ 0).1
  have hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hsw1 := swap_branch_kernel (S := S) (S0 := S0) (S2 := S2) false hY.le hκ₀
    (fun y hy ↦ hκ_lb y ⟨hy.1, hy.2.trans hYZ.le⟩)
    (mono_Icc_kappa h0Z hκ_int ⟨le_rfl, h0Z⟩ ⟨hY.le, hYZ.le⟩) hη1_cont hη1_mem he_meas he_bdd
    zero_le_one hM1_meas hM1_bdd hCM' (fun z' hz' ↦ hS z' ⟨hz'.1, hz'.2.trans hYZ.le⟩)
    (fun j ↦ (hS0_meas j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hYZ.le)
      le_rfl))
    (fun j ↦ (hS2_meas j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hYZ.le)
      le_rfl))
    (fun z' hz' ↦ hS_bdd z' ⟨hz'.1, hz'.2.trans hYZ.le⟩) hCS
  have hsw2 := swap_branch_kernel (S := S) (S0 := S0) (S2 := S2) true hYZ.le hκ₀
    (fun y hy ↦ hκ_lb y ⟨hY.le.trans hy.1, hy.2⟩)
    (mono_Icc_kappa h0Z hκ_int ⟨hY.le, hYZ.le⟩ ⟨h0Z, le_rfl⟩) hη2_cont hη2_mem he_meas he_bdd
    zero_le_one hM2_meas hM2_bdd hCM' (fun z' hz' ↦ hS z' ⟨hY.le.trans hz'.1, hz'.2⟩)
    (fun j ↦ (hS0_meas j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hY.le)
      le_rfl))
    (fun j ↦ (hS2_meas j).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hY.le)
      le_rfl))
    (fun z' hz' ↦ hS_bdd z' ⟨hY.trans hz'.1, hz'.2⟩) hCS
  have hbd1 := bd_term_integrable (v := I0) (η := η1) k hez_meas
    (aesm_exp_div_fn 0 Y hη1_cont.measurable) hez_bdd
    (fun μ hμ ↦ abs_exp_div_fn_le_one hY.le (fun y hy ↦ hκ_nn y ⟨hy.1, hy.2.trans hYZ.le⟩)
      (hη1_mem μ hμ).1) hM1_meas hM1_bdd hη1_cont
    (fun μ hμ ↦ ⟨hI0_bdd _ (hη1_mem μ hμ) 0, hI0_bdd _ (hη1_mem μ hμ) 1⟩) hI0_meas
  have hbd2 := bd_term_integrable (v := IZ) (η := fun μ ↦ -η2 μ) k hez_meas
    (aesm_exp_div_fn Y Z hη2_cont.measurable) hez_bdd
    (fun μ hμ ↦ abs_exp_div_fn_le_one hYZ.le (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2⟩)
      (hη2_mem μ hμ).1) hM2_meas hM2_bdd hη2_cont.neg (fun μ hμ ↦ let hm := hη2_mem μ hμ
      ⟨hIZ_bdd _ ⟨neg_le_neg hm.2, neg_nonpos.mpr hm.1⟩ 0,
       hIZ_bdd _ ⟨neg_le_neg hm.2, neg_nonpos.mpr hm.1⟩ 1⟩) hIZ_meas
  have hsplit (μ : ℝ) : full μ = bd μ +
      ((μ ^ k * e_z μ) • (M1 μ *ᵥ ∫ z' in (0 : ℝ)..Y, Real.exp (-∫ y in z'..Y, κ y / η1 μ) •
        (if 0 < η1 μ then (η1 μ)⁻¹ • S z' (η1 μ) else 0))) +
      ((μ ^ k * e_z μ) • (M2 μ *ᵥ ∫ z' in Y..Z, Real.exp (-∫ y in Y..z', κ y / η2 μ) •
        (if 0 < η2 μ then (η2 μ)⁻¹ • S z' (η2 μ) else 0))) := by
    simp only [full, bd, pcBranchForward_apply, pcBranchBackward_apply, Matrix.mulVec_add,
      smul_add, smul_smul]; abel
  simp only [Bool.false_eq_true, ↓reduceIte, neg_div, ← intervalIntegral.integral_div] at hsw1
  simp only [↓reduceIte, neg_div, ← intervalIntegral.integral_div] at hsw2
  have hbd_int : IntervalIntegrable bd volume 0 1 := (hbd1.add hbd2).congr_ae
    (ae_of_all _ fun μ ↦ by simp only [bd, smul_add])
  refine ⟨((hbd_int.add hsw1.1).add hsw2.1).congr_ae (ae_of_all _ fun μ ↦ (hsplit μ).symm),
    hsw1.2.1, hsw2.2.1, ?_⟩
  rw [funext hsplit, intervalIntegral.integral_add (hbd_int.add hsw1.1) hsw2.1,
    intervalIntegral.integral_add hbd_int hsw1.1, hsw1.2.2, hsw2.2.2]

private lemma moment_delta_sign_split {f g bd k1 k2 kr : ℝ → Fin 2 → ℝ} {bd_res : Fin 2 → ℝ}
    {Y Z : ℝ} (pos? : Bool) (hY : 0 ≤ Y) (hYZ : Y ≤ Z)
    (hzero : ∀ μ ∈ Set.Ioo (0 : ℝ) 1, (if pos? then f (-μ) else f μ) = 0)
    (heq : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, (if pos? then f μ else f (-μ)) = g μ)
    (hg_int : IntervalIntegrable g volume 0 1) (hk1_int : IntervalIntegrable k1 volume 0 Y)
    (hk2_int : IntervalIntegrable k2 volume Y Z)
    (hsum : ∫ μ in (0 : ℝ)..1, g μ =
      (∫ μ in (0 : ℝ)..1, bd μ) + (∫ z' in (0 : ℝ)..Y, k1 z') + (∫ z' in Y..Z, k2 z'))
    (hbd_eq : ∫ μ in (0 : ℝ)..1, bd μ = bd_res)
    (hk1_eq : ∀ z' ∈ Set.Ioo (0 : ℝ) Y, k1 z' = kr z')
    (hk2_eq : ∀ z' ∈ Set.Ioo Y Z, k2 z' = kr z') :
    IntervalIntegrable f volume (-1) 1 ∧
      ∫ μ in (-1 : ℝ)..1, f μ = bd_res + ∫ z' in (0 : ℝ)..Z, kr z' := by
  have hz_int : IntervalIntegrable (fun μ ↦ if pos? then f (-μ) else f μ) volume 0 1 :=
    (IntervalIntegrable.zero : IntervalIntegrable (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) volume 0 1)
      |>.congr_uIoo fun μ hμ ↦ by rw [Set.uIoo_of_le zero_le_one] at hμ; exact (hzero μ hμ).symm
  have hg_fint : IntervalIntegrable (fun μ ↦ if pos? then f μ else f (-μ)) volume 0 1 :=
    hg_int.congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with μ hμ
      rw [Set.uIoc_of_le zero_le_one] at hμ; exact (heq μ hμ).symm
  have hf_pair := by
    cases pos?
    · exact integral_split_symm_fin2 (by simpa using hg_fint) (by simpa using hz_int)
    · exact integral_split_symm_fin2 (by simpa using hz_int) (by simpa using hg_fint)
  have hzero_int : ∫ μ in (0 : ℝ)..1, (if pos? then f (-μ) else f μ) = 0 := by
    rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := (1 : ℝ)) (E := Fin 2 → ℝ)]
    exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one hzero
  have heq_int : ∫ μ in (0 : ℝ)..1, (if pos? then f μ else f (-μ)) = ∫ μ in (0 : ℝ)..1, g μ := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc heq
  have hZ_0Y : IntervalIntegrable kr volume 0 Y :=
    hk1_int.congr_uIoo fun z' hz' ↦ by rw [Set.uIoo_of_le hY] at hz'; exact hk1_eq z' hz'
  have hZ_YZ : IntervalIntegrable kr volume Y Z :=
    hk2_int.congr_uIoo fun z' hz' ↦ by rw [Set.uIoo_of_le hYZ] at hz'; exact hk2_eq z' hz'
  refine ⟨hf_pair.1, ?_⟩; rw [hf_pair.2]
  cases pos? <;> simp only [Bool.false_eq_true, ↓reduceIte] at hzero_int heq_int <;>
    rw [hzero_int, heq_int, hsum, hbd_eq, intervalIntegral.integral_congr_Ioo_of_le hY hk1_eq,
      intervalIntegral.integral_congr_Ioo_of_le hYZ hk2_eq] <;>
    simp only [add_zero, zero_add, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals hZ_0Y hZ_YZ]

private lemma km_eq_Zk_self {e : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {Zk : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hZ : ∀ p : ℤ, ∀ i j, Zk p i j =
      ∫ μ in (0 : ℝ)..1, μ ^ k * e μ * f μ * μ ^ p * M μ i j) :
    ∀ S0 S2 : Fin 2 → ℝ, (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1, (μ ^ k * e μ) *
      (if 0 < id μ then f μ * id μ ^ (-1 : ℤ) else 0) * M μ i j) *ᵥ S0 +
    (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1, (μ ^ k * e μ) *
      (if 0 < id μ then f μ * id μ ^ (1 : ℤ) else 0) * M μ i j) *ᵥ S2 =
      Zk (-1) *ᵥ S0 + Zk 1 *ᵥ S2 := fun S0 S2 ↦ by
  have h (p : ℤ) : (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1, (μ ^ k * e μ) *
      (if 0 < id μ then f μ * id μ ^ p else 0) * M μ i j) = Zk p := by
    ext i j; rw [Matrix.of_apply, hZ p i j]
    exact integral_congr_Ioc_zero_one fun μ hμ ↦ by simp only [id_eq, hμ.1, ↓reduceIte]; ring
  rw [h (-1), h 1]

private lemma km_eq_Zk_cross {e η : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {Zk : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hZ : ∀ p : ℤ, ∀ i j, Zk p i j = ∫ μ in (0 : ℝ)..1,
      μ ^ k * e μ * f μ * (if 0 < η μ then η μ ^ p else 0) * M μ i j) :
    ∀ S0 S2 : Fin 2 → ℝ, (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1, (μ ^ k * e μ) *
      (if 0 < η μ then f μ * η μ ^ (-1 : ℤ) else 0) * M μ i j) *ᵥ S0 +
    (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1, (μ ^ k * e μ) *
      (if 0 < η μ then f μ * η μ ^ (1 : ℤ) else 0) * M μ i j) *ᵥ S2 =
      Zk (-1) *ᵥ S0 + Zk 1 *ᵥ S2 := fun S0 S2 ↦ by
  have h (p : ℤ) : (Matrix.of fun i j ↦ ∫ μ in (0 : ℝ)..1, (μ ^ k * e μ) *
      (if 0 < η μ then f μ * η μ ^ p else 0) * M μ i j) = Zk p := by
    ext i j; rw [Matrix.of_apply, hZ p i j]
    refine intervalIntegral.integral_congr fun μ _ ↦ ?_
    by_cases hη : 0 < η μ
    · simp only [hη, ↓reduceIte]; ring
    · simp only [hη, ↓reduceIte, mul_zero, zero_mul]
  rw [h (-1), h 1]

private lemma integral_moment_delta_aux {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {nMinus nPlus Y Z κ₀ CM CB CS : ℝ} {κ n : ℝ → ℝ} {I0 IZ S0 S2 : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {k : ℕ} {z : ℝ} (hY : 0 < Y) (hYZ : Y < Z)
    (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hnMinus : 0 < nMinus) (hnPlus : 0 < nPlus)
    (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus)) (hk : Even k) (hκ₀ : 0 < κ₀)
    (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y) (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hXpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYpm_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYmp_m : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM)
    (hYpm_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ypm μ i j| ≤ CM)
    (hXmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM)
    (hYmp_b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ymp μ i j| ≤ CM)
    (hI0_m : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_m : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_b : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_b : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_m : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_b : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Δ := pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z
    let Zk := fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k
    let f : ℝ → Fin 2 → ℝ := fun μ ↦ μ ^ k • ((if Y < z ∧ 0 < μ then attenuation κ n z μ Y z
      else if z < Y ∧ μ < 0 then -attenuation κ n z μ z Y else 0) • Δ μ)
    IntervalIntegrable f volume (-1) 1 ∧ ∫ μ in (-1 : ℝ)..1, f μ =
      fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z +
        ∫ z' in (0 : ℝ)..Z, (Zk (-1) z z' *ᵥ S0 z' + Zk 1 z z' *ᵥ S2 z') := by
  intro Δ Zk f
  have hCM : 0 ≤ CM := (abs_nonneg _).trans (hXpm_b 1 ⟨zero_lt_one, le_rfl⟩ 0 0)
  have hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y := fun y hy ↦ hκ₀.le.trans (hκ_lb y hy)
  have hle1 : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM + 1 := fun μ hμ i j ↦
    (hXpm_b μ hμ i j).trans (le_add_of_nonneg_right zero_le_one)
  have hle2 : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM + 1 := fun μ hμ i j ↦
    (hXmp_b μ hμ i j).trans (le_add_of_nonneg_right zero_le_one)
  rcases hz with hzlt | hzgt
  · have hbr := integral_moment_branch_core (e_z := fun μ ↦ Real.exp (-∫ y in z..Y, κ y / μ))
      (η1 := id) (η2 := snellCos (nMinus / nPlus)) (M1 := Xmp) (M2 := fun μ ↦ Ymp μ - 1)
      (CM' := CM + 1) (I0 := I0) (IZ := IZ) (S := S) (S0 := S0) (S2 := S2) (k := k)
      hY hYZ hκ₀ hκ_lb hκ_int (aesm_pow_mul_exp k z Y)
      (fun μ hμ ↦ abs_pow_mul_exp_le_one hzlt.2.le
        (fun y hy ↦ hκ_nn y ⟨hzlt.1.le.trans hy.1, hy.2.trans hYZ.le⟩) k hμ)
      (aesm_exp_div_fn z Y measurable_id) (fun μ hμ ↦ abs_exp_div_fn_le_one hzlt.2.le
        (fun y hy ↦ hκ_nn y ⟨hzlt.1.le.trans hy.1, hy.2.trans hYZ.le⟩) hμ.1.le)
      continuous_id (continuous_snellCos (nMinus / nPlus)) (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩)
      (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩) hXmp_m
      (sub_one_meas hYmp_m) hle2 (sub_one_bdd hYmp_b) (add_nonneg hCM zero_le_one)
      hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
    refine moment_delta_sign_split false hY.le hYZ.le
      (fun μ hμ ↦ by simp [f, not_lt.mpr hzlt.2.le, not_lt.mpr hμ.1.le])
      (fun μ hμ ↦ by
        have hatt := attenuation_pc_lt_Y (κ := κ) hnMinus.ne' hn hzlt.2 hzlt.2.le le_rfl hμ.1
        simp only [Bool.false_eq_true, ↓reduceIte, f, hk.neg_pow,
          not_lt.mpr (neg_lt_zero.mpr hμ.1).le, and_false, hzlt.2, neg_lt_zero.mpr hμ.1, and_self,
          neg_smul, smul_neg, neg_neg, attenuation_neg_mu, hatt, Δ, pcJumpGeneral_apply, id_eq])
      hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2
      (by simp only [fresnelBoundaryMoment_apply, not_lt.mpr hzlt.2.le, hzlt.2, ↓reduceIte, id_eq])
      (fun z' hz' ↦ km_eq_Zk_self (Zk := fun p ↦ Zk p z z') (fun p i j ↦ by
        simp [Zk, fresnelMomentKernel_apply, not_lt.mpr hzlt.2.le, hzlt.2, hz'.2]) _ _)
      (fun z' hz' ↦ km_eq_Zk_cross (Zk := fun p ↦ Zk p z z') (fun p i j ↦ by
        simp [Zk, fresnelMomentKernel_apply, not_lt.mpr hzlt.2.le, hzlt.2,
          not_lt.mpr hz'.1.le, hz'.1]) _ _)
  · have hbr := integral_moment_branch_core (e_z := fun μ ↦ Real.exp (-∫ y in Y..z, κ y / μ))
      (η1 := snellCos (nPlus / nMinus)) (η2 := id) (M1 := fun μ ↦ Ypm μ - 1) (M2 := Xpm)
      (CM' := CM + 1) (I0 := I0) (IZ := IZ) (S := S) (S0 := S0) (S2 := S2) (k := k)
      hY hYZ hκ₀ hκ_lb hκ_int (aesm_pow_mul_exp k Y z)
      (fun μ hμ ↦ abs_pow_mul_exp_le_one hzgt.1.le
        (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2.trans hzgt.2.le⟩) k hμ)
      (aesm_exp_div_fn Y z measurable_id) (fun μ hμ ↦ abs_exp_div_fn_le_one hzgt.1.le
        (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2.trans hzgt.2.le⟩) hμ.1.le)
      (continuous_snellCos (nPlus / nMinus)) continuous_id
      (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩)
      (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩) (sub_one_meas hYpm_m) hXpm_m (sub_one_bdd hYpm_b)
      hle1 (add_nonneg hCM zero_le_one) hI0_m hIZ_m hI0_b hIZ_b hS hS0_m hS2_m hS_b
    refine moment_delta_sign_split true hY.le hYZ.le
      (fun μ hμ ↦ by simp [f, not_lt.mpr hzgt.1.le, not_lt.mpr (neg_lt_zero.mpr hμ.1).le])
      (fun μ hμ ↦ by
        have hatt := attenuation_pc_gt_Y (κ := κ) hnPlus.ne' hn hzgt.1 hzgt.1.le le_rfl hμ.1
        simp only [eq_self, ↓reduceIte, f, hzgt.1, hμ.1, and_self, hatt, Δ, pcJumpGeneral_apply,
          id_eq]; rw [add_comm (Xpm μ *ᵥ _)]) hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2
      (by simp only [fresnelBoundaryMoment_apply, hzgt.1, ↓reduceIte, id_eq]
          exact intervalIntegral.integral_congr fun μ _ ↦ by rw [add_comm])
      (fun z' hz' ↦ km_eq_Zk_cross (Zk := fun p ↦ Zk p z z') (fun p i j ↦ by
        simp [Zk, fresnelMomentKernel_apply, hzgt.1, not_lt.mpr hz'.2.le, hz'.2]) _ _)
      (fun z' hz' ↦ km_eq_Zk_self (Zk := fun p ↦ Zk p z z') (fun p i j ↦ by
        simp [Zk, fresnelMomentKernel_apply, hzgt.1, hz'.1]) _ _)

/-- Repaired Section 7.1 moment reduction `\eqref{zalpha}` (L719-L724) for even `k`, using
`snellCos` and `p = -1, 1`. -/
theorem integral_moment_delta_eq {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {nMinus nPlus Y Z κ₀ CM CB CS : ℝ} {κ : ℝ → ℝ} {I0 IZ : ℝ → Fin 2 → ℝ}
    {S : ℝ → ℝ → Fin 2 → ℝ} {S0 S2 : ℝ → Fin 2 → ℝ} {n : ℝ → ℝ} {k : ℕ} {z : ℝ}
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z) (hnMinus : 0 < nMinus)
    (hnPlus : 0 < nPlus) (hn : (∀ y, y < Y → n y = nMinus) ∧ (∀ y, Y < y → n y = nPlus))
    (hk : Even k) (hκ₀ : 0 < κ₀) (hκ_lb : ∀ y ∈ Set.Icc 0 Z, κ₀ ≤ κ y)
    (hκ_int : IntervalIntegrable κ volume 0 Z)
    (hXpm_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYpm_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXmp_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYmp_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXpm_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM)
    (hYpm_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ypm μ i j| ≤ CM)
    (hXmp_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM)
    (hYmp_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ymp μ i j| ≤ CM)
    (hI0_meas : ∀ i, Measurable (fun μ ↦ I0 μ i)) (hIZ_meas : ∀ i, Measurable (fun μ ↦ IZ μ i))
    (hI0_bdd : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i, |I0 μ i| ≤ CB)
    (hIZ_bdd : ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ i, |IZ μ i| ≤ CB)
    (hS : ∀ z' ∈ Set.Icc 0 Z, ∀ μ', S z' μ' = S0 z' + (μ' ^ 2) • S2 z')
    (hS0_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S0 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS2_meas : ∀ j, AEStronglyMeasurable (fun z' ↦ S2 z' j) (volume.restrict (Set.Ioc 0 Z)))
    (hS_bdd : ∀ z' ∈ Set.Ioc 0 Z, ∀ j, |S0 z' j| ≤ CS ∧ |S2 z' j| ≤ CS) :
    let Δ := pcJumpGeneral Xpm Ypm Xmp Ymp κ I0 IZ S nMinus nPlus Y Z
    let Zk := fresnelMomentKernel Xpm Ypm Xmp Ymp nMinus nPlus κ Y Z k
    ∫ μ in (-1 : ℝ)..1, μ ^ k • ((if Y < z ∧ 0 < μ then attenuation κ n z μ Y z
      else if z < Y ∧ μ < 0 then -attenuation κ n z μ z Y else 0) • Δ μ) =
      fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z +
        ∫ z' in (0 : ℝ)..Z, (Zk (-1) z z' *ᵥ S0 z' + Zk 1 z z' *ᵥ S2 z') :=
  (integral_moment_delta_aux hY hYZ hz hnMinus hnPlus hn hk hκ₀ hκ_lb hκ_int hXpm_meas
    hYpm_meas hXmp_meas hYmp_meas hXpm_bdd hYpm_bdd hXmp_bdd hYmp_bdd hI0_meas hIZ_meas hI0_bdd
    hIZ_bdd hS hS0_meas hS2_meas hS_bdd).2

/-! ### 3. Blackbody Boundary Specialization (L767-L808) -/

/-- Unpolarized blackbody boundary coefficient $\alpha_E^k(z)$ (repaired L783-L790). -/
def alphaEK (Ypm Xmp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ)
    (κ : ℝ → ℝ) (cE Y : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if Y < z then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
    Real.exp (-∫ y in (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) *
    snellCos (nPlus / nMinus) μ * (Ypm μ 0 0 - 1)
  else if z < Y then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) * μ * Xmp μ 0 0 else 0

/-- Definitional unfolding of `alphaEK`. -/
theorem alphaEK_def : alphaEK = fun Ypm Xmp nMinus nPlus κ cE Y k z ↦ if Y < z then
    cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in
      (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) * snellCos (nPlus / nMinus) μ * (Ypm μ 0 0 - 1)
  else if z < Y then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) * μ * Xmp μ 0 0 else 0 := (rfl)

/-- Evaluation formula for `alphaEK`. -/
@[simp, grind =] theorem alphaEK_apply (Ypm Xmp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (cE Y : ℝ) (k : ℕ) (z : ℝ) :
    alphaEK Ypm Xmp nMinus nPlus κ cE Y k z = if Y < z then
      cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in
        (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) * snellCos (nPlus / nMinus) μ *
        (Ypm μ 0 0 - 1)
    else if z < Y then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
      Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) * μ * Xmp μ 0 0 else 0 := (rfl)

/-- Unpolarized blackbody boundary coefficient $\alpha_S^k(z)$ (repaired L794-L806). -/
def alphaSK (Xpm Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ)
    (κ : ℝ → ℝ) (cS Y Z : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if Y < z then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
    Real.exp (-∫ y in Y..Z, κ y / μ) * μ * Xpm μ 0 0
  else if z < Y then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) *
    snellCos (nMinus / nPlus) μ * (Ymp μ 0 0 - 1) else 0

/-- Definitional unfolding of `alphaSK`. -/
theorem alphaSK_def : alphaSK = fun Xpm Ymp nMinus nPlus κ cS Y Z k z ↦ if Y < z then
    cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
      Real.exp (-∫ y in Y..Z, κ y / μ) * μ * Xpm μ 0 0
  else if z < Y then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) * snellCos (nMinus / nPlus) μ *
      (Ymp μ 0 0 - 1) else 0 := (rfl)

/-- Evaluation formula for `alphaSK`. -/
@[simp, grind =] theorem alphaSK_apply (Xpm Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (cS Y Z : ℝ) (k : ℕ) (z : ℝ) :
    alphaSK Xpm Ymp nMinus nPlus κ cS Y Z k z = if Y < z then
      cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
        Real.exp (-∫ y in Y..Z, κ y / μ) * μ * Xpm μ 0 0
    else if z < Y then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
      Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) * snellCos (nMinus / nPlus) μ *
        (Ymp μ 0 0 - 1) else 0 := (rfl)

/-- Polarization component of $\alpha_E^k(z)$ generated by an unpolarized boundary source at
$z = 0$ (repairing L778). -/
def alphaPolEK (Ypm Xmp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ)
    (κ : ℝ → ℝ) (cE Y : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if Y < z then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
    Real.exp (-∫ y in (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) *
    snellCos (nPlus / nMinus) μ * Ypm μ 1 0
  else if z < Y then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) * μ * Xmp μ 1 0 else 0

/-- Definitional unfolding of `alphaPolEK`. -/
theorem alphaPolEK_def : alphaPolEK = fun Ypm Xmp nMinus nPlus κ cE Y k z ↦ if Y < z then
    cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in
      (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) * snellCos (nPlus / nMinus) μ * Ypm μ 1 0
  else if z < Y then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) * μ * Xmp μ 1 0 else 0 := (rfl)

/-- Evaluation formula for `alphaPolEK`. -/
@[simp, grind =] theorem alphaPolEK_apply (Ypm Xmp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (cE Y : ℝ) (k : ℕ) (z : ℝ) :
    alphaPolEK Ypm Xmp nMinus nPlus κ cE Y k z = if Y < z then
      cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) * Real.exp (-∫ y in
        (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) * snellCos (nPlus / nMinus) μ * Ypm μ 1 0
    else if z < Y then cE * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
      Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ) * μ * Xmp μ 1 0 else 0 := (rfl)

/-- Polarization component of $\alpha_S^k(z)$ generated by an unpolarized boundary source at
$z = Z$ (repairing L778). -/
def alphaPolSK (Xpm Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (nMinus nPlus : ℝ)
    (κ : ℝ → ℝ) (cS Y Z : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if Y < z then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
    Real.exp (-∫ y in Y..Z, κ y / μ) * μ * Xpm μ 1 0
  else if z < Y then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) *
    snellCos (nMinus / nPlus) μ * Ymp μ 1 0 else 0

/-- Definitional unfolding of `alphaPolSK`. -/
theorem alphaPolSK_def : alphaPolSK = fun Xpm Ymp nMinus nPlus κ cS Y Z k z ↦ if Y < z then
    cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
      Real.exp (-∫ y in Y..Z, κ y / μ) * μ * Xpm μ 1 0
  else if z < Y then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
    Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) * snellCos (nMinus / nPlus) μ *
      Ymp μ 1 0 else 0 := (rfl)

/-- Evaluation formula for `alphaPolSK`. -/
@[simp, grind =] theorem alphaPolSK_apply (Xpm Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (cS Y Z : ℝ) (k : ℕ) (z : ℝ) :
    alphaPolSK Xpm Ymp nMinus nPlus κ cS Y Z k z = if Y < z then
      cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in Y..z, κ y / μ) *
        Real.exp (-∫ y in Y..Z, κ y / μ) * μ * Xpm μ 1 0
    else if z < Y then cS * ∫ μ in (0 : ℝ)..1, μ ^ k * Real.exp (-∫ y in z..Y, κ y / μ) *
      Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ) * snellCos (nMinus / nPlus) μ *
        Ymp μ 1 0 else 0 := (rfl)

private lemma scalar_unpol_int {e_z e1 η m : ℝ → ℝ} {C : ℝ} (k : ℕ)
    (hezm : AEStronglyMeasurable e_z (volume.restrict (Set.Ioc 0 1)))
    (he1m : AEStronglyMeasurable e1 (volume.restrict (Set.Ioc 0 1)))
    (hezb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e_z μ| ≤ 1)
    (he1b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e1 μ| ≤ 1) (hηc : Continuous η)
    (hηb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |η μ| ≤ 1)
    (hmm : AEStronglyMeasurable m (volume.restrict (Set.Ioc 0 1)))
    (hmb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |m μ| ≤ C) :
    IntervalIntegrable (fun μ ↦ μ ^ k * e_z μ * e1 μ * η μ * m μ) volume 0 1 := by
  refine aesm_intervalIntegrable_of_bdd (C := C) zero_le_one
    (((((continuous_pow k).aestronglyMeasurable.mul hezm).mul he1m).mul
      hηc.aestronglyMeasurable).mul hmm) fun μ hμ ↦ ?_
  have hp : |μ ^ k| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hμ.1.le k)]; exact pow_le_one₀ hμ.1.le hμ.2
  simp only [abs_mul]
  have h4 : |μ ^ k| * |e_z μ| * |e1 μ| * |η μ| ≤ 1 := by
    have := (mul_le_mul hp (hezb μ hμ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have := (mul_le_mul this (he1b μ hμ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul this (hηb μ hμ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h4 (hmb μ hμ) (abs_nonneg _) zero_le_one).trans_eq (one_mul C)

private lemma unpol_branch_core {e_z e1 e2 η1 η2 : ℝ → ℝ}
    {M1 M2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {I0 IZ : ℝ → Fin 2 → ℝ} {cE cS BE BS CM' : ℝ}
    (k : ℕ) (hezm : AEStronglyMeasurable e_z (volume.restrict (Set.Ioc 0 1)))
    (he1m : AEStronglyMeasurable e1 (volume.restrict (Set.Ioc 0 1)))
    (he2m : AEStronglyMeasurable e2 (volume.restrict (Set.Ioc 0 1)))
    (hezb : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e_z μ| ≤ 1)
    (he1b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e1 μ| ≤ 1) (he2b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, |e2 μ| ≤ 1)
    (hη1c : Continuous η1) (hη2c : Continuous η2)
    (hη1m : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η1 μ ∈ Set.Icc (0 : ℝ) 1)
    (hη2m : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, η2 μ ∈ Set.Icc (0 : ℝ) 1)
    (hM1m : ∀ i j, AEStronglyMeasurable (fun μ ↦ M1 μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hM2m : ∀ i j, AEStronglyMeasurable (fun μ ↦ M2 μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hM1b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M1 μ i j| ≤ CM')
    (hM2b : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |M2 μ i j| ≤ CM')
    (hI0 : ∀ μ ∈ Set.Icc (0 : ℝ) 1, I0 μ = ![μ * cE * BE, 0])
    (hIZ : ∀ μ ∈ Set.Icc (0 : ℝ) 1, IZ (-μ) = ![μ * cS * BS, 0]) :
    ∫ μ in (0 : ℝ)..1, μ ^ k • (e_z μ •
        (M1 μ *ᵥ (e1 μ • I0 (η1 μ)) + M2 μ *ᵥ (e2 μ • IZ (-η2 μ)))) =
      ![(cE * ∫ μ in (0 : ℝ)..1, μ ^ k * e_z μ * e1 μ * η1 μ * M1 μ 0 0) * BE +
          (cS * ∫ μ in (0 : ℝ)..1, μ ^ k * e_z μ * e2 μ * η2 μ * M2 μ 0 0) * BS,
        (cE * ∫ μ in (0 : ℝ)..1, μ ^ k * e_z μ * e1 μ * η1 μ * M1 μ 1 0) * BE +
          (cS * ∫ μ in (0 : ℝ)..1, μ ^ k * e_z μ * e2 μ * η2 μ * M2 μ 1 0) * BS] := by
  have hi1 (i : Fin 2) := scalar_unpol_int k hezm he1m hezb he1b hη1c
    (fun μ hμ ↦ by rw [abs_of_nonneg (hη1m μ hμ).1]; exact (hη1m μ hμ).2) (hM1m i 0)
    fun μ hμ ↦ hM1b μ hμ i 0
  have hi2 (i : Fin 2) := scalar_unpol_int k hezm he2m hezb he2b hη2c
    (fun μ hμ ↦ by rw [abs_of_nonneg (hη2m μ hμ).1]; exact (hη2m μ hμ).2) (hM2m i 0)
    fun μ hμ ↦ hM2b μ hμ i 0
  have hpt (μ : ℝ) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) (i : Fin 2) : (μ ^ k • (e_z μ •
      (M1 μ *ᵥ (e1 μ • I0 (η1 μ)) + M2 μ *ᵥ (e2 μ • IZ (-η2 μ))))) i =
      (cE * BE) * (μ ^ k * e_z μ * e1 μ * η1 μ * M1 μ i 0) +
      (cS * BS) * (μ ^ k * e_z μ * e2 μ * η2 μ * M2 μ i 0) := by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hI0 _ (hη1m μ hμ), hIZ _ (hη2m μ hμ), Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]; ring
  have hint : IntervalIntegrable (fun μ ↦ μ ^ k • (e_z μ •
      (M1 μ *ᵥ (e1 μ • I0 (η1 μ)) + M2 μ *ᵥ (e2 μ • IZ (-η2 μ))))) volume 0 1 :=
    intervalIntegrable_fin2_iff.mpr fun i ↦
      (((hi1 i).const_mul (cE * BE)).add ((hi2 i).const_mul (cS * BS))).congr_ae <| by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with μ hμ
        rw [Set.uIoc_of_le zero_le_one] at hμ; exact (hpt μ hμ i).symm
  ext i; rw [eval_intervalIntegral_fin2 hint i]
  have heq : ∫ μ in (0 : ℝ)..1, (μ ^ k • (e_z μ •
      (M1 μ *ᵥ (e1 μ • I0 (η1 μ)) + M2 μ *ᵥ (e2 μ • IZ (-η2 μ))))) i =
      (cE * BE) * (∫ μ in (0 : ℝ)..1, μ ^ k * e_z μ * e1 μ * η1 μ * M1 μ i 0) +
      (cS * BS) * (∫ μ in (0 : ℝ)..1, μ ^ k * e_z μ * e2 μ * η2 μ * M2 μ i 0) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi1 i).const_mul (cE * BE)) ((hi2 i).const_mul (cS * BS)),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ hpt μ hμ i
  rw [heq]; fin_cases i <;> simp <;> ring

/-- Exact decomposition of `fresnelBoundaryMoment` for unpolarized blackbody boundaries
`I0 μ = ![μ * cE * BE, 0]` and `IZ (-μ) = ![μ * cS * BS, 0]`, matching `alphaEK * BE +
alphaSK * BS` in component `0` and giving the true polarization component `alphaPolEK * BE +
alphaPolSK * BS` in component `1` (repairing L778's erroneous `0`). -/
theorem fresnelBoundaryMoment_unpolarized_eq
    {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {nMinus nPlus cE cS BE BS Y Z CM : ℝ}
    {κ : ℝ → ℝ} {I0 IZ : ℝ → Fin 2 → ℝ} (k : ℕ) (z : ℝ)
    (hY : 0 < Y) (hYZ : Y < Z) (hz : z ∈ Set.Ioo 0 Y ∪ Set.Ioo Y Z)
    (hκ_nn : ∀ y ∈ Set.Icc 0 Z, 0 ≤ κ y)
    (hXpm_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xpm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYpm_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ypm μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXmp_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Xmp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hYmp_meas : ∀ i j, AEStronglyMeasurable (fun μ ↦ Ymp μ i j) (volume.restrict (Set.Ioc 0 1)))
    (hXpm_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM)
    (hYpm_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ypm μ i j| ≤ CM)
    (hXmp_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM)
    (hYmp_bdd : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Ymp μ i j| ≤ CM)
    (hI0 : ∀ μ ∈ Set.Icc (0 : ℝ) 1, I0 μ = ![μ * cE * BE, 0])
    (hIZ : ∀ μ ∈ Set.Icc (0 : ℝ) 1, IZ (-μ) = ![μ * cS * BS, 0]) :
    fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z =
      ![alphaEK Ypm Xmp nMinus nPlus κ cE Y k z * BE +
          alphaSK Xpm Ymp nMinus nPlus κ cS Y Z k z * BS,
        alphaPolEK Ypm Xmp nMinus nPlus κ cE Y k z * BE +
          alphaPolSK Xpm Ymp nMinus nPlus κ cS Y Z k z * BS] := by
  have hle1 : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xpm μ i j| ≤ CM + 1 := fun μ hμ i j ↦
    (hXpm_bdd μ hμ i j).trans (le_add_of_nonneg_right zero_le_one)
  have hle2 : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ i j, |Xmp μ i j| ≤ CM + 1 := fun μ hμ i j ↦
    (hXmp_bdd μ hμ i j).trans (le_add_of_nonneg_right zero_le_one)
  rcases hz with hzlt | hzgt
  · have hbr := unpol_branch_core (e_z := fun μ ↦ Real.exp (-∫ y in z..Y, κ y / μ))
      (e1 := fun μ ↦ Real.exp (-∫ y in (0 : ℝ)..Y, κ y / μ))
      (e2 := fun μ ↦ Real.exp (-∫ y in Y..Z, κ y / snellCos (nMinus / nPlus) μ))
      (η1 := id) (η2 := snellCos (nMinus / nPlus)) (M1 := Xmp) (M2 := fun μ ↦ Ymp μ - 1)
      (CM' := CM + 1) k (aesm_exp_div_fn z Y measurable_id) (aesm_exp_div_fn 0 Y measurable_id)
      (aesm_exp_div_fn Y Z (continuous_snellCos (nMinus / nPlus)).measurable)
      (fun μ hμ ↦ abs_exp_div_fn_le_one hzlt.2.le
        (fun y hy ↦ hκ_nn y ⟨hzlt.1.le.trans hy.1, hy.2.trans hYZ.le⟩) hμ.1.le)
      (fun μ hμ ↦ abs_exp_div_fn_le_one hY.le
        (fun y hy ↦ hκ_nn y ⟨hy.1, hy.2.trans hYZ.le⟩) hμ.1.le)
      (fun μ _ ↦ abs_exp_div_fn_le_one hYZ.le
        (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2⟩) (snellCos_nonneg _ _))
      continuous_id (continuous_snellCos (nMinus / nPlus)) (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩)
      (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩)
      hXmp_meas (sub_one_meas hYmp_meas) hle2 (sub_one_bdd hYmp_bdd) hI0 hIZ
    simpa only [fresnelBoundaryMoment_apply, alphaEK_apply, alphaSK_apply, alphaPolEK_apply,
      alphaPolSK_apply, not_lt.mpr hzlt.2.le, hzlt.2, ↓reduceIte, id_eq, Matrix.sub_apply,
      Matrix.one_apply, one_ne_zero, sub_zero] using hbr
  · have hbr := unpol_branch_core (e_z := fun μ ↦ Real.exp (-∫ y in Y..z, κ y / μ))
      (e1 := fun μ ↦ Real.exp (-∫ y in (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ))
      (e2 := fun μ ↦ Real.exp (-∫ y in Y..Z, κ y / μ))
      (η1 := snellCos (nPlus / nMinus)) (η2 := id) (M1 := fun μ ↦ Ypm μ - 1) (M2 := Xpm)
      (CM' := CM + 1) k (aesm_exp_div_fn Y z measurable_id)
      (aesm_exp_div_fn 0 Y (continuous_snellCos (nPlus / nMinus)).measurable)
      (aesm_exp_div_fn Y Z measurable_id) (fun μ hμ ↦ abs_exp_div_fn_le_one hzgt.1.le
        (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2.trans hzgt.2.le⟩) hμ.1.le)
      (fun μ _ ↦ abs_exp_div_fn_le_one hY.le
        (fun y hy ↦ hκ_nn y ⟨hy.1, hy.2.trans hYZ.le⟩) (snellCos_nonneg _ _))
      (fun μ hμ ↦ abs_exp_div_fn_le_one hYZ.le
        (fun y hy ↦ hκ_nn y ⟨hY.le.trans hy.1, hy.2⟩) hμ.1.le)
      (continuous_snellCos (nPlus / nMinus)) continuous_id
      (fun _ hμ ↦ snellCos_mem_Icc_zero_one ⟨by linarith [hμ.1], hμ.2⟩)
      (fun _ hμ ↦ ⟨hμ.1.le, hμ.2⟩) (sub_one_meas hYpm_meas) hXpm_meas (sub_one_bdd hYpm_bdd)
      hle1 hI0 hIZ
    simp only [id_eq] at hbr
    have hsw : fresnelBoundaryMoment Xpm Ypm Xmp Ymp nMinus nPlus κ I0 IZ Y Z k z =
        ∫ μ in (0 : ℝ)..1, μ ^ k • (Real.exp (-∫ y in Y..z, κ y / μ) •
          ((Ypm μ - 1) *ᵥ (Real.exp (-∫ y in (0 : ℝ)..Y, κ y / snellCos (nPlus / nMinus) μ) •
            I0 (snellCos (nPlus / nMinus) μ)) +
           Xpm μ *ᵥ (Real.exp (-∫ y in Y..Z, κ y / μ) • IZ (-μ)))) := by
      simp only [fresnelBoundaryMoment_apply, hzgt.1, ↓reduceIte]
      exact intervalIntegral.integral_congr fun μ _ ↦ by rw [add_comm]
    rw [hsw, hbr]; simp only [alphaEK_apply, alphaSK_apply, alphaPolEK_apply, alphaPolSK_apply,
      hzgt.1, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply, one_ne_zero, sub_zero]

/-- When the Fresnel matrices are diagonal (such as `fresnelXDiag` and `fresnelYDiag`),
`alphaPolEK` and `alphaPolSK` vanish identically. -/
theorem alphaPol_eq_zero_of_diag {Xpm Ypm Xmp Ymp : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hXpm : ∀ μ, Xpm μ 1 0 = 0) (hYpm : ∀ μ, Ypm μ 1 0 = 0)
    (hXmp : ∀ μ, Xmp μ 1 0 = 0) (hYmp : ∀ μ, Ymp μ 1 0 = 0)
    (nMinus nPlus : ℝ) (κ : ℝ → ℝ) (cE cS Y Z : ℝ) (k : ℕ) (z : ℝ) :
    alphaPolEK Ypm Xmp nMinus nPlus κ cE Y k z = 0 ∧
      alphaPolSK Xpm Ymp nMinus nPlus κ cS Y Z k z = 0 := by
  simp [hXpm, hYpm, hXmp, hYmp]

end
end Papers.arxiv_2407_02108

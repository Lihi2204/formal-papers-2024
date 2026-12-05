module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2412_20650.ProcessSpaces
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import PaperLib.Probability.BrownianMotion.ReflectionHitting.Blumenthal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Problem Formulation, Coefficients, Wiener Filtration, and Riccati Predicates

This module formalizes Section 2 (`lines 205–260`), the simplified-coefficient condition
(`\label{eq: simcoeff}`, `line 776`), and the standing Lyapunov and Riccati ODE predicates
(`lines 512–532, 609–621, 891–912`) of Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`).

## Main declarations

- **Coefficients, weights, Assumptions `A1`–`A2` (`lines 222–260`, `776`)**:
  `Papers.arxiv_2412_20650.MeanFieldCoeffs` (`ATilde`, `BTilde`, `CTilde`, `singlePop`),
  `Papers.arxiv_2412_20650.IsBoundedCoeffs`, `Papers.arxiv_2412_20650.IsAssumptionA1`,
  `Papers.arxiv_2412_20650.MeanFieldWeights` (`GTilde`, `QTilde`, `S1Tilde`, `S2Tilde`,
  `R11Tilde`, `R12Tilde`, `R22Tilde`, `singlePop`),
  `Papers.arxiv_2412_20650.NonhomogTerms`, `Papers.arxiv_2412_20650.IsBoundedSymmWeights`,
  `Papers.arxiv_2412_20650.IsAssumptionA2`, `Papers.arxiv_2412_20650.IsSimplifiedWeights`.
- **Standing Wiener filtration (`line 205`)**:
  `Papers.arxiv_2412_20650.IsStandardWienerFiltration`,
  `Papers.arxiv_2412_20650.IsStandardWienerFiltration.ae_eq_integral_of_memAtTimeL2_zero`,
  `Papers.arxiv_2412_20650.isStandardWienerFiltration_gluedWiener_natural`,
  `Papers.arxiv_2412_20650.isStandardWienerFiltration_gluedWiener_ambientNullAugmentation`.
- **Lyapunov & Riccati ODE predicates (`lines 512–532, 609–621, 891–912`)**:
  `Papers.arxiv_2412_20650.IsLyapunovSol`,
  `Papers.arxiv_2412_20650.forwardRiccatiBlockR1`,
  `Papers.arxiv_2412_20650.forwardRiccatiBlockR2`,
  `Papers.arxiv_2412_20650.forwardRiccati1RHS`,
  `Papers.arxiv_2412_20650.forwardRiccati2RHS`,
  `Papers.arxiv_2412_20650.IsForwardRiccati1Sol`,
  `Papers.arxiv_2412_20650.IsForwardRiccati2Sol`,
  `Papers.arxiv_2412_20650.backwardRiccati1RHS`,
  `Papers.arxiv_2412_20650.backwardRiccati2RHS`,
  `Papers.arxiv_2412_20650.IsBackwardRiccati1Sol`,
  `Papers.arxiv_2412_20650.IsBackwardRiccati2Sol`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 2 (`lines 205, 222–260`): standard Wiener filtration, `MeanFieldCoeffs`,
    `IsAssumptionA1`, `MeanFieldWeights`, `NonhomogTerms`, `IsAssumptionA2`, and `\widetilde{P}`
    notation (`line 250`).
  - Section 3 (`\label{eq: Pi riccati1}`, `lines 512–532, 609–621, 776,
    891–912`): Lyapunov and forward/backward Riccati equations.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Standing Coefficient & Weight Structures and Assumptions A1 & A2 -/

section CoeffsAndWeights

/-- Coefficients `(A, \widehat{A}, B, \widehat{B}, C, \widehat{C})` of the controlled mean-field
linear BSDE (`\label{station 1}`, `lines 213–226` of `main.tex`). -/
@[ext]
structure MeanFieldCoeffs (n m : ℕ) where
  /-- State drift matrix $A(t)$. -/ A : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Mean-field state drift matrix $\widehat{A}(t)$. -/ AHat : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Control drift matrix $B(t)$. -/ B : ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Mean-field control drift matrix $\widehat{B}(t)$. -/ BHat : ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Diffusion drift matrix $C(t)$. -/ C : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Mean-field diffusion drift matrix $\widehat{C}(t)$. -/ CHat : ℝ → Matrix (Fin n) (Fin n) ℝ

/-- Zero `MeanFieldCoeffs` instance. -/
instance {n m : ℕ} : Zero (MeanFieldCoeffs n m) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

namespace MeanFieldCoeffs

/-- Zero `A`. -/ @[simp] theorem zero_A {n m : ℕ} : (0 : MeanFieldCoeffs n m).A = 0 := by rfl
/-- Zero `AHat`. -/ @[simp] theorem zero_AHat {n m : ℕ} : (0 : MeanFieldCoeffs n m).AHat = 0 := by
  rfl
/-- Zero `B`. -/ @[simp] theorem zero_B {n m : ℕ} : (0 : MeanFieldCoeffs n m).B = 0 := by rfl
/-- Zero `BHat`. -/ @[simp] theorem zero_BHat {n m : ℕ} : (0 : MeanFieldCoeffs n m).BHat = 0 := by
  rfl
/-- Zero `C`. -/ @[simp] theorem zero_C {n m : ℕ} : (0 : MeanFieldCoeffs n m).C = 0 := by rfl
/-- Zero `CHat`. -/ @[simp] theorem zero_CHat {n m : ℕ} : (0 : MeanFieldCoeffs n m).CHat = 0 := by
  rfl

/-- Aggregate state coefficient $\widetilde{A} = A + \widehat{A}$ (`line 250`). -/
def ATilde {n m : ℕ} (c : MeanFieldCoeffs n m) : ℝ → Matrix (Fin n) (Fin n) ℝ := c.A + c.AHat

/-- Definitional expansion of `ATilde`. -/
theorem ATilde_def {n m : ℕ} (c : MeanFieldCoeffs n m) : c.ATilde = c.A + c.AHat := by rfl

/-- Pointwise evaluation of `ATilde`. -/
@[simp, grind =] theorem ATilde_apply {n m : ℕ} (c : MeanFieldCoeffs n m) (t : ℝ) :
    c.ATilde t = c.A t + c.AHat t := by rfl

/-- Aggregate control coefficient $\widetilde{B} = B + \widehat{B}$ (`line 250` of `main.tex`). -/
def BTilde {n m : ℕ} (c : MeanFieldCoeffs n m) : ℝ → Matrix (Fin n) (Fin m) ℝ := c.B + c.BHat

/-- Definitional expansion of `BTilde`. -/
theorem BTilde_def {n m : ℕ} (c : MeanFieldCoeffs n m) : c.BTilde = c.B + c.BHat := by rfl

/-- Pointwise evaluation of `BTilde`. -/
@[simp, grind =] theorem BTilde_apply {n m : ℕ} (c : MeanFieldCoeffs n m) (t : ℝ) :
    c.BTilde t = c.B t + c.BHat t := by rfl

/-- Aggregate martingale coefficient $\widetilde{C} = C + \widehat{C}$ (`line 250`). -/
def CTilde {n m : ℕ} (c : MeanFieldCoeffs n m) : ℝ → Matrix (Fin n) (Fin n) ℝ := c.C + c.CHat

/-- Definitional expansion of `CTilde`. -/
theorem CTilde_def {n m : ℕ} (c : MeanFieldCoeffs n m) : c.CTilde = c.C + c.CHat := by rfl

/-- Pointwise evaluation of `CTilde`. -/
@[simp, grind =] theorem CTilde_apply {n m : ℕ} (c : MeanFieldCoeffs n m) (t : ℝ) :
    c.CTilde t = c.C t + c.CHat t := by rfl

/-- Single-population (fluctuation) subsystem `(A, 0, B, 0, C, 0)` obtained by zeroing out the
mean-field interaction coefficients. -/
def singlePop {n m : ℕ} (c : MeanFieldCoeffs n m) : MeanFieldCoeffs n m where
  A := c.A
  AHat := 0
  B := c.B
  BHat := 0
  C := c.C
  CHat := 0

/-- Definitional expansion of `singlePop`. -/
theorem singlePop_def {n m : ℕ} (c : MeanFieldCoeffs n m) :
    c.singlePop = ⟨c.A, 0, c.B, 0, c.C, 0⟩ := by rfl

@[simp] theorem singlePop_A {n m : ℕ} (c : MeanFieldCoeffs n m) : c.singlePop.A = c.A := by rfl
@[simp] theorem singlePop_AHat {n m : ℕ} (c : MeanFieldCoeffs n m) : c.singlePop.AHat = 0 := by rfl
@[simp] theorem singlePop_B {n m : ℕ} (c : MeanFieldCoeffs n m) : c.singlePop.B = c.B := by rfl
@[simp] theorem singlePop_BHat {n m : ℕ} (c : MeanFieldCoeffs n m) : c.singlePop.BHat = 0 := by rfl
@[simp] theorem singlePop_C {n m : ℕ} (c : MeanFieldCoeffs n m) : c.singlePop.C = c.C := by rfl
@[simp] theorem singlePop_CHat {n m : ℕ} (c : MeanFieldCoeffs n m) : c.singlePop.CHat = 0 := by rfl

@[simp] theorem singlePop_ATilde {n m : ℕ} (c : MeanFieldCoeffs n m) :
    c.singlePop.ATilde = c.A := by ext t i j; simp

@[simp] theorem singlePop_BTilde {n m : ℕ} (c : MeanFieldCoeffs n m) :
    c.singlePop.BTilde = c.B := by ext t i j; simp

@[simp] theorem singlePop_CTilde {n m : ℕ} (c : MeanFieldCoeffs n m) :
    c.singlePop.CTilde = c.C := by ext t i j; simp

end MeanFieldCoeffs

/-- Deterministic boundedness of the matrix coefficients in `MeanFieldCoeffs` on `[0, T]`
(`lines 222–225` of `main.tex`). -/
@[expose] def IsBoundedCoeffs {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m) : Prop :=
  MemDetLinfty T c.A ∧ MemDetLinfty T c.AHat ∧ MemDetLinfty T c.B ∧
    MemDetLinfty T c.BHat ∧ MemDetLinfty T c.C ∧ MemDetLinfty T c.CHat

/-- Definitional expansion of `IsBoundedCoeffs`. -/
theorem isBoundedCoeffs_def {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m) : IsBoundedCoeffs T c =
      (MemDetLinfty T c.A ∧ MemDetLinfty T c.AHat ∧ MemDetLinfty T c.B ∧
        MemDetLinfty T c.BHat ∧ MemDetLinfty T c.C ∧ MemDetLinfty T c.CHat) := by rfl

/-- Characterization of `IsBoundedCoeffs`. -/
@[simp, grind =] theorem isBoundedCoeffs_iff {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m) :
    IsBoundedCoeffs T c ↔
      MemDetLinfty T c.A ∧ MemDetLinfty T c.AHat ∧ MemDetLinfty T c.B ∧
        MemDetLinfty T c.BHat ∧ MemDetLinfty T c.C ∧ MemDetLinfty T c.CHat := by rfl

/-- Zero coefficients satisfy `IsBoundedCoeffs`. -/
theorem isBoundedCoeffs_zero {n m : ℕ} (T : ℝ≥0) : IsBoundedCoeffs T (0 : MeanFieldCoeffs n m) :=
  ⟨memDetLinfty_zero T, memDetLinfty_zero T, memDetLinfty_zero T,
    memDetLinfty_zero T, memDetLinfty_zero T, memDetLinfty_zero T⟩

/-- `ATilde` belongs to `MemDetLinfty` under `IsBoundedCoeffs`. -/
theorem IsBoundedCoeffs.memDetLinfty_ATilde {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) : MemDetLinfty T c.ATilde := hc.1.add hc.2.1

/-- `BTilde` belongs to `MemDetLinfty` under `IsBoundedCoeffs`. -/
theorem IsBoundedCoeffs.memDetLinfty_BTilde {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) : MemDetLinfty T c.BTilde := hc.2.2.1.add hc.2.2.2.1

/-- `CTilde` belongs to `MemDetLinfty` under `IsBoundedCoeffs`. -/
theorem IsBoundedCoeffs.memDetLinfty_CTilde {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) : MemDetLinfty T c.CTilde := hc.2.2.2.2.1.add hc.2.2.2.2.2

/-- `singlePop` preserves `IsBoundedCoeffs`. -/
theorem IsBoundedCoeffs.singlePop {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    (hc : IsBoundedCoeffs T c) : IsBoundedCoeffs T c.singlePop :=
  ⟨hc.1, memDetLinfty_zero T, hc.2.2.1, memDetLinfty_zero T, hc.2.2.2.2.1, memDetLinfty_zero T⟩

/-- **Assumption A1** (`lines 222–226` of `main.tex`): bounded deterministic coefficients
`c : MeanFieldCoeffs n m` and square-integrable progressively measurable drift `f`. -/
@[expose] def IsAssumptionA1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsBoundedCoeffs T c ∧ MemProgressiveL2 ℱ P T f

/-- Definitional expansion of `IsAssumptionA1`. -/
theorem isAssumptionA1_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsAssumptionA1 ℱ P T c f = (IsBoundedCoeffs T c ∧ MemProgressiveL2 ℱ P T f) := by rfl

/-- Characterization of `IsAssumptionA1`. -/
@[simp, grind =] theorem isAssumptionA1_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) :
    IsAssumptionA1 ℱ P T c f ↔ IsBoundedCoeffs T c ∧ MemProgressiveL2 ℱ P T f := by rfl

/-- Weighting matrices in the quadratic cost functional (`\label{cost functional}`,
`lines 229–258` of `main.tex`). -/
@[ext]
structure MeanFieldWeights (n m : ℕ) where
  /-- Initial state quadratic weight $G$. -/ G : Matrix (Fin n) (Fin n) ℝ
  /-- Mean-field initial state quadratic weight $\widehat{G}$. -/ GHat : Matrix (Fin n) (Fin n) ℝ
  /-- Running state quadratic weight $Q(t)$. -/ Q : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Mean-field running state weight $\widehat{Q}(t)$. -/ QHat : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- State-diffusion cross weight $S_1(t)$. -/ S1 : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Mean-field state-diffusion weight $\widehat{S}_1(t)$. -/ S1Hat : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- State-control cross weight $S_2(t)$. -/ S2 : ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Mean-field state-control weight $\widehat{S}_2(t)$. -/ S2Hat : ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Diffusion quadratic weight $R_{11}(t)$. -/ R11 : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Mean-field diffusion weight $\widehat{R}_{11}(t)$. -/ R11Hat : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Diffusion-control cross weight $R_{12}(t)$. -/ R12 : ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Mean-field diffusion-control weight $\widehat{R}_{12}(t)$. -/
  R12Hat : ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Control quadratic weight $R_{22}(t)$. -/ R22 : ℝ → Matrix (Fin m) (Fin m) ℝ
  /-- Mean-field control quadratic weight $\widehat{R}_{22}(t)$. -/
  R22Hat : ℝ → Matrix (Fin m) (Fin m) ℝ

/-- Zero `MeanFieldWeights` instance. -/
instance {n m : ℕ} : Zero (MeanFieldWeights n m) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

namespace MeanFieldWeights

/-- Zero `G`. -/ @[simp] theorem zero_G {n m : ℕ} : (0 : MeanFieldWeights n m).G = 0 := by rfl
/-- Zero `GHat`. -/ @[simp] theorem zero_GHat {n m : ℕ} : (0 : MeanFieldWeights n m).GHat = 0 := by
  rfl
/-- Zero `Q`. -/ @[simp] theorem zero_Q {n m : ℕ} : (0 : MeanFieldWeights n m).Q = 0 := by rfl
/-- Zero `QHat`. -/ @[simp] theorem zero_QHat {n m : ℕ} : (0 : MeanFieldWeights n m).QHat = 0 := by
  rfl
/-- Zero `S1`. -/ @[simp] theorem zero_S1 {n m : ℕ} : (0 : MeanFieldWeights n m).S1 = 0 := by rfl
/-- Zero `S1Hat`. -/
@[simp] theorem zero_S1Hat {n m : ℕ} : (0 : MeanFieldWeights n m).S1Hat = 0 := by rfl
/-- Zero `S2`. -/ @[simp] theorem zero_S2 {n m : ℕ} : (0 : MeanFieldWeights n m).S2 = 0 := by rfl
/-- Zero `S2Hat`. -/
@[simp] theorem zero_S2Hat {n m : ℕ} : (0 : MeanFieldWeights n m).S2Hat = 0 := by rfl
/-- Zero `R11`. -/ @[simp] theorem zero_R11 {n m : ℕ} : (0 : MeanFieldWeights n m).R11 = 0 := by
  rfl
/-- Zero `R11Hat`. -/
@[simp] theorem zero_R11Hat {n m : ℕ} : (0 : MeanFieldWeights n m).R11Hat = 0 := by rfl
/-- Zero `R12`. -/ @[simp] theorem zero_R12 {n m : ℕ} : (0 : MeanFieldWeights n m).R12 = 0 := by
  rfl
/-- Zero `R12Hat`. -/
@[simp] theorem zero_R12Hat {n m : ℕ} : (0 : MeanFieldWeights n m).R12Hat = 0 := by rfl
/-- Zero `R22`. -/ @[simp] theorem zero_R22 {n m : ℕ} : (0 : MeanFieldWeights n m).R22 = 0 := by
  rfl
/-- Zero `R22Hat`. -/
@[simp] theorem zero_R22Hat {n m : ℕ} : (0 : MeanFieldWeights n m).R22Hat = 0 := by rfl

/-- Aggregate initial weight $\widetilde{G} = G + \widehat{G}$ (`line 250` of `main.tex`). -/
def GTilde {n m : ℕ} (w : MeanFieldWeights n m) : Matrix (Fin n) (Fin n) ℝ := w.G + w.GHat

/-- Definitional expansion of `GTilde`. -/
theorem GTilde_def {n m : ℕ} (w : MeanFieldWeights n m) : w.GTilde = w.G + w.GHat := by rfl

/-- Entrywise evaluation of `GTilde`. -/
@[simp, grind =] theorem GTilde_apply {n m : ℕ} (w : MeanFieldWeights n m) (i j : Fin n) :
    w.GTilde i j = w.G i j + w.GHat i j := by rfl

/-- Aggregate running state weight $\widetilde{Q} = Q + \widehat{Q}$ (`line 250`). -/
def QTilde {n m : ℕ} (w : MeanFieldWeights n m) : ℝ → Matrix (Fin n) (Fin n) ℝ := w.Q + w.QHat

/-- Definitional expansion of `QTilde`. -/
theorem QTilde_def {n m : ℕ} (w : MeanFieldWeights n m) : w.QTilde = w.Q + w.QHat := by rfl

/-- Pointwise evaluation of `QTilde`. -/
@[simp, grind =] theorem QTilde_apply {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ) :
    w.QTilde t = w.Q t + w.QHat t := by rfl

/-- Aggregate cross weight $\widetilde{S}_1 = S_1 + \widehat{S}_1$ (`line 250`). -/
def S1Tilde {n m : ℕ} (w : MeanFieldWeights n m) : ℝ → Matrix (Fin n) (Fin n) ℝ := w.S1 + w.S1Hat

/-- Definitional expansion of `S1Tilde`. -/
theorem S1Tilde_def {n m : ℕ} (w : MeanFieldWeights n m) : w.S1Tilde = w.S1 + w.S1Hat := by rfl

/-- Pointwise evaluation of `S1Tilde`. -/
@[simp, grind =] theorem S1Tilde_apply {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ) :
    w.S1Tilde t = w.S1 t + w.S1Hat t := by rfl

/-- Aggregate cross weight $\widetilde{S}_2 = S_2 + \widehat{S}_2$ (`line 250`). -/
def S2Tilde {n m : ℕ} (w : MeanFieldWeights n m) : ℝ → Matrix (Fin n) (Fin m) ℝ := w.S2 + w.S2Hat

/-- Definitional expansion of `S2Tilde`. -/
theorem S2Tilde_def {n m : ℕ} (w : MeanFieldWeights n m) : w.S2Tilde = w.S2 + w.S2Hat := by rfl

/-- Pointwise evaluation of `S2Tilde`. -/
@[simp, grind =] theorem S2Tilde_apply {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ) :
    w.S2Tilde t = w.S2 t + w.S2Hat t := by rfl

/-- Aggregate quadratic weight $\widetilde{R}_{11} = R_{11} + \widehat{R}_{11}$ (`line 250`). -/
def R11Tilde {n m : ℕ} (w : MeanFieldWeights n m) : ℝ → Matrix (Fin n) (Fin n) ℝ :=
  w.R11 + w.R11Hat

/-- Definitional expansion of `R11Tilde`. -/
theorem R11Tilde_def {n m : ℕ} (w : MeanFieldWeights n m) : w.R11Tilde = w.R11 + w.R11Hat := by rfl

/-- Pointwise evaluation of `R11Tilde`. -/
@[simp, grind =] theorem R11Tilde_apply {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ) :
    w.R11Tilde t = w.R11 t + w.R11Hat t := by rfl

/-- Aggregate cross weight $\widetilde{R}_{12} = R_{12} + \widehat{R}_{12}$ (`line 250`). -/
def R12Tilde {n m : ℕ} (w : MeanFieldWeights n m) : ℝ → Matrix (Fin n) (Fin m) ℝ :=
  w.R12 + w.R12Hat

/-- Definitional expansion of `R12Tilde`. -/
theorem R12Tilde_def {n m : ℕ} (w : MeanFieldWeights n m) : w.R12Tilde = w.R12 + w.R12Hat := by rfl

/-- Pointwise evaluation of `R12Tilde`. -/
@[simp, grind =] theorem R12Tilde_apply {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ) :
    w.R12Tilde t = w.R12 t + w.R12Hat t := by rfl

/-- Aggregate quadratic weight $\widetilde{R}_{22} = R_{22} + \widehat{R}_{22}$ (`line 250`). -/
def R22Tilde {n m : ℕ} (w : MeanFieldWeights n m) : ℝ → Matrix (Fin m) (Fin m) ℝ :=
  w.R22 + w.R22Hat

/-- Definitional expansion of `R22Tilde`. -/
theorem R22Tilde_def {n m : ℕ} (w : MeanFieldWeights n m) : w.R22Tilde = w.R22 + w.R22Hat := by rfl

/-- Pointwise evaluation of `R22Tilde`. -/
@[simp, grind =] theorem R22Tilde_apply {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ) :
    w.R22Tilde t = w.R22 t + w.R22Hat t := by rfl

/-- Single-population (fluctuation) weights obtained by zeroing out all `Hat` mean-field weights. -/
def singlePop {n m : ℕ} (w : MeanFieldWeights n m) : MeanFieldWeights n m where
  G := w.G
  GHat := 0
  Q := w.Q
  QHat := 0
  S1 := w.S1
  S1Hat := 0
  S2 := w.S2
  S2Hat := 0
  R11 := w.R11
  R11Hat := 0
  R12 := w.R12
  R12Hat := 0
  R22 := w.R22
  R22Hat := 0

/-- Definitional expansion of `singlePop`. -/
theorem singlePop_def {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop = ⟨w.G, 0, w.Q, 0, w.S1, 0, w.S2, 0, w.R11, 0, w.R12, 0, w.R22, 0⟩ := by rfl

@[simp] theorem singlePop_G {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.G = w.G := by rfl
@[simp] theorem singlePop_GHat {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.GHat = 0 := by
  rfl
@[simp] theorem singlePop_Q {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.Q = w.Q := by rfl
@[simp] theorem singlePop_QHat {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.QHat = 0 := by
  rfl
@[simp] theorem singlePop_S1 {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.S1 = w.S1 := by rfl
@[simp] theorem singlePop_S1Hat {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.S1Hat = 0 := by
  rfl
@[simp] theorem singlePop_S2 {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.S2 = w.S2 := by rfl
@[simp] theorem singlePop_S2Hat {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.S2Hat = 0 := by
  rfl
@[simp] theorem singlePop_R11 {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.R11 = w.R11 := by
  rfl
@[simp] theorem singlePop_R11Hat {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.R11Hat = 0 := by rfl
@[simp] theorem singlePop_R12 {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.R12 = w.R12 := by
  rfl
@[simp] theorem singlePop_R12Hat {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.R12Hat = 0 := by rfl
@[simp] theorem singlePop_R22 {n m : ℕ} (w : MeanFieldWeights n m) : w.singlePop.R22 = w.R22 := by
  rfl
@[simp] theorem singlePop_R22Hat {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.R22Hat = 0 := by rfl

@[simp] theorem singlePop_GTilde {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.GTilde = w.G := by ext i j; simp

@[simp] theorem singlePop_QTilde {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.QTilde = w.Q := by ext t i j; simp

@[simp] theorem singlePop_S1Tilde {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.S1Tilde = w.S1 := by ext t i j; simp

@[simp] theorem singlePop_S2Tilde {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.S2Tilde = w.S2 := by ext t i j; simp

@[simp] theorem singlePop_R11Tilde {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.R11Tilde = w.R11 := by ext t i j; simp

@[simp] theorem singlePop_R12Tilde {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.R12Tilde = w.R12 := by ext t i j; simp

@[simp] theorem singlePop_R22Tilde {n m : ℕ} (w : MeanFieldWeights n m) :
    w.singlePop.R22Tilde = w.R22 := by ext t i j; simp

end MeanFieldWeights

/-- Nonhomogeneous linear terms `(g, q, \rho_1, \rho_2)` in the quadratic cost functional
(`\label{cost functional}`, `lines 231–243, 258` of `main.tex`). -/
@[ext]
structure NonhomogTerms (Ω : Type*) (n m : ℕ) where
  /-- Initial state linear cost vector $g$. -/ g : Ω → EuclideanSpace ℝ (Fin n)
  /-- Running state linear cost process $q(t)$. -/ q : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)
  /-- Running diffusion linear cost process $\rho_1(t)$. -/
  rho1 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)
  /-- Running control linear cost process $\rho_2(t)$. -/ rho2 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)

/-- Zero `NonhomogTerms` instance. -/
instance {Ω : Type*} {n m : ℕ} : Zero (NonhomogTerms Ω n m) := ⟨⟨0, 0, 0, 0⟩⟩

namespace NonhomogTerms
/-- Zero `g`. -/
@[simp] theorem zero_g {Ω : Type*} {n m : ℕ} : (0 : NonhomogTerms Ω n m).g = 0 := by rfl
/-- Zero `q`. -/
@[simp] theorem zero_q {Ω : Type*} {n m : ℕ} : (0 : NonhomogTerms Ω n m).q = 0 := by rfl
/-- Zero `rho1`. -/
@[simp] theorem zero_rho1 {Ω : Type*} {n m : ℕ} : (0 : NonhomogTerms Ω n m).rho1 = 0 := by rfl
/-- Zero `rho2`. -/
@[simp] theorem zero_rho2 {Ω : Type*} {n m : ℕ} : (0 : NonhomogTerms Ω n m).rho2 = 0 := by rfl
end NonhomogTerms

/-- Boundedness and symmetry conditions on the matrix weights `w : MeanFieldWeights n m` over
`[0, T]` (`lines 255–257` of `main.tex`). -/
@[expose] def IsBoundedSymmWeights {n m : ℕ} (T : ℝ≥0) (w : MeanFieldWeights n m) : Prop :=
  w.G.IsSymm ∧ w.GHat.IsSymm ∧ MemDetLinfty T w.Q ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.Q t).IsSymm) ∧ MemDetLinfty T w.QHat ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.QHat t).IsSymm) ∧ MemDetLinfty T w.S1 ∧
    MemDetLinfty T w.S1Hat ∧ MemDetLinfty T w.S2 ∧ MemDetLinfty T w.S2Hat ∧
    MemDetLinfty T w.R11 ∧ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11 t).IsSymm) ∧
    MemDetLinfty T w.R11Hat ∧ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11Hat t).IsSymm) ∧
    MemDetLinfty T w.R12 ∧ MemDetLinfty T w.R12Hat ∧ MemDetLinfty T w.R22 ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22 t).IsSymm) ∧ MemDetLinfty T w.R22Hat ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22Hat t).IsSymm)

/-- Definitional expansion of `IsBoundedSymmWeights`. -/
theorem isBoundedSymmWeights_def {n m : ℕ} (T : ℝ≥0) (w : MeanFieldWeights n m) :
    IsBoundedSymmWeights T w =
      (w.G.IsSymm ∧ w.GHat.IsSymm ∧ MemDetLinfty T w.Q ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.Q t).IsSymm) ∧ MemDetLinfty T w.QHat ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.QHat t).IsSymm) ∧ MemDetLinfty T w.S1 ∧
        MemDetLinfty T w.S1Hat ∧ MemDetLinfty T w.S2 ∧ MemDetLinfty T w.S2Hat ∧
        MemDetLinfty T w.R11 ∧ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11 t).IsSymm) ∧
        MemDetLinfty T w.R11Hat ∧ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11Hat t).IsSymm) ∧
        MemDetLinfty T w.R12 ∧ MemDetLinfty T w.R12Hat ∧ MemDetLinfty T w.R22 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22 t).IsSymm) ∧ MemDetLinfty T w.R22Hat ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22Hat t).IsSymm)) := by rfl

/-- Characterization of `IsBoundedSymmWeights`. -/
@[simp, grind =] theorem isBoundedSymmWeights_iff {n m : ℕ} (T : ℝ≥0) (w : MeanFieldWeights n m) :
    IsBoundedSymmWeights T w ↔
      w.G.IsSymm ∧ w.GHat.IsSymm ∧ MemDetLinfty T w.Q ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.Q t).IsSymm) ∧ MemDetLinfty T w.QHat ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.QHat t).IsSymm) ∧ MemDetLinfty T w.S1 ∧
        MemDetLinfty T w.S1Hat ∧ MemDetLinfty T w.S2 ∧ MemDetLinfty T w.S2Hat ∧
        MemDetLinfty T w.R11 ∧ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11 t).IsSymm) ∧
        MemDetLinfty T w.R11Hat ∧ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11Hat t).IsSymm) ∧
        MemDetLinfty T w.R12 ∧ MemDetLinfty T w.R12Hat ∧ MemDetLinfty T w.R22 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22 t).IsSymm) ∧ MemDetLinfty T w.R22Hat ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22Hat t).IsSymm) := by rfl

/-- Zero weights satisfy `IsBoundedSymmWeights`. -/
theorem isBoundedSymmWeights_zero {n m : ℕ} (T : ℝ≥0) :
    IsBoundedSymmWeights T (0 : MeanFieldWeights n m) :=
  ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T, memDetLinfty_zero T,
    memDetLinfty_zero T, memDetLinfty_zero T, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T, memDetLinfty_zero T,
    memDetLinfty_zero T, .of_forall fun _ ↦ Matrix.isSymm_zero, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero⟩

/-- `G` is symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.isSymm_G {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : w.G.IsSymm := hw.1

/-- `GHat` is symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.isSymm_GHat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : w.GHat.IsSymm := hw.2.1

/-- `GTilde` is symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.isSymm_GTilde {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : w.GTilde.IsSymm := hw.1.add hw.2.1

/-- `Q` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_Q {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.Q := hw.2.2.1

/-- `Q` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_Q {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.Q t).IsSymm := hw.2.2.2.1

/-- `QHat` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_QHat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.QHat := hw.2.2.2.2.1

/-- `QHat` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_QHat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.QHat t).IsSymm := hw.2.2.2.2.2.1

/-- `QTilde` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_QTilde {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.QTilde :=
  hw.memDetLinfty_Q.add hw.memDetLinfty_QHat

/-- `QTilde` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_QTilde {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.QTilde t).IsSymm := by
  filter_upwards [hw.ae_isSymm_Q, hw.ae_isSymm_QHat] with t h1 h2; exact h1.add h2

/-- `S1` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_S1 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.S1 := by
  rcases hw with ⟨_, _, _, _, _, _, hS1, _⟩; exact hS1

/-- `S1Hat` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_S1Hat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.S1Hat := by
  rcases hw with ⟨_, _, _, _, _, _, _, hS1Hat, _⟩; exact hS1Hat

/-- `S1Tilde` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_S1Tilde {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.S1Tilde :=
  hw.memDetLinfty_S1.add hw.memDetLinfty_S1Hat

/-- `S2` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_S2 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.S2 := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, hS2, _⟩; exact hS2

/-- `S2Hat` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_S2Hat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.S2Hat := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, hS2Hat, _⟩; exact hS2Hat

/-- `S2Tilde` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_S2Tilde {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.S2Tilde :=
  hw.memDetLinfty_S2.add hw.memDetLinfty_S2Hat

/-- `R11` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R11 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R11 := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, hR11, _⟩; exact hR11

/-- `R11` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_R11 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11 t).IsSymm := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, hR11s, _⟩; exact hR11s

/-- `R11Hat` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R11Hat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R11Hat := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hR11Hat, _⟩; exact hR11Hat

/-- `R11Hat` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_R11Hat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11Hat t).IsSymm := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR11Hats, _⟩; exact hR11Hats

/-- `R11Tilde` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R11Tilde {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R11Tilde :=
  hw.memDetLinfty_R11.add hw.memDetLinfty_R11Hat

/-- `R11Tilde` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_R11Tilde {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11Tilde t).IsSymm := by
  filter_upwards [hw.ae_isSymm_R11, hw.ae_isSymm_R11Hat] with t h1 h2
  exact h1.add h2

/-- `R12` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R12 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R12 := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hR12, _⟩; exact hR12

/-- `R12Hat` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R12Hat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R12Hat := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR12Hat, _⟩; exact hR12Hat

/-- `R12Tilde` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R12Tilde {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R12Tilde :=
  hw.memDetLinfty_R12.add hw.memDetLinfty_R12Hat

/-- `R22` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R22 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R22 := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR22, _⟩; exact hR22

/-- `R22` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_R22 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22 t).IsSymm := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR22s, _⟩; exact hR22s

/-- `R22Hat` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R22Hat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R22Hat := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR22Hat, _⟩; exact hR22Hat

/-- `R22Hat` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_R22Hat {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22Hat t).IsSymm := by
  rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR22Hats⟩; exact hR22Hats

/-- `R22Tilde` is bounded under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.memDetLinfty_R22Tilde {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w) : MemDetLinfty T w.R22Tilde :=
  hw.memDetLinfty_R22.add hw.memDetLinfty_R22Hat

/-- `R22Tilde` is a.e. symmetric under `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.ae_isSymm_R22Tilde {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R22Tilde t).IsSymm := by
  filter_upwards [hw.ae_isSymm_R22, hw.ae_isSymm_R22Hat] with t h1 h2
  exact h1.add h2

/-- `singlePop` preserves `IsBoundedSymmWeights`. -/
theorem IsBoundedSymmWeights.singlePop {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : IsBoundedSymmWeights T w.singlePop :=
  ⟨hw.isSymm_G, Matrix.isSymm_zero, hw.memDetLinfty_Q, hw.ae_isSymm_Q, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero, hw.memDetLinfty_S1, memDetLinfty_zero T,
    hw.memDetLinfty_S2, memDetLinfty_zero T, hw.memDetLinfty_R11, hw.ae_isSymm_R11,
    memDetLinfty_zero T, .of_forall fun _ ↦ Matrix.isSymm_zero, hw.memDetLinfty_R12,
    memDetLinfty_zero T, hw.memDetLinfty_R22, hw.ae_isSymm_R22, memDetLinfty_zero T,
    .of_forall fun _ ↦ Matrix.isSymm_zero⟩

/-- **Assumption A2** (`lines 243, 253–260` of `main.tex`): bounded symmetric weighting matrices
`w : MeanFieldWeights n m`, $\mathcal{F}_0$-measurable $L^2$ initial vector `nh.g`, and
progressively measurable $L^2$ linear weights `nh.q`, `nh.rho1`, `nh.rho2`. -/
@[expose] def IsAssumptionA2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) : Prop :=
  IsBoundedSymmWeights T w ∧ MemAtTimeL2 ℱ P 0 nh.g ∧ MemProgressiveL2 ℱ P T nh.q ∧
    MemProgressiveL2 ℱ P T nh.rho1 ∧ MemProgressiveL2 ℱ P T nh.rho2

/-- Definitional expansion of `IsAssumptionA2`. -/
theorem isAssumptionA2_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m) (nh : NonhomogTerms Ω n m) :
    IsAssumptionA2 ℱ P T w nh = (IsBoundedSymmWeights T w ∧ MemAtTimeL2 ℱ P 0 nh.g ∧
      MemProgressiveL2 ℱ P T nh.q ∧ MemProgressiveL2 ℱ P T nh.rho1 ∧
      MemProgressiveL2 ℱ P T nh.rho2) := by rfl

/-- Characterization of `IsAssumptionA2`. -/
@[simp, grind =] theorem isAssumptionA2_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (w : MeanFieldWeights n m)
    (nh : NonhomogTerms Ω n m) :
    IsAssumptionA2 ℱ P T w nh ↔ IsBoundedSymmWeights T w ∧ MemAtTimeL2 ℱ P 0 nh.g ∧
      MemProgressiveL2 ℱ P T nh.q ∧ MemProgressiveL2 ℱ P T nh.rho1 ∧
      MemProgressiveL2 ℱ P T nh.rho2 := by rfl

/-- Zero nonhomogeneous terms satisfy Assumption `A2`. -/
theorem IsBoundedSymmWeights.isAssumptionA2_zero_nh {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsBoundedSymmWeights T w) : IsAssumptionA2 ℱ P T w (0 : NonhomogTerms Ω n m) :=
  ⟨hw, memAtTimeL2_zero ℱ P 0, memProgressiveL2_zero ℱ P T, memProgressiveL2_zero ℱ P T,
    memProgressiveL2_zero ℱ P T⟩

/-- Simplified cost-weighting condition `\eqref{eq: simcoeff}` (`line 776` of `main.tex`):
$G = \widetilde{G} = 0$ and $Q = \widetilde{Q} = R_{12} = \widetilde{R}_{12} = 0$ a.e. on
$[0, T]$. -/
@[expose] def IsSimplifiedWeights {n m : ℕ} (T : ℝ≥0) (w : MeanFieldWeights n m) : Prop :=
  w.G = 0 ∧ w.GTilde = 0 ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      w.Q t = 0 ∧ w.QTilde t = 0 ∧ w.R12 t = 0 ∧ w.R12Tilde t = 0

/-- Definitional expansion of `IsSimplifiedWeights`. -/
theorem isSimplifiedWeights_def {n m : ℕ} (T : ℝ≥0) (w : MeanFieldWeights n m) :
    IsSimplifiedWeights T w = (w.G = 0 ∧ w.GTilde = 0 ∧ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      w.Q t = 0 ∧ w.QTilde t = 0 ∧ w.R12 t = 0 ∧ w.R12Tilde t = 0) := by rfl

/-- Characterization of `IsSimplifiedWeights`. -/
@[simp, grind =] theorem isSimplifiedWeights_iff {n m : ℕ} (T : ℝ≥0) (w : MeanFieldWeights n m) :
    IsSimplifiedWeights T w ↔ w.G = 0 ∧ w.GTilde = 0 ∧ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      w.Q t = 0 ∧ w.QTilde t = 0 ∧ w.R12 t = 0 ∧ w.R12Tilde t = 0 := by rfl

/-- Zero weights satisfy `IsSimplifiedWeights`. -/
theorem isSimplifiedWeights_zero {n m : ℕ} (T : ℝ≥0) :
    IsSimplifiedWeights T (0 : MeanFieldWeights n m) := by
  refine ⟨rfl, ?_, .of_forall fun _ ↦ ⟨rfl, ?_, rfl, ?_⟩⟩ <;> ext i j <;> simp

/-- `singlePop` preserves `IsSimplifiedWeights`. -/
theorem IsSimplifiedWeights.singlePop {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    (hw : IsSimplifiedWeights T w) : IsSimplifiedWeights T w.singlePop := by
  obtain ⟨hG, _, hae⟩ := hw
  refine ⟨hG, by simp [hG], ?_⟩
  filter_upwards [hae] with t ⟨hQ, _, hR12, _⟩
  exact ⟨hQ, by simp [hQ], hR12, by simp [hR12]⟩

end CoeffsAndWeights

/-! ### 2. Standing Filtered Standard Wiener Process & Concrete Witnesses -/

section WienerFiltration

/-- Standing filtered standard Wiener process `(ℱ, W, P)` (`line 205` of `main.tex`):
`W` is a filtered pre-Brownian motion with a.s. continuous sample paths, and `ℱ` is contained in
the `P`-null augmentation of the natural filtration of `W` (preserving Brownian martingale
representation). -/
structure IsStandardWienerFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Filtered pre-Brownian structure of `(ℱ, W, P)`. -/
  isFilteredPreBrownian : IsFilteredPreBrownianReal ℱ W P
  /-- Almost-sure sample-path continuity of `W`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)
  /-- Containment in the `P`-null-augmented natural filtration of `W`. -/
  le_nullAugment_natural :
    ∀ t, ℱ t ≤ (Filtration.natural W
      (fun s ↦ (isFilteredPreBrownian.adapted s).stronglyMeasurable.mono (ℱ.le s))).nullAugment P t

/-- Characterization of `IsStandardWienerFiltration`. -/
theorem isStandardWienerFiltration_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsStandardWienerFiltration ℱ W P ↔
      ∃ hW : IsFilteredPreBrownianReal ℱ W P, (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ ∀ t, ℱ t ≤
        (Filtration.natural W (fun s ↦ (hW.adapted s).stronglyMeasurable.mono
          (ℱ.le s))).nullAugment P t :=
  ⟨fun h ↦ ⟨h.isFilteredPreBrownian, h.ae_continuous, h.le_nullAugment_natural⟩,
    fun ⟨hW, hcont, hle⟩ ↦ ⟨hW, hcont, hle⟩⟩

/-- `P` is a probability measure under `IsStandardWienerFiltration`. -/
theorem IsStandardWienerFiltration.isProbabilityMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsStandardWienerFiltration ℱ W P) : IsProbabilityMeasure P :=
  (h.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure

/-- Ambient strong measurability of `W t` extracted from `IsStandardWienerFiltration`. -/
theorem IsStandardWienerFiltration.stronglyMeasurable_W {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsStandardWienerFiltration ℱ W P) (t : ℝ≥0) : StronglyMeasurable (W t) :=
  (h.isFilteredPreBrownian.adapted t).stronglyMeasurable.mono (ℱ.le t)

/-- On `IsStandardWienerFiltration`, every `ℱ 0`-measurable random vector in `MemAtTimeL2` is
`P`-almost everywhere equal to its deterministic expectation `∫ ω', ξ ω' ∂P`. -/
theorem IsStandardWienerFiltration.ae_eq_integral_of_memAtTimeL2_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsStandardWienerFiltration ℱ W P) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : MemAtTimeL2 ℱ P 0 ξ) :
    ξ =ᵐ[P] fun _ ↦ ∫ ω', ξ ω' ∂P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hcoord (i : Fin d) : (fun ω ↦ (ξ ω).ofLp i) =ᵐ[P] fun _ ↦ ∫ ω', (ξ ω').ofLp i ∂P := by
    have hsm : StronglyMeasurable[ℱ 0] (fun ω ↦ (ξ ω).ofLp i) := (hξ.coord i).1
    have hm : Measurable[(Filtration.natural W h.stronglyMeasurable_W).nullAugment P 0]
        (fun ω ↦ (ξ ω).ofLp i) :=
      hsm.measurable.mono (h.le_nullAugment_natural 0) le_rfl
    let hPre := h.isFilteredPreBrownian.toIsPreBrownianReal
    obtain ⟨c, hc⟩ :=
      hPre.exists_ae_eq_const_of_measurable_nullAugment_natural_zero h.stronglyMeasurable_W hm
    have hint : ∫ ω', (ξ ω').ofLp i ∂P = c := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact hc.mono fun _ hω ↦ hω.trans hint.symm
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin d, (ξ ω).ofLp i = ∫ ω', (ξ ω').ofLp i ∂P :=
    eventually_all.mpr hcoord
  have hcomm (i : Fin d) : ∫ ω', (ξ ω').ofLp i ∂P = (∫ ω', ξ ω' ∂P).ofLp i :=
    (EuclideanSpace.proj i).integral_comp_comm (hξ.2.integrable one_le_two)
  filter_upwards [hall] with ω hω
  ext i
  exact (hω i).trans (hcomm i)

/-- Concrete witness: `gluedWienerProcess` on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`
with its natural filtration satisfies `IsStandardWienerFiltration`. -/
theorem isStandardWienerFiltration_gluedWiener_natural : IsStandardWienerFiltration
      (Filtration.natural gluedWienerProcess
        (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable))
      gluedWienerProcess stdWienerInfinitePi where
  isFilteredPreBrownian :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  ae_continuous := .of_forall continuous_gluedWienerProcess
  le_nullAugment_natural t := Filtration.le_nullAugment _ stdWienerInfinitePi t

/-- Concrete witness: `gluedWienerProcess` on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`
with the ambient null augmentation of its natural filtration satisfies
`IsStandardWienerFiltration`. -/
theorem isStandardWienerFiltration_gluedWiener_ambientNullAugmentation : IsStandardWienerFiltration
      ((Filtration.natural gluedWienerProcess
        (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)).ambientNullAugmentation
          stdWienerInfinitePi)
      gluedWienerProcess stdWienerInfinitePi where
  isFilteredPreBrownian :=
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)).ambientNullAugmentation
  ae_continuous := .of_forall continuous_gluedWienerProcess
  le_nullAugment_natural t := by
    rw [Filtration.ambientNullAugmentation_apply]
    exact inf_le_right

end WienerFiltration

/-! ### 3. Standing Lyapunov & Riccati Matrix ODE Predicates -/

section RiccatiPredicates

/-- Carathéodory solution predicate for the deterministic Lyapunov matrix ODE
$\dot{\Phi} + \Phi A + A^\top \Phi + Q = 0$, $\Phi(0) = -G$ (`lines 609–621` of `main.tex`). -/
@[expose] def IsLyapunovSol {n : ℕ} (T : ℝ≥0) (A Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval Φ 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, (Φ t).IsSymm) ∧
    Φ 0 = -G ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Φ (-(Φ t * A t + (A t)ᵀ * Φ t + Q t)) t

/-- Definitional expansion of `IsLyapunovSol`. -/
theorem isLyapunovSol_def {n : ℕ} (T : ℝ≥0) (A Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovSol T A Q G Φ = (AbsolutelyContinuousOnInterval Φ 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Φ t).IsSymm) ∧ Φ 0 = -G ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt Φ (-(Φ t * A t + (A t)ᵀ * Φ t + Q t)) t) := by rfl

/-- Characterization of `IsLyapunovSol`. -/
@[simp, grind =] theorem isLyapunovSol_iff {n : ℕ} (T : ℝ≥0) (A Q : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovSol T A Q G Φ ↔ AbsolutelyContinuousOnInterval Φ 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Φ t).IsSymm) ∧ Φ 0 = -G ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt Φ (-(Φ t * A t + (A t)ᵀ * Φ t + Q t)) t := by rfl

/-- First regularized `(n + m) × (n + m)` control-diffusion weight matrix
$\begin{pmatrix} R_{11}(t) + \Pi & R_{12}(t) \\ R_{12}(t)^\top & R_{22}(t) \end{pmatrix}$ in
`\eqref{eq: Pi riccati1}` and `\eqref{eq. weight1}` (`lines 514–515, 530–531` of `main.tex`),
indexed on `Fin (n + m)` via `finSumFinEquiv`. -/
def forwardRiccatiBlockR1 {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (w.R11 t + PiMat) (w.R12 t) (w.R12 t)ᵀ (w.R22 t))

/-- Definitional expansion of `forwardRiccatiBlockR1`. -/
theorem forwardRiccatiBlockR1_def {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiBlockR1 w t PiMat = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (w.R11 t + PiMat) (w.R12 t) (w.R12 t)ᵀ (w.R22 t)) := by rfl

/-- Second regularized `(n + m) × (n + m)` control-diffusion weight matrix
$\begin{pmatrix} \widetilde{R}_{11}(t) + \Pi & \widetilde{R}_{12}(t) \\
\widetilde{R}_{12}(t)^\top & \widetilde{R}_{22}(t) \end{pmatrix}$ in `\eqref{eq: Pi riccati2}` and
`\eqref{eq. weight1}` (`lines 522–523, 531–532` of `main.tex`). -/
def forwardRiccatiBlockR2 {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (w.R11Tilde t + PiMat) (w.R12Tilde t) (w.R12Tilde t)ᵀ (w.R22Tilde t))

/-- Definitional expansion of `forwardRiccatiBlockR2`. -/
theorem forwardRiccatiBlockR2_def {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiBlockR2 w t PiMat = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (w.R11Tilde t + PiMat) (w.R12Tilde t) (w.R12Tilde t)ᵀ (w.R22Tilde t)) := by
  rfl

/-- Stacked `(n + m) × n` gain numerator
$\begin{pmatrix} C(t)^\top \Pi + S_1(t)^\top \\ B(t)^\top \Pi + S_2(t)^\top \end{pmatrix}$ in
`\eqref{eq: Pi riccati1}` (`lines 513–516` of `main.tex`). -/
def forwardRiccatiColL1 {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + m)) (Fin n) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))
    (Matrix.of fun i j ↦ match i with
      | Sum.inl i₁ => ((c.C t)ᵀ * PiMat + (w.S1 t)ᵀ) i₁ j
      | Sum.inr i₂ => ((c.B t)ᵀ * PiMat + (w.S2 t)ᵀ) i₂ j)

/-- Definitional expansion of `forwardRiccatiColL1`. -/
theorem forwardRiccatiColL1_def {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) (PiMat : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiColL1 c w t PiMat = Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))
      (Matrix.of fun i j ↦ match i with
        | Sum.inl i₁ => ((c.C t)ᵀ * PiMat + (w.S1 t)ᵀ) i₁ j
        | Sum.inr i₂ => ((c.B t)ᵀ * PiMat + (w.S2 t)ᵀ) i₂ j) := by rfl

/-- Stacked `(n + m) × n` gain numerator
$\begin{pmatrix} \widetilde{C}(t)^\top \widetilde{\Pi} + \widetilde{S}_1(t)^\top \\
\widetilde{B}(t)^\top \widetilde{\Pi} + \widetilde{S}_2(t)^\top \end{pmatrix}$ in
`\eqref{eq: Pi riccati2}` (`lines 521–524` of `main.tex`). -/
def forwardRiccatiColL2 {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ)
    (PiTilde : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + m)) (Fin n) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))
    (Matrix.of fun i j ↦ match i with
      | Sum.inl i₁ => ((c.CTilde t)ᵀ * PiTilde + (w.S1Tilde t)ᵀ) i₁ j
      | Sum.inr i₂ => ((c.BTilde t)ᵀ * PiTilde + (w.S2Tilde t)ᵀ) i₂ j)

/-- Definitional expansion of `forwardRiccatiColL2`. -/
theorem forwardRiccatiColL2_def {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) (PiTilde : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiColL2 c w t PiTilde = Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))
      (Matrix.of fun i j ↦ match i with
        | Sum.inl i₁ => ((c.CTilde t)ᵀ * PiTilde + (w.S1Tilde t)ᵀ) i₁ j
        | Sum.inr i₂ => ((c.BTilde t)ᵀ * PiTilde + (w.S2Tilde t)ᵀ) i₂ j) := by rfl

/-- Time-derivative right-hand side for $\dot{\Pi}_\lambda$ in `\eqref{eq: Pi riccati1}`
(`lines 512–517` of `main.tex`). -/
def forwardRiccati1RHS {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(PiMat * c.A t + (c.A t)ᵀ * PiMat + w.Q t -
      (forwardRiccatiColL1 c w t PiMat)ᵀ * (forwardRiccatiBlockR1 w t PiMat)⁻¹ *
        forwardRiccatiColL1 c w t PiMat)

/-- Definitional expansion of `forwardRiccati1RHS`. -/
theorem forwardRiccati1RHS_def {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) (PiMat : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccati1RHS c w t PiMat = -(PiMat * c.A t + (c.A t)ᵀ * PiMat + w.Q t -
      (forwardRiccatiColL1 c w t PiMat)ᵀ * (forwardRiccatiBlockR1 w t PiMat)⁻¹ *
        forwardRiccatiColL1 c w t PiMat) := by rfl

/-- Time-derivative right-hand side for $\dot{\widetilde{\Pi}}_\lambda$ in `\eqref{eq: Pi riccati2}`
(`lines 520–526` of `main.tex`). -/
def forwardRiccati2RHS {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat PiTilde : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(PiTilde * c.ATilde t + (c.ATilde t)ᵀ * PiTilde + w.QTilde t -
      (forwardRiccatiColL2 c w t PiTilde)ᵀ * (forwardRiccatiBlockR2 w t PiMat)⁻¹ *
        forwardRiccatiColL2 c w t PiTilde)

/-- Definitional expansion of `forwardRiccati2RHS`. -/
theorem forwardRiccati2RHS_def {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) (PiMat PiTilde : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccati2RHS c w t PiMat PiTilde = -(PiTilde * c.ATilde t + (c.ATilde t)ᵀ * PiTilde +
      w.QTilde t - (forwardRiccatiColL2 c w t PiTilde)ᵀ * (forwardRiccatiBlockR2 w t PiMat)⁻¹ *
        forwardRiccatiColL2 c w t PiTilde) := by rfl

/-- Strongly regular Carathéodory solution predicate for forward LQ Riccati equation
`\eqref{eq: Pi riccati1}` with `\eqref{eq. weight1}` (`lines 512–531` of `main.tex`). -/
@[expose] def IsForwardRiccati1Sol {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval PiMat 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, (PiMat t).IsSymm) ∧
    PiMat T = lam • 1 ∧
    IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt PiMat (forwardRiccati1RHS c w t (PiMat t)) t

/-- Definitional expansion of `IsForwardRiccati1Sol`. -/
theorem isForwardRiccati1Sol_def {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati1Sol T c w lam PiMat = (AbsolutelyContinuousOnInterval PiMat 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (PiMat t).IsSymm) ∧ PiMat T = lam • 1 ∧
      IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt PiMat (forwardRiccati1RHS c w t (PiMat t)) t) := by rfl

/-- Characterization of `IsForwardRiccati1Sol`. -/
@[simp, grind =] theorem isForwardRiccati1Sol_iff {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati1Sol T c w lam PiMat ↔ AbsolutelyContinuousOnInterval PiMat 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (PiMat t).IsSymm) ∧ PiMat T = lam • 1 ∧
      IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt PiMat (forwardRiccati1RHS c w t (PiMat t)) t := by rfl

/-- Strongly regular Carathéodory solution predicate for forward LQ Riccati equation
`\eqref{eq: Pi riccati2}` coupled to `Π` with `\eqref{eq. weight1}`
(`lines 520–532` of `main.tex`). -/
@[expose] def IsForwardRiccati2Sol {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval PiTilde 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, (PiTilde t).IsSymm) ∧
    PiTilde T = lam • 1 ∧
    IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt PiTilde (forwardRiccati2RHS c w t (PiMat t) (PiTilde t)) t

/-- Definitional expansion of `IsForwardRiccati2Sol`. -/
theorem isForwardRiccati2Sol_def {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati2Sol T c w lam PiMat PiTilde = (AbsolutelyContinuousOnInterval PiTilde 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (PiTilde t).IsSymm) ∧ PiTilde T = lam • 1 ∧
      IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt PiTilde (forwardRiccati2RHS c w t (PiMat t) (PiTilde t)) t) := by rfl

/-- Characterization of `IsForwardRiccati2Sol`. -/
@[simp, grind =] theorem isForwardRiccati2Sol_iff {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (lam : ℝ) (PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsForwardRiccati2Sol T c w lam PiMat PiTilde ↔ AbsolutelyContinuousOnInterval PiTilde 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (PiTilde t).IsSymm) ∧ PiTilde T = lam • 1 ∧
      IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt PiTilde (forwardRiccati2RHS c w t (PiMat t) (PiTilde t)) t := by rfl

/-- Time-derivative right-hand side for $\dot{\Upsilon}$ in backward LQ Riccati equation
`\eqref{eq.RE1}` (`lines 891–899` of `main.tex`). -/
def backwardRiccati1RHS {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ)
    (Υ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Υ * (c.A t)ᵀ + c.A t * Υ -
    (((c.C t)ᵀ + (w.S1 t)ᵀ * Υ)ᵀ * (1 + Υ * w.R11 t)⁻¹ * (Υ * (c.C t)ᵀ + Υ * (w.S1 t)ᵀ * Υ) +
      ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ)ᵀ * (w.R22 t)⁻¹ * ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ))

/-- Definitional expansion of `backwardRiccati1RHS`. -/
theorem backwardRiccati1RHS_def {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) (Υ : Matrix (Fin n) (Fin n) ℝ) :
    backwardRiccati1RHS c w t Υ = Υ * (c.A t)ᵀ + c.A t * Υ -
      (((c.C t)ᵀ + (w.S1 t)ᵀ * Υ)ᵀ * (1 + Υ * w.R11 t)⁻¹ * (Υ * (c.C t)ᵀ + Υ * (w.S1 t)ᵀ * Υ) +
        ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ)ᵀ * (w.R22 t)⁻¹ * ((c.B t)ᵀ + (w.S2 t)ᵀ * Υ)) := by rfl

/-- Time-derivative right-hand side for $\dot{\widetilde{\Upsilon}}$ in backward LQ Riccati
equation `\eqref{eq.RE2}` (`lines 901–912` of `main.tex`). -/
def backwardRiccati2RHS {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (t : ℝ)
    (Υ ΥTilde : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ΥTilde * (c.ATilde t)ᵀ + c.ATilde t * ΥTilde -
    (((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde)ᵀ * (1 + Υ * w.R11Tilde t)⁻¹ *
        (Υ * (c.CTilde t)ᵀ + Υ * (w.S1Tilde t)ᵀ * ΥTilde) +
      ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde)ᵀ * (w.R22Tilde t)⁻¹ *
        ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde))

/-- Definitional expansion of `backwardRiccati2RHS`. -/
theorem backwardRiccati2RHS_def {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) (Υ ΥTilde : Matrix (Fin n) (Fin n) ℝ) :
    backwardRiccati2RHS c w t Υ ΥTilde = ΥTilde * (c.ATilde t)ᵀ + c.ATilde t * ΥTilde -
      (((c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * ΥTilde)ᵀ * (1 + Υ * w.R11Tilde t)⁻¹ *
          (Υ * (c.CTilde t)ᵀ + Υ * (w.S1Tilde t)ᵀ * ΥTilde) +
        ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde)ᵀ * (w.R22Tilde t)⁻¹ *
          ((c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * ΥTilde)) := by rfl

/-- Regular Carathéodory solution predicate for backward LQ Riccati equation `\eqref{eq.RE1}`
(`lines 891–899, 913–915` of `main.tex`), including a.e. invertibility and boundedness of
$(I + \Upsilon R_{11})^{-1}$. -/
@[expose] def IsBackwardRiccati1Sol {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval Υ 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, (Υ t).IsSymm) ∧
    Υ T = 0 ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11 t)) ∧
    MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11 t)⁻¹) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt Υ (backwardRiccati1RHS c w t (Υ t)) t

/-- Definitional expansion of `IsBackwardRiccati1Sol`. -/
theorem isBackwardRiccati1Sol_def {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsBackwardRiccati1Sol T c w Υ = (AbsolutelyContinuousOnInterval Υ 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Υ t).IsSymm) ∧ Υ T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11 t)) ∧
      MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11 t)⁻¹) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt Υ (backwardRiccati1RHS c w t (Υ t)) t) := by rfl

/-- Characterization of `IsBackwardRiccati1Sol`. -/
@[simp, grind =] theorem isBackwardRiccati1Sol_iff {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsBackwardRiccati1Sol T c w Υ ↔ AbsolutelyContinuousOnInterval Υ 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Υ t).IsSymm) ∧ Υ T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11 t)) ∧
      MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11 t)⁻¹) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt Υ (backwardRiccati1RHS c w t (Υ t)) t := by rfl

/-- Regular Carathéodory solution predicate for backward LQ Riccati equation `\eqref{eq.RE2}`
coupled to `Υ` (`lines 901–915` of `main.tex`), including a.e. invertibility and boundedness of
$(I + \Upsilon \widetilde{R}_{11})^{-1}$. -/
@[expose] def IsBackwardRiccati2Sol {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval ΥTilde 0 T ∧
    (∀ t ∈ Icc (0 : ℝ) T, (ΥTilde t).IsSymm) ∧
    ΥTilde T = 0 ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11Tilde t)) ∧
    MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt ΥTilde (backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) t

/-- Definitional expansion of `IsBackwardRiccati2Sol`. -/
theorem isBackwardRiccati2Sol_def {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsBackwardRiccati2Sol T c w Υ ΥTilde = (AbsolutelyContinuousOnInterval ΥTilde 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (ΥTilde t).IsSymm) ∧ ΥTilde T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11Tilde t)) ∧
      MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt ΥTilde (backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) t) := by rfl

/-- Characterization of `IsBackwardRiccati2Sol`. -/
@[simp, grind =] theorem isBackwardRiccati2Sol_iff {n m : ℕ} (T : ℝ≥0) (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsBackwardRiccati2Sol T c w Υ ΥTilde ↔ AbsolutelyContinuousOnInterval ΥTilde 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T, (ΥTilde t).IsSymm) ∧ ΥTilde T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), IsUnit (1 + Υ t * w.R11Tilde t)) ∧
      MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
        HasDerivAt ΥTilde (backwardRiccati2RHS c w t (Υ t) (ΥTilde t)) t := by rfl

end RiccatiPredicates

end Papers.arxiv_2412_20650

end

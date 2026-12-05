module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

/-!
# Implicit, IMEX, and General Linear Two-Derivative Method Carriers and Order Conditions

Carriers, stage/step equations, Butcher-form conversions, and coupled order conditions (up to order
3) for diagonally implicit two-derivative Runge–Kutta methods (`ImplicitMDRKMethod`),
two-derivative IMEX Runge–Kutta methods (`IMEXMDRKMethod`), and `k`-step `s`-stage two-derivative
IMEX general linear methods (`IMEXGLMMethod`) for `arXiv:2412.15142v1` under standard Lean axioms.

## Main declarations

- Implicit two-derivative RK carrier: `ImplicitMDRKMethod`, `ImplicitMDRKMethod.R`,
  `ImplicitMDRKMethod.IsStageSolution`, `ImplicitMDRKMethod.isValidCoeffs`,
  `ImplicitMDRKMethod.toMDRKMethod`.
- Two-derivative IMEX RK carrier and Appendix B order conditions: `IMEXMDRKMethod`,
  `IMEXMDRKMethod.R`, `IMEXMDRKMethod.IsStageSolution`, `IMEXMDRKMethod.isValidCoeffs`,
  `IMEXMDRKMethod.Ahat`, `IMEXMDRKMethod.A`, `IMEXMDRKMethod.Adot`,
  `IMEXMDRKMethod.bhat`, `IMEXMDRKMethod.b`, `IMEXMDRKMethod.bdot`,
  `IMEXMDRKMethod.chat`, `IMEXMDRKMethod.c`, `IMEXMDRKMethod.cdot`,
  `IMEXMDRKMethod.toIMEXButcherTableau`, `IMEXMDRKMethod.IsOrderOne`,
  `IMEXMDRKMethod.IsOrderTwo`, `IMEXMDRKMethod.IsOrderThree`,
  `IMEXMDRKMethod.imexOrderTwoMaxResidual`, `IMEXMDRKMethod.imexOrderThreeMaxResidual`.
- Two-derivative IMEX GLM carrier and Appendix C order conditions: `IMEXGLMMethod`,
  `IMEXGLMMethod.IsStageSolution`, `IMEXGLMMethod.isValidCoeffs`,
  `IMEXGLMMethod.hasConsistentRows`, `IMEXGLMMethod.ellVec`, `IMEXGLMMethod.Tmat`,
  `IMEXGLMMethod.Ahat`, `IMEXGLMMethod.A`, `IMEXGLMMethod.Adot`, `IMEXGLMMethod.theta`,
  `IMEXGLMMethod.bhat`, `IMEXGLMMethod.b`, `IMEXGLMMethod.bdot`, `IMEXGLMMethod.IsOrderOne`,
  `IMEXGLMMethod.IsOrderTwo`, `IMEXGLMMethod.IsOrderThree`,
  `IMEXGLMMethod.glmOrderTwoMaxResidual`, `IMEXGLMMethod.glmOrderThreeMaxResidual`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`):
  - `\label{iMDRK}`, `\label{coef}`: `ImplicitMDRKMethod`.
  - `\label{IMEX-RK}`, `\label{coefIMEX}`: `IMEXMDRKMethod`.
  - `\label{IMEX-GLM}`, `\label{coefIMEXGLM}`: `IMEXGLMMethod`.
  - `\label{sec:OC-IMEXMD}` (Appendix B): `IMEXMDRKMethod.Ahat`–`cdot`,
    `IMEXMDRKMethod.IsOrderOne`–`Three`, `imexOrderTwoMaxResidual`, `imexOrderThreeMaxResidual`.
  - `\label{sec:OC-IMEXGLM}` (Appendix C): `IMEXGLMMethod.ellVec`, `IMEXGLMMethod.Tmat`–`bdot`,
    `IMEXGLMMethod.IsOrderOne`–`Three`, `glmOrderTwoMaxResidual`, `glmOrderThreeMaxResidual`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142


private lemma listMax_abs_nonneg : ∀ xs : List ℝ, 0 ≤ xs.foldr (fun x acc ↦ max |x| acc) 0
  | [] => le_rfl
  | _ :: xs => le_max_of_le_right (listMax_abs_nonneg xs)

private lemma eq_of_foldr_max_abs_eq_zero :
    ∀ {xs : List ℝ}, xs.foldr (fun x acc ↦ max |x| acc) 0 = 0 → ∀ x ∈ xs, x = 0
  | [], _, x, hx => absurd hx List.not_mem_nil
  | a :: xs, h, x, hx => by
    simp only [List.foldr_cons] at h
    have hle : max |a| (xs.foldr (fun y acc ↦ max |y| acc) 0) ≤ 0 := h.le
    have ha : |a| = 0 := le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg a)
    have hxs : xs.foldr (fun y acc ↦ max |y| acc) 0 = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) (listMax_abs_nonneg xs)
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact abs_eq_zero.mp ha
    · exact eq_of_foldr_max_abs_eq_zero hxs x hmem

private lemma foldr_max_abs_eq_zero_iff (xs : List ℝ) :
    xs.foldr (fun x acc ↦ max |x| acc) 0 = 0 ↔ ∀ x ∈ xs, x = 0 := by
  refine ⟨eq_of_foldr_max_abs_eq_zero, fun hx ↦ ?_⟩
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldr_cons, hx a List.mem_cons_self, abs_zero]
    rw [ih (fun y hy ↦ hx y (List.mem_cons_of_mem a hy)), max_self]

/-! ### Part 1: Implicit Two-Derivative Runge–Kutta Methods (`ImplicitMDRKMethod`) -/

/-- An `s`-stage implicit two-derivative Runge–Kutta method in Shu–Osher form
`U = R e u^n + P U + Δt diag(d) G(U) + Δt^2 diag(ddot) Gdot(U)`, with `P` strictly lower
triangular and `R = 1 - P`. -/
@[ext]
structure ImplicitMDRKMethod (s : ℕ) where
  /-- Strictly lower-triangular stage-mixing matrix `P`. -/
  P : Matrix (Fin s) (Fin s) ℝ
  /-- Proof that `P` is strictly lower triangular (`i ≤ j → P i j = 0`). -/
  P_strictLower : ∀ i j : Fin s, i ≤ j → P i j = 0
  /-- Diagonal first-derivative coefficients `d_i = d_{ii}`. -/
  d : Fin s → ℝ
  /-- Diagonal second-derivative coefficients `ddot_i = ddot_{ii}`. -/
  ddot : Fin s → ℝ

namespace ImplicitMDRKMethod

section BasicAPI
variable {s : ℕ}

/-- Matrix `R = 1 - P` multiplying the prior step `u^n`. -/
def R (M : ImplicitMDRKMethod s) : Matrix (Fin s) (Fin s) ℝ := 1 - M.P

lemma R_def (M : ImplicitMDRKMethod s) : M.R = 1 - M.P := by rfl

@[simp, grind =] lemma R_apply (M : ImplicitMDRKMethod s) (i j : Fin s) :
    M.R i j = (1 : Matrix (Fin s) (Fin s) ℝ) i j - M.P i j := by rfl

/-- Row-sum vector `(R *ᵥ 1)_i = r_i = 1 - ∑_{j} P_{ij}`. -/
def rVec (M : ImplicitMDRKMethod s) : Fin s → ℝ := M.R *ᵥ 1

lemma rVec_def (M : ImplicitMDRKMethod s) : M.rVec = M.R *ᵥ 1 := by rfl

@[simp, grind =] lemma rVec_apply (M : ImplicitMDRKMethod s) (i : Fin s) :
    M.rVec i = 1 - ∑ j : Fin s, M.P i j := by
  simp only [rVec, R, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.sub_apply,
    Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- For an implicit MDRK method, `1 - M.P` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_P (M : ImplicitMDRKMethod s) : IsUnit (1 - M.P) :=
  isUnit_one_sub_of_isStrictlyLower (Matrix.isStrictlyLower_iff.mpr M.P_strictLower)

/-- Non-negativity and sign conditions (`R e ≥ 0, P ≥ 0, d ≥ 0, ddot ≤ 0`) for unconditional SSP
stability. -/
def isValidCoeffs (M : ImplicitMDRKMethod s) : Prop :=
  (∀ i : Fin s, 0 ≤ M.rVec i) ∧
    (∀ i j : Fin s, 0 ≤ M.P i j) ∧
    (∀ i : Fin s, 0 ≤ M.d i) ∧
    (∀ i : Fin s, M.ddot i ≤ 0)

lemma isValidCoeffs_def (M : ImplicitMDRKMethod s) :
    M.isValidCoeffs =
      ((∀ i : Fin s, 0 ≤ M.rVec i) ∧
        (∀ i j : Fin s, 0 ≤ M.P i j) ∧
        (∀ i : Fin s, 0 ≤ M.d i) ∧
        (∀ i : Fin s, M.ddot i ≤ 0)) := by rfl

@[simp, grind =] lemma isValidCoeffs_iff {M : ImplicitMDRKMethod s} :
    M.isValidCoeffs ↔
      (∀ i : Fin s, 0 ≤ M.rVec i) ∧
        (∀ i j : Fin s, 0 ≤ M.P i j) ∧
        (∀ i : Fin s, 0 ≤ M.d i) ∧
        (∀ i : Fin s, M.ddot i ≤ 0) := Iff.rfl

/-- Convert an implicit Shu–Osher MDRK method (for `s ≥ 1`) into its Butcher `MDRKMethod` form
via `A = (1 - P)⁻¹ diag(d)` and `Adot = (1 - P)⁻¹ diag(ddot)`, with `b, bdot` given by the last
rows. -/
noncomputable def toMDRKMethod (M : ImplicitMDRKMethod s) [NeZero s] : MDRKMethod s :=
  let K := (1 - M.P)⁻¹
  let A := K * Matrix.diagonal M.d
  let Adot := K * Matrix.diagonal M.ddot
  { A := A
    Adot := Adot
    b := fun j ↦ A (lastIdx s) j
    bdot := fun j ↦ Adot (lastIdx s) j }

lemma toMDRKMethod_def (M : ImplicitMDRKMethod s) [NeZero s] :
    M.toMDRKMethod =
      let K := (1 - M.P)⁻¹
      let A := K * Matrix.diagonal M.d
      let Adot := K * Matrix.diagonal M.ddot
      ⟨A, Adot, fun j ↦ A (lastIdx s) j, fun j ↦ Adot (lastIdx s) j⟩ := by rfl

@[simp, grind =] lemma toMDRKMethod_A (M : ImplicitMDRKMethod s) [NeZero s] :
    M.toMDRKMethod.A = (1 - M.P)⁻¹ * Matrix.diagonal M.d := by rfl

@[simp, grind =] lemma toMDRKMethod_Adot (M : ImplicitMDRKMethod s) [NeZero s] :
    M.toMDRKMethod.Adot = (1 - M.P)⁻¹ * Matrix.diagonal M.ddot := by rfl

@[simp, grind =] lemma toMDRKMethod_b (M : ImplicitMDRKMethod s) [NeZero s] (j : Fin s) :
    M.toMDRKMethod.b j = ((1 - M.P)⁻¹ * Matrix.diagonal M.d) (lastIdx s) j := by rfl

@[simp, grind =] lemma toMDRKMethod_bdot (M : ImplicitMDRKMethod s) [NeZero s] (j : Fin s) :
    M.toMDRKMethod.bdot j = ((1 - M.P)⁻¹ * Matrix.diagonal M.ddot) (lastIdx s) j := by rfl

end BasicAPI

section StageEquations
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stage and readout relation for an implicit two-derivative RK method `M` applied to `(G, Gdot)`
with step size `dt` from `u0` producing stages `y` and `u1 = y (lastIdx s)`. -/
def IsStageSolution (M : ImplicitMDRKMethod s) [NeZero s] (G Gdot : E → E) (dt : ℝ) (u0 : E)
    (y : Fin s → E) (u1 : E) : Prop :=
  (∀ i : Fin s,
    y i = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
      (dt * M.d i) • G (y i) + (dt ^ 2 * M.ddot i) • Gdot (y i)) ∧
    u1 = y (lastIdx s)

lemma isStageSolution_def (M : ImplicitMDRKMethod s) [NeZero s] (G Gdot : E → E) (dt : ℝ)
    (u0 : E) (y : Fin s → E) (u1 : E) :
    M.IsStageSolution G Gdot dt u0 y u1 =
      ((∀ i : Fin s,
        y i = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
          (dt * M.d i) • G (y i) + (dt ^ 2 * M.ddot i) • Gdot (y i)) ∧
        u1 = y (lastIdx s)) := by rfl

@[simp, grind =] lemma isStageSolution_iff {M : ImplicitMDRKMethod s} [NeZero s]
    {G Gdot : E → E} {dt : ℝ} {u0 : E} {y : Fin s → E} {u1 : E} :
    M.IsStageSolution G Gdot dt u0 y u1 ↔
      (∀ i : Fin s,
        y i = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
          (dt * M.d i) • G (y i) + (dt ^ 2 * M.ddot i) • Gdot (y i)) ∧
        u1 = y (lastIdx s) := Iff.rfl

end StageEquations

end ImplicitMDRKMethod

/-! ### Part 2: Two-Derivative IMEX Runge–Kutta Methods (`IMEXMDRKMethod`) -/

/-- An `s`-stage two-derivative IMEX Runge–Kutta method in Shu–Osher form
`U = R e u^n + P U + W (U + (Δt / r) F_{ex}(U)) + Δt diag(d) F_{im}(U) +
Δt^2 diag(ddot) \dot{F}_{im}(U)`, with `P, W` strictly lower triangular and `R = 1 - P - W`. -/
@[ext]
structure IMEXMDRKMethod (s : ℕ) where
  /-- Explicit SSP parameter `r > 0` scaling the forward Euler blocks. -/
  r : ℝ
  /-- Strictly lower-triangular stage-mixing matrix `P`. -/
  P : Matrix (Fin s) (Fin s) ℝ
  /-- Strictly lower-triangular explicit-FE stage matrix `W`. -/
  W : Matrix (Fin s) (Fin s) ℝ
  /-- Proof that `P` and `W` are strictly lower triangular (`i ≤ j → P i j = 0 ∧ W i j = 0`). -/
  PW_strictLower : ∀ i j : Fin s, i ≤ j → P i j = 0 ∧ W i j = 0
  /-- Diagonal implicit first-derivative coefficients `d_i = d_{ii}`. -/
  d : Fin s → ℝ
  /-- Diagonal implicit second-derivative coefficients `ddot_i = ddot_{ii}`. -/
  ddot : Fin s → ℝ

namespace IMEXMDRKMethod

section BasicAPI
variable {s : ℕ}

/-- Matrix `R = 1 - P - W` multiplying `u^n`. -/
def R (M : IMEXMDRKMethod s) : Matrix (Fin s) (Fin s) ℝ := 1 - M.P - M.W

lemma R_def (M : IMEXMDRKMethod s) : M.R = 1 - M.P - M.W := by rfl

@[simp, grind =] lemma R_apply (M : IMEXMDRKMethod s) (i j : Fin s) :
    M.R i j = (1 : Matrix (Fin s) (Fin s) ℝ) i j - M.P i j - M.W i j := by rfl

/-- Row-sum vector `(R *ᵥ 1)_i = r_i = 1 - ∑_j (P_{ij} + W_{ij})`. -/
def rVec (M : IMEXMDRKMethod s) : Fin s → ℝ := M.R *ᵥ 1

lemma rVec_def (M : IMEXMDRKMethod s) : M.rVec = M.R *ᵥ 1 := by rfl

@[simp, grind =] lemma rVec_apply (M : IMEXMDRKMethod s) (i : Fin s) :
    M.rVec i = 1 - ∑ j : Fin s, (M.P i j + M.W i j) := by
  simp only [rVec, R, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.sub_apply,
    Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_add_distrib]
  ring

/-- For an IMEX MDRK method, `1 - M.P - M.W` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_P_sub_W (M : IMEXMDRKMethod s) : IsUnit (1 - M.P - M.W) := by
  rw [sub_sub]
  refine isUnit_one_sub_of_isStrictlyLower (Matrix.isStrictlyLower_iff.mpr fun i j hij ↦ ?_)
  obtain ⟨hP, hW⟩ := M.PW_strictLower i j hij
  simp [hP, hW]

/-- SSP sign and positivity requirements (`0 < r, R e ≥ 0, P ≥ 0, W ≥ 0, d ≥ 0, ddot ≤ 0`). -/
def isValidCoeffs (M : IMEXMDRKMethod s) : Prop :=
  0 < M.r ∧
    (∀ i : Fin s, 0 ≤ M.rVec i) ∧
    (∀ i j : Fin s, 0 ≤ M.P i j) ∧
    (∀ i j : Fin s, 0 ≤ M.W i j) ∧
    (∀ i : Fin s, 0 ≤ M.d i) ∧
    (∀ i : Fin s, M.ddot i ≤ 0)

lemma isValidCoeffs_def (M : IMEXMDRKMethod s) :
    M.isValidCoeffs =
      (0 < M.r ∧
        (∀ i : Fin s, 0 ≤ M.rVec i) ∧
        (∀ i j : Fin s, 0 ≤ M.P i j) ∧
        (∀ i j : Fin s, 0 ≤ M.W i j) ∧
        (∀ i : Fin s, 0 ≤ M.d i) ∧
        (∀ i : Fin s, M.ddot i ≤ 0)) := by rfl

@[simp, grind =] lemma isValidCoeffs_iff {M : IMEXMDRKMethod s} :
    M.isValidCoeffs ↔
      0 < M.r ∧
        (∀ i : Fin s, 0 ≤ M.rVec i) ∧
        (∀ i j : Fin s, 0 ≤ M.P i j) ∧
        (∀ i j : Fin s, 0 ≤ M.W i j) ∧
        (∀ i : Fin s, 0 ≤ M.d i) ∧
        (∀ i : Fin s, M.ddot i ≤ 0) := Iff.rfl

/-- Asymptotic-preserving condition `d_i + ddot_i > 0` for each stage `i`. -/
def IsAsymptoticPreservingCoeffs (M : IMEXMDRKMethod s) : Prop :=
  ∀ i : Fin s, 0 < M.d i + M.ddot i

lemma isAsymptoticPreservingCoeffs_def (M : IMEXMDRKMethod s) :
    M.IsAsymptoticPreservingCoeffs = (∀ i : Fin s, 0 < M.d i + M.ddot i) := by rfl

@[simp, grind =] lemma isAsymptoticPreservingCoeffs_iff {M : IMEXMDRKMethod s} :
    M.IsAsymptoticPreservingCoeffs ↔ ∀ i : Fin s, 0 < M.d i + M.ddot i := Iff.rfl

end BasicAPI

section StageEquations
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stage and step relation for an `IMEXMDRKMethod s` applied to `(Fex, Fim, Fimdot)` with step
`dt` from `u0` producing stages `y` and `u1 = y (lastIdx s)`. -/
def IsStageSolution (M : IMEXMDRKMethod s) [NeZero s] (Fex Fim Fimdot : E → E) (dt : ℝ)
    (u0 : E) (y : Fin s → E) (u1 : E) : Prop :=
  (∀ i : Fin s,
    y i = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
      ∑ j : Fin s, M.W i j • (y j + (dt / M.r) • Fex (y j)) +
      (dt * M.d i) • Fim (y i) + (dt ^ 2 * M.ddot i) • Fimdot (y i)) ∧
    u1 = y (lastIdx s)

lemma isStageSolution_def (M : IMEXMDRKMethod s) [NeZero s] (Fex Fim Fimdot : E → E)
    (dt : ℝ) (u0 : E) (y : Fin s → E) (u1 : E) :
    M.IsStageSolution Fex Fim Fimdot dt u0 y u1 =
      ((∀ i : Fin s,
        y i = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
          ∑ j : Fin s, M.W i j • (y j + (dt / M.r) • Fex (y j)) +
          (dt * M.d i) • Fim (y i) + (dt ^ 2 * M.ddot i) • Fimdot (y i)) ∧
        u1 = y (lastIdx s)) := by rfl

@[simp, grind =] lemma isStageSolution_iff {M : IMEXMDRKMethod s} [NeZero s]
    {Fex Fim Fimdot : E → E} {dt : ℝ} {u0 : E} {y : Fin s → E} {u1 : E} :
    M.IsStageSolution Fex Fim Fimdot dt u0 y u1 ↔
      (∀ i : Fin s,
        y i = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
          ∑ j : Fin s, M.W i j • (y j + (dt / M.r) • Fex (y j)) +
          (dt * M.d i) • Fim (y i) + (dt ^ 2 * M.ddot i) • Fimdot (y i)) ∧
        u1 = y (lastIdx s) := Iff.rfl

end StageEquations

section ButcherConversion
variable {s : ℕ}

/-- Explicit Butcher matrix `Â = (1 / r) (I - P - W)⁻¹ W`. -/
noncomputable def Ahat (M : IMEXMDRKMethod s) : Matrix (Fin s) (Fin s) ℝ :=
  (1 / M.r) • ((1 - M.P - M.W)⁻¹ * M.W)

/-- Implicit first-derivative Butcher matrix `A = (I - P - W)⁻¹ diag(d)`. -/
noncomputable def A (M : IMEXMDRKMethod s) : Matrix (Fin s) (Fin s) ℝ :=
  (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.d

/-- Implicit second-derivative Butcher matrix `Adot = (I - P - W)⁻¹ diag(ddot)`. -/
noncomputable def Adot (M : IMEXMDRKMethod s) : Matrix (Fin s) (Fin s) ℝ :=
  (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.ddot

/-- Explicit Butcher weight vector `b̂` (last row of `Â`). -/
noncomputable def bhat (M : IMEXMDRKMethod s) [NeZero s] (j : Fin s) : ℝ :=
  M.Ahat (lastIdx s) j

/-- Implicit first-derivative Butcher weight vector `b` (last row of `A`). -/
noncomputable def b (M : IMEXMDRKMethod s) [NeZero s] (j : Fin s) : ℝ :=
  M.A (lastIdx s) j

/-- Implicit second-derivative Butcher weight vector `bdot` (last row of `Adot`). -/
noncomputable def bdot (M : IMEXMDRKMethod s) [NeZero s] (j : Fin s) : ℝ :=
  M.Adot (lastIdx s) j

/-- Explicit abscissas `ĉ = Â *ᵥ 1`. -/
noncomputable def chat (M : IMEXMDRKMethod s) : Fin s → ℝ := M.Ahat *ᵥ 1

/-- Implicit first-derivative abscissas `c = A *ᵥ 1`. -/
noncomputable def c (M : IMEXMDRKMethod s) : Fin s → ℝ := M.A *ᵥ 1

/-- Implicit second-derivative abscissas `cdot = Adot *ᵥ 1`. -/
noncomputable def cdot (M : IMEXMDRKMethod s) : Fin s → ℝ := M.Adot *ᵥ 1

lemma Ahat_def (M : IMEXMDRKMethod s) :
    M.Ahat = (1 / M.r) • ((1 - M.P - M.W)⁻¹ * M.W) := by rfl
lemma A_def (M : IMEXMDRKMethod s) :
    M.A = (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.d := by rfl
lemma Adot_def (M : IMEXMDRKMethod s) :
    M.Adot = (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.ddot := by rfl
lemma bhat_def (M : IMEXMDRKMethod s) [NeZero s] : M.bhat = fun j ↦ M.Ahat (lastIdx s) j := by rfl
lemma b_def (M : IMEXMDRKMethod s) [NeZero s] : M.b = fun j ↦ M.A (lastIdx s) j := by rfl
lemma bdot_def (M : IMEXMDRKMethod s) [NeZero s] : M.bdot = fun j ↦ M.Adot (lastIdx s) j := by rfl
lemma chat_def (M : IMEXMDRKMethod s) : M.chat = M.Ahat *ᵥ 1 := by rfl
lemma c_def (M : IMEXMDRKMethod s) : M.c = M.A *ᵥ 1 := by rfl
lemma cdot_def (M : IMEXMDRKMethod s) : M.cdot = M.Adot *ᵥ 1 := by rfl

/-- Project an `IMEXMDRKMethod` (for `s ≥ 1`) onto the first-derivative `IMEXButcherTableau`
`⟨⟨A, b, c⟩, ⟨Â, b̂, ĉ⟩⟩` from `PaperLib`. -/
noncomputable def toIMEXButcherTableau (M : IMEXMDRKMethod s) [NeZero s] :
    IMEXButcherTableau s where
  implicit := ⟨M.A, M.b, M.c⟩
  explicit := ⟨M.Ahat, M.bhat, M.chat⟩

@[simp, grind =] lemma toIMEXButcherTableau_implicit (M : IMEXMDRKMethod s) [NeZero s] :
    M.toIMEXButcherTableau.implicit = ⟨M.A, M.b, M.c⟩ := by rfl

@[simp, grind =] lemma toIMEXButcherTableau_explicit (M : IMEXMDRKMethod s) [NeZero s] :
    M.toIMEXButcherTableau.explicit = ⟨M.Ahat, M.bhat, M.chat⟩ := by rfl

/-- First-order IMEX-MDRK conditions (`p ≥ 1`). -/
def IsOrderOne (M : IMEXMDRKMethod s) [NeZero s] : Prop :=
  M.b ⬝ᵥ 1 = 1 ∧ M.bhat ⬝ᵥ 1 = 1

lemma isOrderOne_def (M : IMEXMDRKMethod s) [NeZero s] :
    M.IsOrderOne = (M.b ⬝ᵥ 1 = 1 ∧ M.bhat ⬝ᵥ 1 = 1) := by rfl

@[simp, grind =] lemma isOrderOne_iff {M : IMEXMDRKMethod s} [NeZero s] :
    M.IsOrderOne ↔ M.b ⬝ᵥ 1 = 1 ∧ M.bhat ⬝ᵥ 1 = 1 := Iff.rfl

/-- Compatibility between `IMEXMDRKMethod.IsOrderOne` and `IMEXButcherTableau.IsIMEXOrderOne`. -/
theorem isOrderOne_iff_toIMEXButcherTableau (M : IMEXMDRKMethod s) [NeZero s] :
    M.IsOrderOne ↔ M.toIMEXButcherTableau.IsIMEXOrderOne := by
  simp only [isOrderOne_iff, IMEXButcherTableau.isIMEXOrderOne_iff, ButcherTableau.isOrderOne_iff,
    toIMEXButcherTableau_implicit, toIMEXButcherTableau_explicit, dotProduct, Pi.one_apply, mul_one]

/-- List of the 6 signed order-2 algebraic condition residuals (`lhs - rhs`) of an
`IMEXMDRKMethod`. -/
noncomputable def imexOrderTwoResiduals (M : IMEXMDRKMethod s) [NeZero s] : List ℝ :=
  [ M.b ⬝ᵥ 1 - 1,
    M.bhat ⬝ᵥ 1 - 1,
    M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 - 1 / 2,
    M.b ⬝ᵥ M.chat - 1 / 2,
    M.bhat ⬝ᵥ M.c - 1 / 2,
    M.bhat ⬝ᵥ M.chat - 1 / 2 ]

/-- Exact order-2 IMEX-MDRK conditions (`p ≥ 2`). -/
def IsOrderTwo (M : IMEXMDRKMethod s) [NeZero s] : Prop :=
  M.IsOrderOne ∧
    M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 = 1 / 2 ∧
    M.b ⬝ᵥ M.chat = 1 / 2 ∧
    M.bhat ⬝ᵥ M.c = 1 / 2 ∧
    M.bhat ⬝ᵥ M.chat = 1 / 2

lemma isOrderTwo_def (M : IMEXMDRKMethod s) [NeZero s] :
    M.IsOrderTwo = (M.IsOrderOne ∧
      M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 = 1 / 2 ∧
      M.b ⬝ᵥ M.chat = 1 / 2 ∧
      M.bhat ⬝ᵥ M.c = 1 / 2 ∧
      M.bhat ⬝ᵥ M.chat = 1 / 2) := by rfl

@[simp, grind =] lemma isOrderTwo_iff {M : IMEXMDRKMethod s} [NeZero s] :
    M.IsOrderTwo ↔ M.IsOrderOne ∧
      M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 = 1 / 2 ∧
      M.b ⬝ᵥ M.chat = 1 / 2 ∧
      M.bhat ⬝ᵥ M.c = 1 / 2 ∧
      M.bhat ⬝ᵥ M.chat = 1 / 2 := Iff.rfl

lemma imexOrderTwoResiduals_def (M : IMEXMDRKMethod s) [NeZero s] :
    M.imexOrderTwoResiduals =
      [ M.b ⬝ᵥ 1 - 1,
        M.bhat ⬝ᵥ 1 - 1,
        M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 - 1 / 2,
        M.b ⬝ᵥ M.chat - 1 / 2,
        M.bhat ⬝ᵥ M.c - 1 / 2,
        M.bhat ⬝ᵥ M.chat - 1 / 2 ] := by rfl

/-- Maximum absolute residual over all 6 order-1 and order-2 IMEX-MDRK conditions. -/
noncomputable def imexOrderTwoMaxResidual (M : IMEXMDRKMethod s) [NeZero s] : ℝ :=
  (M.imexOrderTwoResiduals).foldr (fun x acc ↦ max |x| acc) 0

lemma imexOrderTwoMaxResidual_def (M : IMEXMDRKMethod s) [NeZero s] :
    M.imexOrderTwoMaxResidual =
      (M.imexOrderTwoResiduals).foldr (fun x acc ↦ max |x| acc) 0 := by rfl

/-- Equivalence between `IMEXMDRKMethod.IsOrderTwo` and vanishing `imexOrderTwoMaxResidual`. -/
theorem isOrderTwo_iff_maxResidual_eq_zero (M : IMEXMDRKMethod s) [NeZero s] :
    M.IsOrderTwo ↔ M.imexOrderTwoMaxResidual = 0 := by
  rw [imexOrderTwoMaxResidual, foldr_max_abs_eq_zero_iff, imexOrderTwoResiduals]
  simp [isOrderTwo_iff, isOrderOne_iff, sub_eq_zero, and_assoc]

/-- List of the 14 signed cubic (`p = 3`) algebraic residuals (`lhs - rhs`) of an
`IMEXMDRKMethod`. -/
noncomputable def imexOrderThreeCubicResiduals (M : IMEXMDRKMethod s) [NeZero s] : List ℝ :=
  [ M.b ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.c + M.b ⬝ᵥ M.cdot - 1 / 6,
    M.b ⬝ᵥ (M.A *ᵥ M.chat) + M.bdot ⬝ᵥ M.chat - 1 / 6,
    M.b ⬝ᵥ (M.Ahat *ᵥ M.c) - 1 / 6,
    M.b ⬝ᵥ (M.Ahat *ᵥ M.chat) - 1 / 6,
    M.bhat ⬝ᵥ (M.A *ᵥ M.c) + M.bhat ⬝ᵥ M.cdot - 1 / 6,
    M.bhat ⬝ᵥ (M.A *ᵥ M.chat) - 1 / 6,
    M.bhat ⬝ᵥ (M.Ahat *ᵥ M.c) - 1 / 6,
    M.bhat ⬝ᵥ (M.Ahat *ᵥ M.chat) - 1 / 6,
    M.b ⬝ᵥ (M.c * M.c) + 2 * (M.bdot ⬝ᵥ M.c) - 1 / 3,
    M.b ⬝ᵥ (M.c * M.chat) + M.bdot ⬝ᵥ M.chat - 1 / 3,
    M.b ⬝ᵥ (M.chat * M.chat) - 1 / 3,
    M.bhat ⬝ᵥ (M.c * M.c) - 1 / 3,
    M.bhat ⬝ᵥ (M.c * M.chat) - 1 / 3,
    M.bhat ⬝ᵥ (M.chat * M.chat) - 1 / 3 ]

lemma imexOrderThreeCubicResiduals_def (M : IMEXMDRKMethod s) [NeZero s] :
    M.imexOrderThreeCubicResiduals =
      [ M.b ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.c + M.b ⬝ᵥ M.cdot - 1 / 6,
        M.b ⬝ᵥ (M.A *ᵥ M.chat) + M.bdot ⬝ᵥ M.chat - 1 / 6,
        M.b ⬝ᵥ (M.Ahat *ᵥ M.c) - 1 / 6,
        M.b ⬝ᵥ (M.Ahat *ᵥ M.chat) - 1 / 6,
        M.bhat ⬝ᵥ (M.A *ᵥ M.c) + M.bhat ⬝ᵥ M.cdot - 1 / 6,
        M.bhat ⬝ᵥ (M.A *ᵥ M.chat) - 1 / 6,
        M.bhat ⬝ᵥ (M.Ahat *ᵥ M.c) - 1 / 6,
        M.bhat ⬝ᵥ (M.Ahat *ᵥ M.chat) - 1 / 6,
        M.b ⬝ᵥ (M.c * M.c) + 2 * (M.bdot ⬝ᵥ M.c) - 1 / 3,
        M.b ⬝ᵥ (M.c * M.chat) + M.bdot ⬝ᵥ M.chat - 1 / 3,
        M.b ⬝ᵥ (M.chat * M.chat) - 1 / 3,
        M.bhat ⬝ᵥ (M.c * M.c) - 1 / 3,
        M.bhat ⬝ᵥ (M.c * M.chat) - 1 / 3,
        M.bhat ⬝ᵥ (M.chat * M.chat) - 1 / 3 ] := by rfl

/-- Exact order-3 IMEX-MDRK conditions (`p ≥ 3`). -/
def IsOrderThree (M : IMEXMDRKMethod s) [NeZero s] : Prop :=
  M.IsOrderTwo ∧
    M.b ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.c + M.b ⬝ᵥ M.cdot = 1 / 6 ∧
    M.b ⬝ᵥ (M.A *ᵥ M.chat) + M.bdot ⬝ᵥ M.chat = 1 / 6 ∧
    M.b ⬝ᵥ (M.Ahat *ᵥ M.c) = 1 / 6 ∧
    M.b ⬝ᵥ (M.Ahat *ᵥ M.chat) = 1 / 6 ∧
    M.bhat ⬝ᵥ (M.A *ᵥ M.c) + M.bhat ⬝ᵥ M.cdot = 1 / 6 ∧
    M.bhat ⬝ᵥ (M.A *ᵥ M.chat) = 1 / 6 ∧
    M.bhat ⬝ᵥ (M.Ahat *ᵥ M.c) = 1 / 6 ∧
    M.bhat ⬝ᵥ (M.Ahat *ᵥ M.chat) = 1 / 6 ∧
    M.b ⬝ᵥ (M.c * M.c) + 2 * (M.bdot ⬝ᵥ M.c) = 1 / 3 ∧
    M.b ⬝ᵥ (M.c * M.chat) + M.bdot ⬝ᵥ M.chat = 1 / 3 ∧
    M.b ⬝ᵥ (M.chat * M.chat) = 1 / 3 ∧
    M.bhat ⬝ᵥ (M.c * M.c) = 1 / 3 ∧
    M.bhat ⬝ᵥ (M.c * M.chat) = 1 / 3 ∧
    M.bhat ⬝ᵥ (M.chat * M.chat) = 1 / 3

lemma isOrderThree_def (M : IMEXMDRKMethod s) [NeZero s] :
    M.IsOrderThree = (M.IsOrderTwo ∧
      M.b ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.c + M.b ⬝ᵥ M.cdot = 1 / 6 ∧
      M.b ⬝ᵥ (M.A *ᵥ M.chat) + M.bdot ⬝ᵥ M.chat = 1 / 6 ∧
      M.b ⬝ᵥ (M.Ahat *ᵥ M.c) = 1 / 6 ∧
      M.b ⬝ᵥ (M.Ahat *ᵥ M.chat) = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.A *ᵥ M.c) + M.bhat ⬝ᵥ M.cdot = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.A *ᵥ M.chat) = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.Ahat *ᵥ M.c) = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.Ahat *ᵥ M.chat) = 1 / 6 ∧
      M.b ⬝ᵥ (M.c * M.c) + 2 * (M.bdot ⬝ᵥ M.c) = 1 / 3 ∧
      M.b ⬝ᵥ (M.c * M.chat) + M.bdot ⬝ᵥ M.chat = 1 / 3 ∧
      M.b ⬝ᵥ (M.chat * M.chat) = 1 / 3 ∧
      M.bhat ⬝ᵥ (M.c * M.c) = 1 / 3 ∧
      M.bhat ⬝ᵥ (M.c * M.chat) = 1 / 3 ∧
      M.bhat ⬝ᵥ (M.chat * M.chat) = 1 / 3) := by rfl

@[simp, grind =] lemma isOrderThree_iff {M : IMEXMDRKMethod s} [NeZero s] :
    M.IsOrderThree ↔ M.IsOrderTwo ∧
      M.b ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.c + M.b ⬝ᵥ M.cdot = 1 / 6 ∧
      M.b ⬝ᵥ (M.A *ᵥ M.chat) + M.bdot ⬝ᵥ M.chat = 1 / 6 ∧
      M.b ⬝ᵥ (M.Ahat *ᵥ M.c) = 1 / 6 ∧
      M.b ⬝ᵥ (M.Ahat *ᵥ M.chat) = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.A *ᵥ M.c) + M.bhat ⬝ᵥ M.cdot = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.A *ᵥ M.chat) = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.Ahat *ᵥ M.c) = 1 / 6 ∧
      M.bhat ⬝ᵥ (M.Ahat *ᵥ M.chat) = 1 / 6 ∧
      M.b ⬝ᵥ (M.c * M.c) + 2 * (M.bdot ⬝ᵥ M.c) = 1 / 3 ∧
      M.b ⬝ᵥ (M.c * M.chat) + M.bdot ⬝ᵥ M.chat = 1 / 3 ∧
      M.b ⬝ᵥ (M.chat * M.chat) = 1 / 3 ∧
      M.bhat ⬝ᵥ (M.c * M.c) = 1 / 3 ∧
      M.bhat ⬝ᵥ (M.c * M.chat) = 1 / 3 ∧
      M.bhat ⬝ᵥ (M.chat * M.chat) = 1 / 3 := Iff.rfl

/-- Maximum absolute residual over all 20 order-3 IMEX-MDRK conditions (`p = 1, 2, 3`). -/
noncomputable def imexOrderThreeMaxResidual (M : IMEXMDRKMethod s) [NeZero s] : ℝ :=
  (M.imexOrderTwoResiduals ++ M.imexOrderThreeCubicResiduals).foldr (fun x acc ↦ max |x| acc) 0

lemma imexOrderThreeMaxResidual_def (M : IMEXMDRKMethod s) [NeZero s] :
    M.imexOrderThreeMaxResidual =
      (M.imexOrderTwoResiduals ++ M.imexOrderThreeCubicResiduals).foldr
        (fun x acc ↦ max |x| acc) 0 := by rfl

/-- Equivalence between `IMEXMDRKMethod.IsOrderThree` and vanishing `imexOrderThreeMaxResidual`. -/
theorem isOrderThree_iff_maxResidual_eq_zero (M : IMEXMDRKMethod s) [NeZero s] :
    M.IsOrderThree ↔ M.imexOrderThreeMaxResidual = 0 := by
  have h2 : M.IsOrderTwo ↔ (M.imexOrderTwoResiduals).foldr (fun x acc ↦ max |x| acc) 0 = 0 :=
    isOrderTwo_iff_maxResidual_eq_zero M
  rw [imexOrderThreeMaxResidual, foldr_max_abs_eq_zero_iff]
  simp only [List.mem_append, or_imp, forall_and]
  rw [← foldr_max_abs_eq_zero_iff, ← foldr_max_abs_eq_zero_iff, ← h2]
  rw [foldr_max_abs_eq_zero_iff, imexOrderThreeCubicResiduals]
  simp [IsOrderThree, sub_eq_zero, and_assoc]

attribute [irreducible] imexOrderThreeMaxResidual

end ButcherConversion

end IMEXMDRKMethod

/-! ### Part 3: Two-Derivative IMEX General Linear Methods (`IMEXGLMMethod`) -/

/-- A `k`-step `s`-stage two-derivative IMEX general linear method in Shu–Osher form
(`Y = R U + P Y + W (Y + (Δt / r) F_{ex}(Y)) + Δt diag(d) F_{im}(Y) +
Δt^2 diag(ddot) \dot{F}_{im}(Y)`, `u^{n+1} = Γ U + Q Y + V (Y + (Δt / r) F_{ex}(Y))`). -/
@[ext]
structure IMEXGLMMethod (k s : ℕ) where
  /-- Explicit SSP parameter `r > 0`. -/
  r : ℝ
  /-- `s × k` prior-step stage weight matrix `R`. -/
  R : Matrix (Fin s) (Fin k) ℝ
  /-- `s × s` strictly lower-triangular stage-mixing matrix `P`. -/
  P : Matrix (Fin s) (Fin s) ℝ
  /-- `s × s` strictly lower-triangular explicit-FE stage matrix `W`. -/
  W : Matrix (Fin s) (Fin s) ℝ
  /-- Proof that `P` and `W` are strictly lower triangular (`i ≤ j → P i j = 0 ∧ W i j = 0`). -/
  PW_strictLower : ∀ i j : Fin s, i ≤ j → P i j = 0 ∧ W i j = 0
  /-- Diagonal implicit first-derivative coefficients `d_i = d_{ii}`. -/
  d : Fin s → ℝ
  /-- Diagonal implicit second-derivative coefficients `ddot_i = ddot_{ii}`. -/
  ddot : Fin s → ℝ
  /-- `k`-vector `Γ` of prior-step weights in the final update `u^{n+1}`. -/
  Gamma : Fin k → ℝ
  /-- `s`-vector `Q` of stage weights in the final update `u^{n+1}`. -/
  Q : Fin s → ℝ
  /-- `s`-vector `V` of forward-Euler stage weights in the final update `u^{n+1}`. -/
  V : Fin s → ℝ

namespace IMEXGLMMethod

section BasicAPI
variable {k s : ℕ}

/-- For an IMEX GLM, `1 - M.P - M.W` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_P_sub_W (M : IMEXGLMMethod k s) : IsUnit (1 - M.P - M.W) := by
  rw [sub_sub]
  refine isUnit_one_sub_of_isStrictlyLower (Matrix.isStrictlyLower_iff.mpr fun i j hij ↦ ?_)
  obtain ⟨hP, hW⟩ := M.PW_strictLower i j hij
  simp [hP, hW]

/-- SSP non-negativity and sign conditions (`0 < r, R, P, W, d ≥ 0, ddot ≤ 0, Γ, Q, V ≥ 0`) for an
`IMEXGLMMethod`. -/
def isValidCoeffs (M : IMEXGLMMethod k s) : Prop :=
  0 < M.r ∧
    (∀ i : Fin s, ∀ l : Fin k, 0 ≤ M.R i l) ∧
    (∀ i j : Fin s, 0 ≤ M.P i j) ∧
    (∀ i j : Fin s, 0 ≤ M.W i j) ∧
    (∀ i : Fin s, 0 ≤ M.d i) ∧
    (∀ i : Fin s, M.ddot i ≤ 0) ∧
    (∀ l : Fin k, 0 ≤ M.Gamma l) ∧
    (∀ j : Fin s, 0 ≤ M.Q j) ∧
    (∀ j : Fin s, 0 ≤ M.V j)

lemma isValidCoeffs_def (M : IMEXGLMMethod k s) :
    M.isValidCoeffs =
      (0 < M.r ∧
        (∀ i : Fin s, ∀ l : Fin k, 0 ≤ M.R i l) ∧
        (∀ i j : Fin s, 0 ≤ M.P i j) ∧
        (∀ i j : Fin s, 0 ≤ M.W i j) ∧
        (∀ i : Fin s, 0 ≤ M.d i) ∧
        (∀ i : Fin s, M.ddot i ≤ 0) ∧
        (∀ l : Fin k, 0 ≤ M.Gamma l) ∧
        (∀ j : Fin s, 0 ≤ M.Q j) ∧
        (∀ j : Fin s, 0 ≤ M.V j)) := by rfl

@[simp, grind =] lemma isValidCoeffs_iff {M : IMEXGLMMethod k s} :
    M.isValidCoeffs ↔
      0 < M.r ∧
        (∀ i : Fin s, ∀ l : Fin k, 0 ≤ M.R i l) ∧
        (∀ i j : Fin s, 0 ≤ M.P i j) ∧
        (∀ i j : Fin s, 0 ≤ M.W i j) ∧
        (∀ i : Fin s, 0 ≤ M.d i) ∧
        (∀ i : Fin s, M.ddot i ≤ 0) ∧
        (∀ l : Fin k, 0 ≤ M.Gamma l) ∧
        (∀ j : Fin s, 0 ≤ M.Q j) ∧
        (∀ j : Fin s, 0 ≤ M.V j) := Iff.rfl

/-- Row-sum consistency (preconsistency) conditions for an IMEX GLM: every stage row satisfies
`∑_l R_{il} + ∑_j P_{ij} + ∑_j W_{ij} = 1` and the readout satisfies
`∑_l Γ_l + ∑_j Q_j + ∑_j V_j = 1`. -/
def hasConsistentRows (M : IMEXGLMMethod k s) : Prop :=
  (∀ i : Fin s, (∑ l : Fin k, M.R i l) + (∑ j : Fin s, M.P i j) +
      (∑ j : Fin s, M.W i j) = 1) ∧
    ((∑ l : Fin k, M.Gamma l) + (∑ j : Fin s, M.Q j) + (∑ j : Fin s, M.V j) = 1)

lemma hasConsistentRows_def (M : IMEXGLMMethod k s) :
    M.hasConsistentRows =
      ((∀ i : Fin s, (∑ l : Fin k, M.R i l) + (∑ j : Fin s, M.P i j) +
          (∑ j : Fin s, M.W i j) = 1) ∧
        ((∑ l : Fin k, M.Gamma l) + (∑ j : Fin s, M.Q j) + (∑ j : Fin s, M.V j) = 1)) := by rfl

@[simp, grind =] lemma hasConsistentRows_iff {M : IMEXGLMMethod k s} :
    M.hasConsistentRows ↔
      (∀ i : Fin s, (∑ l : Fin k, M.R i l) + (∑ j : Fin s, M.P i j) +
          (∑ j : Fin s, M.W i j) = 1) ∧
        ((∑ l : Fin k, M.Gamma l) + (∑ j : Fin s, M.Q j) + (∑ j : Fin s, M.V j) = 1) := Iff.rfl

end BasicAPI

section StageEquations
variable {k s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stage and step relation for a `k`-step `s`-stage IMEX GLM `M` given prior steps `U : Fin k → E`
(representing `u^{n + l + 1 - k}` for `l : Fin k`). -/
def IsStageSolution (M : IMEXGLMMethod k s) (Fex Fim Fimdot : E → E) (dt : ℝ) (U : Fin k → E)
    (Y : Fin s → E) (u1 : E) : Prop :=
  (∀ i : Fin s,
    Y i = (∑ l : Fin k, M.R i l • U l) +
      (∑ j : Fin s, M.P i j • Y j) +
      (∑ j : Fin s, M.W i j • (Y j + (dt / M.r) • Fex (Y j))) +
      (dt * M.d i) • Fim (Y i) + (dt ^ 2 * M.ddot i) • Fimdot (Y i)) ∧
    u1 = (∑ l : Fin k, M.Gamma l • U l) +
      (∑ j : Fin s, M.Q j • Y j) +
      (∑ j : Fin s, M.V j • (Y j + (dt / M.r) • Fex (Y j)))

lemma isStageSolution_def (M : IMEXGLMMethod k s) (Fex Fim Fimdot : E → E) (dt : ℝ)
    (U : Fin k → E) (Y : Fin s → E) (u1 : E) :
    M.IsStageSolution Fex Fim Fimdot dt U Y u1 =
      ((∀ i : Fin s,
        Y i = (∑ l : Fin k, M.R i l • U l) +
          (∑ j : Fin s, M.P i j • Y j) +
          (∑ j : Fin s, M.W i j • (Y j + (dt / M.r) • Fex (Y j))) +
          (dt * M.d i) • Fim (Y i) + (dt ^ 2 * M.ddot i) • Fimdot (Y i)) ∧
        u1 = (∑ l : Fin k, M.Gamma l • U l) +
          (∑ j : Fin s, M.Q j • Y j) +
          (∑ j : Fin s, M.V j • (Y j + (dt / M.r) • Fex (Y j)))) := by rfl

@[simp, grind =] lemma isStageSolution_iff {M : IMEXGLMMethod k s} {Fex Fim Fimdot : E → E}
    {dt : ℝ} {U : Fin k → E} {Y : Fin s → E} {u1 : E} :
    M.IsStageSolution Fex Fim Fimdot dt U Y u1 ↔
      (∀ i : Fin s,
        Y i = (∑ l : Fin k, M.R i l • U l) +
          (∑ j : Fin s, M.P i j • Y j) +
          (∑ j : Fin s, M.W i j • (Y j + (dt / M.r) • Fex (Y j))) +
          (dt * M.d i) • Fim (Y i) + (dt ^ 2 * M.ddot i) • Fimdot (Y i)) ∧
        u1 = (∑ l : Fin k, M.Gamma l • U l) +
          (∑ j : Fin s, M.Q j • Y j) +
          (∑ j : Fin s, M.V j • (Y j + (dt / M.r) • Fex (Y j))) := Iff.rfl

end StageEquations

section OrderConditions
variable {k s : ℕ}

/-- Offset vector `ℓ = [1 - k, 2 - k, ..., 0] : Fin k → ℝ` (`ℓ_l = l + 1 - k` for `0 ≤ l < k`). -/
def ellVec (k : ℕ) (l : Fin k) : ℝ := (l.1 : ℝ) + 1 - (k : ℝ)

lemma ellVec_def (k : ℕ) : ellVec k = fun l : Fin k ↦ (l.1 : ℝ) + 1 - (k : ℝ) := by rfl

@[simp, grind =] lemma ellVec_apply (k : ℕ) (l : Fin k) :
    ellVec k l = (l.1 : ℝ) + 1 - (k : ℝ) := by rfl

/-- Converted prior-step stage matrix `T = (I - P - W)⁻¹ R`. -/
noncomputable def Tmat (M : IMEXGLMMethod k s) : Matrix (Fin s) (Fin k) ℝ :=
  (1 - M.P - M.W)⁻¹ * M.R

/-- Converted explicit stage matrix `Â = (1 / r) (I - P - W)⁻¹ W`. -/
noncomputable def Ahat (M : IMEXGLMMethod k s) : Matrix (Fin s) (Fin s) ℝ :=
  (1 / M.r) • ((1 - M.P - M.W)⁻¹ * M.W)

/-- Converted implicit first-derivative stage matrix `A = (I - P - W)⁻¹ diag(d)`. -/
noncomputable def A (M : IMEXGLMMethod k s) : Matrix (Fin s) (Fin s) ℝ :=
  (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.d

/-- Converted implicit second-derivative stage matrix `Adot = (I - P - W)⁻¹ diag(ddot)`. -/
noncomputable def Adot (M : IMEXGLMMethod k s) : Matrix (Fin s) (Fin s) ℝ :=
  (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.ddot

/-- Converted prior-step readout weights `θ = Γ + (Q + V) (I - P - W)⁻¹ R`. -/
noncomputable def theta (M : IMEXGLMMethod k s) : Fin k → ℝ :=
  M.Gamma + (M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * M.R)

/-- Converted explicit readout weights `b̂ = (1 / r) ((Q + V) (I - P - W)⁻¹ W + V)`. -/
noncomputable def bhat (M : IMEXGLMMethod k s) : Fin s → ℝ :=
  (1 / M.r) • ((M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * M.W) + M.V)

/-- Converted implicit first-derivative readout weights `b = (Q + V) (I - P - W)⁻¹ diag(d)`. -/
noncomputable def b (M : IMEXGLMMethod k s) : Fin s → ℝ :=
  (M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * Matrix.diagonal M.d)

/-- Converted implicit second-derivative readout weights
`bdot = (Q + V) (I - P - W)⁻¹ diag(ddot)`. -/
noncomputable def bdot (M : IMEXGLMMethod k s) : Fin s → ℝ :=
  (M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * Matrix.diagonal M.ddot)

lemma Tmat_def (M : IMEXGLMMethod k s) : M.Tmat = (1 - M.P - M.W)⁻¹ * M.R := by rfl
lemma Ahat_def (M : IMEXGLMMethod k s) :
    M.Ahat = (1 / M.r) • ((1 - M.P - M.W)⁻¹ * M.W) := by rfl
lemma A_def (M : IMEXGLMMethod k s) : M.A = (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.d := by rfl
lemma Adot_def (M : IMEXGLMMethod k s) :
    M.Adot = (1 - M.P - M.W)⁻¹ * Matrix.diagonal M.ddot := by rfl
lemma theta_def (M : IMEXGLMMethod k s) :
    M.theta = M.Gamma + (M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * M.R) := by rfl
lemma bhat_def (M : IMEXGLMMethod k s) :
    M.bhat = (1 / M.r) • ((M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * M.W) + M.V) := by rfl
lemma b_def (M : IMEXGLMMethod k s) :
    M.b = (M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * Matrix.diagonal M.d) := by rfl
lemma bdot_def (M : IMEXGLMMethod k s) :
    M.bdot = (M.Q + M.V) ᵥ* ((1 - M.P - M.W)⁻¹ * Matrix.diagonal M.ddot) := by rfl

/-- First-order IMEX-GLM conditions (`p = 1`): `θ · ℓ + b̂ · 1 = 1` and `θ · ℓ + b · 1 = 1`. -/
def IsOrderOne (M : IMEXGLMMethod k s) : Prop :=
  M.theta ⬝ᵥ ellVec k + M.bhat ⬝ᵥ 1 = 1 ∧ M.theta ⬝ᵥ ellVec k + M.b ⬝ᵥ 1 = 1

lemma isOrderOne_def (M : IMEXGLMMethod k s) :
    M.IsOrderOne =
      (M.theta ⬝ᵥ ellVec k + M.bhat ⬝ᵥ 1 = 1 ∧ M.theta ⬝ᵥ ellVec k + M.b ⬝ᵥ 1 = 1) := by rfl

@[simp, grind =] lemma isOrderOne_iff {M : IMEXGLMMethod k s} :
    M.IsOrderOne ↔
      M.theta ⬝ᵥ ellVec k + M.bhat ⬝ᵥ 1 = 1 ∧ M.theta ⬝ᵥ ellVec k + M.b ⬝ᵥ 1 = 1 := Iff.rfl

/-- List of the 6 signed order-1 and order-2 GLM residuals (`lhs - rhs`). -/
noncomputable def glmOrderTwoResiduals (M : IMEXGLMMethod k s) : List ℝ :=
  let ℓ := ellVec k
  let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
  let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
  [ M.theta ⬝ᵥ ℓ + M.bhat ⬝ᵥ 1 - 1,
    M.theta ⬝ᵥ ℓ + M.b ⬝ᵥ 1 - 1,
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ chat - 1 / 2,
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ c - 1 / 2,
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ chat - 1 / 2,
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ c + M.bdot ⬝ᵥ 1 - 1 / 2 ]

lemma glmOrderTwoResiduals_def (M : IMEXGLMMethod k s) :
    M.glmOrderTwoResiduals =
      let ℓ := ellVec k
      let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
      let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
      [ M.theta ⬝ᵥ ℓ + M.bhat ⬝ᵥ 1 - 1,
        M.theta ⬝ᵥ ℓ + M.b ⬝ᵥ 1 - 1,
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ chat - 1 / 2,
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ c - 1 / 2,
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ chat - 1 / 2,
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ c + M.bdot ⬝ᵥ 1 - 1 / 2 ] := by rfl

/-- Exact order-2 IMEX-GLM conditions (`p ≤ 2`, excluding preconsistency `hasConsistentRows`). -/
def IsOrderTwo (M : IMEXGLMMethod k s) : Prop :=
  let ℓ := ellVec k
  let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
  let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
  M.IsOrderOne ∧
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ chat = 1 / 2 ∧
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ c = 1 / 2 ∧
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ chat = 1 / 2 ∧
    (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ c + M.bdot ⬝ᵥ 1 = 1 / 2

lemma isOrderTwo_def (M : IMEXGLMMethod k s) :
    M.IsOrderTwo =
      (let ℓ := ellVec k
      let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
      let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
      M.IsOrderOne ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ chat = 1 / 2 ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ c = 1 / 2 ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ chat = 1 / 2 ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ c + M.bdot ⬝ᵥ 1 = 1 / 2) := by rfl

@[simp, grind =] lemma isOrderTwo_iff {M : IMEXGLMMethod k s} :
    M.IsOrderTwo ↔
      let ℓ := ellVec k
      let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
      let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
      M.IsOrderOne ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ chat = 1 / 2 ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.bhat ⬝ᵥ c = 1 / 2 ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ chat = 1 / 2 ∧
        (1 / 2) * (M.theta ⬝ᵥ (ℓ ^ 2)) + M.b ⬝ᵥ c + M.bdot ⬝ᵥ 1 = 1 / 2 := Iff.rfl

/-- Maximum absolute residual over the 6 order-1 and order-2 IMEX-GLM conditions. -/
noncomputable def glmOrderTwoMaxResidual (M : IMEXGLMMethod k s) : ℝ :=
  (M.glmOrderTwoResiduals).foldr (fun x acc ↦ max |x| acc) 0

lemma glmOrderTwoMaxResidual_def (M : IMEXGLMMethod k s) :
    M.glmOrderTwoMaxResidual =
      (M.glmOrderTwoResiduals).foldr (fun x acc ↦ max |x| acc) 0 := by rfl

/-- Equivalence between `IMEXGLMMethod.IsOrderTwo` and vanishing maximum residual. -/
theorem isOrderTwo_iff_maxResidual_eq_zero (M : IMEXGLMMethod k s) :
    M.IsOrderTwo ↔ M.glmOrderTwoMaxResidual = 0 := by
  rw [glmOrderTwoMaxResidual, foldr_max_abs_eq_zero_iff, glmOrderTwoResiduals]
  simp [IsOrderTwo, isOrderOne_iff, sub_eq_zero, and_assoc]

/-- List of the 14 signed cubic (`p = 3`) IMEX-GLM residuals (`lhs - rhs`). -/
noncomputable def glmOrderThreeCubicResiduals (M : IMEXGLMMethod k s) : List ℝ :=
  let ℓ := ellVec k
  let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
  let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
  let t2 := (1 / 2 : ℝ) • (M.Tmat *ᵥ (ℓ ^ 2))
  let cdot := M.Adot *ᵥ 1
  [ (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ chat) - 1 / 6,
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ c) - 1 / 6,
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ chat) - 1 / 6,
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ c + cdot) - 1 / 6,
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ chat) - 1 / 6,
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ c) - 1 / 6,
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ chat) + M.bdot ⬝ᵥ chat - 1 / 6,
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ c + cdot) + M.bdot ⬝ᵥ c - 1 / 6,
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * chat) - 1 / 3,
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * c) - 1 / 3,
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (c * c) - 1 / 3,
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (chat * chat) - 1 / 3,
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * chat) + M.bdot ⬝ᵥ chat - 1 / 3,
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * c) + 2 * (M.bdot ⬝ᵥ c) - 1 / 3 ]

lemma glmOrderThreeCubicResiduals_def (M : IMEXGLMMethod k s) :
    M.glmOrderThreeCubicResiduals =
      let ℓ := ellVec k
      let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
      let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
      let t2 := (1 / 2 : ℝ) • (M.Tmat *ᵥ (ℓ ^ 2))
      let cdot := M.Adot *ᵥ 1
      [ (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ chat) - 1 / 6,
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ c) - 1 / 6,
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ chat) - 1 / 6,
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ c + cdot) - 1 / 6,
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ chat) - 1 / 6,
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ c) - 1 / 6,
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ chat) + M.bdot ⬝ᵥ chat - 1 / 6,
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ c + cdot) + M.bdot ⬝ᵥ c - 1 / 6,
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * chat) - 1 / 3,
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * c) - 1 / 3,
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (c * c) - 1 / 3,
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (chat * chat) - 1 / 3,
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * chat) + M.bdot ⬝ᵥ chat - 1 / 3,
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * c) + 2 * (M.bdot ⬝ᵥ c) - 1 / 3 ] := by rfl

/-- Exact order-3 IMEX-GLM conditions (`p ≤ 3`, excluding preconsistency `hasConsistentRows`). -/
def IsOrderThree (M : IMEXGLMMethod k s) : Prop :=
  let ℓ := ellVec k
  let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
  let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
  let t2 := (1 / 2 : ℝ) • (M.Tmat *ᵥ (ℓ ^ 2))
  let cdot := M.Adot *ᵥ 1
  M.IsOrderTwo ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ chat) = 1 / 6 ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ c) = 1 / 6 ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ chat) = 1 / 6 ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ c + cdot) = 1 / 6 ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ chat) = 1 / 6 ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ c) = 1 / 6 ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ chat) + M.bdot ⬝ᵥ chat = 1 / 6 ∧
    (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ c + cdot) + M.bdot ⬝ᵥ c = 1 / 6 ∧
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * chat) = 1 / 3 ∧
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * c) = 1 / 3 ∧
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (c * c) = 1 / 3 ∧
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (chat * chat) = 1 / 3 ∧
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * chat) + M.bdot ⬝ᵥ chat = 1 / 3 ∧
    (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * c) + 2 * (M.bdot ⬝ᵥ c) = 1 / 3

lemma isOrderThree_def (M : IMEXGLMMethod k s) :
    M.IsOrderThree =
      (let ℓ := ellVec k
      let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
      let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
      let t2 := (1 / 2 : ℝ) • (M.Tmat *ᵥ (ℓ ^ 2))
      let cdot := M.Adot *ᵥ 1
      M.IsOrderTwo ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ chat) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ c) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ chat) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ c + cdot) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ chat) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ c) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ chat) + M.bdot ⬝ᵥ chat = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ c + cdot) + M.bdot ⬝ᵥ c = 1 / 6 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * chat) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * c) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (c * c) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (chat * chat) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * chat) + M.bdot ⬝ᵥ chat = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * c) + 2 * (M.bdot ⬝ᵥ c) = 1 / 3) := by rfl

@[simp, grind =] lemma isOrderThree_iff {M : IMEXGLMMethod k s} :
    M.IsOrderThree ↔
      let ℓ := ellVec k
      let chat := M.Tmat *ᵥ ℓ + M.Ahat *ᵥ 1
      let c := M.Tmat *ᵥ ℓ + M.A *ᵥ 1
      let t2 := (1 / 2 : ℝ) • (M.Tmat *ᵥ (ℓ ^ 2))
      let cdot := M.Adot *ᵥ 1
      M.IsOrderTwo ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ chat) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.Ahat *ᵥ c) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ chat) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (t2 + M.A *ᵥ c + cdot) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ chat) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.Ahat *ᵥ c) = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ chat) + M.bdot ⬝ᵥ chat = 1 / 6 ∧
        (1 / 6) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (t2 + M.A *ᵥ c + cdot) + M.bdot ⬝ᵥ c = 1 / 6 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * chat) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (chat * c) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.bhat ⬝ᵥ (c * c) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (chat * chat) = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * chat) + M.bdot ⬝ᵥ chat = 1 / 3 ∧
        (1 / 3) * (M.theta ⬝ᵥ (ℓ ^ 3)) + M.b ⬝ᵥ (c * c) + 2 * (M.bdot ⬝ᵥ c) = 1 / 3 := Iff.rfl

/-- Maximum absolute residual over all 20 order-3 IMEX-GLM conditions (`p = 1, 2, 3`). -/
noncomputable def glmOrderThreeMaxResidual (M : IMEXGLMMethod k s) : ℝ :=
  (M.glmOrderTwoResiduals ++ M.glmOrderThreeCubicResiduals).foldr (fun x acc ↦ max |x| acc) 0

lemma glmOrderThreeMaxResidual_def (M : IMEXGLMMethod k s) :
    M.glmOrderThreeMaxResidual =
      (M.glmOrderTwoResiduals ++ M.glmOrderThreeCubicResiduals).foldr
        (fun x acc ↦ max |x| acc) 0 := by rfl

/-- Equivalence between `IMEXGLMMethod.IsOrderThree` and vanishing maximum residual. -/
theorem isOrderThree_iff_maxResidual_eq_zero (M : IMEXGLMMethod k s) :
    M.IsOrderThree ↔ M.glmOrderThreeMaxResidual = 0 := by
  have h2 : M.IsOrderTwo ↔ (M.glmOrderTwoResiduals).foldr (fun x acc ↦ max |x| acc) 0 = 0 :=
    isOrderTwo_iff_maxResidual_eq_zero M
  rw [glmOrderThreeMaxResidual, foldr_max_abs_eq_zero_iff]
  simp only [List.mem_append, or_imp, forall_and]
  rw [← foldr_max_abs_eq_zero_iff, ← foldr_max_abs_eq_zero_iff, ← h2]
  rw [foldr_max_abs_eq_zero_iff, glmOrderThreeCubicResiduals]
  simp [IsOrderThree, sub_eq_zero]

attribute [irreducible] glmOrderThreeMaxResidual

end OrderConditions

end IMEXGLMMethod

end Papers.arxiv_2412_15142

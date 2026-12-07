module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier López-Pedrares, Marcos
   Suárez-Vázquez, Juan Pérez-Mercader, Alberto P. Muñuzuri, "Minimum nonlinearity for
   pattern-forming Turing instability in a mathematical autocatalytic model", arXiv:2412.13783
   (v2), https://arxiv.org/abs/2412.13783. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TuringInstability
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Turing Instability Formulation and General Autocatalytic Reaction-Diffusion System

Core definitions and bridge lemmas for Section 2 ("Turing instability",
`sec:turing_formulation`, equations `(1)`–`(7)`) of
*Minimum nonlinearity for pattern-forming Turing instability in a mathematical autocatalytic
model* (`arXiv:2412.13783v2`).

## Main declarations

- `Papers.«arxiv-2412.13783».jacobianMatrix2`: `2 × 2` real Jacobian matrix from partial
  derivatives `(fu, fv, gu, gv)`.
- `Papers.«arxiv-2412.13783».turingCond1`, `turingCond2`, `turingCond3`,
  `HasTuringInstability`: linear homogeneous stability (`tr(A) < 0`, `det(A) > 0`) and
  diffusion-driven instability (`∃ m : ℝ, det(A - m² diag(D_u, D_v)) < 0`).
- `Papers.«arxiv-2412.13783».hasTuringInstability_iff_tauCeti`: equivalence with
  `TauCeti.PDE.IsTuringUnstable A (D_v / D_u)` for `0 < D_u` and `0 < D_v`.
- `Papers.«arxiv-2412.13783».autocatalyticF`, `autocatalyticG`, `autocatalyticFRpow`,
  `autocatalyticGRpow`, `IsAutocatalyticSteadyState`, `autocatalyticJacobian`: mass-action
  autocatalytic reaction terms, steady states, and exact Jacobian matrix.
- `Papers.«arxiv-2412.13783».hasFDerivAt_autocatalytic`: Fréchet differentiability of the
  autocatalytic reaction vector field matching `autocatalyticJacobian`.

## Source correspondence

- `main.tex:80-118` (`sec:turing_formulation`, eqs. `(1)`–`(3)`, label `reac_diff`): two-species
  reaction-diffusion PDE, Jacobian matrix, and Turing instability Conditions 1–3.
- `main.tex:121-208` (eqs. `(5)`–`(6)`, label `general_system`): general autocatalytic mass-action
  reaction kinetics with exponents `α, β`.
- `main.tex:216-253` (eq. `(7)`, label `eq:jac_matrix`): reduced `α = 1`, `β ∈ ℕ` reaction
  system and its Jacobian matrix at a steady state `(u₀, v₀)`.
-/

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2412_13783

@[expose] public section

/-! ### 1. Two-Species Jacobian and Turing Instability Conditions -/

/-- Construct a `2 × 2` real Jacobian matrix from partial derivatives `f_u, f_v, g_u, g_v`. -/
def jacobianMatrix2 (fu fv gu gv : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => fu
    | 0, 1 => fv
    | 1, 0 => gu
    | 1, 1 => gv

theorem jacobianMatrix2_def (fu fv gu gv : ℝ) :
    jacobianMatrix2 fu fv gu gv =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => fu
        | 0, 1 => fv
        | 1, 0 => gu
        | 1, 1 => gv := rfl

@[simp, grind =] theorem jacobianMatrix2_zero_zero (fu fv gu gv : ℝ) :
    jacobianMatrix2 fu fv gu gv 0 0 = fu := rfl

@[simp, grind =] theorem jacobianMatrix2_zero_one (fu fv gu gv : ℝ) :
    jacobianMatrix2 fu fv gu gv 0 1 = fv := rfl

@[simp, grind =] theorem jacobianMatrix2_one_zero (fu fv gu gv : ℝ) :
    jacobianMatrix2 fu fv gu gv 1 0 = gu := rfl

@[simp, grind =] theorem jacobianMatrix2_one_one (fu fv gu gv : ℝ) :
    jacobianMatrix2 fu fv gu gv 1 1 = gv := rfl

@[simp, grind =] theorem trace_jacobianMatrix2 (fu fv gu gv : ℝ) :
    (jacobianMatrix2 fu fv gu gv).trace = fu + gv := by
  rw [Matrix.trace_fin_two]; rfl

@[simp, grind =] theorem det_jacobianMatrix2 (fu fv gu gv : ℝ) :
    (jacobianMatrix2 fu fv gu gv).det = fu * gv - fv * gu := by
  rw [Matrix.det_fin_two]; rfl

/-- Turing Condition 1 (`main.tex:106`): negative trace `tr(A) = A 0 0 + A 1 1 < 0` of the
homogeneous reaction Jacobian. -/
def turingCond1 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.trace < 0

theorem turingCond1_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    turingCond1 A = (A.trace < 0) := rfl

@[simp, grind =] theorem turingCond1_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    turingCond1 A ↔ A.trace < 0 := Iff.rfl

/-- Turing Condition 2 (`main.tex:107`): positive determinant `det(A) > 0` of the homogeneous
reaction Jacobian. -/
def turingCond2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < A.det

theorem turingCond2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    turingCond2 A = (0 < A.det) := rfl

@[simp, grind =] theorem turingCond2_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    turingCond2 A ↔ 0 < A.det := Iff.rfl

/-- Full dispersion determinant `det(A - κ • diag(Du, Dv))` at squared wavenumber `κ = m²`,
equal to `Du * Dv * κ² - (Dv * A 0 0 + Du * A 1 1) * κ + det(A)`. -/
def dispersionDetFull (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) : ℝ :=
  (A - κ • Matrix.diagonal ![Du, Dv]).det

theorem dispersionDetFull_def (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) :
    dispersionDetFull A Du Dv κ = (A - κ • Matrix.diagonal ![Du, Dv]).det := rfl

@[simp, grind =] theorem dispersionDetFull_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) :
    dispersionDetFull A Du Dv κ =
      Du * Dv * κ ^ 2 - (Dv * A 0 0 + Du * A 1 1) * κ + A.det := by
  rw [dispersionDetFull_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, sub_zero, Matrix.det_fin_two]
  ring

/-- Diagonal-product dispersion function `(A 0 0 - κ * Du) * (A 1 1 - κ * Dv)` written in
`main.tex:113`. -/
def dispersionDetDiag (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) : ℝ :=
  (A 0 0 - κ * Du) * (A 1 1 - κ * Dv)

theorem dispersionDetDiag_def (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) :
    dispersionDetDiag A Du Dv κ = (A 0 0 - κ * Du) * (A 1 1 - κ * Dv) := rfl

@[simp, grind =] theorem dispersionDetDiag_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) :
    dispersionDetDiag A Du Dv κ =
      Du * Dv * κ ^ 2 - (Dv * A 0 0 + Du * A 1 1) * κ + A 0 0 * A 1 1 := by
  rw [dispersionDetDiag_def]; ring

/-- Relation between `dispersionDetFull` and `dispersionDetDiag`: they differ by `A 0 1 * A 1 0`
and coincide whenever `A 0 1 * A 1 0 = 0`. -/
theorem dispersionDetFull_eq_sub_offDiag (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv κ : ℝ) :
    dispersionDetFull A Du Dv κ = dispersionDetDiag A Du Dv κ - A 0 1 * A 1 0 := by
  rw [dispersionDetFull_apply, dispersionDetDiag_apply, Matrix.det_fin_two]; ring

theorem dispersionDetFull_eq_dispersionDetDiag {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hoff : A 0 1 * A 1 0 = 0) (Du Dv κ : ℝ) :
    dispersionDetFull A Du Dv κ = dispersionDetDiag A Du Dv κ := by
  rw [dispersionDetFull_eq_sub_offDiag, hoff, sub_zero]

/-- Relation between `dispersionDetFull` and `TauCeti.PDE.dispersionBeta` under spatial
rescaling `κ_norm = Du * κ` and diffusion ratio `d = Dv / Du`. -/
theorem dispersionDetFull_eq_dispersionBeta {A : Matrix (Fin 2) (Fin 2) ℝ}
    {Du Dv : ℝ} (hDu : Du ≠ 0) (κ : ℝ) :
    dispersionDetFull A Du Dv κ = TauCeti.PDE.dispersionBeta A (Dv / Du) (Du * κ) := by
  rw [dispersionDetFull_apply, TauCeti.PDE.dispersionBeta_apply]
  field_simp [hDu]

/-- Turing Condition 3 (`main.tex:113`, `main.tex:404`): existence of a real wavenumber `m : ℝ`
with `det(A - m² diag(Du, Dv)) < 0`. -/
def turingCond3 (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv : ℝ) : Prop :=
  ∃ m : ℝ, dispersionDetFull A Du Dv (m ^ 2) < 0

theorem turingCond3_def (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv : ℝ) :
    turingCond3 A Du Dv = ∃ m : ℝ, dispersionDetFull A Du Dv (m ^ 2) < 0 := rfl

@[simp, grind =] theorem turingCond3_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {Du Dv : ℝ} :
    turingCond3 A Du Dv ↔ ∃ m : ℝ, dispersionDetFull A Du Dv (m ^ 2) < 0 := Iff.rfl

/-- Diagonal-product form of Turing Condition 3 (`main.tex:113`). -/
def turingCond3Diag (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv : ℝ) : Prop :=
  ∃ m : ℝ, dispersionDetDiag A Du Dv (m ^ 2) < 0

theorem turingCond3Diag_def (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv : ℝ) :
    turingCond3Diag A Du Dv = ∃ m : ℝ, dispersionDetDiag A Du Dv (m ^ 2) < 0 := rfl

@[simp, grind =] theorem turingCond3Diag_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {Du Dv : ℝ} :
    turingCond3Diag A Du Dv ↔ ∃ m : ℝ, dispersionDetDiag A Du Dv (m ^ 2) < 0 := Iff.rfl

/-- Combined Turing diffusion-driven instability predicate (`main.tex:95–118`) for positive
diffusion coefficients `Du, Dv > 0` and homogeneous Jacobian `A`. -/
def HasTuringInstability (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv : ℝ) : Prop :=
  0 < Du ∧ 0 < Dv ∧ turingCond1 A ∧ turingCond2 A ∧ turingCond3 A Du Dv

theorem hasTuringInstability_def (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv : ℝ) :
    HasTuringInstability A Du Dv =
      (0 < Du ∧ 0 < Dv ∧ turingCond1 A ∧ turingCond2 A ∧ turingCond3 A Du Dv) := rfl

@[simp, grind =] theorem hasTuringInstability_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {Du Dv : ℝ} :
    HasTuringInstability A Du Dv ↔
      0 < Du ∧ 0 < Dv ∧ turingCond1 A ∧ turingCond2 A ∧ turingCond3 A Du Dv := Iff.rfl

/-- Equivalence between `HasTuringInstability A Du Dv` and `TauCeti.PDE.IsTuringUnstable` with
diffusion ratio `d = Dv / Du`. -/
theorem hasTuringInstability_iff_tauCeti (A : Matrix (Fin 2) (Fin 2) ℝ) (Du Dv : ℝ) :
    HasTuringInstability A Du Dv ↔
      0 < Du ∧ 0 < Dv ∧ TauCeti.PDE.IsTuringUnstable A (Dv / Du) := by
  rw [hasTuringInstability_iff, TauCeti.PDE.isTuringUnstable_iff]
  refine ⟨fun ⟨hDu, hDv, hc1, hc2, m, hm⟩ ↦ ?_, fun ⟨hDu, hDv, _, htr, hdet, hlin, hdisc⟩ ↦ ?_⟩
  · have hd : 0 < Dv / Du := div_pos hDv hDu
    rw [dispersionDetFull_eq_dispersionBeta hDu.ne'] at hm
    have hlin' : 0 < (Dv / Du) * A 0 0 + A 1 1 := by
      have hdet0 : 0 < A.det := turingCond2_iff.mp hc2
      have hmul : 0 < ((Dv / Du) * A 0 0 + A 1 1) * (Du * m ^ 2) := by
        rw [TauCeti.PDE.dispersionBeta_apply] at hm
        nlinarith [mul_nonneg hd.le (sq_nonneg (Du * m ^ 2))]
      exact pos_of_mul_pos_left hmul (mul_nonneg hDu.le (sq_nonneg m))
    have hmin_lt := (TauCeti.PDE.dispersionBeta_ge_min hd (Du * m ^ 2)).trans_lt hm
    rw [TauCeti.PDE.dispersionBeta_at_min hd, sub_neg,
      lt_div_iff₀ (by positivity : 0 < 4 * (Dv / Du))] at hmin_lt
    exact ⟨hDu, hDv, hd, hc1, hc2, hlin', by linarith⟩
  · refine ⟨hDu, hDv, htr, hdet, ?_⟩
    set κ_min := ((Dv / Du) * A 0 0 + A 1 1) / (2 * (Dv / Du))
    have hd : 0 < Dv / Du := div_pos hDv hDu
    have hκ_nn : 0 ≤ κ_min / Du := div_nonneg (div_nonneg hlin.le (by positivity)) hDu.le
    refine ⟨Real.sqrt (κ_min / Du), ?_⟩
    rw [Real.sq_sqrt hκ_nn, dispersionDetFull_eq_dispersionBeta hDu.ne',
      mul_div_cancel₀ _ hDu.ne', TauCeti.PDE.dispersionBeta_at_min hd, sub_neg,
      lt_div_iff₀ (by positivity : 0 < 4 * (Dv / Du))]
    linarith

/-- Quadratic vertex characterization of `turingCond3 A Du Dv` for `0 < Du` and `0 < Dv`. -/
theorem turingCond3_iff_vertex {A : Matrix (Fin 2) (Fin 2) ℝ} {Du Dv : ℝ}
    (hDu : 0 < Du) (hDv : 0 < Dv) :
    turingCond3 A Du Dv ↔
      (0 < Dv * A 0 0 + Du * A 1 1 ∧
        4 * Du * Dv * A.det < (Dv * A 0 0 + Du * A 1 1) ^ 2) ∨
      A.det < 0 := by
  rw [turingCond3_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [dispersionDetFull_apply] at hm
    by_cases hdet : A.det < 0
    · exact Or.inr hdet
    · push Not at hdet
      left
      have hpos_lin : 0 < (Dv * A 0 0 + Du * A 1 1) * m ^ 2 := by
        nlinarith [mul_nonneg (mul_pos hDu hDv).le (sq_nonneg (m ^ 2)), sq_nonneg m]
      have hlin : 0 < Dv * A 0 0 + Du * A 1 1 := pos_of_mul_pos_left hpos_lin (sq_nonneg m)
      refine ⟨hlin, ?_⟩
      have hsq : 0 ≤ (2 * Du * Dv * m ^ 2 - (Dv * A 0 0 + Du * A 1 1)) ^ 2 := sq_nonneg _
      nlinarith [mul_pos hDu hDv]
  · rcases h with ⟨hlin, hdisc⟩ | hdet
    · let κ := (Dv * A 0 0 + Du * A 1 1) / (2 * Du * Dv)
      have hκ : 0 ≤ κ := div_nonneg hlin.le (by positivity)
      refine ⟨Real.sqrt κ, ?_⟩
      rw [Real.sq_sqrt hκ, dispersionDetFull_apply]
      have hval : Du * Dv * κ ^ 2 - (Dv * A 0 0 + Du * A 1 1) * κ + A.det =
          A.det - (Dv * A 0 0 + Du * A 1 1) ^ 2 / (4 * Du * Dv) := by
        dsimp [κ]; field_simp [hDu.ne', hDv.ne']; ring
      rw [hval, sub_neg, lt_div_iff₀ (by positivity : 0 < 4 * Du * Dv)]
      linarith
    · exact ⟨0, by simp [hdet]⟩

/-! ### 2. General Autocatalytic Reaction System (`main.tex:185–253`) -/

/-- General real-exponent autocatalytic reaction rate `f(u, v) = -λ u^α v^β + F(1 - u)`
(`main.tex:199`, eq. `(5)`). -/
noncomputable def autocatalyticFRpow (lam F α β u v : ℝ) : ℝ :=
  -lam * u ^ α * v ^ β + F * (1 - u)

theorem autocatalyticFRpow_def (lam F α β u v : ℝ) :
    autocatalyticFRpow lam F α β u v = -lam * u ^ α * v ^ β + F * (1 - u) := rfl

@[simp, grind =] theorem autocatalyticFRpow_apply (lam F α β u v : ℝ) :
    autocatalyticFRpow lam F α β u v = -lam * u ^ α * v ^ β + F * (1 - u) := rfl

/-- General real-exponent autocatalytic reaction rate `g(u, v) = λ u^α v^β - (F + k)v`
(`main.tex:200`, eq. `(6)`). -/
noncomputable def autocatalyticGRpow (lam F k α β u v : ℝ) : ℝ :=
  lam * u ^ α * v ^ β - (F + k) * v

theorem autocatalyticGRpow_def (lam F k α β u v : ℝ) :
    autocatalyticGRpow lam F k α β u v = lam * u ^ α * v ^ β - (F + k) * v := rfl

@[simp, grind =] theorem autocatalyticGRpow_apply (lam F k α β u v : ℝ) :
    autocatalyticGRpow lam F k α β u v = lam * u ^ α * v ^ β - (F + k) * v := rfl

/-- Reduced `α = 1`, `β ∈ ℕ` autocatalytic reaction term `f(u, v) = -λ u v^β + F(1 - u)`
(`main.tex:240`). -/
def autocatalyticF (lam F : ℝ) (β : ℕ) (u v : ℝ) : ℝ :=
  -lam * u * v ^ β + F * (1 - u)

theorem autocatalyticF_def (lam F : ℝ) (β : ℕ) (u v : ℝ) :
    autocatalyticF lam F β u v = -lam * u * v ^ β + F * (1 - u) := rfl

@[simp, grind =] theorem autocatalyticF_apply (lam F : ℝ) (β : ℕ) (u v : ℝ) :
    autocatalyticF lam F β u v = -lam * u * v ^ β + F * (1 - u) := rfl

/-- Reduced `α = 1`, `β ∈ ℕ` autocatalytic reaction term `g(u, v) = λ u v^β - (F + k)v`
(`main.tex:241`). -/
def autocatalyticG (lam F k : ℝ) (β : ℕ) (u v : ℝ) : ℝ :=
  lam * u * v ^ β - (F + k) * v

theorem autocatalyticG_def (lam F k : ℝ) (β : ℕ) (u v : ℝ) :
    autocatalyticG lam F k β u v = lam * u * v ^ β - (F + k) * v := rfl

@[simp, grind =] theorem autocatalyticG_apply (lam F k : ℝ) (β : ℕ) (u v : ℝ) :
    autocatalyticG lam F k β u v = lam * u * v ^ β - (F + k) * v := rfl

/-- Homogeneous steady-state predicate for the `α = 1`, `β ∈ ℕ` autocatalytic system
(`main.tex:246`): `f(u₀, v₀) = 0 ∧ g(u₀, v₀) = 0`. -/
def IsAutocatalyticSteadyState (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) : Prop :=
  autocatalyticF lam F β u₀ v₀ = 0 ∧ autocatalyticG lam F k β u₀ v₀ = 0

theorem isAutocatalyticSteadyState_def (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) :
    IsAutocatalyticSteadyState lam F k β u₀ v₀ =
      (autocatalyticF lam F β u₀ v₀ = 0 ∧ autocatalyticG lam F k β u₀ v₀ = 0) := rfl

@[simp, grind =] theorem isAutocatalyticSteadyState_iff {lam F k : ℝ} {β : ℕ} {u₀ v₀ : ℝ} :
    IsAutocatalyticSteadyState lam F k β u₀ v₀ ↔
      autocatalyticF lam F β u₀ v₀ = 0 ∧ autocatalyticG lam F k β u₀ v₀ = 0 := Iff.rfl

/-- Connection to the reaction-diffusion PDE (`TauCeti.PDE.IsTwoSpeciesRDSol`): a spatially
uniform state `(u₀, v₀)` is a constant PDE solution on any nonempty time interval `I` iff
`IsAutocatalyticSteadyState lam F k β u₀ v₀`. -/
theorem isTwoSpeciesRDSol_autocatalytic_const_iff {N : ℕ} {lam F k : ℝ} {β : ℕ}
    {d : ℝ} {I : Set ℝ} (hI : I.Nonempty) (u₀ v₀ : ℝ) :
    TauCeti.PDE.IsTwoSpeciesRDSol (fun p ↦ autocatalyticF lam F β p.1 p.2)
      (fun p ↦ autocatalyticG lam F k β p.1 p.2) d I
      (fun _ (_ : EuclideanSpace ℝ (Fin N)) ↦ u₀)
      (fun _ (_ : EuclideanSpace ℝ (Fin N)) ↦ v₀) ↔
      IsAutocatalyticSteadyState lam F k β u₀ v₀ :=
  TauCeti.PDE.isTwoSpeciesRDSol_const_iff hI

/-- Exact Jacobian matrix `A(u₀, v₀)` of the `α = 1`, `β ∈ ℕ` autocatalytic reaction system
(`main.tex:249`, eq. `(7)`). -/
def autocatalyticJacobian (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianMatrix2
    (-lam * v₀ ^ β - F)
    (-lam * (β : ℝ) * u₀ * v₀ ^ (β - 1))
    (lam * v₀ ^ β)
    (lam * (β : ℝ) * u₀ * v₀ ^ (β - 1) - (F + k))

theorem autocatalyticJacobian_def (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) :
    autocatalyticJacobian lam F k β u₀ v₀ =
      jacobianMatrix2
        (-lam * v₀ ^ β - F)
        (-lam * (β : ℝ) * u₀ * v₀ ^ (β - 1))
        (lam * v₀ ^ β)
        (lam * (β : ℝ) * u₀ * v₀ ^ (β - 1) - (F + k)) := rfl

@[simp, grind =] theorem autocatalyticJacobian_zero_zero (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) :
    autocatalyticJacobian lam F k β u₀ v₀ 0 0 = -lam * v₀ ^ β - F := rfl

@[simp, grind =] theorem autocatalyticJacobian_zero_one (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) :
    autocatalyticJacobian lam F k β u₀ v₀ 0 1 = -lam * (β : ℝ) * u₀ * v₀ ^ (β - 1) := rfl

@[simp, grind =] theorem autocatalyticJacobian_one_zero (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) :
    autocatalyticJacobian lam F k β u₀ v₀ 1 0 = lam * v₀ ^ β := rfl

@[simp, grind =] theorem autocatalyticJacobian_one_one (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) :
    autocatalyticJacobian lam F k β u₀ v₀ 1 1 =
      lam * (β : ℝ) * u₀ * v₀ ^ (β - 1) - (F + k) := rfl

/-- Fréchet derivative of the autocatalytic reaction map `(u, v) ↦ (f(u, v), g(u, v))` at
`(u₀, v₀)`, confirming that `autocatalyticJacobian` is the exact Jacobian matrix. -/
theorem hasFDerivAt_autocatalytic (lam F k : ℝ) (β : ℕ) (u₀ v₀ : ℝ) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ (autocatalyticF lam F β p.1 p.2, autocatalyticG lam F k β p.1 p.2))
      (ODE.prodMatrixCLM (autocatalyticJacobian lam F k β u₀ v₀)) (u₀, v₀) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_fst
  have hv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_snd
  have hvpow : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ β)
      (((β : ℝ) * v₀ ^ (β - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    simpa [Function.comp_def] using (hasDerivAt_pow β v₀).comp_hasFDerivAt (u₀, v₀) hv
  have huv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ β)
      (u₀ • (((β : ℝ) * v₀ ^ (β - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (v₀ ^ β) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) :=
    hu.mul hvpow
  have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ autocatalyticF lam F β p.1 p.2)
      ((-lam) • (u₀ • (((β : ℝ) * v₀ ^ (β - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (v₀ ^ β) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        F • (0 - ContinuousLinearMap.fst ℝ ℝ ℝ)) (u₀, v₀) := by
    convert (huv.const_mul (-lam)).add
      (((hasFDerivAt_const (1 : ℝ) (u₀, v₀)).sub hu).const_mul F) using 1
    ext p; simp; ring
  have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ autocatalyticG lam F k β p.1 p.2)
      (lam • (u₀ • (((β : ℝ) * v₀ ^ (β - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (v₀ ^ β) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (F + k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    convert (huv.const_mul lam).sub (hv.const_mul (F + k)) using 1
    ext p; simp; ring
  refine HasFDerivAt.congr_fderiv (hf.prodMk hg) ?_
  ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring

/-- `(u₀, v₀) = (1, 0)` is always a steady state for every `β ≥ 1` (`main.tex:246`). -/
theorem isAutocatalyticSteadyState_one_zero (lam F k : ℝ) {β : ℕ} (hβ : 1 ≤ β) :
    IsAutocatalyticSteadyState lam F k β 1 0 := by
  have hβ0 : β ≠ 0 := by omega
  simp [IsAutocatalyticSteadyState, autocatalyticF_apply, autocatalyticG_apply, zero_pow hβ0]

/-- When `β = 0` and `lam ≠ 0`, `(1, 0)` is not a steady state. -/
theorem not_isAutocatalyticSteadyState_one_zero_betaZero {lam : ℝ} (hlam : lam ≠ 0) (F k : ℝ) :
    ¬ IsAutocatalyticSteadyState lam F k 0 1 0 := by
  simp [IsAutocatalyticSteadyState, autocatalyticF_apply, hlam]

end

end Papers.arxiv_2412_13783

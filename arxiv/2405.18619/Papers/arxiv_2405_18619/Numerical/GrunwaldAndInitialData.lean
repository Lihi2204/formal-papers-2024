module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2405_18619.Numerical.MbodjeScheme

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Grünwald–Letnikov Scheme, Energy Balance, and Section 5.5 Initial Data Analysis

Formalization of the fractional trapezoidal Grünwald–Letnikov discretization `\eqref{caputoapprox}`–
`\eqref{Unmas1}`, the discrete energy identity `\eqref{ener_est}`, Remark 5.1 non-monotonicity
witness, and Section 5.5 initial-condition regularity and boundary analysis (`\eqref{CI}`) of
Ammari, Komornik, Sepúlveda, and Vera.

## Main declarations

- `Papers.arxiv_2405_18619.glTrapWeight`, `Papers.arxiv_2405_18619.glMidWeight`,
  `Papers.arxiv_2405_18619.glCaputoApprox`, `Papers.arxiv_2405_18619.glCaputoApprox_zero`.
- `Papers.arxiv_2405_18619.glEffectiveMatrix`,
  `Papers.arxiv_2405_18619.glEffectiveMatrix_posDef`,
  `Papers.arxiv_2405_18619.glEffectiveMatrix_isUnit`,
  `Papers.arxiv_2405_18619.gl_explicit_step_equiv`,
  `Papers.arxiv_2405_18619.literal_Unmas1_counterexample`.
- `Papers.arxiv_2405_18619.discreteGLEnergy_step_sub`,
  `Papers.arxiv_2405_18619.literal_ener_est_counterexample`,
  `Papers.arxiv_2405_18619.gl_energy_strict_increase_witness`.
- `Papers.arxiv_2405_18619.exampleInitU`, `Papers.arxiv_2405_18619.exampleInitW`,
  `Papers.arxiv_2405_18619.deriv_exampleInitW_zero`,
  `Papers.arxiv_2405_18619.deriv_exampleInitW_length`,
  `Papers.arxiv_2405_18619.deriv_exampleInitW_length_ne_zero`,
  `Papers.arxiv_2405_18619.contDiff_two_exampleInitU`,
  `Papers.arxiv_2405_18619.not_continuous_iteratedDeriv_three_exampleInitU`,
  `Papers.arxiv_2405_18619.contDiff_three_exampleInitW`,
  `Papers.arxiv_2405_18619.not_continuous_iteratedDeriv_four_exampleInitW`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_18619

/-! ### 3. Grünwald–Letnikov Fractional Trapezoidal Scheme, Energy Balance, and Sign Failure -/

section GrunwaldLetnikov

/-- Fractional trapezoidal quadrature weights `a_{k, n}` from `\eqref{akn}`. -/
noncomputable def glTrapWeight (α δt : ℝ) (k n : ℕ) : ℝ :=
  (δt ^ (1 - α) / Real.Gamma (3 - α)) *
    if k = 0 then
      if n = 0 then 0
      else ((n - 1 : ℕ) : ℝ) ^ (2 - α) - ((n : ℝ) - 2 + α) * (n : ℝ) ^ (1 - α)
    else if k < n then
      ((n - k + 1 : ℕ) : ℝ) ^ (2 - α) + ((n - k - 1 : ℕ) : ℝ) ^ (2 - α) -
        2 * ((n - k : ℕ) : ℝ) ^ (2 - α)
    else if k = n then 1 else 0

theorem glTrapWeight_def (α δt : ℝ) (k n : ℕ) :
    glTrapWeight α δt k n =
      (δt ^ (1 - α) / Real.Gamma (3 - α)) *
        if k = 0 then
          if n = 0 then 0
          else ((n - 1 : ℕ) : ℝ) ^ (2 - α) - ((n : ℝ) - 2 + α) * (n : ℝ) ^ (1 - α)
        else if k < n then
          ((n - k + 1 : ℕ) : ℝ) ^ (2 - α) + ((n - k - 1 : ℕ) : ℝ) ^ (2 - α) -
            2 * ((n - k : ℕ) : ℝ) ^ (2 - α)
        else if k = n then 1 else 0 := rfl

@[simp]
theorem glTrapWeight_self {n : ℕ} (hn : n ≠ 0) (α δt : ℝ) :
    glTrapWeight α δt n n = δt ^ (1 - α) / Real.Gamma (3 - α) := by
  simp [glTrapWeight_def, hn]

/-- Boundary weight `a_{0, 1} = (1 - α) δt^{1 - α} / Γ(3 - α)` for `α < 2`. -/
theorem glTrapWeight_zero_one {α : ℝ} (hα : α < 2) (δt : ℝ) :
    glTrapWeight α δt 0 1 = (1 - α) * (δt ^ (1 - α) / Real.Gamma (3 - α)) := by
  have h2 : 2 - α ≠ 0 := by linarith
  simp only [glTrapWeight_def, ↓reduceIte, one_ne_zero, Nat.sub_self, Nat.cast_zero,
    Real.zero_rpow h2, Nat.cast_one, Real.one_rpow]; ring

/-- Boundary weight `a_{0, 2} = (1 - α 2^{1 - α}) δt^{1 - α} / Γ(3 - α)`. -/
theorem glTrapWeight_zero_two (α δt : ℝ) :
    glTrapWeight α δt 0 2 =
      (1 - α * (2 : ℝ) ^ (1 - α)) * (δt ^ (1 - α) / Real.Gamma (3 - α)) := by
  simp only [glTrapWeight_def, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceSub, Nat.cast_one,
    Real.one_rpow, Nat.cast_ofNat]; ring

/-- Subdiagonal weight `a_{n, n+1} = (2^{2 - α} - 2) δt^{1 - α} / Γ(3 - α)` for `n ≥ 1`, `α < 2`. -/
theorem glTrapWeight_pred_succ {n : ℕ} (hn : n ≠ 0) {α : ℝ} (hα : α < 2) (δt : ℝ) :
    glTrapWeight α δt n (n + 1) =
      ((2 : ℝ) ^ (2 - α) - 2) * (δt ^ (1 - α) / Real.Gamma (3 - α)) := by
  have h2 : 2 - α ≠ 0 := by linarith
  simp only [glTrapWeight_def, hn, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one,
    Nat.add_sub_cancel_left, Nat.reduceAdd, Nat.cast_ofNat, Nat.sub_self, Nat.cast_zero,
    Real.zero_rpow h2, Nat.cast_one, Real.one_rpow]; ring

/-- Midpoint fractional trapezoidal weight `a_{k, n+1/2} = (a_{k, n+1} + a_{k, n}) / 2`. -/
noncomputable def glMidWeight (α δt : ℝ) (k n : ℕ) : ℝ :=
  (glTrapWeight α δt k (n + 1) + glTrapWeight α δt k n) / 2

theorem glMidWeight_def (α δt : ℝ) (k n : ℕ) :
    glMidWeight α δt k n = (glTrapWeight α δt k (n + 1) + glTrapWeight α δt k n) / 2 := rfl

/-- Fractional trapezoidal Caputo approximation `\eqref{caputoapprox}` at level `n` with
exponential damping weight `exp(-η δt (n - k))`. -/
noncomputable def glCaputoApprox {ι : Type*} (α η δt : ℝ) (V : ℕ → ι → ℝ) (n : ℕ) : ι → ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (glTrapWeight α δt k n * Real.exp (-η * δt * ((n - k : ℕ) : ℝ))) • V k

theorem glCaputoApprox_def {ι : Type*} (α η δt : ℝ) (V : ℕ → ι → ℝ) (n : ℕ) :
    glCaputoApprox α η δt V n =
      ∑ k ∈ Finset.range (n + 1),
        (glTrapWeight α δt k n * Real.exp (-η * δt * ((n - k : ℕ) : ℝ))) • V k := rfl

/-- At `η = 0`, `glCaputoApprox` simplifies to the unweighted fractional trapezoidal sum. -/
@[simp]
theorem glCaputoApprox_zero {ι : Type*} (α δt : ℝ) (V : ℕ → ι → ℝ) (n : ℕ) :
    glCaputoApprox α 0 δt V n =
      ∑ k ∈ Finset.range (n + 1), glTrapWeight α δt k n • V k := by
  simp [glCaputoApprox_def]

/-- Effective linear-system matrix
`M + β̃ δt² K + (γ̃ δt (δt^{1 - α} / Γ(3 - α))) C` for the eliminated Newmark–Grünwald
acceleration update `\eqref{Unmas1}`. -/
noncomputable def glEffectiveMatrix {ι : Type*} (M K C : Matrix ι ι ℝ) (α β γ δt : ℝ) :
    Matrix ι ι ℝ :=
  M + (β * δt ^ 2) • K + (γ * δt * (δt ^ (1 - α) / Real.Gamma (3 - α))) • C

theorem glEffectiveMatrix_def {ι : Type*} (M K C : Matrix ι ι ℝ) (α β γ δt : ℝ) :
    glEffectiveMatrix M K C α β γ δt =
      M + (β * δt ^ 2) • K + (γ * δt * (δt ^ (1 - α) / Real.Gamma (3 - α))) • C := rfl

/-- **Strict positive definiteness of `glEffectiveMatrix`** for positive definite `M`,
positive semidefinite `K` and `C`, `α < 2`, and nonnegative `β, γ, δt`. -/
theorem glEffectiveMatrix_posDef {ι : Type*} {M K C : Matrix ι ι ℝ} {α β γ δt : ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hC : C.PosSemidef)
    (hα : α < 2) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδt : 0 ≤ δt) :
    (glEffectiveMatrix M K C α β γ δt).PosDef := by
  rw [glEffectiveMatrix_def]
  have hG : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hrpow : 0 ≤ δt ^ (1 - α) := Real.rpow_nonneg hδt (1 - α)
  have hc1 : 0 ≤ β * δt ^ 2 := by positivity
  have hc2 : 0 ≤ γ * δt * (δt ^ (1 - α) / Real.Gamma (3 - α)) := by positivity
  exact (hM.add_posSemidef (hK.smul hc1)).add_posSemidef (hC.smul hc2)

/-- Invertibility (unique solvability of every Newmark–Grünwald step) of `glEffectiveMatrix`. -/
theorem glEffectiveMatrix_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M K C : Matrix ι ι ℝ} {α β γ δt : ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hC : C.PosSemidef)
    (hα : α < 2) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδt : 0 ≤ δt) :
    IsUnit (glEffectiveMatrix M K C α β γ δt) :=
  (glEffectiveMatrix_posDef hM hK hC hα hβ hγ hδt).isUnit

/-- **Exact algebraic elimination into repaired `\eqref{Unmas1}`**: combining the Newmark velocity
update `\eqref{702}` with the Newmark–Grünwald momentum balance `\eqref{NewmarkW}` using
`glCaputoApprox α η δt V (n + 1)` yields the eliminated linear system for `A (n + 1)` with
effective matrix `glEffectiveMatrix`, correcting the duplicated `δt^{1 - α} / Γ(3 - α)` factor
(line 846) and omitted `exp(-η δt (n + 1 - k))` weight in literal `\eqref{Unmas1}`. -/
theorem gl_explicit_step_equiv {ι : Type*} [Fintype ι]
    (M K C : Matrix ι ι ℝ) (α η β γ δt : ℝ) (n : ℕ)
    (U V A : ℕ → ι → ℝ)
    (hV : V (n + 1) = V n + ((1 - γ) * δt) • A n + (γ * δt) • A (n + 1)) :
    (M + (β * δt ^ 2) • K) *ᵥ A (n + 1) + C *ᵥ glCaputoApprox α η δt V (n + 1) =
      -(K *ᵥ (U n + δt • V n + ((1 / 2 - β) * δt ^ 2) • A n)) ↔
    glEffectiveMatrix M K C α β γ δt *ᵥ A (n + 1) =
      -(K *ᵥ (U n + δt • V n + ((1 / 2 - β) * δt ^ 2) • A n)) -
        (δt ^ (1 - α) / Real.Gamma (3 - α)) • (C *ᵥ (V n + ((1 - γ) * δt) • A n)) -
        C *ᵥ ∑ k ∈ Finset.range (n + 1),
          (glTrapWeight α δt k (n + 1) *
            Real.exp (-η * δt * ((n + 1 - k : ℕ) : ℝ))) • V k := by
  have hcap : glCaputoApprox α η δt V (n + 1) =
      (∑ k ∈ Finset.range (n + 1),
        (glTrapWeight α δt k (n + 1) *
          Real.exp (-η * δt * ((n + 1 - k : ℕ) : ℝ))) • V k) +
        (δt ^ (1 - α) / Real.Gamma (3 - α)) • (V n + ((1 - γ) * δt) • A n) +
        (γ * δt * (δt ^ (1 - α) / Real.Gamma (3 - α))) • A (n + 1) := by
    rw [glCaputoApprox_def, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one, glTrapWeight_self (Nat.succ_ne_zero n), hV]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlhs : glEffectiveMatrix M K C α β γ δt *ᵥ A (n + 1) =
      (M + (β * δt ^ 2) • K) *ᵥ A (n + 1) +
        (γ * δt * (δt ^ (1 - α) / Real.Gamma (3 - α))) • (C *ᵥ A (n + 1)) := by
    ext i
    simp only [glEffectiveMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hcap, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hlhs]
  constructor <;> intro h <;> ext i
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

/-- **Refutation of the literal printed `\eqref{Unmas1}` system (`AKSO-RAO-NAKRA-2023.tex`,
lines 828–852)**: on genuine 1-DOF Newmark–Grünwald steps (`M = K = C = I₁, α = 1/2, β = 1/4,
γ = 1/2, δt = 1, n = 0`) satisfying `\eqref{702}` and `\eqref{NewmarkW}` with
`glCaputoApprox`:
1. at `η = 0`, literal `\eqref{Unmas1}` fails because placing `∑_{k=0}^n a_{k,n+1} V k` inside
   the `δt^{1 - α} / Γ(3 - α)` parentheses (line 846) duplicates that factor;
2. at `η = 1 > 0`, both literal `\eqref{Unmas1}` and the prefactor-corrected version without
   `exp(-η δt (n + 1 - k))` fail. -/
theorem literal_Unmas1_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 4
    let γ : ℝ := 1 / 2
    let δt : ℝ := 1
    (∃ (U V A : ℕ → Fin 1 → ℝ),
      V 1 = V 0 + ((1 - γ) * δt) • A 0 + (γ * δt) • A 1 ∧
      (M + (β * δt ^ 2) • K) *ᵥ A 1 + C *ᵥ glCaputoApprox α 0 δt V 1 =
        -(K *ᵥ (U 0 + δt • V 0 + ((1 / 2 - β) * δt ^ 2) • A 0)) ∧
      (M + (β * δt ^ 2) • K + (γ * δt ^ (2 - α) / Real.Gamma (3 - α)) • C) *ᵥ A 1 ≠
        -(K *ᵥ (U 0 + δt • V 0 + ((1 / 2 - β) * δt ^ 2) • A 0)) -
          (δt ^ (1 - α) / Real.Gamma (3 - α)) •
            (C *ᵥ (V 0 + ((1 - γ) * δt) • A 0 +
              ∑ k ∈ Finset.range 1, glTrapWeight α δt k 1 • V k))) ∧
    (∃ (η : ℝ) (U V A : ℕ → Fin 1 → ℝ),
      0 < η ∧
      V 1 = V 0 + ((1 - γ) * δt) • A 0 + (γ * δt) • A 1 ∧
      (M + (β * δt ^ 2) • K) *ᵥ A 1 + C *ᵥ glCaputoApprox α η δt V 1 =
        -(K *ᵥ (U 0 + δt • V 0 + ((1 / 2 - β) * δt ^ 2) • A 0)) ∧
      ((M + (β * δt ^ 2) • K + (γ * δt ^ (2 - α) / Real.Gamma (3 - α)) • C) *ᵥ A 1 ≠
        -(K *ᵥ (U 0 + δt • V 0 + ((1 / 2 - β) * δt ^ 2) • A 0)) -
          (δt ^ (1 - α) / Real.Gamma (3 - α)) •
            (C *ᵥ (V 0 + ((1 - γ) * δt) • A 0 +
              ∑ k ∈ Finset.range 1, glTrapWeight α δt k 1 • V k))) ∧
      ((M + (β * δt ^ 2) • K + (γ * δt ^ (2 - α) / Real.Gamma (3 - α)) • C) *ᵥ A 1 ≠
        -(K *ᵥ (U 0 + δt • V 0 + ((1 / 2 - β) * δt ^ 2) • A 0)) -
          (δt ^ (1 - α) / Real.Gamma (3 - α)) • (C *ᵥ (V 0 + ((1 - γ) * δt) • A 0)) -
          C *ᵥ ∑ k ∈ Finset.range 1, glTrapWeight α δt k 1 • V k)) := by
  intro M K C α β γ δt
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2, mul_one]
  have hG_gt1 : (1 : ℝ) < Real.Gamma (3 - α) := by
    rw [← hG2]
    exact Real.Gamma_strictMonoOn_Ici (by norm_num) (by norm_num [α]) (by norm_num [α])
  have hG_lt2 : Real.Gamma (3 - α) < 2 := by
    rw [← hG3]
    exact Real.Gamma_strictMonoOn_Ici (by norm_num [α]) (by norm_num) (by norm_num [α])
  have hG_pos : (0 : ℝ) < Real.Gamma (3 - α) := by linarith
  have hw01 : glTrapWeight α δt 0 1 = (1 / 2) * (1 / Real.Gamma (3 - α)) := by
    rw [glTrapWeight_zero_one (by norm_num [α]), Real.one_rpow]; norm_num [α]
  have hw01_pos : (0 : ℝ) < glTrapWeight α δt 0 1 := by rw [hw01]; positivity
  constructor
  · let V : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let A : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let U : ℕ → Fin 1 → ℝ := fun _ _ ↦ -(glCaputoApprox α 0 δt V 1 0) - 1
    have hV : V 1 = V 0 + ((1 - γ) * δt) • A 0 + (γ * δt) • A 1 := by
      ext i; simp [V, A]
    have hbal : (M + (β * δt ^ 2) • K) *ᵥ A 1 + C *ᵥ glCaputoApprox α 0 δt V 1 =
        -(K *ᵥ (U 0 + δt • V 0 + ((1 / 2 - β) * δt ^ 2) • A 0)) := by
      ext i; fin_cases i; simp [M, K, C, δt, U, V, A]
    refine ⟨U, V, A, hV, hbal, ?_⟩
    have hrep := (gl_explicit_step_equiv M K C α 0 β γ δt 0 U V A hV).mp hbal
    intro hlit
    have h1 := congr_fun hrep 0
    have h2 := congr_fun hlit 0
    simp only [glEffectiveMatrix_def, M, K, C, δt, A, Matrix.mulVec_zero, Pi.zero_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Matrix.one_mulVec, smul_eq_mul,
      Nat.zero_add, Finset.sum_range_one, Real.one_rpow, neg_zero, zero_mul, Real.exp_zero,
      mul_one] at h1 h2
    have hdiff : glTrapWeight α 1 0 1 * (1 - 1 / Real.Gamma (3 - α)) = 0 := by
      have hV0 : V 0 0 = 1 := rfl
      rw [hV0] at h1 h2; linarith
    have hne : (1 : ℝ) - 1 / Real.Gamma (3 - α) ≠ 0 := by
      have hlt : 1 / Real.Gamma (3 - α) < 1 := (div_lt_one hG_pos).mpr hG_gt1
      linarith
    exact mul_ne_zero hw01_pos.ne' hne hdiff
  · let η : ℝ := 1
    let V : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let A : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let U : ℕ → Fin 1 → ℝ := fun _ _ ↦ -(glCaputoApprox α η δt V 1 0) - 1
    have hV : V 1 = V 0 + ((1 - γ) * δt) • A 0 + (γ * δt) • A 1 := by
      ext i; simp [V, A]
    have hbal : (M + (β * δt ^ 2) • K) *ᵥ A 1 + C *ᵥ glCaputoApprox α η δt V 1 =
        -(K *ᵥ (U 0 + δt • V 0 + ((1 / 2 - β) * δt ^ 2) • A 0)) := by
      ext i; fin_cases i; simp [M, K, C, δt, U, V, A]
    have hrep := (gl_explicit_step_equiv M K C α η β γ δt 0 U V A hV).mp hbal
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num; exact hexp1
    have hhalf_lt : (1 / 2 : ℝ) < 1 / Real.Gamma (3 - α) := by
      rw [one_div_lt_one_div (by norm_num) hG_pos]; exact hG_lt2
    refine ⟨η, U, V, A, by norm_num [η], hV, hbal, ?_, ?_⟩
    · intro hlit
      have h1 := congr_fun hrep 0
      have h2 := congr_fun hlit 0
      simp only [glEffectiveMatrix_def, M, K, C, δt, η, A, Matrix.mulVec_zero, Pi.zero_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Matrix.one_mulVec, smul_eq_mul,
        Nat.zero_add, Finset.sum_range_one, Real.one_rpow, Nat.sub_zero, Nat.cast_one,
        mul_one] at h1 h2
      have hdiff : glTrapWeight α 1 0 1 * (1 / Real.Gamma (3 - α) - Real.exp (-1)) = 0 := by
        have hV0 : V 0 0 = 1 := rfl
        rw [hV0] at h1 h2; linarith
      exact mul_ne_zero hw01_pos.ne' (by linarith) hdiff
    · intro hnoexp
      have h1 := congr_fun hrep 0
      have h2 := congr_fun hnoexp 0
      simp only [glEffectiveMatrix_def, M, K, C, δt, η, A, Matrix.mulVec_zero, Pi.zero_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Matrix.one_mulVec, smul_eq_mul,
        Nat.zero_add, Finset.sum_range_one, Real.one_rpow, Nat.sub_zero, Nat.cast_one,
        mul_one] at h1 h2
      have hdiff : glTrapWeight α 1 0 1 * (1 - Real.exp (-1)) = 0 := by
        have hV0 : V 0 0 = 1 := rfl
        rw [hV0] at h1 h2; linarith
      exact mul_ne_zero hw01_pos.ne' (by linarith) hdiff

/-- **Exact midpoint Grünwald–Letnikov discrete energy identity** (correcting the missing `δt`
factor in the third term of `\eqref{ener_est}` and noting the implicit `η = 0` specialization):
for symmetric `M, K`, `n ≥ 1`, `α < 2`, along a midpoint average-acceleration Newmark +
Grünwald–Letnikov step at `η = 0`. -/
theorem discreteGLEnergy_step_sub {ι : Type*} [Fintype ι]
    {M K C : Matrix ι ι ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    {α : ℝ} (hα : α < 2) (δt : ℝ) {n : ℕ} (hn : n ≠ 0)
    (U V A : ℕ → ι → ℝ)
    (hV : V (n + 1) = (averageAccelerationScheme δt).velUpdate (V n) (A n) (A (n + 1)))
    (hU : U (n + 1) = (averageAccelerationScheme δt).displUpdate (U n) (V n) (A n) (A (n + 1)))
    (hmid : M *ᵥ midpointVec (A n) (A (n + 1)) + K *ᵥ midpointVec (U n) (U (n + 1)) +
      C *ᵥ midpointVec (glCaputoApprox α 0 δt V n) (glCaputoApprox α 0 δt V (n + 1)) = 0) :
    discreteMechanicalEnergy M K (U (n + 1)) (V (n + 1)) -
        discreteMechanicalEnergy M K (U n) (V n) =
      -(δt * (δt ^ (1 - α) / Real.Gamma (3 - α))) *
          (midpointVec (V n) (V (n + 1)) ⬝ᵥ (C *ᵥ midpointVec (V n) (V (n + 1)))) -
        ((2 : ℝ) ^ (1 - α) - 1) * (δt * (δt ^ (1 - α) / Real.Gamma (3 - α))) *
          (midpointVec (V n) (V (n + 1)) ⬝ᵥ (C *ᵥ V n)) -
        δt * ∑ k ∈ Finset.range n,
          glMidWeight α δt k n * (midpointVec (V n) (V (n + 1)) ⬝ᵥ (C *ᵥ V k)) := by
  have hstep := mechanicalEnergy_step_of_midpoint_balance hM hK δt hV hU hmid
  have hmidCap : midpointVec (glCaputoApprox α 0 δt V n) (glCaputoApprox α 0 δt V (n + 1)) =
      (δt ^ (1 - α) / Real.Gamma (3 - α)) • midpointVec (V n) (V (n + 1)) +
        (((2 : ℝ) ^ (1 - α) - 1) * (δt ^ (1 - α) / Real.Gamma (3 - α))) • V n +
        ∑ k ∈ Finset.range n, glMidWeight α δt k n • V k := by
    have hpow : (2 : ℝ) ^ (2 - α) = 2 * (2 : ℝ) ^ (1 - α) := by
      rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]
    ext i
    simp only [midpointVec_apply, glCaputoApprox_zero, Finset.sum_range_succ, Pi.add_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, glTrapWeight_self hn,
      glTrapWeight_self (Nat.succ_ne_zero n), glTrapWeight_pred_succ hn hα, glMidWeight_def]
    rw [hpow]
    have hsum : (1 / 2 : ℝ) * ((∑ k ∈ Finset.range n, glTrapWeight α δt k n * V k i) +
        (∑ k ∈ Finset.range n, glTrapWeight α δt k (n + 1) * V k i)) =
        ∑ k ∈ Finset.range n,
          (glTrapWeight α δt k (n + 1) + glTrapWeight α δt k n) / 2 * V k i := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hstep, hmidCap]
  have hCsum : C *ᵥ ∑ k ∈ Finset.range n, glMidWeight α δt k n • V k =
      ∑ k ∈ Finset.range n, glMidWeight α δt k n • (C *ᵥ V k) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdotSum : midpointVec (V n) (V (n + 1)) ⬝ᵥ
      (∑ k ∈ Finset.range n, glMidWeight α δt k n • (C *ᵥ V k)) =
      ∑ k ∈ Finset.range n, glMidWeight α δt k n *
        (midpointVec (V n) (V (n + 1)) ⬝ᵥ (C *ᵥ V k)) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hCsum, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hdotSum]
  ring

/-- **Refutation of the literal printed `\eqref{ener_est}` identity
(`AKSO-RAO-NAKRA-2023.tex`, line 990)**: omitting the time step `δt` in front of the third sum
`∑_{k=0}^{n-1} a_{k, n+1/2} (U̇^{n+1/2})ᵀ C U̇^k` fails on a genuine 1-DOF average-acceleration
Newmark + Grünwald–Letnikov step at `α = 1/2, η = 0, n = 1, δt = 2, M = K = C = I₁`. -/
theorem literal_ener_est_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 1 / 2
    let δt : ℝ := 2
    ∃ (U V A : ℕ → Fin 1 → ℝ),
      V 2 = (averageAccelerationScheme δt).velUpdate (V 1) (A 1) (A 2) ∧
      U 2 = (averageAccelerationScheme δt).displUpdate (U 1) (V 1) (A 1) (A 2) ∧
      M *ᵥ midpointVec (A 1) (A 2) + K *ᵥ midpointVec (U 1) (U 2) +
        C *ᵥ midpointVec (glCaputoApprox α 0 δt V 1) (glCaputoApprox α 0 δt V 2) = 0 ∧
      discreteMechanicalEnergy M K (U 2) (V 2) - discreteMechanicalEnergy M K (U 1) (V 1) ≠
        -(δt ^ (2 - α) / Real.Gamma (3 - α)) *
            (midpointVec (V 1) (V 2) ⬝ᵥ (C *ᵥ midpointVec (V 1) (V 2))) -
          ((2 : ℝ) ^ (1 - α) - 1) * (δt ^ (2 - α) / Real.Gamma (3 - α)) *
            (midpointVec (V 1) (V 2) ⬝ᵥ (C *ᵥ V 1)) -
          ∑ k ∈ Finset.range 1,
            glMidWeight α δt k 1 * (midpointVec (V 1) (V 2) ⬝ᵥ (C *ᵥ V k)) := by
  intro M K C α δt
  let V : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let A : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
  let Dmid : ℝ := (midpointVec (glCaputoApprox α 0 δt V 1) (glCaputoApprox α 0 δt V 2)) 0
  let U : ℕ → Fin 1 → ℝ := fun k _ ↦ match k with | 1 => -1 - Dmid | 2 => 1 - Dmid | _ => 0
  have hV : V 2 = (averageAccelerationScheme δt).velUpdate (V 1) (A 1) (A 2) := by
    ext i; simp [V, A, δt, GeneralizedAlphaScheme.velUpdate_apply, averageAccelerationScheme_gamma,
      averageAccelerationScheme_dt]
  have hU : U 2 = (averageAccelerationScheme δt).displUpdate (U 1) (V 1) (A 1) (A 2) := by
    ext i; simp [U, V, A, δt, GeneralizedAlphaScheme.displUpdate_apply,
      averageAccelerationScheme_beta, averageAccelerationScheme_dt]; ring
  have hmid : M *ᵥ midpointVec (A 1) (A 2) + K *ᵥ midpointVec (U 1) (U 2) +
      C *ᵥ midpointVec (glCaputoApprox α 0 δt V 1) (glCaputoApprox α 0 δt V 2) = 0 := by
    ext i; fin_cases i; simp [M, K, C, U, A, Dmid, midpointVec_apply]; ring
  refine ⟨U, V, A, hV, hU, hmid, ?_⟩
  have hstep := discreteGLEnergy_step_sub (M := M) (K := K) (C := C)
    Matrix.isSymm_one Matrix.isSymm_one (α := α) (by norm_num [α]) δt (n := 1)
    one_ne_zero U V A hV hU hmid
  rw [hstep]
  have hpow : δt ^ (2 - α) = δt * δt ^ (1 - α) := by
    rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add (by norm_num [δt]), Real.rpow_one]
  have hmidV : midpointVec (V 1) (V 2) = fun _ ↦ 1 := by
    ext i; simp [V, midpointVec_apply]; norm_num
  have hsqrt2_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hgl0_pos : 0 < glMidWeight α δt 0 1 := by
    rw [glMidWeight_def, glTrapWeight_zero_two, glTrapWeight_zero_one (by norm_num [α])]
    have hG_pos : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by norm_num [α])
    have h2_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h1a : 1 - α = 1 / 2 := by norm_num [α]
    rw [h1a]
    have hnum : 0 < (1 - α * (2 : ℝ) ^ (1 / 2 : ℝ)) + (1 / 2 : ℝ) := by norm_num [α]; linarith
    have hfac : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 - α) := div_pos h2_pos hG_pos
    change 0 < ((1 - α * (2 : ℝ) ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 - α)) +
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 - α))) / 2
    nlinarith
  rw [hpow, hmidV]
  simp only [Finset.sum_range_one, C, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  have hV0 : V 0 0 = 1 := rfl
  rw [hV0]
  have hmul_div : δt * δt ^ (1 - α) / Real.Gamma (3 - α) =
      δt * (δt ^ (1 - α) / Real.Gamma (3 - α)) := mul_div_assoc _ _ _
  rw [hmul_div]
  intro heq
  have : δt * glMidWeight α δt 0 1 = glMidWeight α δt 0 1 := by linarith
  dsimp [δt] at this
  linarith

/-- **Rigorous confirmation of Remark 5.1 (Grünwald–Letnikov energy non-monotonicity)**:
for `α = 1/2`, `η = 0`, `δt = 1`, `M = K = C = I_1`, there exists an exact midpoint
average-acceleration Newmark + Grünwald–Letnikov step at `n = 1` whose discrete mechanical energy
`E_Δ^{GL}` strictly increases (`E_Δ^{GL, 2} > E_Δ^{GL, 1}`). -/
theorem gl_energy_strict_increase_witness :
    ∃ (U V A : ℕ → Fin 1 → ℝ),
      V 2 = (averageAccelerationScheme (1 : ℝ)).velUpdate (V 1) (A 1) (A 2) ∧
      U 2 = (averageAccelerationScheme (1 : ℝ)).displUpdate (U 1) (V 1) (A 1) (A 2) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ midpointVec (A 1) (A 2) +
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ midpointVec (U 1) (U 2) +
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          midpointVec (glCaputoApprox (1 / 2) 0 1 V 1) (glCaputoApprox (1 / 2) 0 1 V 2) = 0 ∧
      discreteMechanicalEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (U 1) (V 1) <
        discreteMechanicalEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (U 2) (V 2) := by
  let g : ℝ := Real.Gamma (3 - (1 / 2 : ℝ))
  have hg_pos : 0 < g := Real.Gamma_pos_of_pos (by norm_num)
  let V : ℕ → Fin 1 → ℝ := fun k _ ↦ match k with | 0 => -100 | 1 => -10 | _ => 12
  let Dmid : ℝ :=
    (midpointVec (glCaputoApprox (1 / 2) 0 1 V 1) (glCaputoApprox (1 / 2) 0 1 V 2)) 0
  let u1 : ℝ := -(22 + Dmid) - 1 / 2
  let U : ℕ → Fin 1 → ℝ := fun k _ ↦ match k with | 1 => u1 | 2 => u1 + 1 | _ => 0
  let A : ℕ → Fin 1 → ℝ := fun _ _ ↦ 22
  have hV : V 2 = (averageAccelerationScheme (1 : ℝ)).velUpdate (V 1) (A 1) (A 2) := by
    ext i; simp [V, A, GeneralizedAlphaScheme.velUpdate_apply, averageAccelerationScheme_gamma,
      averageAccelerationScheme_dt]; norm_num
  have hU : U 2 = (averageAccelerationScheme (1 : ℝ)).displUpdate (U 1) (V 1) (A 1) (A 2) := by
    ext i; simp [U, V, A, GeneralizedAlphaScheme.displUpdate_apply, averageAccelerationScheme_beta,
      averageAccelerationScheme_dt]; ring
  have hmid : (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ midpointVec (A 1) (A 2) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ midpointVec (U 1) (U 2) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
        midpointVec (glCaputoApprox (1 / 2) 0 1 V 1) (glCaputoApprox (1 / 2) 0 1 V 2) = 0 := by
    ext i; fin_cases i; simp [U, A, u1, Dmid, midpointVec_apply]; ring
  refine ⟨U, V, A, hV, hU, hmid, ?_⟩
  have hstep := discreteGLEnergy_step_sub
    (M := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (K := 1) (C := 1)
    Matrix.isSymm_one Matrix.isSymm_one (α := 1 / 2) (by norm_num) 1 (n := 1)
    one_ne_zero U V A hV hU hmid
  have hmidV : midpointVec (V 1) (V 2) = fun _ ↦ 1 := by
    ext i; simp [V, midpointVec_apply]; norm_num
  have hgl0 : glMidWeight (1 / 2) 1 0 1 =
      (3 / 2 - (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) / (2 * g) := by
    rw [glMidWeight_def, glTrapWeight_zero_two, glTrapWeight_zero_one (by norm_num),
      Real.one_rpow, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    dsimp [g]; ring
  have hsqrt2_lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt2_gt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  rw [hmidV] at hstep
  simp only [Finset.sum_range_one, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Real.one_rpow, one_mul] at hstep
  have hV1 : V 1 0 = -10 := rfl
  have hV0 : V 0 0 = -100 := rfl
  rw [hgl0, hV1, hV0, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hstep
  have hnum_pos : 0 < -(1 : ℝ) - ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) * (-10) -
      ((3 / 2 - (1 / 2) * (2 : ℝ) ^ (1 / 2 : ℝ)) / 2) * (-100) := by nlinarith
  have hpos : 0 < discreteMechanicalEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (U 2) (V 2) -
      discreteMechanicalEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (U 1) (V 1) := by
    rw [hstep]
    have hrewrite :
        -(1 / g) * 1 - ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) * (1 / g) * (-10) -
          (3 / 2 - (1 / 2) * (2 : ℝ) ^ (1 / 2 : ℝ)) / (2 * g) * (-100) =
        (-(1 : ℝ) - ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) * (-10) -
          ((3 / 2 - (1 / 2) * (2 : ℝ) ^ (1 / 2 : ℝ)) / 2) * (-100)) / g := by
      field_simp [hg_pos.ne']
    change 0 < -(1 / g) * 1 - ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) * (1 / g) * (-10) -
      (3 / 2 - (1 / 2) * (2 : ℝ) ^ (1 / 2 : ℝ)) / (2 * g) * (-100)
    rw [hrewrite]; exact div_pos hnum_pos hg_pos
  linarith

end GrunwaldLetnikov

/-! ### 4. Section 5.5 Initial Condition Regularity and Boundary Analysis -/

section InitialConditionAnalysis

/-- Longitudinal initial displacement `u(x, 0) = x (ℓ³/8 - |x - ℓ/2|³)` from `\eqref{CI}`. -/
noncomputable def exampleInitU (ℓ x : ℝ) : ℝ :=
  x * (ℓ ^ 3 / 8 - |x - ℓ / 2| ^ 3)

theorem exampleInitU_def (ℓ : ℝ) :
    exampleInitU ℓ = fun x ↦ x * (ℓ ^ 3 / 8 - |x - ℓ / 2| ^ 3) := rfl

@[simp, grind =]
theorem exampleInitU_apply (ℓ x : ℝ) :
    exampleInitU ℓ x = x * (ℓ ^ 3 / 8 - |x - ℓ / 2| ^ 3) := rfl

/-- Transverse initial displacement `w(x, 0) = x (x - ℓ/2) (ℓ³/8 - |x - ℓ/2|³)` from
`\eqref{CI}`. -/
noncomputable def exampleInitW (ℓ x : ℝ) : ℝ :=
  x * (x - ℓ / 2) * (ℓ ^ 3 / 8 - |x - ℓ / 2| ^ 3)

theorem exampleInitW_def (ℓ : ℝ) :
    exampleInitW ℓ = fun x ↦ x * (x - ℓ / 2) * (ℓ ^ 3 / 8 - |x - ℓ / 2| ^ 3) := rfl

@[simp, grind =]
theorem exampleInitW_apply (ℓ x : ℝ) :
    exampleInitW ℓ x = x * (x - ℓ / 2) * (ℓ ^ 3 / 8 - |x - ℓ / 2| ^ 3) := rfl

/-- Left Dirichlet boundary value `exampleInitU ℓ 0 = 0`. -/
theorem exampleInitU_zero (ℓ : ℝ) : exampleInitU ℓ 0 = 0 := by simp

/-- Right Dirichlet boundary value `exampleInitU ℓ ℓ = 0` for `ℓ ≥ 0`. -/
theorem exampleInitU_length {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : exampleInitU ℓ ℓ = 0 := by
  rw [exampleInitU_apply, show ℓ - ℓ / 2 = ℓ / 2 by ring, abs_of_nonneg (by linarith)]; ring

/-- Left Dirichlet boundary value `exampleInitW ℓ 0 = 0`. -/
theorem exampleInitW_zero (ℓ : ℝ) : exampleInitW ℓ 0 = 0 := by simp

/-- Right Dirichlet boundary value `exampleInitW ℓ ℓ = 0` for `ℓ ≥ 0`. -/
theorem exampleInitW_length {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : exampleInitW ℓ ℓ = 0 := by
  rw [exampleInitW_apply, show ℓ - ℓ / 2 = ℓ / 2 by ring, abs_of_nonneg (by linarith)]; ring

private lemma hasDerivAt_abs_cube (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ 3) (3 * t * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : (fun s : ℝ ↦ |s| ^ 3) =ᶠ[nhds t] fun s : ℝ ↦ (-s) ^ 3 := by
      filter_upwards [gt_mem_nhds ht] with s hs; rw [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ 3) (3 * t * |t|) t := by
      have hc := (hasDerivAt_pow 3 (-t)).comp t (hasDerivAt_neg t)
      have hval : (3 : ℕ) * (-t) ^ (3 - 1) * (-1) = 3 * t * |t| := by
        rw [abs_of_neg ht]; norm_num; ring
      simpa only [Function.comp_def, hval] using hc
    exact hd.congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero, show (3 : ℝ) * 0 * |(0 : ℝ)| = 0 by simp]
    have hEq : (fun s : ℝ ↦ s⁻¹ • (|0 + s| ^ 3 - |(0 : ℝ)| ^ 3)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun s : ℝ ↦ s * |s| := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      simp only [zero_add, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne hs' with hneg | hpos
      · rw [abs_of_neg hneg]; field_simp [hs']
      · rw [abs_of_pos hpos]; field_simp [hs']
    refine Filter.Tendsto.congr' hEq.symm ?_
    have htend : Filter.Tendsto (fun s : ℝ ↦ s * |s|) (nhdsWithin 0 {0}ᶜ) (nhds (0 * |(0 : ℝ)|)) :=
      ((continuous_id.mul continuous_abs).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using htend
  · have hEq : (fun s : ℝ ↦ |s| ^ 3) =ᶠ[nhds t] fun s : ℝ ↦ s ^ 3 := by
      filter_upwards [lt_mem_nhds ht] with s hs; rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t * |t|) t := by
      have hc := hasDerivAt_pow 3 t
      have hval : (3 : ℕ) * t ^ (3 - 1) = 3 * t * |t| := by rw [abs_of_pos ht]; norm_num; ring
      simpa only [hval] using hc
    exact hd.congr_of_eventuallyEq hEq

private lemma hasDerivAt_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : (fun s : ℝ ↦ s * |s|) =ᶠ[nhds t] fun s : ℝ ↦ -(s ^ 2) := by
      filter_upwards [gt_mem_nhds ht] with s hs; rw [abs_of_neg hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (2 * |t|) t := by
      have hc := (hasDerivAt_pow 2 t).neg
      have hval : -((2 : ℕ) * t ^ (2 - 1)) = 2 * |t| := by
        rw [abs_of_neg ht]; norm_num
      have hfun : (-(fun s : ℝ ↦ s ^ 2)) = fun s : ℝ ↦ -(s ^ 2) := rfl
      rw [hfun, hval] at hc; exact hc
    exact hd.congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero, show (2 : ℝ) * |(0 : ℝ)| = 0 by simp]
    have hEq : (fun s : ℝ ↦ s⁻¹ • ((0 + s) * |0 + s| - 0 * |(0 : ℝ)|)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun s : ℝ ↦ |s| := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 0 := hs
      simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]; field_simp [hs']
    refine Filter.Tendsto.congr' hEq.symm ?_
    have htend : Filter.Tendsto (fun s : ℝ ↦ |s|) (nhdsWithin 0 {0}ᶜ) (nhds |(0 : ℝ)|) :=
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using htend
  · have hEq : (fun s : ℝ ↦ s * |s|) =ᶠ[nhds t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs; rw [abs_of_pos hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * |t|) t := by
      have hc := hasDerivAt_pow 2 t
      have hval : (2 : ℕ) * t ^ (2 - 1) = 2 * |t| := by rw [abs_of_pos ht]; norm_num
      simpa only [hval] using hc
    exact hd.congr_of_eventuallyEq hEq

private lemma hasDerivAt_mul_abs_cube (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * |s| ^ 3) (4 * |t| ^ 3) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * |s| ^ 3) (1 * |t| ^ 3 + t * (3 * t * |t|)) t :=
    (hasDerivAt_id t).mul (hasDerivAt_abs_cube t)
  have hval : 1 * |t| ^ 3 + t * (3 * t * |t|) = 4 * |t| ^ 3 := by
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    calc 1 * |t| ^ 3 + t * (3 * t * |t|) = |t| ^ 3 + 3 * t ^ 2 * |t| := by ring
      _ = |t| ^ 3 + 3 * |t| ^ 2 * |t| := by rw [hsq]
      _ = 4 * |t| ^ 3 := by ring
  rwa [hval] at h1

private lemma contDiff_two_abs_cube : ContDiff ℝ 2 (fun t : ℝ ↦ |t| ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_cube t).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ |t| ^ 3) = fun t : ℝ ↦ 3 * (t * |t|) := by
    ext t; rw [(hasDerivAt_abs_cube t).deriv]; ring
  rw [hderiv, show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ ((hasDerivAt_mul_abs t).const_mul 3).differentiableAt, by simp, ?_⟩
  have hderiv2 : deriv (fun t : ℝ ↦ 3 * (t * |t|)) = fun t : ℝ ↦ 6 * |t| := by
    ext t; rw [((hasDerivAt_mul_abs t).const_mul 3).deriv]; ring
  rw [hderiv2, show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
  exact continuous_const.mul continuous_abs

private lemma contDiff_three_mul_abs_cube : ContDiff ℝ 3 (fun t : ℝ ↦ t * |t| ^ 3) := by
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mul_abs_cube t).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ t * |t| ^ 3) = fun t : ℝ ↦ 4 * |t| ^ 3 := by
    ext t; exact (hasDerivAt_mul_abs_cube t).deriv
  rw [hderiv]; exact contDiff_const.mul contDiff_two_abs_cube

private lemma hasDerivAt_exampleInitW (ℓ x : ℝ) :
    HasDerivAt (exampleInitW ℓ)
      ((2 * x - ℓ / 2) * (ℓ ^ 3 / 8 - |x - ℓ / 2| ^ 3) +
        x * (x - ℓ / 2) * (-(3 * (x - ℓ / 2) * |x - ℓ / 2|))) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * (s - ℓ / 2)) (2 * x - ℓ / 2) x := by
    have h := (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const (ℓ / 2))
    have hfun : (id * fun s : ℝ ↦ id s - ℓ / 2) = fun s : ℝ ↦ s * (s - ℓ / 2) := rfl
    rw [hfun, show 1 * (id x - ℓ / 2) + id x * 1 = 2 * x - ℓ / 2 by simp; ring] at h
    exact h
  have h2 : HasDerivAt (fun s : ℝ ↦ ℓ ^ 3 / 8 - |s - ℓ / 2| ^ 3)
      (-(3 * (x - ℓ / 2) * |x - ℓ / 2|)) x := by
    have hc := (hasDerivAt_abs_cube (x - ℓ / 2)).comp x ((hasDerivAt_id x).sub_const (ℓ / 2))
    have hcf : ((fun s : ℝ ↦ |s| ^ 3) ∘ fun s : ℝ ↦ id s - ℓ / 2) =
        fun s : ℝ ↦ |s - ℓ / 2| ^ 3 := rfl
    rw [hcf] at hc
    have hsub := (hasDerivAt_const x (ℓ ^ 3 / 8)).sub hc
    have hsf : ((fun _ : ℝ ↦ ℓ ^ 3 / 8) - fun s : ℝ ↦ |s - ℓ / 2| ^ 3) =
        fun s : ℝ ↦ ℓ ^ 3 / 8 - |s - ℓ / 2| ^ 3 := rfl
    rw [hsf, show 0 - 3 * (x - ℓ / 2) * |x - ℓ / 2| * 1 =
      -(3 * (x - ℓ / 2) * |x - ℓ / 2|) by ring] at hsub
    exact hsub
  have hprod := h1.mul h2
  have hpf : ((fun s : ℝ ↦ s * (s - ℓ / 2)) * fun s : ℝ ↦ ℓ ^ 3 / 8 - |s - ℓ / 2| ^ 3) =
      exampleInitW ℓ := rfl
  rwa [hpf] at hprod

/-- Exact first derivative of `exampleInitW ℓ` at `x = 0` for `ℓ ≥ 0`: `w'(0, 0) = 0`. -/
theorem deriv_exampleInitW_zero {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : deriv (exampleInitW ℓ) 0 = 0 := by
  rw [(hasDerivAt_exampleInitW ℓ 0).deriv, zero_sub, abs_neg, abs_of_nonneg (by linarith)]; ring

/-- Exact first derivative of `exampleInitW ℓ` at `x = ℓ` for `ℓ ≥ 0`:
`w'(ℓ, 0) = -(3 / 8) ℓ⁴`. -/
theorem deriv_exampleInitW_length {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    deriv (exampleInitW ℓ) ℓ = -(3 / 8) * ℓ ^ 4 := by
  rw [(hasDerivAt_exampleInitW ℓ ℓ).deriv, show ℓ - ℓ / 2 = ℓ / 2 by ring,
    abs_of_nonneg (by linarith)]; ring

/-- **Failure of the right clamped boundary condition for `\eqref{CI}`**: for every `ℓ > 0`,
`w'(ℓ, 0) = -(3 / 8) ℓ⁴ ≠ 0`, so `w(·, 0) ∉ H_0^2(0, ℓ)`. -/
theorem deriv_exampleInitW_length_ne_zero {ℓ : ℝ} (hℓ : 0 < ℓ) :
    deriv (exampleInitW ℓ) ℓ ≠ 0 := by
  rw [deriv_exampleInitW_length hℓ.le]
  have hpos : (0 : ℝ) < (3 / 8) * ℓ ^ 4 := by positivity
  linarith

/-- `exampleInitU ℓ` is `C²` on all of `ℝ` (correcting line 1029 of `AKSO-RAO-NAKRA-2023.tex`,
which claimed a second-derivative discontinuity at `x = ℓ / 2`). -/
theorem contDiff_two_exampleInitU (ℓ : ℝ) : ContDiff ℝ 2 (exampleInitU ℓ) := by
  rw [exampleInitU_def]
  exact contDiff_id.mul (contDiff_const.sub (contDiff_two_abs_cube.comp
    (contDiff_id.sub contDiff_const)))

private lemma deriv_poly4 (a b c d e : ℝ) :
    deriv (fun s : ℝ ↦ a * s ^ 4 + b * s ^ 3 + c * s ^ 2 + d * s + e) =
      fun s ↦ (4 * a) * s ^ 3 + (3 * b) * s ^ 2 + (2 * c) * s + d := by
  ext s
  have htot := ((((hasDerivAt_pow 4 s).const_mul a).add ((hasDerivAt_pow 3 s).const_mul b)).add
    ((hasDerivAt_pow 2 s).const_mul c)).add ((hasDerivAt_id s).const_mul d) |>.add
    (hasDerivAt_const s e)
  have hfun : (((((fun y ↦ a * y ^ 4) + fun y ↦ b * y ^ 3) + fun y ↦ c * y ^ 2) +
      fun y ↦ d * id y) + fun _ ↦ e) =
      fun s : ℝ ↦ a * s ^ 4 + b * s ^ 3 + c * s ^ 2 + d * s + e := rfl
  rw [hfun] at htot
  rw [htot.deriv]; norm_num; ring

private lemma deriv_poly5 (a b c d e f : ℝ) :
    deriv (fun s : ℝ ↦ a * s ^ 5 + b * s ^ 4 + c * s ^ 3 + d * s ^ 2 + e * s + f) =
      fun s ↦ (5 * a) * s ^ 4 + (4 * b) * s ^ 3 + (3 * c) * s ^ 2 + (2 * d) * s + e := by
  ext s
  have htot := (((((hasDerivAt_pow 5 s).const_mul a).add ((hasDerivAt_pow 4 s).const_mul b)).add
    ((hasDerivAt_pow 3 s).const_mul c)).add ((hasDerivAt_pow 2 s).const_mul d)).add
    ((hasDerivAt_id s).const_mul e) |>.add (hasDerivAt_const s f)
  have hfun : ((((((fun y ↦ a * y ^ 5) + fun y ↦ b * y ^ 4) + fun y ↦ c * y ^ 3) +
      fun y ↦ d * y ^ 2) + fun y ↦ e * id y) + fun _ ↦ f) =
      fun s : ℝ ↦ a * s ^ 5 + b * s ^ 4 + c * s ^ 3 + d * s ^ 2 + e * s + f := rfl
  rw [hfun] at htot
  rw [htot.deriv]; norm_num; ring

private lemma not_continuous_of_jump {f : ℝ → ℝ} {x₀ a b c d : ℝ}
    (hright : ∀ x, x₀ < x → f x = a * x + b)
    (hleft : ∀ x, x < x₀ → f x = c * x + d)
    (hjump : a * x₀ + b ≠ c * x₀ + d) : ¬ Continuous f := by
  intro hcont
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htR : Filter.Tendsto (fun n : ℕ ↦ x₀ + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds x₀) := by
    have h := (tendsto_const_nhds (x := x₀)).add h0
    rwa [add_zero] at h
  have htL : Filter.Tendsto (fun n : ℕ ↦ x₀ - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds x₀) := by
    have h := (tendsto_const_nhds (x := x₀)).sub h0
    rwa [sub_zero] at h
  have hlimR : Filter.Tendsto (fun n : ℕ ↦ f (x₀ + 1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds (a * x₀ + b)) := by
    have hfn : (fun n : ℕ ↦ f (x₀ + 1 / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ a * (x₀ + 1 / ((n : ℝ) + 1)) + b := by
      ext n; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hright _ (by linarith)
    rw [hfn]
    exact (((continuous_const.mul continuous_id).add continuous_const).tendsto x₀).comp htR
  have hlimL : Filter.Tendsto (fun n : ℕ ↦ f (x₀ - 1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds (c * x₀ + d)) := by
    have hfn : (fun n : ℕ ↦ f (x₀ - 1 / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ c * (x₀ - 1 / ((n : ℝ) + 1)) + d := by
      ext n; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hleft _ (by linarith)
    rw [hfn]
    exact (((continuous_const.mul continuous_id).add continuous_const).tendsto x₀).comp htL
  exact hjump ((tendsto_nhds_unique ((hcont.tendsto x₀).comp htR) hlimR).symm.trans
    (tendsto_nhds_unique ((hcont.tendsto x₀).comp htL) hlimL))

private lemma iteratedDeriv_three_poly4 (a b c d e x : ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ a * s ^ 4 + b * s ^ 3 + c * s ^ 2 + d * s + e) x =
      24 * a * x + 6 * b := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, deriv_poly4]
  have h2 : (fun s : ℝ ↦ 4 * a * s ^ 3 + 3 * b * s ^ 2 + 2 * c * s + d) =
      fun s : ℝ ↦ 0 * s ^ 4 + (4 * a) * s ^ 3 + (3 * b) * s ^ 2 + (2 * c) * s + d := by
    ext s; ring
  rw [h2, deriv_poly4]
  have h3 : (fun s : ℝ ↦ 4 * 0 * s ^ 3 + 3 * (4 * a) * s ^ 2 + 2 * (3 * b) * s + 2 * c) =
      fun s : ℝ ↦ 0 * s ^ 4 + 0 * s ^ 3 + (12 * a) * s ^ 2 + (6 * b) * s + 2 * c := by
    ext s; ring
  rw [h3, deriv_poly4]; ring

private lemma iteratedDeriv_four_poly5 (a b c d e f x : ℝ) :
    iteratedDeriv 4 (fun s : ℝ ↦ a * s ^ 5 + b * s ^ 4 + c * s ^ 3 + d * s ^ 2 + e * s + f) x =
      120 * a * x + 24 * b := by
  rw [iteratedDeriv_succ', deriv_poly5, iteratedDeriv_three_poly4]; ring

/-- The third derivative of `exampleInitU ℓ` has a jump discontinuity at `x = ℓ / 2` for `ℓ ≠ 0`
(limits `-3 ℓ` from the right and `3 ℓ` from the left). -/
theorem not_continuous_iteratedDeriv_three_exampleInitU {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    ¬ Continuous (iteratedDeriv 3 (exampleInitU ℓ)) := by
  refine not_continuous_of_jump (x₀ := ℓ / 2) (a := -24) (b := 9 * ℓ) (c := 24) (d := -9 * ℓ)
    ?_ ?_ (by intro h; apply hℓ; linarith)
  · intro x hx
    have hEq : exampleInitU ℓ =ᶠ[nhds x]
        fun s : ℝ ↦ (-1) * s ^ 4 + (3 * ℓ / 2) * s ^ 3 +
          (-(3 * ℓ ^ 2 / 4)) * s ^ 2 + (ℓ ^ 3 / 4) * s + 0 := by
      filter_upwards [lt_mem_nhds hx] with s hs
      rw [exampleInitU_apply, abs_of_pos (by linarith)]; ring
    rw [hEq.iteratedDeriv_eq 3, iteratedDeriv_three_poly4]; ring
  · intro x hx
    have hEq : exampleInitU ℓ =ᶠ[nhds x]
        fun s : ℝ ↦ (1) * s ^ 4 + (-(3 * ℓ / 2)) * s ^ 3 +
          (3 * ℓ ^ 2 / 4) * s ^ 2 + 0 * s + 0 := by
      filter_upwards [gt_mem_nhds hx] with s hs
      rw [exampleInitU_apply, abs_of_neg (by linarith)]; ring
    rw [hEq.iteratedDeriv_eq 3, iteratedDeriv_three_poly4]; ring

/-- `exampleInitW ℓ` is `C³` on all of `ℝ` (confirming the `C³` regularity claim of Section 5.5).
-/
theorem contDiff_three_exampleInitW (ℓ : ℝ) : ContDiff ℝ 3 (exampleInitW ℓ) := by
  have hrewrite : exampleInitW ℓ =
      fun x : ℝ ↦ x * (x - ℓ / 2) * (ℓ ^ 3 / 8) - x * ((x - ℓ / 2) * |x - ℓ / 2| ^ 3) := by
    ext x; simp only [exampleInitW_apply]; ring
  rw [hrewrite]
  exact ((contDiff_id.mul (contDiff_id.sub contDiff_const)).mul contDiff_const).sub
    (contDiff_id.mul (contDiff_three_mul_abs_cube.comp (contDiff_id.sub contDiff_const)))

/-- The fourth derivative of `exampleInitW ℓ` has a jump discontinuity at `x = ℓ / 2` for `ℓ ≠ 0`
(limits `-12 ℓ` from the right and `12 ℓ` from the left). -/
theorem not_continuous_iteratedDeriv_four_exampleInitW {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    ¬ Continuous (iteratedDeriv 4 (exampleInitW ℓ)) := by
  refine not_continuous_of_jump (x₀ := ℓ / 2) (a := -120) (b := 48 * ℓ) (c := 120) (d := -48 * ℓ)
    ?_ ?_ (by intro h; apply hℓ; linarith)
  · intro x hx
    have hEq : exampleInitW ℓ =ᶠ[nhds x]
        fun s : ℝ ↦ (-1) * s ^ 5 + (2 * ℓ) * s ^ 4 + (-(3 * ℓ ^ 2 / 2)) * s ^ 3 +
          (5 * ℓ ^ 3 / 8) * s ^ 2 + (-(ℓ ^ 4 / 8)) * s + 0 := by
      filter_upwards [lt_mem_nhds hx] with s hs
      rw [exampleInitW_apply, abs_of_pos (by linarith)]; ring
    rw [hEq.iteratedDeriv_eq 4, iteratedDeriv_four_poly5]; ring
  · intro x hx
    have hEq : exampleInitW ℓ =ᶠ[nhds x]
        fun s : ℝ ↦ (1) * s ^ 5 + (-(2 * ℓ)) * s ^ 4 + (3 * ℓ ^ 2 / 2) * s ^ 3 +
          (-(3 * ℓ ^ 3 / 8)) * s ^ 2 + 0 * s + 0 := by
      filter_upwards [gt_mem_nhds hx] with s hs
      rw [exampleInitW_apply, abs_of_neg (by linarith)]; ring
    rw [hEq.iteratedDeriv_eq 4, iteratedDeriv_four_poly5]; ring

end InitialConditionAnalysis

end Papers.arxiv_2405_18619

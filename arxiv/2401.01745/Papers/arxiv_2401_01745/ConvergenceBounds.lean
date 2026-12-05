module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStageRecurrence
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2401_01745.ExponentialMultirate
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First-Order Convergence Analysis of emRKC

Formalization of Section 4.5 (`src/exp_mES.tex:184-238`, Theorem `thm:convergence`) of
`arXiv:2401.01745` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Autonomous step family `emrkcAutonomousStep`, total right-hand side `emrkcTotalRHS`, and
  linear scaling `η ≤ (2 / β(ε)) Δt` of the auxiliary step size.
* Telescoping matrix-polynomial and `phiSeries` Lipschitz bounds for state-dependent matrices
  `Λ(y)` (`norm_phiSeries_one_sub_phiSeries_one_mulVec_le`).
* Uniform boundedness, Lipschitz regularity, and `O(η)` consistency (`eq:acc_1`, `eq:acc_tfe`) of
  `emrkcAveragedForce` on closed balls for arbitrary inner stage counts `m ≥ 1`.
* Uniform flow-to-Euler error bounds (`norm_flowOfLipschitz_sub_self_le`,
  `norm_flowOfLipschitz_sub_euler_le`) for `TauCeti.flowOfLipschitz`.
* Main local truncation and global convergence theorems are proved in
  `Papers.arxiv_2401_01745.Convergence`.
-/

public section

namespace Papers.arxiv_2401_01745

open Filter MeasureTheory NumericalAnalysis Set
open scoped Matrix NNReal

private lemma lip_norm_le {E : Type*} [NormedAddCommGroup E] {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (u v : E) : ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := by
  simpa [dist_eq_norm] using hf.dist_le_mul u v

/-! ### Autonomous emRKC Step Family and Telescoping Matrix Bounds -/

section AutonomousDefs

/-- Autonomous emRKC single-step map `Φ(Δt, y)` for `y' = f_F y + f_S y + Λ y *ᵥ (y - y_∞ y)`. -/
noncomputable def emrkcAutonomousStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (fF fS : (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS : ℝ) (dt : ℝ) (y : ι → ℝ) : ι → ℝ :=
  emrkcStep Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps rhoF rhoS 0 dt y

/-- Definitional unfolding of `emrkcAutonomousStep`. -/
theorem emrkcAutonomousStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (fF fS : (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS : ℝ) :
    emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS =
      fun dt y ↦ emrkcStep Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps rhoF rhoS 0 dt y := by
  rfl

@[simp, grind =]
theorem emrkcAutonomousStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (fF fS : (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS dt : ℝ) (y : ι → ℝ) :
    emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS dt y =
      emrkcStep Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps rhoF rhoS 0 dt y := by rfl

theorem emrkcAutonomousStep_zero_dt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (fF fS : (ι → ℝ) → (ι → ℝ)) (eps rhoF rhoS : ℝ) (y : ι → ℝ) :
    emrkcAutonomousStep Λ y_inf fF fS eps rhoF rhoS 0 y = y := by
  rw [emrkcAutonomousStep_apply, emrkcStep_zero_dt]

/-- Autonomous full vector field `f_F y + f_S y + Λ y *ᵥ (y - y_∞ y)`. -/
noncomputable def emrkcTotalRHS {ι : Type*} [Fintype ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (fF fS : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : ι → ℝ :=
  fF y + fS y + Λ y *ᵥ (y - y_inf y)

/-- Definitional unfolding of `emrkcTotalRHS`. -/
theorem emrkcTotalRHS_def {ι : Type*} [Fintype ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (fF fS : (ι → ℝ) → (ι → ℝ)) :
    emrkcTotalRHS Λ y_inf fF fS = fun y ↦ fF y + fS y + Λ y *ᵥ (y - y_inf y) := by rfl

@[simp, grind =]
theorem emrkcTotalRHS_apply {ι : Type*} [Fintype ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    (fF fS : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) :
    emrkcTotalRHS Λ y_inf fF fS y = fF y + fS y + Λ y *ᵥ (y - y_inf y) := by rfl

/-- Auxiliary step size `η = 2 Δt / ℓ_s` selected inside `emrkcStep`. -/
noncomputable def emrkcEta (dt rhoS eps : ℝ) : ℝ :=
  2 * dt / (emrkcGetStages dt rhoS eps).2

/-- Definitional unfolding of `emrkcEta`. -/
theorem emrkcEta_def (dt rhoS eps : ℝ) :
    emrkcEta dt rhoS eps = 2 * dt / (emrkcGetStages dt rhoS eps).2 := by rfl

/-- Nonnegativity of `emrkcEta` for `Δt ≥ 0` and `ε < 3 / 2`. -/
theorem emrkcEta_nonneg {dt rhoS eps : ℝ} (hdt : 0 ≤ dt) (heps : eps < 3 / 2) :
    0 ≤ emrkcEta dt rhoS eps := by
  have hβ : 0 < rkcBeta eps := by rw [rkcBeta_def]; linarith
  have hs_pos : (0 : ℝ) < ((emrkcGetStages dt rhoS eps).1 : ℝ) :=
    Nat.cast_pos.mpr (one_le_emrkcGetStages dt rhoS eps)
  have hellS_pos : 0 < (emrkcGetStages dt rhoS eps).2 := by
    rw [emrkcGetStages_snd]; exact mul_pos hβ (sq_pos_of_pos hs_pos)
  rw [emrkcEta_def]; exact div_nonneg (mul_nonneg two_pos.le hdt) hellS_pos.le

/-- Positivity of `emrkcEta` when `0 < Δt` and `ε < 3 / 2`. -/
theorem emrkcEta_pos {dt rhoS eps : ℝ} (hdt : 0 < dt) (heps : eps < 3 / 2) :
    0 < emrkcEta dt rhoS eps := by
  have hβ : 0 < rkcBeta eps := by rw [rkcBeta_def]; linarith
  have hs_pos : (0 : ℝ) < ((emrkcGetStages dt rhoS eps).1 : ℝ) :=
    Nat.cast_pos.mpr (one_le_emrkcGetStages dt rhoS eps)
  have hellS_pos : 0 < (emrkcGetStages dt rhoS eps).2 := by
    rw [emrkcGetStages_snd]; exact mul_pos hβ (sq_pos_of_pos hs_pos)
  rw [emrkcEta_def]; exact div_pos (mul_pos two_pos hdt) hellS_pos

/-- Linear scaling `emrkcEta Δt ρ_S ε ≤ (2 / β(ε)) * Δt` (`η = O(Δt)` in `thm:convergence`). -/
theorem emrkcEta_le_two_div_beta_mul {dt rhoS eps : ℝ} (hdt : 0 ≤ dt) (heps : eps < 3 / 2) :
    emrkcEta dt rhoS eps ≤ (2 / rkcBeta eps) * dt := by
  have hβ : 0 < rkcBeta eps := by rw [rkcBeta_def]; linarith
  have hs1 : (1 : ℝ) ≤ ((emrkcGetStages dt rhoS eps).1 : ℝ) := by
    exact_mod_cast one_le_emrkcGetStages dt rhoS eps
  have hβ_le : rkcBeta eps ≤ (emrkcGetStages dt rhoS eps).2 := by
    rw [emrkcGetStages_snd]
    have hsq : (1 : ℝ) ≤ ((emrkcGetStages dt rhoS eps).1 : ℝ) ^ 2 := by nlinarith
    exact (le_mul_of_one_le_right hβ.le hsq)
  rw [emrkcEta_def, show (2 / rkcBeta eps) * dt = 2 * dt / rkcBeta eps by ring]
  exact div_le_div_of_nonneg_left (mul_nonneg two_pos.le hdt) hβ hβ_le

private lemma norm_matrix_pow_mulVec_le' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v : ι → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖)
    (k : ℕ) (v : ι → ℝ) : ‖(A ^ k) *ᵥ v‖ ≤ M ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    calc ‖A *ᵥ ((A ^ k) *ᵥ v)‖ ≤ M * ‖(A ^ k) *ᵥ v‖ := hA _
      _ ≤ M * (M ^ k * ‖v‖) := mul_le_mul_of_nonneg_left ih hM
      _ = (M * M ^ k) * ‖v‖ := by ring

private lemma norm_phiSeries_one_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v : ι → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖)
    (s : ℝ) (v : ι → ℝ) :
    ‖NumericalAnalysis.phiSeries 1 (s • A) *ᵥ v‖ ≤ Real.exp (|s| * M) * ‖v‖ := by
  have hs := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 1 (s • A) v
  let g : ℕ → ℝ := fun k ↦ ‖v‖ * ((|s| * M) ^ k / (k.factorial : ℝ))
  have hg_sum : Summable g :=
    (Real.summable_pow_div_factorial (|s| * M)).mul_left ‖v‖
  have hle : ∀ k : ℕ, ‖(((k + 1).factorial : ℚ)⁻¹) • ((s • A) ^ k *ᵥ v)‖ ≤ g k := fun k ↦ by
    have hfac : (((k + 1).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ := by
      have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      rw [inv_le_inv₀ (by positivity) hk_pos]
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    rw [← inv_natCast_smul_eq ℝ ℚ (k + 1).factorial, norm_smul,
      Real.norm_of_nonneg (by positivity), smul_pow, Matrix.smul_mulVec, norm_smul,
      Real.norm_eq_abs, abs_pow]
    calc (((k + 1).factorial : ℝ)⁻¹) * (|s| ^ k * ‖(A ^ k) *ᵥ v‖)
        ≤ (k.factorial : ℝ)⁻¹ * (|s| ^ k * (M ^ k * ‖v‖)) :=
            mul_le_mul hfac
              (mul_le_mul_of_nonneg_left (norm_matrix_pow_mulVec_le' A hM hA k v) (by positivity))
              (by positivity) (by positivity)
      _ = g k := by dsimp [g]; rw [mul_pow]; ring
  have hfn_sum : Summable fun k ↦ ‖(((k + 1).factorial : ℚ)⁻¹) • ((s • A) ^ k *ᵥ v)‖ :=
    hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hnorm_sum := (norm_tsum_le_tsum_norm hfn_sum).trans (hfn_sum.tsum_le_tsum hle hg_sum)
  rw [hs.tsum_eq] at hnorm_sum
  refine hnorm_sum.trans_eq ?_
  dsimp [g]
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, mul_comm]

private lemma norm_matrix_pow_sub_pow_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hA : ∀ v : ι → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖) (hB : ∀ v : ι → ℝ, ‖B *ᵥ v‖ ≤ M * ‖v‖)
    (hAB : ∀ v : ι → ℝ, ‖(A - B) *ᵥ v‖ ≤ d * ‖v‖) (k : ℕ) (v : ι → ℝ) :
    ‖(A ^ k - B ^ k) *ᵥ v‖ ≤ (k : ℝ) * M ^ (k - 1) * d * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : A ^ (k + 1) - B ^ (k + 1) = A * (A ^ k - B ^ k) + (A - B) * B ^ k := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h2 : ‖(A - B) *ᵥ ((B ^ k) *ᵥ v)‖ ≤ d * (M ^ k * ‖v‖) :=
      (hAB _).trans (mul_le_mul_of_nonneg_left (norm_matrix_pow_mulVec_le' B hM hB k v) hd)
    cases k with
    | zero =>
      simp only [pow_zero, sub_self, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.one_mulVec,
        zero_add, Nat.cast_one, Nat.sub_self, one_mul] at h2 ⊢
      exact h2
    | succ j =>
      have htri := norm_add_le (A *ᵥ ((A ^ (j + 1) - B ^ (j + 1)) *ᵥ v))
        ((A - B) *ᵥ ((B ^ (j + 1)) *ᵥ v))
      have h1 : ‖A *ᵥ ((A ^ (j + 1) - B ^ (j + 1)) *ᵥ v)‖ ≤
          M * (((j + 1 : ℕ) : ℝ) * M ^ (j + 1 - 1) * d * ‖v‖) :=
        (hA _).trans (mul_le_mul_of_nonneg_left ih hM)
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      calc ‖A *ᵥ ((A ^ (j + 1) - B ^ (j + 1)) *ᵥ v) +
              (A - B) *ᵥ ((B ^ (j + 1)) *ᵥ v)‖
          ≤ M * (((j : ℝ) + 1) * M ^ j * d * ‖v‖) + d * (M ^ (j + 1) * ‖v‖) := by linarith
        _ = ((j : ℝ) + 1 + 1) * M ^ (j + 1) * d * ‖v‖ := by rw [pow_succ']; ring

/-- Operator-difference Lipschitz bound for `phiSeries 1 (s • A)`. -/
theorem norm_phiSeries_one_sub_phiSeries_one_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hA : ∀ v : ι → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖) (hB : ∀ v : ι → ℝ, ‖B *ᵥ v‖ ≤ M * ‖v‖)
    (hAB : ∀ v : ι → ℝ, ‖(A - B) *ᵥ v‖ ≤ d * ‖v‖) (s : ℝ) (v : ι → ℝ) :
    ‖(NumericalAnalysis.phiSeries 1 (s • A) - NumericalAnalysis.phiSeries 1 (s • B)) *ᵥ v‖ ≤
      |s| * Real.exp (|s| * M) * d * ‖v‖ := by
  have hsA := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 1 (s • A) v
  have hsB := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 1 (s • B) v
  have hsub := hsA.sub hsB
  rw [← Matrix.sub_mulVec] at hsub
  let term : ℕ → ι → ℝ := fun k ↦
    (((k + 1).factorial : ℚ)⁻¹) • ((s • A) ^ k *ᵥ v) -
      (((k + 1).factorial : ℚ)⁻¹) • ((s • B) ^ k *ᵥ v)
  let g : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 0
    | m + 1 => (|s| * d * ‖v‖) * ((|s| * M) ^ m / (m.factorial : ℝ))
  have hsA_bd : ∀ w : ι → ℝ, ‖(s • A) *ᵥ w‖ ≤ (|s| * M) * ‖w‖ := fun w ↦ by
    rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hA w) (abs_nonneg s)).trans_eq (by ring)
  have hsB_bd : ∀ w : ι → ℝ, ‖(s • B) *ᵥ w‖ ≤ (|s| * M) * ‖w‖ := fun w ↦ by
    rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hB w) (abs_nonneg s)).trans_eq (by ring)
  have hsAB_bd : ∀ w : ι → ℝ, ‖(s • A - s • B) *ᵥ w‖ ≤ (|s| * d) * ‖w‖ := fun w ↦ by
    rw [← smul_sub, Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hAB w) (abs_nonneg s)).trans_eq (by ring)
  have hle : ∀ k : ℕ, ‖term k‖ ≤ g k := fun k ↦ by
    cases k with
    | zero => simp [term, g]
    | succ m =>
      have hpow := norm_matrix_pow_sub_pow_mulVec_le (s • A) (s • B)
        (mul_nonneg (abs_nonneg s) hM) (mul_nonneg (abs_nonneg s) hd)
        hsA_bd hsB_bd hsAB_bd (m + 1) v
      have hterm_eq : term (m + 1) =
          (((m + 2).factorial : ℚ)⁻¹) • (((s • A) ^ (m + 1) - (s • B) ^ (m + 1)) *ᵥ v) := by
        dsimp [term]
        rw [← smul_sub, ← Matrix.sub_mulVec]
      rw [hterm_eq, ← inv_natCast_smul_eq ℝ ℚ ((m + 2).factorial), norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hfac : ((m + 1 : ℝ)) / ((m + 2).factorial : ℝ) ≤ (m.factorial : ℝ)⁻¹ := by
        have hfac_eq : ((m + 2).factorial : ℝ) =
            (m + 2 : ℝ) * ((m + 1 : ℝ) * (m.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        rw [hfac_eq, div_le_iff₀ (by positivity)]
        field_simp [(Nat.factorial_pos m).ne']
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
      have hpow' : ‖((s • A) ^ (m + 1) - (s • B) ^ (m + 1)) *ᵥ v‖ ≤
          ((m + 1 : ℕ) : ℝ) * (|s| * M) ^ m * (|s| * d) * ‖v‖ := by
        simpa using hpow
      calc (((m + 2).factorial : ℝ)⁻¹) * ‖((s • A) ^ (m + 1) - (s • B) ^ (m + 1)) *ᵥ v‖
          ≤ (((m + 2).factorial : ℝ)⁻¹) *
              (((m + 1 : ℕ) : ℝ) * (|s| * M) ^ m * (|s| * d) * ‖v‖) :=
              mul_le_mul_of_nonneg_left hpow' (by positivity)
        _ = ((m + 1 : ℝ) / ((m + 2).factorial : ℝ)) *
              ((|s| * d * ‖v‖) * (|s| * M) ^ m) := by push_cast; ring
        _ ≤ (m.factorial : ℝ)⁻¹ * ((|s| * d * ‖v‖) * (|s| * M) ^ m) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = g (m + 1) := by dsimp [g]; ring
  have hg_shift : HasSum (fun m : ℕ ↦ g (m + 1)) (|s| * Real.exp (|s| * M) * d * ‖v‖) := by
    have hexp := (Real.summable_pow_div_factorial (|s| * M)).hasSum.mul_left (|s| * d * ‖v‖)
    have hval : (|s| * d * ‖v‖) * ∑' n : ℕ, (|s| * M) ^ n / (n.factorial : ℝ) =
        |s| * Real.exp (|s| * M) * d * ‖v‖ := by
      have hexp_eq : ∑' n : ℕ, (|s| * M) ^ n / (n.factorial : ℝ) = Real.exp (|s| * M) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [hexp_eq]; ring
    exact hval ▸ hexp
  have hg_sum : HasSum g (|s| * Real.exp (|s| * M) * d * ‖v‖) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g] using hg_shift
  have hterm_sum : Summable fun k ↦ ‖term k‖ :=
    hg_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hbd := (norm_tsum_le_tsum_norm hterm_sum).trans (hterm_sum.tsum_le_tsum hle hg_sum.summable)
  rw [hsub.tsum_eq] at hbd
  exact hbd.trans_eq hg_sum.tsum_eq

end AutonomousDefs

/-! ### Uniform Ball Bounds, Consistency (`eq:acc_tfe`), and Lipschitz Regularity -/

section UniformBallEstimates

/-- Exponential displacement bound `‖φ t x - x‖ ≤ 2 t exp(K t) ‖F x‖` for
`TauCeti.flowOfLipschitz` when `0 ≤ t`. -/
theorem norm_flowOfLipschitz_sub_self_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖TauCeti.flowOfLipschitz F hF t x - x‖ ≤ 2 * t * Real.exp ((K : ℝ) * t) * ‖F x‖ := by
  let φ := TauCeti.flowOfLipschitz F hF
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * t * (K : ℝ))
    let n : ℕ := max 1 n₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_K : 2 * t * (K : ℝ) ≤ (n : ℝ) := hn₀.le.trans (by exact_mod_cast le_max_right 1 n₀)
    let h : ℝ := t / (n : ℝ)
    have hh_pos : 0 < h := div_pos ht_pos hn_pos
    have hK_le : h * (K : ℝ) ≤ 1 / 2 := by
      dsimp [h]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos two_pos]; linarith
    let M : ℝ := 2 * ‖F x‖
    have hbound : ∀ w ∈ Metric.closedBall x (h * M), ‖F w‖ ≤ M := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hdist : ‖F w - F x‖ ≤ (K : ℝ) * ‖w - x‖ := by
        simpa [dist_eq_norm] using hF.dist_le_mul w x
      have hlip : ‖F w - F x‖ ≤ (K : ℝ) * (h * M) :=
        hdist.trans (mul_le_mul_of_nonneg_left hw K.coe_nonneg)
      have htri : ‖F w‖ ≤ ‖F w - F x‖ + ‖F x‖ :=
        (congrArg norm (sub_add_cancel (F w) (F x))).symm.trans_le (norm_add_le _ _)
      have hKM : (K : ℝ) * (h * M) ≤ ‖F x‖ := by
        calc (K : ℝ) * (h * (2 * ‖F x‖)) = 2 * (h * (K : ℝ)) * ‖F x‖ := by ring
          _ ≤ 2 * (1 / 2) * ‖F x‖ := by gcongr
          _ = ‖F x‖ := by ring
      dsimp [M]; linarith
    have hstep := NumericalAnalysis.norm_flowOfLipschitz_sub_le_of_ball hF hh_pos.le
      (by positivity : 0 ≤ M) le_rfl hbound h ⟨hh_pos.le, le_rfl⟩
    have hnh : (n : ℝ) * h = t := mul_div_cancel₀ t hn_pos.ne'
    have hsum_eq : φ t x - x =
        ∑ k ∈ Finset.range n, (φ (((k + 1 : ℕ) : ℝ) * h) x - φ ((k : ℝ) * h) x) := by
      have htel := Finset.sum_range_sub (fun k : ℕ ↦ φ ((k : ℝ) * h) x) n
      rw [Nat.cast_zero, zero_mul, show φ 0 x = x from Flow.map_zero_apply φ x, hnh] at htel
      exact htel.symm
    have hpiece : ∀ k ∈ Finset.range n,
        ‖φ (((k + 1 : ℕ) : ℝ) * h) x - φ ((k : ℝ) * h) x‖ ≤
          Real.exp ((K : ℝ) * t) * (h * M) := fun k hk ↦ by
      have hk_le : (k : ℝ) * h ≤ t :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le)
          hh_pos.le).trans_eq hnh
      rw [show φ (((k + 1 : ℕ) : ℝ) * h) x = φ ((k : ℝ) * h) (φ h x) by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Flow.map_add]]
      have hdist : ‖φ ((k : ℝ) * h) (φ h x) - φ ((k : ℝ) * h) x‖ ≤
          Real.exp ((K : ℝ) * ((k : ℝ) * h)) * ‖φ h x - x‖ := by
        have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hF ((k : ℝ) * h)).dist_le_mul
          (φ h x) x
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)] at hlip
      exact hdist.trans (mul_le_mul
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_le K.coe_nonneg))
        hstep (norm_nonneg _) (Real.exp_pos _).le)
    calc ‖φ t x - x‖
        ≤ ∑ k ∈ Finset.range n, ‖φ (((k + 1 : ℕ) : ℝ) * h) x - φ ((k : ℝ) * h) x‖ := by
            rw [hsum_eq]; exact norm_sum_le _ _
      _ ≤ (n : ℝ) * (Real.exp ((K : ℝ) * t) * (h * M)) :=
            (Finset.sum_le_sum hpiece).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      _ = 2 * t * Real.exp ((K : ℝ) * t) * ‖F x‖ := by
            calc (n : ℝ) * (Real.exp ((K : ℝ) * t) * (h * (2 * ‖F x‖)))
                = 2 * ((n : ℝ) * h) * Real.exp ((K : ℝ) * t) * ‖F x‖ := by ring
              _ = 2 * t * Real.exp ((K : ℝ) * t) * ‖F x‖ := by rw [hnh]

/-- Second-order Euler comparison `‖φ η x - (x + η • F x)‖ ≤ K exp(K η₀) ‖F x‖ η²` for
`TauCeti.flowOfLipschitz` on `[0, η₀]`. -/
theorem norm_flowOfLipschitz_sub_euler_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    (x : E) {η₀ η : ℝ} (hη0 : 0 ≤ η) (hηη₀ : η ≤ η₀) :
    ‖TauCeti.flowOfLipschitz F hF η x - (x + η • F x)‖ ≤
      (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖ * η ^ 2 := by
  let φ := TauCeti.flowOfLipschitz F hF
  have hcont : Continuous fun s : ℝ ↦ φ s x :=
    continuous_iff_continuousAt.mpr fun s ↦ (TauCeti.hasDerivAt_flowOfLipschitz hF x s).continuousAt
  have hint_F : IntervalIntegrable (fun s : ℝ ↦ F (φ s x)) volume 0 η :=
    (hF.continuous.comp hcont).intervalIntegrable 0 η
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ F x) volume 0 η :=
    continuous_const.intervalIntegrable 0 η
  have hφ_int : φ η x = x + ∫ s in (0 : ℝ)..η, F (φ s x) :=
    TauCeti.flowOfLipschitz_eq_add_integral hF x η
  have hint_eq : φ η x - (x + η • F x) = ∫ s in (0 : ℝ)..η, (F (φ s x) - F x) := by
    calc φ η x - (x + η • F x) = (φ η x - x) - η • F x := by abel
      _ = (∫ s in (0 : ℝ)..η, F (φ s x)) - ∫ _ in (0 : ℝ)..η, F x := by
          rw [hφ_int, add_sub_cancel_left]; simp
      _ = ∫ s in (0 : ℝ)..η, (F (φ s x) - F x) :=
          (intervalIntegral.integral_sub hint_F hint_c).symm
  have hnorm_on : ∀ s ∈ Set.Icc (0 : ℝ) η,
      ‖F (φ s x) - F x‖ ≤ (2 * (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖) * s := fun s hs ↦ by
    have h1 : ‖F (φ s x) - F x‖ ≤ (K : ℝ) * ‖φ s x - x‖ := by
      simpa [dist_eq_norm] using hF.dist_le_mul (φ s x) x
    have h2 := norm_flowOfLipschitz_sub_self_le hF x hs.1
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hηη₀) K.coe_nonneg)
    have hs_nn := hs.1
    calc ‖F (φ s x) - F x‖
        ≤ (K : ℝ) * (2 * s * Real.exp ((K : ℝ) * s) * ‖F x‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
      _ ≤ (K : ℝ) * (2 * s * Real.exp ((K : ℝ) * η₀) * ‖F x‖) := by gcongr
      _ = (2 * (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖) * s := by ring
  rw [hint_eq]
  calc ‖∫ s in (0 : ℝ)..η, (F (φ s x) - F x)‖
      ≤ ∫ s in (0 : ℝ)..η, ‖F (φ s x) - F x‖ := intervalIntegral.norm_integral_le_integral_norm hη0
    _ ≤ ∫ s in (0 : ℝ)..η, (2 * (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖) * s :=
        intervalIntegral.integral_mono_on hη0 (hint_F.sub hint_c).norm
          ((continuous_const.mul continuous_id).intervalIntegrable 0 η) hnorm_on
    _ = (K : ℝ) * Real.exp ((K : ℝ) * η₀) * ‖F x‖ * η ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma norm_rkcStageIter_sub_self_of_small_step {ι : Type*} [Fintype ι]
    {fF : (ι → ℝ) → (ι → ℝ)} {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    {m : ℕ} (hm : 1 ≤ m) {eps : ℝ} (heps : 0 ≤ eps) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : 2 * (KF : ℝ) * η ≤ 1) (yE : ι → ℝ) (c : ι → ℝ) :
    ∀ j ≤ m, ‖rkcStageIter m eps η (fun _ u ↦ fF u + c) 0 yE j - yE‖ ≤
      2 * η * ‖fF yE + c‖ := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [rkcStageIter_zero, sub_self, norm_zero]
      positivity
    | succ k =>
      have hsub := rkcStageIter_sub_eq_sum m heps η (fun _ u ↦ fF u + c) 0 yE (k + 1)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
      have hterm : ∀ r ∈ Finset.Icc 1 (k + 1),
          ‖rkcStageWeight m eps (k + 1) r •
            (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c) 0 yE (r - 1)) + c)‖ ≤
            rkcStageWeight m eps (k + 1) r * (2 * ‖fF yE + c‖) := fun r hr ↦ by
        have hr_mem := Finset.mem_Icc.mp hr
        have hw_nn : 0 ≤ rkcStageWeight m eps (k + 1) r := rkcStageWeight_nonneg hm heps hr_mem.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        have hr1_lt : r - 1 < k + 1 := by omega
        have hr1_le : r - 1 ≤ m := by omega
        have hih := ih (r - 1) hr1_lt hr1_le
        have hF_lip :
            ‖fF (rkcStageIter m eps η (fun _ u ↦ fF u + c) 0 yE (r - 1)) - fF yE‖ ≤
              (KF : ℝ) * (2 * η * ‖fF yE + c‖) :=
          (lip_norm_le hfF _ yE).trans (mul_le_mul_of_nonneg_left hih KF.coe_nonneg)
        have hKF : (KF : ℝ) * (2 * η * ‖fF yE + c‖) ≤ ‖fF yE + c‖ := by
          calc (KF : ℝ) * (2 * η * ‖fF yE + c‖) = (2 * (KF : ℝ) * η) * ‖fF yE + c‖ := by ring
            _ ≤ 1 * ‖fF yE + c‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
            _ = ‖fF yE + c‖ := one_mul _
        have htri := (show fF (rkcStageIter m eps η (fun _ u ↦ fF u + c) 0 yE (r - 1)) + c =
            (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c) 0 yE (r - 1)) - fF yE) +
              (fF yE + c) by abel) ▸ norm_add_le _ (fF yE + c)
        linarith
      have hsum_le : ‖∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r •
            (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c) 0 yE (r - 1)) + c)‖ ≤
          (∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r) * (2 * ‖fF yE + c‖) := by
        calc ‖∑ r ∈ Finset.Icc 1 (k + 1), _‖
            ≤ ∑ r ∈ Finset.Icc 1 (k + 1),
                ‖rkcStageWeight m eps (k + 1) r •
                  (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c) 0 yE (r - 1)) + c)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ r ∈ Finset.Icc 1 (k + 1),
                rkcStageWeight m eps (k + 1) r * (2 * ‖fF yE + c‖) :=
                Finset.sum_le_sum hterm
          _ = (∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r) *
                (2 * ‖fF yE + c‖) := (Finset.sum_mul _ _ _).symm
      have hC_le : ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r ≤ 1 := by
        rw [sum_rkcStageWeight_eq_rkcStageC m heps (k + 1)]
        exact rkcStageC_le_one hm heps hj
      have hmul := mul_le_mul_of_nonneg_right hC_le (by positivity : 0 ≤ 2 * ‖fF yE + c‖)
      rw [one_mul] at hmul
      exact (mul_le_mul_of_nonneg_left (hsum_le.trans hmul) hη).trans_eq (by ring)

private lemma norm_rkcStageIter_sub_rkcStageIter_of_small_step
    {ι : Type*} [Fintype ι]
    {fF : (ι → ℝ) → (ι → ℝ)} {KF : ℝ≥0} (hfF : LipschitzWith KF fF)
    {m : ℕ} (hm : 1 ≤ m) {eps : ℝ} (heps : 0 ≤ eps) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : 2 * (KF : ℝ) * η ≤ 1) (a b c₁ c₂ : ι → ℝ) :
    ∀ j ≤ m, ‖rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a j -
      rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b j‖ ≤
      2 * (‖a - b‖ + η * ‖c₁ - c₂‖) := by
  let D : ℝ := 2 * (‖a - b‖ + η * ‖c₁ - c₂‖)
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [rkcStageIter_zero, rkcStageIter_zero]
      linarith [norm_nonneg (a - b), mul_nonneg hη (norm_nonneg (c₁ - c₂))]
    | succ k =>
      have h1 := rkcStageIter_sub_eq_sum m heps η (fun _ u ↦ fF u + c₁) 0 a (k + 1)
      have h2 := rkcStageIter_sub_eq_sum m heps η (fun _ u ↦ fF u + c₂) 0 b (k + 1)
      let termSum : ι → ℝ :=
        ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r •
          ((fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (r - 1)) -
            fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (r - 1))) + (c₁ - c₂))
      have hdiff : rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (k + 1) -
          rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (k + 1) = (a - b) + η • termSum := by
        have hsub1 : rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (k + 1) =
            a + η • ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r •
              (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (r - 1)) + c₁) :=
          eq_add_of_sub_eq' h1
        have hsub2 : rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (k + 1) =
            b + η • ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r •
              (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (r - 1)) + c₂) :=
          eq_add_of_sub_eq' h2
        let sumA : ι → ℝ := ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r •
          (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (r - 1)) + c₁)
        let sumB : ι → ℝ := ∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r •
          (fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (r - 1)) + c₂)
        have hcongr : sumA - sumB = termSum := by
          dsimp [sumA, sumB, termSum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← smul_sub]
          congr 1; abel
        rw [hsub1, hsub2]
        change (a + η • sumA) - (b + η • sumB) = (a - b) + η • termSum
        calc (a + η • sumA) - (b + η • sumB)
            = (a - b) + η • (sumA - sumB) := by rw [smul_sub]; abel
          _ = (a - b) + η • termSum := by rw [hcongr]
      rw [hdiff]
      have htri := norm_add_le (a - b) (η • termSum)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη] at htri
      have hterm : ∀ r ∈ Finset.Icc 1 (k + 1),
          ‖rkcStageWeight m eps (k + 1) r •
            ((fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (r - 1)) -
              fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (r - 1))) + (c₁ - c₂))‖ ≤
            rkcStageWeight m eps (k + 1) r * ((KF : ℝ) * D + ‖c₁ - c₂‖) := fun r hr ↦ by
        have hr_mem := Finset.mem_Icc.mp hr
        have hw_nn : 0 ≤ rkcStageWeight m eps (k + 1) r := rkcStageWeight_nonneg hm heps hr_mem.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        have hih := ih (r - 1) (by omega) (by omega)
        have hF_lip : ‖fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (r - 1)) -
              fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (r - 1))‖ ≤ (KF : ℝ) * D :=
          (lip_norm_le hfF _ _).trans (mul_le_mul_of_nonneg_left hih KF.coe_nonneg)
        exact (norm_add_le _ _).trans (add_le_add hF_lip le_rfl)
      have hsum_le : ‖termSum‖ ≤ (KF : ℝ) * D + ‖c₁ - c₂‖ := by
        calc ‖termSum‖
            ≤ ∑ r ∈ Finset.Icc 1 (k + 1),
                ‖rkcStageWeight m eps (k + 1) r •
                  ((fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₁) 0 a (r - 1)) -
                    fF (rkcStageIter m eps η (fun _ u ↦ fF u + c₂) 0 b (r - 1))) + (c₁ - c₂))‖ :=
                norm_sum_le _ _
          _ ≤ ∑ r ∈ Finset.Icc 1 (k + 1),
                rkcStageWeight m eps (k + 1) r * ((KF : ℝ) * D + ‖c₁ - c₂‖) :=
                Finset.sum_le_sum hterm
          _ = (∑ r ∈ Finset.Icc 1 (k + 1), rkcStageWeight m eps (k + 1) r) *
                ((KF : ℝ) * D + ‖c₁ - c₂‖) := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((KF : ℝ) * D + ‖c₁ - c₂‖) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [sum_rkcStageWeight_eq_rkcStageC m heps (k + 1)]
                exact rkcStageC_le_one hm heps hj
          _ = (KF : ℝ) * D + ‖c₁ - c₂‖ := one_mul _
      have hKD : η * (KF : ℝ) * D ≤ (1 / 2 : ℝ) * D := by
        have hD_nn : 0 ≤ D := by positivity
        calc η * (KF : ℝ) * D = (2 * (KF : ℝ) * η) * ((1 / 2 : ℝ) * D) := by ring
          _ ≤ 1 * ((1 / 2 : ℝ) * D) := mul_le_mul_of_nonneg_right hsmall (by positivity)
          _ = (1 / 2 : ℝ) * D := one_mul _
      calc ‖(a - b) + η • termSum‖
          ≤ ‖a - b‖ + η * ((KF : ℝ) * D + ‖c₁ - c₂‖) :=
              htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hη))
        _ = (1 / 2 : ℝ) * D + η * (KF : ℝ) * D := by dsimp [D]; ring
        _ ≤ (1 / 2 : ℝ) * D + (1 / 2 : ℝ) * D := add_le_add le_rfl hKD
        _ = D := by ring

/-- Uniform bound on `emrkcAveragedForce` on `closedBall x₀ R` for arbitrary `m ≥ 1` and
`η ∈ [0, η₀]` with `2 K_F η₀ ≤ 1`. -/
theorem norm_emrkcAveragedForce_le_on_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    {x₀ : ι → ℝ} {R Ky MΛ η₀ : ℝ} (hR : 0 ≤ R) (hKy : 0 ≤ Ky) (hMΛ : 0 ≤ MΛ) (hη₀ : 0 ≤ η₀)
    (hyInf : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
      ‖y_inf u - y_inf v‖ ≤ Ky * ‖u - v‖)
    (hΛ_bd : ∀ u ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ, ‖Λ u *ᵥ w‖ ≤ MΛ * ‖w‖)
    {eps : ℝ} (heps : 0 ≤ eps) {m : ℕ} (hm : 1 ≤ m) (hsmall : 2 * (KF : ℝ) * η₀ ≤ 1) :
    let My : ℝ := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
    let D0 : ℝ := Real.exp (η₀ * MΛ) * (MΛ * My)
    let MFS : ℝ := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
    let Mbar : ℝ := 2 * (MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)) + D0
    0 ≤ Mbar ∧ ∀ η ∈ Set.Icc (0 : ℝ) η₀, ∀ y ∈ Metric.closedBall x₀ R,
      ‖emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m 0 η y‖ ≤ Mbar := by
  intro My D0 MFS Mbar
  have hMy_nn : 0 ≤ My := by positivity
  have hD0_nn : 0 ≤ D0 := by positivity
  have hMFS_nn : 0 ≤ MFS := by positivity
  refine ⟨by dsimp [Mbar]; positivity, fun η hη y hy ↦ ?_⟩
  rcases hη.1.eq_or_lt with rfl | hη_pos
  · simp only [emrkcAveragedForce_zero, norm_zero]
    dsimp [Mbar]; positivity
  · have hx₀_mem : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR
    have hy_dist : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hy_diff : ‖y - y_inf y‖ ≤ My := by
      have hyi := hyInf y hy x₀ hx₀_mem
      have hsp : y - y_inf y = (x₀ - y_inf x₀) + (y - x₀) - (y_inf y - y_inf x₀) := by abel
      have ht := hsp ▸ norm_sub_le ((x₀ - y_inf x₀) + (y - x₀)) (y_inf y - y_inf x₀)
      have ht2 := norm_add_le (x₀ - y_inf x₀) (y - x₀)
      dsimp [My]; nlinarith
    have hyE_self : ‖emrkcExpPoint Λ y_inf η y - y‖ ≤ η * D0 := by
      have h1 := emrkcExpPoint_sub_self_le Λ y_inf hMΛ y (hΛ_bd y hy) η
      rw [abs_of_nonneg hη.1] at h1
      have hΛy : ‖Λ y *ᵥ (y - y_inf y)‖ ≤ MΛ * My :=
        (hΛ_bd y hy (y - y_inf y)).trans (mul_le_mul_of_nonneg_left hy_diff hMΛ)
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη.2 hMΛ)
      have hη0 := hη.1
      calc ‖emrkcExpPoint Λ y_inf η y - y‖
          ≤ η * Real.exp (η * MΛ) * ‖Λ y *ᵥ (y - y_inf y)‖ := h1
        _ ≤ η * Real.exp (η₀ * MΛ) * (MΛ * My) := by gcongr
        _ = η * D0 := by dsimp [D0]; ring
    set yE := emrkcExpPoint Λ y_inf η y
    have hFS_y : ‖fF y + fS y‖ ≤ MFS := by
      have hF : ‖fF y - fF x₀‖ ≤ (KF : ℝ) * R :=
        (lip_norm_le hfF y x₀).trans (mul_le_mul_of_nonneg_left hy_dist KF.coe_nonneg)
      have hS : ‖fS y - fS x₀‖ ≤ (KS : ℝ) * R :=
        (lip_norm_le hfS y x₀).trans (mul_le_mul_of_nonneg_left hy_dist KS.coe_nonneg)
      have hsp : fF y + fS y = (fF x₀ + fS x₀) + (fF y - fF x₀) + (fS y - fS x₀) := by abel
      have ht1 := hsp ▸ norm_add_le ((fF x₀ + fS x₀) + (fF y - fF x₀)) (fS y - fS x₀)
      have ht2 := norm_add_le (fF x₀ + fS x₀) (fF y - fF x₀)
      dsimp [MFS]; linarith
    have hFS_yE : ‖fF yE + fS yE‖ ≤ MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0) := by
      have hF : ‖fF yE - fF y‖ ≤ (KF : ℝ) * (η * D0) :=
        (lip_norm_le hfF yE y).trans (mul_le_mul_of_nonneg_left hyE_self KF.coe_nonneg)
      have hS : ‖fS yE - fS y‖ ≤ (KS : ℝ) * (η * D0) :=
        (lip_norm_le hfS yE y).trans (mul_le_mul_of_nonneg_left hyE_self KS.coe_nonneg)
      have hsp : fF yE + fS yE = (fF y + fS y) + (fF yE - fF y) + (fS yE - fS y) := by abel
      have ht1 := hsp ▸ norm_add_le ((fF y + fS y) + (fF yE - fF y)) (fS yE - fS y)
      have ht2 := norm_add_le (fF y + fS y) (fF yE - fF y)
      have hηD : η * D0 ≤ η₀ * D0 := mul_le_mul_of_nonneg_right hη.2 hD0_nn
      nlinarith [KF.coe_nonneg, KS.coe_nonneg]
    have hsmall_η : 2 * (KF : ℝ) * η ≤ 1 := by
      have hη2 := hη.2
      calc 2 * (KF : ℝ) * η ≤ 2 * (KF : ℝ) * η₀ := by gcongr
        _ ≤ 1 := hsmall
    let U : ℕ → ι → ℝ := rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE
    have hU_sub := norm_rkcStageIter_sub_self_of_small_step hfF hm heps hη.1 hsmall_η yE (fS yE)
    have hsum_eq := rkcStageIter_sub_eq_sum m heps η (fun _ u ↦ fF u + fS yE) 0 yE m
    rw [emrkcAveragedForce_of_ne_zero _ _ _ _ eps m 0 hη_pos.ne']
    have hrew : η⁻¹ • (U m - y) =
        (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (U (k - 1)) + fS yE)) +
          η⁻¹ • (yE - y) := by
      have hU_m : U m - y = (U m - yE) + (yE - y) := by abel
      rw [hU_m, smul_add, hsum_eq, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul]
    have hU_m_eq : rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m = U m := rfl
    rw [hU_m_eq, hrew]
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        ‖rkcStageWeight m eps m k • (fF (U (k - 1)) + fS yE)‖ ≤
          rkcStageWeight m eps m k * (2 * ‖fF yE + fS yE‖) := fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hw_nn : 0 ≤ rkcStageWeight m eps m k := rkcStageWeight_nonneg hm heps hk_mem.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have hUk := hU_sub (k - 1) (by omega)
      have hF_lip : ‖fF (U (k - 1)) - fF yE‖ ≤ (KF : ℝ) * (2 * η * ‖fF yE + fS yE‖) :=
        (lip_norm_le hfF _ yE).trans (mul_le_mul_of_nonneg_left hUk KF.coe_nonneg)
      have hKF : (KF : ℝ) * (2 * η * ‖fF yE + fS yE‖) ≤ ‖fF yE + fS yE‖ := by
        calc (KF : ℝ) * (2 * η * ‖fF yE + fS yE‖) = (2 * (KF : ℝ) * η) * ‖fF yE + fS yE‖ := by
              ring
          _ ≤ 1 * ‖fF yE + fS yE‖ := mul_le_mul_of_nonneg_right hsmall_η (norm_nonneg _)
          _ = ‖fF yE + fS yE‖ := one_mul _
      have hsp := (show fF (U (k - 1)) + fS yE =
          (fF (U (k - 1)) - fF yE) + (fF yE + fS yE) by abel) ▸ norm_add_le _ (fF yE + fS yE)
      linarith
    have hsum_bd : ‖∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (U (k - 1)) + fS yE)‖ ≤
        2 * ‖fF yE + fS yE‖ := by
      calc ‖∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (U (k - 1)) + fS yE)‖
          ≤ ∑ k ∈ Finset.Icc 1 m,
              ‖rkcStageWeight m eps m k • (fF (U (k - 1)) + fS yE)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k * (2 * ‖fF yE + fS yE‖) :=
              Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k) * (2 * ‖fF yE + fS yE‖) :=
              (Finset.sum_mul _ _ _).symm
        _ = 2 * ‖fF yE + fS yE‖ := by rw [sum_rkcStageWeight_eq_one hm heps, one_mul]
    have hinv_bd : ‖η⁻¹ • (yE - y)‖ ≤ D0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη_pos)]
      calc η⁻¹ * ‖yE - y‖ ≤ η⁻¹ * (η * D0) :=
          mul_le_mul_of_nonneg_left hyE_self (inv_pos.mpr hη_pos).le
        _ = D0 := by field_simp [hη_pos.ne']
    have htri := norm_add_le
      (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (U (k - 1)) + fS yE))
      (η⁻¹ • (yE - y))
    dsimp [Mbar]
    linarith

/-- Uniform Lipschitz regularity of `emrkcAveragedForce` on `closedBall x₀ R` for arbitrary
`m ≥ 1` and `η ∈ [0, η₀]` with `2 K_F η₀ ≤ 1`. -/
theorem norm_emrkcAveragedForce_sub_le_on_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    {x₀ : ι → ℝ} {R Ky MΛ LΛ η₀ : ℝ} (hR : 0 ≤ R) (hKy : 0 ≤ Ky) (hMΛ : 0 ≤ MΛ)
    (hLΛ : 0 ≤ LΛ) (hη₀ : 0 ≤ η₀)
    (hyInf : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
      ‖y_inf u - y_inf v‖ ≤ Ky * ‖u - v‖)
    (hΛ_bd : ∀ u ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ, ‖Λ u *ᵥ w‖ ≤ MΛ * ‖w‖)
    (hΛ_lip : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ,
      ‖(Λ u - Λ v) *ᵥ w‖ ≤ LΛ * ‖u - v‖ * ‖w‖)
    {eps : ℝ} (heps : 0 ≤ eps) {m : ℕ} (hm : 1 ≤ m) (hsmall : 2 * (KF : ℝ) * η₀ ≤ 1) :
    let My : ℝ := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
    let Lφ : ℝ := Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My + η₀ * MΛ * LΛ * My)
    let LwE : ℝ := 1 + η₀ * Lφ
    let Lbar : ℝ := ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE + Lφ
    0 ≤ Lbar ∧ ∀ η ∈ Set.Icc (0 : ℝ) η₀,
      ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
        ‖emrkcAveragedForce Λ y_inf (fun _ w ↦ fF w) (fun _ w ↦ fS w) eps m 0 η u -
          emrkcAveragedForce Λ y_inf (fun _ w ↦ fF w) (fun _ w ↦ fS w) eps m 0 η v‖ ≤
          Lbar * ‖u - v‖ := by
  intro My Lφ LwE Lbar
  have hMy_nn : 0 ≤ My := by positivity
  have hLφ_nn : 0 ≤ Lφ := by positivity
  have hLwE_nn : 0 ≤ LwE := by positivity
  refine ⟨by dsimp [Lbar]; positivity, fun η hη u hu v hv ↦ ?_⟩
  rcases hη.1.eq_or_lt with rfl | hη_pos
  · simp only [emrkcAveragedForce_zero, sub_self, norm_zero]
    exact mul_nonneg (by dsimp [Lbar]; positivity) (norm_nonneg _)
  · have hx₀_mem : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR
    have hv_diff : ‖v - y_inf v‖ ≤ My := by
      have hvi := hyInf v hv x₀ hx₀_mem
      have hv_dist : ‖v - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have hsp : v - y_inf v = (x₀ - y_inf x₀) + (v - x₀) - (y_inf v - y_inf x₀) := by abel
      have ht := hsp ▸ norm_sub_le ((x₀ - y_inf x₀) + (v - x₀)) (y_inf v - y_inf x₀)
      have ht2 := norm_add_le (x₀ - y_inf x₀) (v - x₀)
      dsimp [My]; nlinarith
    let fE : (ι → ℝ) → (ι → ℝ) := fun w ↦ Λ w *ᵥ (w - y_inf w)
    let gφ : (ι → ℝ) → (ι → ℝ) := fun w ↦
      NumericalAnalysis.phiSeries 1 (η • Λ w) *ᵥ fE w
    have hgφ_lip : ‖gφ u - gφ v‖ ≤ Lφ * ‖u - v‖ := by
      have hfE_diff : ‖fE u - fE v‖ ≤ (MΛ * (1 + Ky) + LΛ * My) * ‖u - v‖ := by
        have hsp : fE u - fE v =
            Λ u *ᵥ ((u - v) - (y_inf u - y_inf v)) + (Λ u - Λ v) *ᵥ (v - y_inf v) := by
          simp only [fE, Matrix.sub_mulVec, Matrix.mulVec_sub]
          abel
        have h1 : ‖Λ u *ᵥ ((u - v) - (y_inf u - y_inf v))‖ ≤ MΛ * (1 + Ky) * ‖u - v‖ := by
          have hsub : ‖(u - v) - (y_inf u - y_inf v)‖ ≤ (1 + Ky) * ‖u - v‖ :=
            (norm_sub_le (u - v) (y_inf u - y_inf v)).trans
              (by linarith [hyInf u hu v hv])
          exact ((hΛ_bd u hu _).trans (mul_le_mul_of_nonneg_left hsub hMΛ)).trans_eq (by ring)
        have h2 : ‖(Λ u - Λ v) *ᵥ (v - y_inf v)‖ ≤ LΛ * My * ‖u - v‖ := by
          have h := hΛ_lip u hu v hv (v - y_inf v)
          calc ‖(Λ u - Λ v) *ᵥ (v - y_inf v)‖
              ≤ LΛ * ‖u - v‖ * ‖v - y_inf v‖ := h
            _ ≤ LΛ * ‖u - v‖ * My :=
                mul_le_mul_of_nonneg_left hv_diff (mul_nonneg hLΛ (norm_nonneg _))
            _ = LΛ * My * ‖u - v‖ := by ring
        rw [hsp]
        exact (norm_add_le _ _).trans (by linarith)
      have hφ_sub := norm_phiSeries_one_sub_phiSeries_one_mulVec_le (Λ u) (Λ v) hMΛ
        (mul_nonneg hLΛ (norm_nonneg (u - v))) (hΛ_bd u hu) (hΛ_bd v hv) (hΛ_lip u hu v hv)
        η (fE v)
      rw [abs_of_nonneg hη.1] at hφ_sub
      have hfEv_bd : ‖fE v‖ ≤ MΛ * My :=
        (hΛ_bd v hv (v - y_inf v)).trans (mul_le_mul_of_nonneg_left hv_diff hMΛ)
      have hterm2 : ‖(NumericalAnalysis.phiSeries 1 (η • Λ u) -
            NumericalAnalysis.phiSeries 1 (η • Λ v)) *ᵥ fE v‖ ≤
          Real.exp (η₀ * MΛ) * (η₀ * MΛ * LΛ * My) * ‖u - v‖ := by
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη.2 hMΛ)
        have hη0 := hη.1
        have hη2 := hη.2
        calc ‖(NumericalAnalysis.phiSeries 1 (η • Λ u) -
                NumericalAnalysis.phiSeries 1 (η • Λ v)) *ᵥ fE v‖
            ≤ η * Real.exp (η * MΛ) * (LΛ * ‖u - v‖) * ‖fE v‖ := hφ_sub
          _ ≤ η₀ * Real.exp (η₀ * MΛ) * (LΛ * ‖u - v‖) * (MΛ * My) := by gcongr
          _ = Real.exp (η₀ * MΛ) * (η₀ * MΛ * LΛ * My) * ‖u - v‖ := by ring
      have hterm1 : ‖NumericalAnalysis.phiSeries 1 (η • Λ u) *ᵥ (fE u - fE v)‖ ≤
          Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My) * ‖u - v‖ := by
        have h1 := norm_phiSeries_one_mulVec_le (Λ u) hMΛ (hΛ_bd u hu) η (fE u - fE v)
        rw [abs_of_nonneg hη.1] at h1
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη.2 hMΛ)
        calc ‖NumericalAnalysis.phiSeries 1 (η • Λ u) *ᵥ (fE u - fE v)‖
            ≤ Real.exp (η * MΛ) * ‖fE u - fE v‖ := h1
          _ ≤ Real.exp (η₀ * MΛ) * ((MΛ * (1 + Ky) + LΛ * My) * ‖u - v‖) := by gcongr
          _ = Real.exp (η₀ * MΛ) * (MΛ * (1 + Ky) + LΛ * My) * ‖u - v‖ := by ring
      have hsp : gφ u - gφ v =
          NumericalAnalysis.phiSeries 1 (η • Λ u) *ᵥ (fE u - fE v) +
            (NumericalAnalysis.phiSeries 1 (η • Λ u) -
              NumericalAnalysis.phiSeries 1 (η • Λ v)) *ᵥ fE v := by
        dsimp [gφ]
        rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
        abel
      rw [hsp]
      exact (norm_add_le _ _).trans (by dsimp [Lφ]; linarith)
    set uE := emrkcExpPoint Λ y_inf η u
    set vE := emrkcExpPoint Λ y_inf η v
    have huE_lip : ‖uE - vE‖ ≤ LwE * ‖u - v‖ := by
      have hsp : uE - vE = (u - v) + η • (gφ u - gφ v) := by
        dsimp [uE, vE, gφ, fE]
        rw [emrkcExpPoint_eq_add_smul_phiSeries, emrkcExpPoint_eq_add_smul_phiSeries, smul_sub]
        abel
      rw [hsp]
      have htri := norm_add_le (u - v) (η • (gφ u - gφ v))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη.1] at htri
      have hmul : η * ‖gφ u - gφ v‖ ≤ η₀ * (Lφ * ‖u - v‖) :=
        mul_le_mul hη.2 hgφ_lip (norm_nonneg _) hη₀
      dsimp [LwE]; linarith
    have hsmall_η : 2 * (KF : ℝ) * η ≤ 1 := by
      have hη2 := hη.2
      calc 2 * (KF : ℝ) * η ≤ 2 * (KF : ℝ) * η₀ := by gcongr
        _ ≤ 1 := hsmall
    let Uu : ℕ → ι → ℝ := rkcStageIter m eps η (fun _ w ↦ fF w + fS uE) 0 uE
    let Uv : ℕ → ι → ℝ := rkcStageIter m eps η (fun _ w ↦ fF w + fS vE) 0 vE
    have hU_diff := norm_rkcStageIter_sub_rkcStageIter_of_small_step hfF hm heps hη.1 hsmall_η
      uE vE (fS uE) (fS vE)
    have hS_lip : ‖fS uE - fS vE‖ ≤ (KS : ℝ) * ‖uE - vE‖ := by
      simpa [dist_eq_norm] using hfS.dist_le_mul uE vE
    have hU_bd : ∀ j ≤ m, ‖Uu j - Uv j‖ ≤ 2 * (1 + η₀ * (KS : ℝ)) * ‖uE - vE‖ := fun j hj ↦ by
      refine (hU_diff j hj).trans ?_
      have hη_le : η * ‖fS uE - fS vE‖ ≤ η₀ * ((KS : ℝ) * ‖uE - vE‖) :=
        mul_le_mul hη.2 hS_lip (norm_nonneg _) hη₀
      linarith
    have hsum_u := rkcStageIter_sub_eq_sum m heps η (fun _ w ↦ fF w + fS uE) 0 uE m
    have hsum_v := rkcStageIter_sub_eq_sum m heps η (fun _ w ↦ fF w + fS vE) 0 vE m
    rw [emrkcAveragedForce_of_ne_zero _ _ _ _ eps m 0 hη_pos.ne',
      emrkcAveragedForce_of_ne_zero _ _ _ _ eps m 0 hη_pos.ne']
    have hrew_u : η⁻¹ • (Uu m - u) =
        (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (Uu (k - 1)) + fS uE)) + gφ u := by
      have huE_gφ : η⁻¹ • (uE - u) = gφ u := by
        dsimp [uE, gφ, fE]
        rw [emrkcExpPoint_eq_add_smul_phiSeries, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hη_pos.ne', one_smul]
      rw [show Uu m - u = (Uu m - uE) + (uE - u) by abel, smul_add, hsum_u, smul_smul,
        inv_mul_cancel₀ hη_pos.ne', one_smul, huE_gφ]
    have hrew_v : η⁻¹ • (Uv m - v) =
        (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (Uv (k - 1)) + fS vE)) + gφ v := by
      have hvE_gφ : η⁻¹ • (vE - v) = gφ v := by
        dsimp [vE, gφ, fE]
        rw [emrkcExpPoint_eq_add_smul_phiSeries, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hη_pos.ne', one_smul]
      rw [show Uv m - v = (Uv m - vE) + (vE - v) by abel, smul_add, hsum_v, smul_smul,
        inv_mul_cancel₀ hη_pos.ne', one_smul, hvE_gφ]
    have hdiff_rew : η⁻¹ • (Uu m - u) - η⁻¹ • (Uv m - v) =
        (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k •
          ((fF (Uu (k - 1)) - fF (Uv (k - 1))) + (fS uE - fS vE))) + (gφ u - gφ v) := by
      rw [hrew_u, hrew_v]
      have hcongr : (∑ k ∈ Finset.Icc 1 m,
          (rkcStageWeight m eps m k • (fF (Uu (k - 1)) + fS uE) -
            rkcStageWeight m eps m k • (fF (Uv (k - 1)) + fS vE))) =
          ∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k •
            ((fF (Uu (k - 1)) - fF (Uv (k - 1))) + (fS uE - fS vE)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_sub]; congr 1; abel
      calc (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (Uu (k - 1)) + fS uE) + gφ u) -
            (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (Uv (k - 1)) + fS vE) + gφ v)
          = ((∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (Uu (k - 1)) + fS uE)) -
              (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k • (fF (Uv (k - 1)) + fS vE))) +
              (gφ u - gφ v) := by abel
        _ = _ := by rw [← Finset.sum_sub_distrib, hcongr]
    rw [show rkcStageIter m eps η (fun _ w ↦ fF w + fS uE) 0 uE m = Uu m from rfl,
      show rkcStageIter m eps η (fun _ w ↦ fF w + fS vE) 0 vE m = Uv m from rfl, hdiff_rew]
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        ‖rkcStageWeight m eps m k •
          ((fF (Uu (k - 1)) - fF (Uv (k - 1))) + (fS uE - fS vE))‖ ≤
          rkcStageWeight m eps m k *
            (((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE * ‖u - v‖) := fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp hk
      have hw_nn : 0 ≤ rkcStageWeight m eps m k := rkcStageWeight_nonneg hm heps hk_mem.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have hFk : ‖fF (Uu (k - 1)) - fF (Uv (k - 1))‖ ≤
          (KF : ℝ) * (2 * (1 + η₀ * (KS : ℝ)) * ‖uE - vE‖) :=
        (lip_norm_le hfF _ _).trans
          (mul_le_mul_of_nonneg_left (hU_bd (k - 1) (by omega)) KF.coe_nonneg)
      have htri := norm_add_le (fF (Uu (k - 1)) - fF (Uv (k - 1))) (fS uE - fS vE)
      calc ‖(fF (Uu (k - 1)) - fF (Uv (k - 1))) + (fS uE - fS vE)‖
          ≤ ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * ‖uE - vE‖ := by linarith
        _ ≤ ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * (LwE * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left huE_lip (by positivity)
        _ = ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE * ‖u - v‖ := by ring
    have hsum_bd : ‖∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k •
          ((fF (Uu (k - 1)) - fF (Uv (k - 1))) + (fS uE - fS vE))‖ ≤
        ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE * ‖u - v‖ := by
      calc ‖∑ k ∈ Finset.Icc 1 m, _‖
          ≤ ∑ k ∈ Finset.Icc 1 m, ‖rkcStageWeight m eps m k •
              ((fF (Uu (k - 1)) - fF (Uv (k - 1))) + (fS uE - fS vE))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k *
              (((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE * ‖u - v‖) :=
              Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k) *
              (((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE * ‖u - v‖) :=
              (Finset.sum_mul _ _ _).symm
        _ = ((KF : ℝ) * 2 * (1 + η₀ * (KS : ℝ)) + (KS : ℝ)) * LwE * ‖u - v‖ := by
              rw [sum_rkcStageWeight_eq_one hm heps, one_mul]
    have htri := norm_add_le
      (∑ k ∈ Finset.Icc 1 m, rkcStageWeight m eps m k •
        ((fF (Uu (k - 1)) - fF (Uv (k - 1))) + (fS uE - fS vE))) (gφ u - gφ v)
    dsimp [Lbar]; linarith

/-- Uniform `O(η)` consistency (`eq:acc_1`, `eq:acc_tfe`) of `emrkcAveragedForce` across
`y ∈ closedBall x₀ R` and arbitrary inner stage counts `m ≥ 1`. -/
theorem emrkcAveragedForce_sub_rhs_on_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : (ι → ℝ) → Matrix ι ι ℝ) (y_inf : (ι → ℝ) → (ι → ℝ))
    {fF fS : (ι → ℝ) → (ι → ℝ)} {KF KS : ℝ≥0}
    (hfF : LipschitzWith KF fF) (hfS : LipschitzWith KS fS)
    {x₀ : ι → ℝ} {R Ky MΛ η₀ : ℝ} (hR : 0 ≤ R) (hKy : 0 ≤ Ky) (hMΛ : 0 ≤ MΛ) (hη₀ : 0 ≤ η₀)
    (hyInf : ∀ u ∈ Metric.closedBall x₀ R, ∀ v ∈ Metric.closedBall x₀ R,
      ‖y_inf u - y_inf v‖ ≤ Ky * ‖u - v‖)
    (hΛ_bd : ∀ u ∈ Metric.closedBall x₀ R, ∀ w : ι → ℝ, ‖Λ u *ᵥ w‖ ≤ MΛ * ‖w‖)
    {eps : ℝ} (heps : 0 ≤ eps) {m : ℕ} (hm : 1 ≤ m) (hsmall : 2 * (KF : ℝ) * η₀ ≤ 1) :
    let My : ℝ := ‖x₀ - y_inf x₀‖ + (1 + Ky) * R
    let D0 : ℝ := Real.exp (η₀ * MΛ) * (MΛ * My)
    let MFS : ℝ := ‖fF x₀ + fS x₀‖ + ((KF : ℝ) + (KS : ℝ)) * R
    let Mu : ℝ := MFS + ((KF : ℝ) + (KS : ℝ)) * (η₀ * D0)
    let Cavg : ℝ := (1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * MΛ * (MΛ * My) +
      (KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * Mu + ((KF : ℝ) + (KS : ℝ)) * D0 +
      (3 / 2 : ℝ) * (KF : ℝ) * (2 * Mu)
    0 ≤ Cavg ∧ ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ y ∈ Metric.closedBall x₀ R,
      ‖emrkcAveragedForce Λ y_inf (fun _ u ↦ fF u) (fun _ u ↦ fS u) eps m 0 η y -
        emrkcTotalRHS Λ y_inf fF fS y‖ ≤ Cavg * η := by
  intro My D0 MFS Mu Cavg
  have hMy_nn : 0 ≤ My := by positivity
  have hD0_nn : 0 ≤ D0 := by positivity
  have hMFS_nn : 0 ≤ MFS := by positivity
  have hMu_nn : 0 ≤ Mu := by positivity
  refine ⟨by dsimp [Cavg]; positivity, fun η hη y hy ↦ ?_⟩
  have hx₀_mem : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR
  have hy_dist : ‖y - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hy_diff : ‖y - y_inf y‖ ≤ My := by
    have hyi := hyInf y hy x₀ hx₀_mem
    have hsp : y - y_inf y = (x₀ - y_inf x₀) + (y - x₀) - (y_inf y - y_inf x₀) := by abel
    have ht := hsp ▸ norm_sub_le ((x₀ - y_inf x₀) + (y - x₀)) (y_inf y - y_inf x₀)
    have ht2 := norm_add_le (x₀ - y_inf x₀) (y - x₀)
    dsimp [My]; nlinarith
  have hΛ_fE : ‖Λ y *ᵥ (y - y_inf y)‖ ≤ MΛ * My :=
    (hΛ_bd y hy (y - y_inf y)).trans (mul_le_mul_of_nonneg_left hy_diff hMΛ)
  set yE := emrkcExpPoint Λ y_inf η y
  have hyE_self : ‖yE - y‖ ≤ η * D0 := by
    have h1 := emrkcExpPoint_sub_self_le Λ y_inf hMΛ y (hΛ_bd y hy) η
    rw [abs_of_nonneg hη.1.le] at h1
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη.2 hMΛ)
    have hη0 := hη.1.le
    calc ‖yE - y‖ ≤ η * Real.exp (η * MΛ) * ‖Λ y *ᵥ (y - y_inf y)‖ := h1
      _ ≤ η * Real.exp (η₀ * MΛ) * (MΛ * My) := by gcongr
      _ = η * D0 := by dsimp [D0]; ring
  have hFS_y : ‖fF y + fS y‖ ≤ MFS := by
    have hF : ‖fF y - fF x₀‖ ≤ (KF : ℝ) * R :=
      (lip_norm_le hfF y x₀).trans (mul_le_mul_of_nonneg_left hy_dist KF.coe_nonneg)
    have hS : ‖fS y - fS x₀‖ ≤ (KS : ℝ) * R :=
      (lip_norm_le hfS y x₀).trans (mul_le_mul_of_nonneg_left hy_dist KS.coe_nonneg)
    have hsp : fF y + fS y = (fF x₀ + fS x₀) + (fF y - fF x₀) + (fS y - fS x₀) := by abel
    have ht1 := hsp ▸ norm_add_le ((fF x₀ + fS x₀) + (fF y - fF x₀)) (fS y - fS x₀)
    have ht2 := norm_add_le (fF x₀ + fS x₀) (fF y - fF x₀)
    dsimp [MFS]; linarith
  have hFS_yE : ‖fF yE + fS yE‖ ≤ Mu := by
    have hF : ‖fF yE - fF y‖ ≤ (KF : ℝ) * (η * D0) :=
      (lip_norm_le hfF yE y).trans (mul_le_mul_of_nonneg_left hyE_self KF.coe_nonneg)
    have hS : ‖fS yE - fS y‖ ≤ (KS : ℝ) * (η * D0) :=
      (lip_norm_le hfS yE y).trans (mul_le_mul_of_nonneg_left hyE_self KS.coe_nonneg)
    have hsp : fF yE + fS yE = (fF y + fS y) + (fF yE - fF y) + (fS yE - fS y) := by abel
    have ht1 := hsp ▸ norm_add_le ((fF y + fS y) + (fF yE - fF y)) (fS yE - fS y)
    have ht2 := norm_add_le (fF y + fS y) (fF yE - fF y)
    have hηD : η * D0 ≤ η₀ * D0 := mul_le_mul_of_nonneg_right hη.2 hD0_nn
    dsimp [Mu]; nlinarith [KF.coe_nonneg, KS.coe_nonneg]
  have hyE_eul :
      ‖yE - (y + η • (Λ y *ᵥ (y - y_inf y)))‖ ≤
        ((1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * MΛ * (MΛ * My)) * η ^ 2 := by
    have h1 := emrkcExpPoint_sub_euler_le Λ y_inf hMΛ y (hΛ_bd y hy) η
    rw [abs_of_nonneg hη.1.le] at h1
    have hΛ2 : ‖Λ y *ᵥ (Λ y *ᵥ (y - y_inf y))‖ ≤ MΛ * (MΛ * My) :=
      (hΛ_bd y hy _).trans (mul_le_mul_of_nonneg_left hΛ_fE hMΛ)
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη.2 hMΛ)
    calc ‖yE - (y + η • (Λ y *ᵥ (y - y_inf y)))‖
        ≤ (1 / 2 : ℝ) * Real.exp (η * MΛ) * ‖Λ y *ᵥ (Λ y *ᵥ (y - y_inf y))‖ * η ^ 2 := h1
      _ ≤ (1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * (MΛ * (MΛ * My)) * η ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) * Real.exp (η₀ * MΛ) * MΛ * (MΛ * My)) * η ^ 2 := by ring
  have hu_eul :
      ‖emrkcAuxFlow fF fS hfF yE η yE - (yE + η • (fF yE + fS yE))‖ ≤
        ((KF : ℝ) * Real.exp ((KF : ℝ) * η₀) * Mu) * η ^ 2 := by
    have hfadd : LipschitzWith KF (fun u ↦ fF u + fS yE) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hfF.dist_le_mul a b
    have h1 := norm_flowOfLipschitz_sub_euler_le (K := KF) hfadd yE hη.1.le hη.2
    rw [← emrkcAuxFlow_apply fF fS hfF yE hfadd η yE] at h1
    exact h1.trans (by gcongr)
  have hFS_diff :
      ‖η • ((fF yE + fS yE) - (fF y + fS y))‖ ≤ (((KF : ℝ) + (KS : ℝ)) * D0) * η ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη.1]
    have hF : ‖fF yE - fF y‖ ≤ (KF : ℝ) * (η * D0) :=
      (lip_norm_le hfF yE y).trans (mul_le_mul_of_nonneg_left hyE_self KF.coe_nonneg)
    have hS : ‖fS yE - fS y‖ ≤ (KS : ℝ) * (η * D0) :=
      (lip_norm_le hfS yE y).trans (mul_le_mul_of_nonneg_left hyE_self KS.coe_nonneg)
    have hlip : ‖(fF yE + fS yE) - (fF y + fS y)‖ ≤ ((KF : ℝ) + (KS : ℝ)) * (η * D0) := by
      rw [show (fF yE + fS yE) - (fF y + fS y) = (fF yE - fF y) + (fS yE - fS y) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hlip hη.1.le).trans_eq (by ring)
  have hinner_bd : ‖rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m -
        emrkcAuxFlow fF fS hfF yE η yE‖ ≤ ((3 / 2 : ℝ) * (KF : ℝ) * (2 * Mu)) * η ^ 2 := by
    have hfadd : LipschitzWith KF (fun u ↦ fF u + fS yE) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hfF.dist_le_mul a b
    have hball : ∀ w ∈ Metric.closedBall yE (η * (2 * Mu)), ‖fF w + fS yE‖ ≤ 2 * Mu :=
      fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have hFw : ‖fF w - fF yE‖ ≤ (KF : ℝ) * (η * (2 * Mu)) :=
          (lip_norm_le hfF w yE).trans (mul_le_mul_of_nonneg_left hw KF.coe_nonneg)
        have hKr : (KF : ℝ) * (η * (2 * Mu)) ≤ Mu := by
          have hη2 := hη.2
          calc (KF : ℝ) * (η * (2 * Mu)) = (2 * (KF : ℝ) * η) * Mu := by ring
            _ ≤ (2 * (KF : ℝ) * η₀) * Mu := by gcongr
            _ ≤ 1 * Mu := mul_le_mul_of_nonneg_right hsmall hMu_nn
            _ = Mu := one_mul _
        have hsp := (show fF w + fS yE = (fF w - fF yE) + (fF yE + fS yE) by abel) ▸
          norm_add_le _ (fF yE + fS yE)
        linarith
    have hloc := NumericalAnalysis.norm_localTruncationDefect_rkcStageIter_le
      hfadd hm heps (y := yE) (r := η * (2 * Mu)) (M := 2 * Mu) (h := η)
      hη.1.le (by positivity) le_rfl hball 0
    rw [localTruncationDefect_apply, ← emrkcAuxFlow_apply fF fS hfF yE hfadd η yE] at hloc
    exact hloc.trans_eq (by ring)
  have htotal :
      ‖rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m -
        (y + η • emrkcTotalRHS Λ y_inf fF fS y)‖ ≤ Cavg * η ^ 2 := by
    have hsp_id (u1 u2 : ι → ℝ) :
        u1 - (y + η • emrkcTotalRHS Λ y_inf fF fS y) =
          (u1 - u2) + (u2 - (yE + η • (fF yE + fS yE))) +
            (yE - (y + η • (Λ y *ᵥ (y - y_inf y)))) +
            η • ((fF yE + fS yE) - (fF y + fS y)) := by
      simp only [emrkcTotalRHS_apply, smul_add, smul_sub]
      abel
    have hsp := hsp_id
      (rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m)
      (emrkcAuxFlow fF fS hfF yE η yE)
    have ht1 := hsp ▸ norm_add_le _ (η • ((fF yE + fS yE) - (fF y + fS y)))
    have ht2 := norm_add_le
      ((rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m - emrkcAuxFlow fF fS hfF yE η yE) +
        (emrkcAuxFlow fF fS hfF yE η yE - (yE + η • (fF yE + fS yE))))
      (yE - (y + η • (Λ y *ᵥ (y - y_inf y))))
    have ht3 := norm_add_le
      (rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m - emrkcAuxFlow fF fS hfF yE η yE)
      (emrkcAuxFlow fF fS hfF yE η yE - (yE + η • (fF yE + fS yE)))
    dsimp [Cavg]
    linarith
  rw [emrkcAveragedForce_of_ne_zero _ _ _ _ eps m 0 hη.1.ne']
  have hrew : η⁻¹ • (rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m - y) -
        emrkcTotalRHS Λ y_inf fF fS y =
      η⁻¹ • (rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m -
        (y + η • emrkcTotalRHS Λ y_inf fF fS y)) := by
    rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hη.1.ne', one_smul]; abel
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη.1)]
  calc η⁻¹ * ‖rkcStageIter m eps η (fun _ u ↦ fF u + fS yE) 0 yE m -
        (y + η • emrkcTotalRHS Λ y_inf fF fS y)‖
      ≤ η⁻¹ * (Cavg * η ^ 2) := mul_le_mul_of_nonneg_left htotal (inv_pos.mpr hη.1).le
    _ = Cavg * η := by field_simp [hη.1.ne']

end UniformBallEstimates

end Papers.arxiv_2401_01745

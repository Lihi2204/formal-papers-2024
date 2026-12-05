module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2412_18309.Amplification
public import Papers.arxiv_2412_18309.BlockEncoding
public import Papers.arxiv_2412_18309.DiagonalEncoding
public import Papers.arxiv_2412_18309.GenericQGD
public import Papers.arxiv_2412_18309.QSVT

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Separable Quantum Gradient Descent, Initial Conditions, Post-Selection & Non-Vacuity

This module formalizes Section 3.2 (`main.tex:533-642`), Section 4 (`main.tex:644-710`), and the
homogeneous even-degree polynomial structure of Section 2 (`main.tex:146-155`), together with
unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the main theorems.

## Main definitions
- `separableEval`: separable objective `f(x) = ∑_i F(x_i)` (`main.tex:539`).
- `uniformSuperposition`, `solutionState`: `q`-qubit uniform superposition `H^{⊗ q} |0^q⟩` and
  unnormalized solution vector state (`main.tex:694-696`).
- `tensorFormEval`, `tensorGradMat`: homogeneous even-degree polynomial
  `f(x) = (1/2) (x^T)^{⊗ p} A x^{⊗ p}` and its gradient operator `D(x)` (`main.tex:148-154`).

## Main results
- `separable_hasDerivAt`: analytic partial derivative `∂f/∂x_p = F'(x_p)` (`main.tex:543`).
- `method_anotherquantumalgorithm`, `method_anotherquantumalgorithm_analytic`: Method 3
  (`main.tex:563-642`) for polynomial-surrogate and analytic separable objectives.
- `gdIter_l2_norm_le`, `gdIter_linfty_le`, `hadamardInit_satisfies_bound`: Section 4 initial
  condition guarantees (`main.tex:648-680`).
- `postSelect_exact_solution`, `postSelect_approx_solution`: Section 4 post-selection state
  extraction and success probability `(1 / 2^q) ∑ x_{i,T}²` (`main.tex:683-696`).
- `tensorForm_hasDerivAt`, `tensorForm_nonzero_count_le`: `∇f(x) = D(x) x` and monomial count
  `K ≤ s * S ≤ s * n^p` (`main.tex:148-154, 701-706`).
- `nonvacuity_generic_qgd`, `nonvacuity_separable_qgd`, `nonvacuity_lemma_amp_amp`:
  unconditional non-degenerate joint-hypothesis witnesses.
-/

namespace Papers.arxiv_2412_18309

open scoped Matrix Matrix.Norms.L2Operator
open Matrix Polynomial Cslib.Quantum

public section

section SeparableObjectives

variable {ι : Type*}

/-- Separable objective function `f(x) = ∑_i F(x_i)` (`main.tex:539`). -/
def separableEval [Fintype ι] (F : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, F (x i)

/-- Analytic partial derivative of a separable objective: `∂f/∂x_p = F'(x_p)` (`main.tex:543`). -/
theorem separable_hasDerivAt [Fintype ι] [DecidableEq ι] {F : ℝ → ℝ} {x : ι → ℝ} {p : ι}
    {d : ℝ} (hF : HasDerivAt F d (x p)) :
    HasDerivAt (fun t : ℝ ↦ separableEval F (Function.update x p t)) d (x p) := by
  unfold separableEval
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, F (Function.update x p t i))
      (∑ i : ι, if i = p then d else 0) (x p) := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    by_cases hip : i = p
    · subst hip
      simpa [Function.update_self] using hF
    · have hconst : (fun t : ℝ ↦ F (Function.update x p t i)) = fun _ ↦ F (x i) := by
        ext t; rw [Function.update_of_ne hip]
      simp only [hconst, hip, ↓reduceIte]
      exact hasDerivAt_const (x p) (F (x i))
  simpa using hsum

/-- Explicit Lipschitz constant of a real polynomial `P` on `[-1, 1]`. -/
def polyLipConst (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (k : ℝ)

theorem polyLipConst_nonneg (P : Polynomial ℝ) : 0 ≤ polyLipConst P :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

private theorem abs_pow_sub_pow_le_unit {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b| := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
    rw [hsplit]
    calc
      |(a - b) * a ^ m + b * (a ^ m - b ^ m)|
        ≤ |(a - b) * a ^ m| + |b * (a ^ m - b ^ m)| := abs_add_le _ _
      _ = |a - b| * |a| ^ m + |b| * |a ^ m - b ^ m| := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ |a - b| * 1 + 1 * ((m : ℝ) * |a - b|) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) ha) (abs_nonneg _))
            (mul_le_mul hb ih (abs_nonneg _) zero_le_one)
      _ = ((m + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

theorem abs_poly_eval_sub_le (P : Polynomial ℝ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |P.eval a - P.eval b| ≤ polyLipConst P * |a - b| := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
    polyLipConst, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le_unit ha hb k) (abs_nonneg _)

/-- One step of Method 3 (`method: anotherquantumalgorithm`, `main.tex:576-633`):
from an exact real-diagonal block encoding of `diag(x)`, applies QSVT (`qsvt_diagonal_exact`) to
`(1 / (2 M)) P`, inserts `η` via either `lemma_scale_real_exact` (when `2 M η ≤ 1`) or
`blockEncoding_amplify_diagonal` (when `1 < 2 M η`), forms `(1/2)(x - η P(x))` via
`halfDiffBlockEncoding`, and amplifies by `2` to obtain an exact real-diagonal block encoding of
`diag(x_next)` approximating `x - η P(x)` entrywise to accuracy `ε`. -/
theorem method_anotherquantumalgorithm_step {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x : (Fin q → Bool) → ℝ}
    {U_X : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hX : IsExactBlockEncoding z₀ (Matrix.diagonal fun r ↦ (x r : ℂ)) U_X)
    (hx : ∀ r, |x r| ≤ 1)
    (P : Polynomial ℝ) {M η ε : ℝ} (hM : 0 < M) (hη : 0 < η)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hP_bdd : ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ M)
    (hηP_bdd : ∀ t : ℝ, |t| ≤ 1 → |η * P.eval t| ≤ 3 / 4)
    (hnext_le : ∀ p, |x p - η * P.eval (x p)| ≤ 5 / 8) :
    ∃ (x_next : (Fin q → Bool) → ℝ)
      (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_next : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding z (Matrix.diagonal fun p ↦ (x_next p : ℂ)) U_next ∧
      ∀ p, |x_next p - (x p - η * P.eval (x p))| ≤ ε := by
  -- Step 2: apply QSVT (`qsvt_diagonal_exact`) to `P_scaled = (1 / (2 M)) P`.
  let Ps : Polynomial ℝ := C ((2 * M)⁻¹) * P
  have hPs_bdd : ∀ t : ℝ, |t| ≤ 1 → |Ps.eval t| ≤ 1 / 2 := by
    intro t ht
    simp only [Ps, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * M))]
    calc
      (2 * M)⁻¹ * |P.eval t| ≤ (2 * M)⁻¹ * M :=
        mul_le_mul_of_nonneg_left (hP_bdd t ht) (by positivity)
      _ = 1 / 2 := by field_simp [hM.ne']
  rcases qsvt_diagonal_exact hX Ps le_rfl hPs_bdd with ⟨U_Ps, hU_Ps⟩
  -- Step 3: insert `η` via `lemma_scale_real_exact` (if `2 M η ≤ 1`) or amplification.
  set ε₁ : ℝ := min (ε / 2) (1 / 8)
  have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  have hε₁1 : ε₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hstep3 : ∃ (g : (Fin q → Bool) → ℝ)
      (βg : Type) (_ : Fintype βg) (_ : DecidableEq βg) (zg : βg)
      (U_g : Matrix (βg × (Fin q → Bool)) (βg × (Fin q → Bool)) ℂ),
      IsExactBlockEncoding zg (Matrix.diagonal fun p ↦ (g p : ℂ)) U_g ∧
      ∀ p, |g p - η * P.eval (x p)| ≤ ε₁ := by
    by_cases hcase : 2 * M * η ≤ 1
    · have hsc := lemma_scale_real_exact (c := 2 * M * η)
        (le_trans (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hM.le) hη.le)) hcase hU_Ps
      have hdiag : ((2 * M * η : ℝ) : ℂ) •
          Matrix.diagonal (fun p ↦ ((Ps.eval (x p) : ℝ) : ℂ)) =
          Matrix.diagonal (fun p ↦ (((η * P.eval (x p) : ℝ)) : ℂ)) := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.smul_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul, Ps,
            Polynomial.eval_mul, Polynomial.eval_C]
          have hval : 2 * M * η * ((2 * M)⁻¹ * P.eval (x r)) = η * P.eval (x r) := by
            field_simp [hM.ne']
          rw [← Complex.ofReal_mul, hval]
        · simp [hrc]
      rw [hdiag] at hsc
      let N₁ : ℕ := Fintype.card (Bool × ((Bool × Bool) × α)) + 1
      rcases exists_fin_ancilla_exact hsc (Nat.succ_pos _) (Nat.le_succ _) with ⟨U_g, hU_g⟩
      exact ⟨fun p ↦ η * P.eval (x p), Fin N₁, inferInstance, inferInstance,
        ⟨0, Nat.succ_pos _⟩, U_g, hU_g, fun p ↦ by simp [hε₁0.le]⟩
    · push Not at hcase
      set γ : ℝ := 2 * M * η
      have hγ : 1 < γ := hcase
      have hPs_le : ∀ p, |Ps.eval (x p)| ≤ (1 - 1 / 4) / γ := by
        intro p
        have h1 : |η * P.eval (x p)| ≤ 3 / 4 := hηP_bdd (x p) (hx p)
        have hPs_eq : Ps.eval (x p) = (η * P.eval (x p)) / γ := by
          simp only [Ps, Polynomial.eval_mul, Polynomial.eval_C, γ]
          field_simp [hM.ne', hη.ne']
        rw [hPs_eq, abs_div, abs_of_pos (by linarith : 0 < γ)]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      rcases blockEncoding_amplify_diagonal hU_Ps hγ (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1 / 2) hε₁0 hε₁1 hPs_le with
        ⟨g, U_amp, hU_amp, _, habs, _⟩
      let N₂ : ℕ := Fintype.card (Bool × ((Bool × Bool) × α)) + 1
      rcases exists_fin_ancilla_exact hU_amp (Nat.succ_pos _) (Nat.le_succ _) with ⟨U_g, hU_g⟩
      refine ⟨g, Fin N₂, inferInstance, inferInstance, ⟨0, Nat.succ_pos _⟩, U_g, hU_g, fun p ↦ ?_⟩
      have hmul : γ * Ps.eval (x p) = η * P.eval (x p) := by
        simp only [Ps, Polynomial.eval_mul, Polynomial.eval_C, γ]
        field_simp [hM.ne']
      rw [← hmul]
      exact habs p
  rcases hstep3 with ⟨g, βg, _, _, zg, U_g, hU_g, hg_err⟩
  -- Step 4: `halfDiffBlockEncoding` on aligned ancillas `Fin N`.
  let N : ℕ := max (Fintype.card α) (Fintype.card βg) + 1
  have hN : 0 < N := Nat.succ_pos _
  rcases exists_fin_ancilla_exact hX hN (Nat.le_succ_of_le (le_max_left _ _)) with ⟨U_X', hU_X'⟩
  rcases exists_fin_ancilla_exact hU_g hN (Nat.le_succ_of_le (le_max_right _ _)) with ⟨U_g', hU_g'⟩
  let U_hd := halfDiffBlockEncoding U_X' U_g'
  have hU_hd : IsExactBlockEncoding ((⟨0, by decide⟩ : Fin 2), (⟨0, hN⟩ : Fin N))
      (Matrix.diagonal fun p ↦ ((((x p - g p) / 2 : ℝ)) : ℂ)) U_hd := by
    refine ⟨halfDiffBlockEncoding_mem_unitaryGroup hU_X'.unitary hU_g'.unitary, ?_⟩
    rw [topLeftBlock_halfDiffBlockEncoding, hU_X'.block_eq, hU_g'.block_eq]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul]
      push_cast; ring
    · simp [hrc]
  -- Step 5: amplify by `γ = 2` with `δ = 1 / 4`.
  have hhd_le : ∀ p, |(x p - g p) / 2| ≤ (1 - 1 / 4) / 2 := by
    intro p
    have htri : |x p - g p| ≤ |x p - η * P.eval (x p)| + |g p - η * P.eval (x p)| := by
      have heq : x p - g p = (x p - η * P.eval (x p)) - (g p - η * P.eval (x p)) := by ring
      rw [heq]; exact abs_sub _ _
    have h1 : |x p - g p| ≤ 3 / 4 := by
      have h2 := hnext_le p
      have h3 := (hg_err p).trans (min_le_right _ _)
      linarith
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  rcases blockEncoding_amplify_diagonal hU_hd (γ := 2) (δ := 1 / 4) (ε := ε / 2)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) hhd_le with
    ⟨x_next, U_amp, hU_amp, _, hamp_err, _⟩
  refine ⟨x_next, Bool × (Fin 2 × Fin N), inferInstance, inferInstance,
    (false, (⟨0, by decide⟩, ⟨0, hN⟩)), U_amp, hU_amp, fun p ↦ ?_⟩
  have h2mul : (2 : ℝ) * ((x p - g p) / 2) = x p - g p := by ring
  have h1 := hamp_err p
  rw [h2mul] at h1
  have h2 := (hg_err p).trans (min_le_left _ _)
  have htri : |x_next p - (x p - η * P.eval (x p))| ≤
      |x_next p - (x p - g p)| + |g p - η * P.eval (x p)| := by
    have heq : x_next p - (x p - η * P.eval (x p)) =
        (x_next p - (x p - g p)) - (g p - η * P.eval (x p)) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

/-- Method 3 (`method: anotherquantumalgorithm`, `main.tex:563-642`, polynomial gradient form):
Starting from a `q`-qubit state-preparation unitary `U₀` preparing `x₀`, runs `T` iterations of
separable QSVT gradient descent with polynomial `P` (degree `deg P`, bounded by `M` on `[-1, 1]`
with `|η P| ≤ 3/4` on `[-1, 1]`) to produce an `ε`-approximate block encoding of `diag(x_T)`,
whenever the exact trajectory remains inside `[-1/2, 1/2]^n`. -/
theorem method_anotherquantumalgorithm {q : ℕ}
    {U₀ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU₀ : U₀ ∈ unitaryGroup (Fin q → Bool) ℂ)
    {x₀ : (Fin q → Bool) → ℝ}
    (hx₀_prep : ∀ j, U₀ j (qubitZero q) = (x₀ j : ℂ))
    (P : Polynomial ℝ) {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    (hP_bdd : ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ M)
    (hηP_bdd : ∀ t : ℝ, |t| ≤ 1 → |η * P.eval t| ≤ 3 / 4)
    (T : ℕ)
    (htrajectory : ∀ t ≤ T, ∀ p, |gdIter (fun x i ↦ P.eval (x i)) η x₀ t p| ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_T : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsBlockEncoding z 1 ε
        (Matrix.diagonal fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ)) U_T := by
  let gP : ((Fin q → Bool) → ℝ) → ((Fin q → Bool) → ℝ) := fun x i ↦ P.eval (x i)
  set L : ℝ := polyLipConst P
  have hL_nonneg : 0 ≤ L := polyLipConst_nonneg P
  set r : ℝ := 1 + η * L
  have hr_ge1 : 1 ≤ r := by
    have : 0 ≤ η * L := mul_nonneg hη.le hL_nonneg
    dsimp only [r]; linarith
  set ε_goal : ℝ := min ε (1 / 8)
  have hε_goal_pos : 0 < ε_goal := lt_min hε0 (by norm_num)
  set ε_step : ℝ := ε_goal / (2 * ((T + 1 : ℕ) : ℝ) * r ^ T)
  have hrT_pos : 0 < r ^ T := pow_pos (by linarith) T
  have hε_step_pos : 0 < ε_step := by positivity
  have hε_step_lt : ε_step < 1 / 2 := by
    have h1 : ε_goal ≤ 1 / 8 := min_le_right _ _
    have h2 : (2 : ℝ) ≤ 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by
      have hT1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hr1 : (1 : ℝ) ≤ r ^ T := one_le_pow₀ hr_ge1
      nlinarith
    have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by linarith
    dsimp only [ε_step]
    rw [div_lt_iff₀ hden]
    linarith
  have hind : ∀ t : ℕ, t ≤ T →
      ∃ (x_t : (Fin q → Bool) → ℝ)
        (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
        (U_t : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
        IsExactBlockEncoding z (Matrix.diagonal fun p ↦ (x_t p : ℂ)) U_t ∧
        ∀ p, |x_t p - gdIter gP η x₀ t p| ≤ (t : ℝ) * r ^ t * ε_step := by
    intro t
    induction t with
    | zero =>
      intro _
      have hdiag := lemma_diagonal hU₀
      refine ⟨x₀, Fin q → Bool, inferInstance, inferInstance, qubitZero q,
        diagonalBlockEncoding q U₀, ⟨hdiag.unitary, ?_⟩, fun p ↦ by simp [gdIter_zero]⟩
      rw [hdiag.block_eq]
      congr 1; ext p; rw [toEuclideanCLM_ket_ofLp, hx₀_prep]
    | succ t ih =>
      intro ht1
      rcases ih (Nat.le_of_succ_le ht1) with ⟨x_t, β, _, _, z, U_t, hU_t, hdrift⟩
      have hdrift_le : (t : ℝ) * r ^ t * ε_step ≤ 1 / 16 := by
        have ht_le : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
        have hrt_le : r ^ t ≤ r ^ T := pow_le_pow_right₀ hr_ge1 (Nat.le_of_succ_le ht1)
        have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by positivity
        have hprod_le : (t : ℝ) * r ^ t ≤ ((T + 1 : ℕ) : ℝ) * r ^ T :=
          mul_le_mul ht_le hrt_le (pow_nonneg (by linarith) t) (by positivity)
        have h1 : (t : ℝ) * r ^ t * ε_step ≤ ε_goal / 2 := by
          dsimp only [ε_step]
          have heq : (t : ℝ) * r ^ t * (ε_goal / (2 * ((T + 1 : ℕ) : ℝ) * r ^ T)) =
              ((t : ℝ) * r ^ t / (((T + 1 : ℕ) : ℝ) * r ^ T)) * (ε_goal / 2) := by
            field_simp [hden.ne']
          rw [heq]
          have hfrac : (t : ℝ) * r ^ t / (((T + 1 : ℕ) : ℝ) * r ^ T) ≤ 1 :=
            (div_le_one (by positivity)).mpr hprod_le
          nlinarith
        have h2 : ε_goal ≤ 1 / 8 := min_le_right _ _
        linarith
      have hxt_le1 : ∀ p, |x_t p| ≤ 1 := by
        intro p
        have h1 := htrajectory t (Nat.le_of_succ_le ht1) p
        have h2 := (hdrift p).trans hdrift_le
        have htri : |x_t p| ≤ |gdIter gP η x₀ t p| + |x_t p - gdIter gP η x₀ t p| := by
          have := abs_add_le (gdIter gP η x₀ t p) (x_t p - gdIter gP η x₀ t p)
          simpa using this
        linarith
      have hx_exact_le1 : ∀ p, |gdIter gP η x₀ t p| ≤ 1 := fun p ↦
        (htrajectory t (Nat.le_of_succ_le ht1) p).trans (by norm_num)
      have hlip_step : ∀ p,
          |(x_t p - η * P.eval (x_t p)) - gdIter gP η x₀ (t + 1) p| ≤
            r * ((t : ℝ) * r ^ t * ε_step) := by
        intro p
        have hrec : gdIter gP η x₀ (t + 1) p =
            gdIter gP η x₀ t p - η * P.eval (gdIter gP η x₀ t p) :=
          gdIter_succ gP η x₀ t p
        rw [hrec]
        have hsplit : (x_t p - η * P.eval (x_t p)) -
            (gdIter gP η x₀ t p - η * P.eval (gdIter gP η x₀ t p)) =
            (x_t p - gdIter gP η x₀ t p) -
            η * (P.eval (x_t p) - P.eval (gdIter gP η x₀ t p)) := by ring
        rw [hsplit]
        have hPdiff := abs_poly_eval_sub_le P (hxt_le1 p) (hx_exact_le1 p)
        calc
          |(x_t p - gdIter gP η x₀ t p) - η * (P.eval (x_t p) - P.eval (gdIter gP η x₀ t p))|
            ≤ |x_t p - gdIter gP η x₀ t p| +
                |η * (P.eval (x_t p) - P.eval (gdIter gP η x₀ t p))| := abs_sub _ _
          _ = |x_t p - gdIter gP η x₀ t p| +
                η * |P.eval (x_t p) - P.eval (gdIter gP η x₀ t p)| := by
              rw [abs_mul, abs_of_pos hη]
          _ ≤ (t : ℝ) * r ^ t * ε_step + η * (L * ((t : ℝ) * r ^ t * ε_step)) :=
              add_le_add (hdrift p)
                (mul_le_mul_of_nonneg_left
                  (hPdiff.trans (mul_le_mul_of_nonneg_left (hdrift p) hL_nonneg)) hη.le)
          _ = r * ((t : ℝ) * r ^ t * ε_step) := by dsimp only [r]; ring
      have hnext_bound : ∀ p, |x_t p - η * P.eval (x_t p)| ≤ 5 / 8 := by
        intro p
        have htri : |x_t p - η * P.eval (x_t p)| ≤ |gdIter gP η x₀ (t + 1) p| +
            |(x_t p - η * P.eval (x_t p)) - gdIter gP η x₀ (t + 1) p| := by
          have := abs_add_le (gdIter gP η x₀ (t + 1) p)
            ((x_t p - η * P.eval (x_t p)) - gdIter gP η x₀ (t + 1) p)
          simpa using this
        have htr := htrajectory (t + 1) ht1 p
        have hrt1 : r * ((t : ℝ) * r ^ t * ε_step) ≤ 1 / 8 := by
          have ht_le : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
          have hrt_le : r ^ (t + 1) ≤ r ^ T := pow_le_pow_right₀ hr_ge1 ht1
          have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by positivity
          have heq : r * ((t : ℝ) * r ^ t * ε_step) =
              ((t : ℝ) * r ^ (t + 1) / (((T + 1 : ℕ) : ℝ) * r ^ T)) * (ε_goal / 2) := by
            dsimp only [ε_step]; rw [pow_succ]; field_simp [hden.ne']
          rw [heq]
          have hprod_le : (t : ℝ) * r ^ (t + 1) ≤ ((T + 1 : ℕ) : ℝ) * r ^ T :=
            mul_le_mul ht_le hrt_le (pow_nonneg (by linarith) _) (by positivity)
          have hfrac : (t : ℝ) * r ^ (t + 1) / (((T + 1 : ℕ) : ℝ) * r ^ T) ≤ 1 :=
            (div_le_one (by positivity)).mpr hprod_le
          have hgoal : ε_goal ≤ 1 / 8 := min_le_right _ _
          nlinarith
        linarith [hlip_step p]
      rcases method_anotherquantumalgorithm_step hU_t hxt_le1 P hM hη hε_step_pos hε_step_lt
        hP_bdd hηP_bdd hnext_bound with ⟨x_next, β', _, _, z', U_next, hU_next, hstep_err⟩
      refine ⟨x_next, β', inferInstance, inferInstance, z', U_next, hU_next, fun p ↦ ?_⟩
      have htri : |x_next p - gdIter gP η x₀ (t + 1) p| ≤
          |x_next p - (x_t p - η * P.eval (x_t p))| +
          |(x_t p - η * P.eval (x_t p)) - gdIter gP η x₀ (t + 1) p| := by
        have := abs_add_le (x_next p - (x_t p - η * P.eval (x_t p)))
          ((x_t p - η * P.eval (x_t p)) - gdIter gP η x₀ (t + 1) p)
        simpa using this
      have h1_le_rt : 1 ≤ r ^ (t + 1) := one_le_pow₀ hr_ge1
      calc
        |x_next p - gdIter gP η x₀ (t + 1) p|
          ≤ ε_step + r * ((t : ℝ) * r ^ t * ε_step) :=
            htri.trans (add_le_add (hstep_err p) (hlip_step p))
        _ = ε_step + (t : ℝ) * r ^ (t + 1) * ε_step := by rw [pow_succ]; ring
        _ ≤ r ^ (t + 1) * ε_step + (t : ℝ) * r ^ (t + 1) * ε_step := by nlinarith [hε_step_pos]
        _ = ((t + 1 : ℕ) : ℝ) * r ^ (t + 1) * ε_step := by push_cast; ring
  rcases hind T le_rfl with ⟨x_T, β, _, _, z, U_T, hU_T, hdrift_T⟩
  have hfinal_err : ∀ p, |x_T p - gdIter gP η x₀ T p| ≤ ε := by
    intro p
    have h1 := hdrift_T p
    have hT_lt : (T : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hden : 0 < 2 * ((T + 1 : ℕ) : ℝ) * r ^ T := by positivity
    have h2 : (T : ℝ) * r ^ T * ε_step ≤ ε_goal / 2 := by
      dsimp only [ε_step]
      have heq : (T : ℝ) * r ^ T * (ε_goal / (2 * ((T + 1 : ℕ) : ℝ) * r ^ T)) =
          ((T : ℝ) / ((T + 1 : ℕ) : ℝ)) * (ε_goal / 2) := by
        field_simp [hden.ne', hrT_pos.ne']
      rw [heq]
      have hfrac : (T : ℝ) / ((T + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hT_lt
      nlinarith
    have h3 : ε_goal ≤ ε := min_le_left _ _
    linarith
  refine ⟨β, inferInstance, inferInstance, z, U_T, hU_T.unitary, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  rw [hU_T.block_eq]
  have hsub : Matrix.diagonal (fun p ↦ ((gdIter gP η x₀ T p : ℝ) : ℂ)) -
      Matrix.diagonal (fun p ↦ (x_T p : ℂ)) =
      Matrix.diagonal (fun p ↦ (((gdIter gP η x₀ T p - x_T p : ℝ)) : ℂ)) := by
    ext r c; by_cases hrc : r = c <;> simp [hrc]
  rw [hsub]
  refine l2_opNorm_diagonal_le hε0.le fun p ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hfinal_err p

/-- Method 3 (`method: anotherquantumalgorithm`, `main.tex:549, 563-642`, analytic separable
function form): if `F'` is `L_F`-Lipschitz on `[-1, 1]` and uniformly approximated on `[-1, 1]`
by a polynomial `P` within `ε_P`, then running `method_anotherquantumalgorithm` with `P` yields
an `(ε + T * (1 + η L_F)^T * η * ε_P)`-approximate block encoding of the true analytic gradient
descent iterate `diag(x_T)`. -/
theorem method_anotherquantumalgorithm_analytic {q : ℕ}
    {U₀ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU₀ : U₀ ∈ unitaryGroup (Fin q → Bool) ℂ)
    {x₀ : (Fin q → Bool) → ℝ}
    (hx₀_prep : ∀ j, U₀ j (qubitZero q) = (x₀ j : ℂ))
    (F' : ℝ → ℝ) {L_F : ℝ} (hLF : 0 ≤ L_F)
    (hF'_lip : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |F' a - F' b| ≤ L_F * |a - b|)
    (P : Polynomial ℝ) {M η ε_P : ℝ} (hM : 0 < M) (hη : 0 < η) (hεP : 0 ≤ ε_P)
    (happrox : ∀ t : ℝ, |t| ≤ 1 → |F' t - P.eval t| ≤ ε_P)
    (hP_bdd : ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ M)
    (hηP_bdd : ∀ t : ℝ, |t| ≤ 1 → |η * P.eval t| ≤ 3 / 4)
    (T : ℕ)
    (htrajectory_F : ∀ t ≤ T, ∀ p, |gdIter (fun x i ↦ F' (x i)) η x₀ t p| ≤ 1 / 2)
    (htrajectory_P : ∀ t ≤ T, ∀ p, |gdIter (fun x i ↦ P.eval (x i)) η x₀ t p| ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_T : Matrix (β × (Fin q → Bool)) (β × (Fin q → Bool)) ℂ),
      IsBlockEncoding z 1 (ε + (T : ℝ) * (1 + η * L_F) ^ T * (η * ε_P))
        (Matrix.diagonal fun p ↦ ((gdIter (fun x i ↦ F' (x i)) η x₀ T p : ℝ) : ℂ)) U_T := by
  rcases method_anotherquantumalgorithm hU₀ hx₀_prep P hM hη hP_bdd hηP_bdd T htrajectory_P hε0
    with ⟨β, _, _, z, U_T, hU_T⟩
  set rF : ℝ := 1 + η * L_F
  have hrF : 1 ≤ rF := by
    have : 0 ≤ η * L_F := mul_nonneg hη.le hLF
    dsimp only [rF]; linarith
  have htraj_diff : ∀ t ≤ T, ∀ p,
      |gdIter (fun x i ↦ F' (x i)) η x₀ t p - gdIter (fun x i ↦ P.eval (x i)) η x₀ t p| ≤
        (t : ℝ) * rF ^ t * (η * ε_P) := by
    intro t
    induction t with
    | zero => intro _ p; simp [gdIter_zero]
    | succ t ih =>
      intro ht1 p
      have hprev := ih (Nat.le_of_succ_le ht1) p
      set a := gdIter (fun x i ↦ F' (x i)) η x₀ t p
      set b := gdIter (fun x i ↦ P.eval (x i)) η x₀ t p
      have ha1 : |a| ≤ 1 := (htrajectory_F t (Nat.le_of_succ_le ht1) p).trans (by norm_num)
      have hb1 : |b| ≤ 1 := (htrajectory_P t (Nat.le_of_succ_le ht1) p).trans (by norm_num)
      have hrec : gdIter (fun x i ↦ F' (x i)) η x₀ (t + 1) p -
          gdIter (fun x i ↦ P.eval (x i)) η x₀ (t + 1) p =
          (a - b) - η * (F' a - F' b) - η * (F' b - P.eval b) := by
        rw [gdIter_succ, gdIter_succ]; dsimp only [a, b]; ring
      rw [hrec]
      have htri : |(a - b) - η * (F' a - F' b) - η * (F' b - P.eval b)| ≤
          |a - b| + η * |F' a - F' b| + η * |F' b - P.eval b| := by
        calc
          |(a - b) - η * (F' a - F' b) - η * (F' b - P.eval b)|
            ≤ |(a - b) - η * (F' a - F' b)| + |η * (F' b - P.eval b)| := abs_sub _ _
          _ ≤ |a - b| + |η * (F' a - F' b)| + |η * (F' b - P.eval b)| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = |a - b| + η * |F' a - F' b| + η * |F' b - P.eval b| := by
              rw [abs_mul, abs_mul, abs_of_pos hη]
      have h1 := hF'_lip a b ha1 hb1
      have h2 := happrox b hb1
      have h1_le_rFt : 1 ≤ rF ^ (t + 1) := one_le_pow₀ hrF
      have hstep : |a - b| + η * |F' a - F' b| + η * |F' b - P.eval b| ≤
          rF * ((t : ℝ) * rF ^ t * (η * ε_P)) + η * ε_P := by
        have hm1 : η * |F' a - F' b| ≤ η * (L_F * ((t : ℝ) * rF ^ t * (η * ε_P))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hprev hLF)) hη.le
        have hm2 : η * |F' b - P.eval b| ≤ η * ε_P := mul_le_mul_of_nonneg_left h2 hη.le
        have hrF_eq : (t : ℝ) * rF ^ t * (η * ε_P) + η * (L_F * ((t : ℝ) * rF ^ t * (η * ε_P))) =
            rF * ((t : ℝ) * rF ^ t * (η * ε_P)) := by dsimp only [rF]; ring
        linarith
      calc
        |(a - b) - η * (F' a - F' b) - η * (F' b - P.eval b)|
          ≤ rF * ((t : ℝ) * rF ^ t * (η * ε_P)) + η * ε_P := htri.trans hstep
        _ = (t : ℝ) * rF ^ (t + 1) * (η * ε_P) + 1 * (η * ε_P) := by rw [pow_succ]; ring
        _ ≤ (t : ℝ) * rF ^ (t + 1) * (η * ε_P) + rF ^ (t + 1) * (η * ε_P) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right h1_le_rFt (mul_nonneg hη.le hεP))
        _ = ((t + 1 : ℕ) : ℝ) * rF ^ (t + 1) * (η * ε_P) := by push_cast; ring
  refine ⟨β, inferInstance, inferInstance, z, U_T, hU_T.unitary, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  have hdiff_mat : Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ F' (x i)) η x₀ T p : ℝ) : ℂ)) -
      topLeftBlock z U_T =
      (Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ F' (x i)) η x₀ T p : ℝ) : ℂ)) -
       Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ))) +
      (Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ)) -
       topLeftBlock z U_T) := by abel
  rw [hdiff_mat]
  have h1 : ‖Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ F' (x i)) η x₀ T p : ℝ) : ℂ)) -
      Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ))‖ ≤
      (T : ℝ) * rF ^ T * (η * ε_P) := by
    have hsub : Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ F' (x i)) η x₀ T p : ℝ) : ℂ)) -
        Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ)) =
        Matrix.diagonal (fun p ↦
          (((gdIter (fun x i ↦ F' (x i)) η x₀ T p -
             gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ)) : ℂ)) := by
      ext r c; by_cases hrc : r = c <;> simp [hrc]
    rw [hsub]
    refine l2_opNorm_diagonal_le (by positivity) fun p ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact htraj_diff T le_rfl p
  have h2 := hU_T.approx
  simp only [Complex.ofReal_one, one_smul] at h2
  calc
    ‖(Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ F' (x i)) η x₀ T p : ℝ) : ℂ)) -
        Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ))) +
      (Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ)) -
        topLeftBlock z U_T)‖
      ≤ ‖Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ F' (x i)) η x₀ T p : ℝ) : ℂ)) -
          Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ))‖ +
        ‖Matrix.diagonal (fun p ↦ ((gdIter (fun x i ↦ P.eval (x i)) η x₀ T p : ℝ) : ℂ)) -
          topLeftBlock z U_T‖ := norm_add_le _ _
    _ ≤ (T : ℝ) * rF ^ T * (η * ε_P) + ε := add_le_add h1 h2
    _ = ε + (T : ℝ) * (1 + η * L_F) ^ T * (η * ε_P) := by ring

end SeparableObjectives

section Section4InitialConditionAndPostSelection

variable {ι : Type*}

/-- Section 4 Euclidean-norm trajectory bound (`main.tex:663-666`):
if `‖g(x_t)‖₂ ≤ M` at every step `t < T`, then `‖x_t‖₂ ≤ ‖x₀‖₂ + t η M` (and hence every
coordinate satisfies `|x_{t,i}| ≤ ‖x₀‖₂ + t η M`). -/
theorem gdIter_l2_norm_le [Fintype ι] (g : (ι → ℝ) → (ι → ℝ)) {η M : ℝ}
    (hη : 0 ≤ η) (x₀ : ι → ℝ) (T : ℕ)
    (hg : ∀ t < T, Real.sqrt (∑ i : ι, (g (gdIter g η x₀ t) i) ^ 2) ≤ M) :
    ∀ t ≤ T,
      Real.sqrt (∑ i : ι, (gdIter g η x₀ t i) ^ 2) ≤
        Real.sqrt (∑ i : ι, (x₀ i) ^ 2) + (t : ℝ) * η * M := by
  intro t
  induction t with
  | zero => intro _; simp [gdIter_zero]
  | succ t ih =>
    intro ht1
    have hprev := ih (Nat.le_of_succ_le ht1)
    have hgt := hg t (Nat.lt_of_succ_le ht1)
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (gdIter g η x₀ t)
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (g (gdIter g η x₀ t))
    have hu : ‖u‖ = Real.sqrt (∑ i : ι, (gdIter g η x₀ t i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u, Real.norm_eq_abs, sq_abs]
    have hv : ‖v‖ = Real.sqrt (∑ i : ι, (g (gdIter g η x₀ t) i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, Real.norm_eq_abs, sq_abs]
    have huv : ‖u - η • v‖ = Real.sqrt (∑ i : ι, (gdIter g η x₀ (t + 1) i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u, v, gdIter_succ, Real.norm_eq_abs, sq_abs]
    have htri : ‖u - η • v‖ ≤ ‖u‖ + η * ‖v‖ := by
      calc
        ‖u - η • v‖ ≤ ‖u‖ + ‖η • v‖ := norm_sub_le _ _
        _ = ‖u‖ + η * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hη]
    rw [← huv]
    calc
      ‖u - η • v‖ ≤ ‖u‖ + η * ‖v‖ := htri
      _ ≤ (Real.sqrt (∑ i : ι, (x₀ i) ^ 2) + (t : ℝ) * η * M) + η * M :=
          add_le_add (hu ▸ hprev) (mul_le_mul_of_nonneg_left (hv ▸ hgt) hη)
      _ = Real.sqrt (∑ i : ι, (x₀ i) ^ 2) + ((t + 1 : ℕ) : ℝ) * η * M := by push_cast; ring

/-- Section 4 `ℓ_∞` trajectory bound (`main.tex:657-671`):
if `|x₀ i| ≤ B` and `|g(x_t) i| ≤ M` for all `t < T`, then `|x_t i| ≤ B + t η M` for all `t ≤ T`. -/
theorem gdIter_linfty_le (g : (ι → ℝ) → (ι → ℝ)) {η M B : ℝ}
    (hη : 0 ≤ η) (x₀ : ι → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ B) (T : ℕ)
    (hg : ∀ t < T, ∀ i, |g (gdIter g η x₀ t) i| ≤ M) :
    ∀ t ≤ T, ∀ i, |gdIter g η x₀ t i| ≤ B + (t : ℝ) * η * M := by
  intro t
  induction t with
  | zero => intro _ i; simpa [gdIter_zero] using hx₀ i
  | succ t ih =>
    intro ht1 i
    have hprev := ih (Nat.le_of_succ_le ht1) i
    have hgt := hg t (Nat.lt_of_succ_le ht1) i
    rw [gdIter_succ]
    calc
      |gdIter g η x₀ t i - η * g (gdIter g η x₀ t) i|
        ≤ |gdIter g η x₀ t i| + |η * g (gdIter g η x₀ t) i| := abs_sub _ _
      _ = |gdIter g η x₀ t i| + η * |g (gdIter g η x₀ t) i| := by
          rw [abs_mul, abs_of_nonneg hη]
      _ ≤ (B + (t : ℝ) * η * M) + η * M :=
          add_le_add hprev (mul_le_mul_of_nonneg_left hgt hη)
      _ = B + ((t + 1 : ℕ) : ℝ) * η * M := by push_cast; ring

/-- Section 4 Hadamard initialization guarantee (`main.tex:668-680`):
preparing `x₀` via the depth-1 Hadamard circuit `H^{⊗ q} |0^q⟩` gives `x₀ i = 1 / √(2^q)`.
Whenever `1 / √(2^q) ≤ 1/2 - η M T` and `|g(x_t) i| ≤ M` on `[-1/2, 1/2]^n`, every iterate
`x_t` (`t ≤ T`) satisfies `max_i |x_{t,i}| ≤ 1/2`. -/
theorem hadamardInit_satisfies_bound {q : ℕ} (g : ((Fin q → Bool) → ℝ) → ((Fin q → Bool) → ℝ))
    {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (T : ℕ)
    (hq : 1 / Real.sqrt ((2 : ℝ) ^ q) + (T : ℝ) * η * M ≤ 1 / 2)
    (hg : ∀ x : (Fin q → Bool) → ℝ, (∀ i, |x i| ≤ 1 / 2) → ∀ i, |g x i| ≤ M) :
    ∀ t ≤ T, ∀ i,
      |gdIter g η (fun _ ↦ (Real.sqrt ((2 : ℝ) ^ q))⁻¹) t i| ≤ 1 / 2 := by
  let x₀ : (Fin q → Bool) → ℝ := fun _ ↦ (Real.sqrt ((2 : ℝ) ^ q))⁻¹
  have hstrong : ∀ t ≤ T, ∀ i,
      |gdIter g η x₀ t i| ≤ 1 / Real.sqrt ((2 : ℝ) ^ q) + (t : ℝ) * η * M := by
    intro t
    induction t with
    | zero =>
      intro _ i
      simp only [gdIter_zero, x₀, Nat.cast_zero, zero_mul, add_zero, one_div]
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    | succ t ih =>
      intro ht1 i
      have hprev_all : ∀ j, |gdIter g η x₀ t j| ≤ 1 / 2 := by
        intro j
        have h1 := ih (Nat.le_of_succ_le ht1) j
        have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le ht1)
        have hmon : (t : ℝ) * η * M ≤ (T : ℝ) * η * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hη) hM
        linarith
      have hgt := hg (gdIter g η x₀ t) hprev_all i
      have hprev := ih (Nat.le_of_succ_le ht1) i
      rw [gdIter_succ]
      calc
        |gdIter g η x₀ t i - η * g (gdIter g η x₀ t) i|
          ≤ |gdIter g η x₀ t i| + |η * g (gdIter g η x₀ t) i| := abs_sub _ _
        _ = |gdIter g η x₀ t i| + η * |g (gdIter g η x₀ t) i| := by
            rw [abs_mul, abs_of_nonneg hη]
        _ ≤ (1 / Real.sqrt ((2 : ℝ) ^ q) + (t : ℝ) * η * M) + η * M :=
            add_le_add hprev (mul_le_mul_of_nonneg_left hgt hη)
        _ = 1 / Real.sqrt ((2 : ℝ) ^ q) + ((t + 1 : ℕ) : ℝ) * η * M := by push_cast; ring
  intro t ht i
  have h1 := hstrong t ht i
  have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
  have hmon : (t : ℝ) * η * M ≤ (T : ℝ) * η * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hη) hM
  linarith

/-- Uniform superposition state `|+⟩^{⊗ q} = H^{⊗ q} |0^q⟩` (`main.tex:694-696`). -/
noncomputable def uniformSuperposition (q : ℕ) : EuclideanSpace ℂ (Fin q → Bool) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (hadamardLayer q)) (ket (qubitZero q))

theorem uniformSuperposition_apply (q : ℕ) (j : Fin q → Bool) :
    (uniformSuperposition q).ofLp j = ((Real.sqrt ((2 : ℝ) ^ q) : ℂ))⁻¹ := by
  unfold uniformSuperposition
  simpa [Complex.ofReal_inv] using hadamardLayer_ket_zero q j

theorem norm_uniformSuperposition (q : ℕ) : ‖uniformSuperposition q‖ = 1 := by
  have hsq : ‖uniformSuperposition q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin q → Bool, ‖(uniformSuperposition q).ofLp j‖ ^ 2 = ((2 : ℝ) ^ q)⁻¹ := by
      intro j
      rw [uniformSuperposition_apply, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have h0 : 0 ≤ ‖uniformSuperposition q‖ := norm_nonneg _
  nlinarith

/-- Unnormalized complex state vector associated to a real vector `x : ι → ℝ`. -/
def solutionState {ι : Type*} (x : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun j ↦ (x j : ℂ))

theorem norm_solutionState_sq [Fintype ι] (x : ι → ℝ) :
    ‖solutionState x‖ ^ 2 = ∑ j : ι, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [solutionState, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem condState_unitary_prodState {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    (z₀ : α) (U : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ)
    (φ : EuclideanSpace ℂ (Fin q → Bool)) :
    condState z₀ ((Matrix.toEuclideanCLM (𝕜 := ℂ) U) (prodState (ket z₀) φ)) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock z₀ U)) φ := by
  ext j
  rw [condState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, prodState_apply, ket_apply, topLeftBlock_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z₀]
  · refine Finset.sum_congr rfl fun k _ ↦ by simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun k _ ↦ by simp [ha]
  · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim

/-- Section 4 post-selection state extraction (`main.tex:683-696`, exact case):
applying an exact block encoding `U_T` of `diag(x_T)` to `|z₀⟩ ⊗ H^{⊗ q}|0^q⟩` and measuring
the ancilla register in outcome `z₀` succeeds with probability `(1 / 2^q) ∑_j x_{T,j}²`, and
when `x_T ≠ 0` the post-measurement state `postMeasure z₀ Ψ` is the exact normalized solution
state `|x_T⟩ = x_T / ‖x_T‖₂`. -/
theorem postSelect_exact_solution {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {x_T : (Fin q → Bool) → ℝ}
    {U_T : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hT : IsExactBlockEncoding z₀ (Matrix.diagonal fun j ↦ (x_T j : ℂ)) U_T) :
    let Ψ := (Matrix.toEuclideanCLM (𝕜 := ℂ) U_T) (prodState (ket z₀) (uniformSuperposition q))
    (∀ j, (condState z₀ Ψ).ofLp j = ((x_T j / Real.sqrt ((2 : ℝ) ^ q) : ℝ) : ℂ)) ∧
    measureProb Ψ (Finset.univ.filter fun p ↦ p.1 = z₀) =
      (∑ j : Fin q → Bool, (x_T j) ^ 2) / ((2 : ℝ) ^ q) ∧
    (x_T ≠ 0 →
      postMeasure z₀ Ψ = ((‖solutionState x_T‖⁻¹ : ℝ) : ℂ) • solutionState x_T) := by
  intro Ψ
  have hcond : condState z₀ Ψ =
      (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℝ) : ℂ) • solutionState x_T := by
    rw [condState_unitary_prodState, hT.block_eq]
    ext j
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, uniformSuperposition_apply,
      PiLp.smul_apply, smul_eq_mul, solutionState, Complex.ofReal_inv]
    ring
  have hentry : ∀ j, (condState z₀ Ψ).ofLp j = ((x_T j / Real.sqrt ((2 : ℝ) ^ q) : ℝ) : ℂ) := by
    intro j
    rw [hcond]
    simp only [PiLp.smul_apply, smul_eq_mul, solutionState, Complex.ofReal_div, Complex.ofReal_inv]
    ring
  have hprob : measureProb Ψ (Finset.univ.filter fun p ↦ p.1 = z₀) =
      (∑ j : Fin q → Bool, (x_T j) ^ 2) / ((2 : ℝ) ^ q) := by
    rw [← norm_condState_sq, hcond, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by positivity), norm_solutionState_sq, div_eq_inv_mul]
  refine ⟨hentry, hprob, fun hne ↦ ?_⟩
  rw [postMeasure_def, hcond, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), smul_smul]
  have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ q) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hnorm_ne : ‖solutionState x_T‖ ≠ 0 := by
    intro h0
    apply hne
    ext j
    have hj : (solutionState x_T).ofLp j = 0 := by
      have : solutionState x_T = 0 := norm_eq_zero.mp h0
      simp [this]
    simpa [solutionState] using hj
  congr 1
  have hreal : ((Real.sqrt ((2 : ℝ) ^ q))⁻¹ * ‖solutionState x_T‖)⁻¹ *
      (Real.sqrt ((2 : ℝ) ^ q))⁻¹ = ‖solutionState x_T‖⁻¹ := by
    field_simp [hsqrt_ne, hnorm_ne]
  exact_mod_cast hreal

/-- Section 4 post-selection approximation bound (`main.tex:692-696`, approximate case):
for any `ε`-approximate block encoding `U_T` of `diag(x_T)`, the unnormalized post-selected
branch `condState z₀ (U_T (|z₀⟩ ⊗ |+⟩^{⊗ q}))` is within `ℓ₂` distance `ε` of
`(1 / √(2^q)) |x_T⟩`. -/
theorem postSelect_approx_solution {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {z₀ : α} {ε : ℝ} {x_T : (Fin q → Bool) → ℝ}
    {U_T : Matrix (α × (Fin q → Bool)) (α × (Fin q → Bool)) ℂ}
    (hT : IsBlockEncoding z₀ 1 ε (Matrix.diagonal fun j ↦ (x_T j : ℂ)) U_T) :
    let Ψ := (Matrix.toEuclideanCLM (𝕜 := ℂ) U_T) (prodState (ket z₀) (uniformSuperposition q))
    ‖condState z₀ Ψ - (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℝ) : ℂ) • solutionState x_T‖ ≤ ε := by
  intro Ψ
  have htarget : (((Real.sqrt ((2 : ℝ) ^ q))⁻¹ : ℝ) : ℂ) • solutionState x_T =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun j ↦ (x_T j : ℂ)))
        (uniformSuperposition q) := by
    ext j
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, uniformSuperposition_apply,
      PiLp.smul_apply, smul_eq_mul, solutionState, Complex.ofReal_inv]
    ring
  rw [condState_unitary_prodState, htarget, norm_sub_rev]
  have hsub : (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun j ↦ (x_T j : ℂ)))
        (uniformSuperposition q) -
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock z₀ U_T)) (uniformSuperposition q) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal (fun j ↦ (x_T j : ℂ)) - topLeftBlock z₀ U_T))
        (uniformSuperposition q) := by
    rw [map_sub, sub_apply]
  rw [hsub]
  have hop := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal (fun j ↦ (x_T j : ℂ)) - topLeftBlock z₀ U_T))
    (uniformSuperposition q)
  rw [norm_uniformSuperposition, mul_one] at hop
  have happ := hT.approx
  simp only [Complex.ofReal_one, one_smul] at happ
  rw [Matrix.l2_opNorm_def] at happ
  exact hop.trans happ

end Section4InitialConditionAndPostSelection

section HomogeneousTensorPolynomials

/-- Homogeneous even-degree polynomial in tensor algebraic form
`f(x) = (1/2) (x^T)^{⊗ p} A x^{⊗ p}` (`eqn: tensorformf`, `main.tex:148`). -/
noncomputable def tensorFormEval {n p : ℕ} (A : Matrix (Fin p → Fin n) (Fin p → Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n,
      A I J * (∏ r : Fin p, x (I r)) * (∏ s : Fin p, x (J s))

/-- Explicit `n × n` gradient matrix `D(x)` such that `∇f(x) = D(x) x` for any homogeneous
even-degree polynomial `f(x) = (1/2) (x^T)^{⊗ p} A x^{⊗ p}` with `p ≥ 1` (`main.tex:153`). -/
noncomputable def tensorGradMat {n p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p → Fin n) (Fin p → Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let s₀ : Fin p := ⟨0, hp⟩
  Matrix.of fun k l ↦
    (1 / 2 : ℝ) *
      ((∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n, ∑ r : Fin p,
          if I r = k ∧ J s₀ = l then
            A I J * (∏ r' ∈ Finset.univ.erase r, x (I r')) *
              (∏ s' ∈ Finset.univ.erase s₀, x (J s'))
          else 0) +
       (∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n, ∑ s : Fin p,
          if J s = k ∧ I s₀ = l then
            A I J * (∏ r' ∈ Finset.univ.erase s₀, x (I r')) *
              (∏ s' ∈ Finset.univ.erase s, x (J s'))
          else 0))

private theorem hasDerivAt_finset_prod_update {n p : ℕ} (I : Fin p → Fin n) (x : Fin n → ℝ)
    (k : Fin n) :
    HasDerivAt (fun t : ℝ ↦ ∏ r : Fin p, Function.update x k t (I r))
      (∑ r : Fin p, (if I r = k then (1 : ℝ) else 0) *
        ∏ r' ∈ Finset.univ.erase r, x (I r')) (x k) := by
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin p)))
    (f := fun r (t : ℝ) ↦ Function.update x k t (I r))
    (f' := fun r ↦ if I r = k then (1 : ℝ) else 0) (x := x k) fun r _ ↦ by
      by_cases hr : I r = k
      · have hfun : (fun t : ℝ ↦ Function.update x k t (I r)) = fun t ↦ t := by
          ext t; rw [hr, Function.update_self]
        rw [hfun]; simp only [hr, ↓reduceIte]; exact hasDerivAt_id' (x k)
      · have hfun : (fun t : ℝ ↦ Function.update x k t (I r)) = fun _ ↦ x (I r) := by
          ext t; rw [Function.update_of_ne hr]
        rw [hfun]; simp only [hr, ↓reduceIte]; exact hasDerivAt_const (x k) (x (I r))
  convert h using 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Function.update_eq_self, smul_eq_mul, mul_comm]

/-- Section 2 gradient identity `∇f(x) = D(x) x` (`main.tex:153`) for any homogeneous even-degree
polynomial `f(x) = (1/2) (x^T)^{⊗ p} A x^{⊗ p}` (`p ≥ 1`). -/
theorem tensorForm_hasDerivAt {n p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p → Fin n) (Fin p → Fin n) ℝ) (x : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t : ℝ ↦ tensorFormEval A (Function.update x k t))
      ((tensorGradMat hp A x *ᵥ x) k) (x k) := by
  let s₀ : Fin p := ⟨0, hp⟩
  have hterm : ∀ I J : Fin p → Fin n,
      HasDerivAt
        (fun t : ℝ ↦ A I J * (∏ r : Fin p, Function.update x k t (I r)) *
          (∏ s : Fin p, Function.update x k t (J s)))
        (A I J *
          ((∑ r : Fin p, (if I r = k then (1 : ℝ) else 0) *
              ∏ r' ∈ Finset.univ.erase r, x (I r')) * (∏ s : Fin p, x (J s)) +
           (∏ r : Fin p, x (I r)) *
            (∑ s : Fin p, (if J s = k then (1 : ℝ) else 0) *
              ∏ s' ∈ Finset.univ.erase s, x (J s')))) (x k) := by
    intro I J
    have h1 := hasDerivAt_finset_prod_update I x k
    have h2 := hasDerivAt_finset_prod_update J x k
    have hmul := (h1.mul h2).const_mul (A I J)
    convert hmul using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · simp only [Function.update_eq_self]
  have hsum : HasDerivAt (fun t : ℝ ↦ tensorFormEval A (Function.update x k t))
      ((1 / 2 : ℝ) * ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n,
        A I J *
          ((∑ r : Fin p, (if I r = k then (1 : ℝ) else 0) *
              ∏ r' ∈ Finset.univ.erase r, x (I r')) * (∏ s : Fin p, x (J s)) +
           (∏ r : Fin p, x (I r)) *
            (∑ s : Fin p, (if J s = k then (1 : ℝ) else 0) *
              ∏ s' ∈ Finset.univ.erase s, x (J s')))) (x k) := by
    unfold tensorFormEval
    exact (HasDerivAt.fun_sum fun I _ ↦ HasDerivAt.fun_sum fun J _ ↦ hterm I J).const_mul _
  convert hsum using 1
  have hpart1 :
      ∑ l : Fin n, ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n, ∑ r : Fin p,
          (if I r = k ∧ J s₀ = l then
            A I J * (∏ r' ∈ Finset.univ.erase r, x (I r')) *
              (∏ s' ∈ Finset.univ.erase s₀, x (J s'))
          else 0) * x l =
      ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n,
        A I J * ((∑ r : Fin p, (if I r = k then (1 : ℝ) else 0) *
          ∏ r' ∈ Finset.univ.erase r, x (I r')) * (∏ s : Fin p, x (J s))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single (J s₀)]
    · by_cases hr : I r = k
      · simp only [hr, true_and, ite_true, one_mul]
        rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ x (J s)) (Finset.mem_univ s₀)]
        ring
      · simp [hr]
    · intro l _ hl; simp [Ne.symm hl]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hpart2 :
      ∑ l : Fin n, ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n, ∑ s : Fin p,
          (if J s = k ∧ I s₀ = l then
            A I J * (∏ r' ∈ Finset.univ.erase s₀, x (I r')) *
              (∏ s' ∈ Finset.univ.erase s, x (J s'))
          else 0) * x l =
      ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n,
        A I J * ((∏ r : Fin p, x (I r)) *
          (∑ s : Fin p, (if J s = k then (1 : ℝ) else 0) *
            ∏ s' ∈ Finset.univ.erase s, x (J s'))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (I s₀)]
    · by_cases hs : J s = k
      · simp only [hs, true_and, ite_true, one_mul]
        rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ x (I r)) (Finset.mem_univ s₀)]
        ring
      · simp [hs]
    · intro l _ hl; simp [Ne.symm hl]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hmv : (tensorGradMat hp A x *ᵥ x) k =
      (1 / 2 : ℝ) *
        ((∑ l : Fin n, ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n, ∑ r : Fin p,
            (if I r = k ∧ J s₀ = l then
              A I J * (∏ r' ∈ Finset.univ.erase r, x (I r')) *
                (∏ s' ∈ Finset.univ.erase s₀, x (J s'))
            else 0) * x l) +
         (∑ l : Fin n, ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n, ∑ s : Fin p,
            (if J s = k ∧ I s₀ = l then
              A I J * (∏ r' ∈ Finset.univ.erase s₀, x (I r')) *
                (∏ s' ∈ Finset.univ.erase s, x (J s'))
            else 0) * x l)) := by
    simp only [Matrix.mulVec, dotProduct, tensorGradMat, Matrix.of_apply, s₀]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, add_mul]
    simp_rw [Finset.sum_mul]
  rw [hmv, hpart1, hpart2, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ by ring

/-- Section 4 monomial-count bound (`main.tex:703-705`):
if `A` is an `n^p × n^p` matrix with at most `S_rows` nonzero rows and row sparsity at most `s`,
then the total number of nonzero entries (monomials `K`) satisfies `K ≤ s * S_rows ≤ s * n^p`. -/
theorem tensorForm_nonzero_count_le {n p s S_rows : ℕ}
    (A : Matrix (Fin p → Fin n) (Fin p → Fin n) ℝ)
    (hrow_sparse : ∀ I, (Finset.univ.filter fun J ↦ A I J ≠ 0).card ≤ s)
    (hactive_rows :
      (Finset.univ.filter fun I ↦ (Finset.univ.filter fun J ↦ A I J ≠ 0).Nonempty).card ≤
        S_rows) :
    (Finset.univ.filter fun q : (Fin p → Fin n) × (Fin p → Fin n) ↦ A q.1 q.2 ≠ 0).card ≤
      s * S_rows ∧
    (Finset.univ.filter fun q : (Fin p → Fin n) × (Fin p → Fin n) ↦ A q.1 q.2 ≠ 0).card ≤
      s * n ^ p := by
  let active := Finset.univ.filter fun I ↦ (Finset.univ.filter fun J ↦ A I J ≠ 0).Nonempty
  have hcard_eq :
      (Finset.univ.filter fun q : (Fin p → Fin n) × (Fin p → Fin n) ↦ A q.1 q.2 ≠ 0).card =
      ∑ I ∈ active, (Finset.univ.filter fun J ↦ A I J ≠ 0).card := by
    have hsub : (Finset.univ.filter fun q : (Fin p → Fin n) × (Fin p → Fin n) ↦ A q.1 q.2 ≠ 0) =
        active.biUnion
          (fun I ↦ (Finset.univ.filter fun J ↦ A I J ≠ 0).map
            ⟨fun J ↦ (I, J), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      ext ⟨I, J⟩
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h
        exact ⟨I, ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ J, h⟩⟩, J, h, rfl⟩
      · rintro ⟨I', _, J', h', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h'
    rw [hsub, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun I _ ↦ Finset.card_map _
    · intro I₁ _ I₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨J₁, _, rfl⟩
      rcases hx2 with ⟨J₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have h1 : (Finset.univ.filter fun q : (Fin p → Fin n) × (Fin p → Fin n) ↦ A q.1 q.2 ≠ 0).card ≤
      s * S_rows := by
    rw [hcard_eq]
    calc
      ∑ I ∈ active, (Finset.univ.filter fun J ↦ A I J ≠ 0).card
        ≤ ∑ _I ∈ active, s := Finset.sum_le_sum fun I _ ↦ hrow_sparse I
      _ = active.card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S_rows * s := Nat.mul_le_mul_right s hactive_rows
      _ = s * S_rows := Nat.mul_comm _ _
  have h2 : (Finset.univ.filter fun q : (Fin p → Fin n) × (Fin p → Fin n) ↦ A q.1 q.2 ≠ 0).card ≤
      s * n ^ p := by
    rw [hcard_eq]
    have hcard_all : active.card ≤ n ^ p := by
      calc
        active.card ≤ (Finset.univ : Finset (Fin p → Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n ^ p := by simp [Fintype.card_fin]
    calc
      ∑ I ∈ active, (Finset.univ.filter fun J ↦ A I J ≠ 0).card
        ≤ ∑ _I ∈ active, s := Finset.sum_le_sum fun I _ ↦ hrow_sparse I
      _ = active.card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n ^ p * s := Nat.mul_le_mul_right s hcard_all
      _ = s * n ^ p := Nat.mul_comm _ _
  exact ⟨h1, h2⟩

end HomogeneousTensorPolynomials

section JointNonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `method_quantumgradientdescent`:
`q = 3` (`n = 8` variables), `K = 2` nontrivial monomials (`(1/4) x₀² x₁ + (1/8) x₂ x₃`),
`M = 1`, `T = 2` iterations, `U₀ = hadamardLayer 3`, `ε = 1 / 10`. -/
theorem nonvacuity_generic_qgd :
    ∃ (f : MonomialSum (Fin 3 → Bool) (Fin 2))
      (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_T : Matrix (β × (Fin 3 → Bool)) (β × (Fin 3 → Bool)) ℂ),
      IsBlockEncoding z 1 (1 / 10)
        (Matrix.diagonal fun p ↦
          ((gdIter f.grad (1 / (2 * (1 : ℝ) * (2 : ℕ)))
            (fun _ ↦ (Real.sqrt ((2 : ℝ) ^ 3))⁻¹) 2 p : ℝ) : ℂ)) U_T := by
  let b0 : Fin 3 → Bool := fun _ ↦ false
  let b1 : Fin 3 → Bool := fun i ↦ decide (i.1 = 0)
  let b2 : Fin 3 → Bool := fun i ↦ decide (i.1 = 1)
  let b3 : Fin 3 → Bool := fun i ↦ decide (i.1 = 2)
  let m0 : Monomial (Fin 3 → Bool) := ⟨1 / 4, fun p ↦ if p = b0 then 2 else if p = b1 then 1 else 0⟩
  let m1 : Monomial (Fin 3 → Bool) := ⟨1 / 8, fun p ↦ if p = b2 then 1 else if p = b3 then 1 else 0⟩
  let f : MonomialSum (Fin 3 → Bool) (Fin 2) := ⟨fun i ↦ if i.1 = 0 then m0 else m1⟩
  have hbound : ∀ i p, |(f.terms i).coeff * ((f.terms i).exp p : ℝ)| ≤ (1 : ℝ) := by
    intro i p
    fin_cases i
    · simp only [f, m0, ite_true]
      split_ifs <;> norm_num
    · simp only [f, m1, one_ne_zero, ite_false]
      split_ifs <;> norm_num
  -- On `[-1/2, 1/2]^8`, each monomial partial is bounded by `1/8`, so `|∇f(x)_p| ≤ 1/4`.
  have hg_tight : ∀ x : (Fin 3 → Bool) → ℝ, (∀ r, |x r| ≤ 1 / 2) → ∀ p, |f.grad x p| ≤ 1 / 4 := by
    intro x hx p
    have hpd0 : |(f.terms 0).partialDeriv p x| ≤ 1 / 8 := by
      have hne01 : b0 ≠ b1 := by intro h; have := congr_fun h 0; simp [b0, b1] at this
      have hb01 : b0 ∈ (Finset.univ.erase b1 : Finset (Fin 3 → Bool)) :=
        Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ b0⟩
      have hb10 : b1 ∈ (Finset.univ.erase b0 : Finset (Fin 3 → Bool)) :=
        Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ b1⟩
      rw [Monomial.partialDeriv_apply]
      simp only [f, m0, Fin.val_zero, ite_true]
      by_cases hp0 : p = b0
      · subst hp0
        simp only [ite_true, show (2 : ℕ) ≠ 0 by decide, ite_false]
        have hprod : |∏ j ∈ Finset.univ.erase b0,
            (x j) ^ (if j = b0 then 2 else if j = b1 then 1 else 0)| ≤ 1 / 2 := by
          rw [← Finset.mul_prod_erase _ _ hb10, abs_mul]
          have h1 : |(x b1) ^ (if b1 = b0 then 2 else if b1 = b1 then 1 else 0)| ≤ 1 / 2 := by
            simp only [hne01.symm, ite_false, ite_true, pow_one]; exact hx b1
          have h2 : |∏ j ∈ (Finset.univ.erase b0).erase b1,
              (x j) ^ (if j = b0 then 2 else if j = b1 then 1 else 0)| ≤ 1 := by
            rw [Finset.abs_prod]
            exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
              rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((hx j).trans (by norm_num))
          calc
            |(x b1) ^ _| * |∏ j ∈ _, (x j) ^ _| ≤ (1 / 2) * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            _ = 1 / 2 := mul_one _
        rw [abs_mul, abs_mul]
        have hx0 : |(x b0) ^ (2 - 1)| ≤ 1 / 2 := by simpa using hx b0
        have hc : |(1 / 4 : ℝ) * ((2 : ℕ) : ℝ)| = 1 / 2 := by norm_num
        rw [hc]
        calc
          (1 / 2 : ℝ) * |(x b0) ^ (2 - 1)| * |∏ j ∈ _, _|
            ≤ (1 / 2) * (1 / 2) * (1 / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx0 (by norm_num)) hprod (abs_nonneg _)
                (by norm_num)
          _ = 1 / 8 := by norm_num
      · by_cases hp1 : p = b1
        · subst hp1
          simp only [hp0, ite_false, ite_true, show (1 : ℕ) ≠ 0 by decide]
          have hprod : |∏ j ∈ Finset.univ.erase b1,
              (x j) ^ (if j = b0 then 2 else if j = b1 then 1 else 0)| ≤ 1 / 4 := by
            rw [← Finset.mul_prod_erase _ _ hb01, abs_mul]
            have h1 : |(x b0) ^ (if b0 = b0 then 2 else if b0 = b1 then 1 else 0)| ≤ 1 / 4 := by
              simp only [ite_true, abs_pow]
              have := hx b0; nlinarith [abs_nonneg (x b0)]
            have h2 : |∏ j ∈ (Finset.univ.erase b1).erase b0,
                (x j) ^ (if j = b0 then 2 else if j = b1 then 1 else 0)| ≤ 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((hx j).trans (by norm_num))
            calc
              |(x b0) ^ _| * |∏ j ∈ _, _| ≤ (1 / 4) * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
              _ = 1 / 4 := mul_one _
          rw [abs_mul, abs_mul]
          simp only [Nat.sub_self, pow_zero, abs_one, mul_one]
          have hc : |(1 / 4 : ℝ) * ((1 : ℕ) : ℝ)| = 1 / 4 := by norm_num
          rw [hc]
          linarith
        · simp [hp0, hp1]
    have hpd1 : |(f.terms 1).partialDeriv p x| ≤ 1 / 8 := by
      have hx1 : ∀ r, |x r| ≤ 1 := fun r ↦ (hx r).trans (by norm_num)
      have h1 := (f.terms 1).abs_partialDeriv_le p hx1
      have h2 : |(f.terms 1).coeff * ((f.terms 1).exp p : ℝ)| ≤ 1 / 8 := by
        simp only [f, m1, Fin.val_one, one_ne_zero, ite_false]
        split_ifs <;> norm_num
      exact h1.trans h2
    rw [MonomialSum.grad_apply, Fin.sum_univ_two]
    calc
      |(f.terms 0).partialDeriv p x + (f.terms 1).partialDeriv p x|
        ≤ |(f.terms 0).partialDeriv p x| + |(f.terms 1).partialDeriv p x| := abs_add_le _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add hpd0 hpd1
      _ = 1 / 4 := by norm_num
  have hsqrt8_tight :
      (1 / Real.sqrt ((2 : ℝ) ^ 3)) + (2 : ℝ) * (1 / (2 * (1 : ℝ) * (2 : ℕ))) * (1 / 4) ≤
        1 / 2 := by
    have h1 : (2.7 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 3) := by
      have hsq : (2.7 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 3 := by norm_num
      calc (2.7 : ℝ) = Real.sqrt ((2.7 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((2 : ℝ) ^ 3) := Real.sqrt_le_sqrt hsq
    have hinv : 1 / Real.sqrt ((2 : ℝ) ^ 3) ≤ 1 / 2.7 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h1
    norm_num at hinv ⊢
    linarith
  have htraj := hadamardInit_satisfies_bound (q := 3) f.grad
    (η := 1 / (2 * (1 : ℝ) * (2 : ℕ))) (M := 1 / 4) (by norm_num) (by norm_num) 2
    hsqrt8_tight hg_tight
  rcases method_quantumgradientdescent (q := 3) (K := 2) (by decide)
    (hadamardLayer_mem_unitaryGroup 3)
    (fun j ↦ by
      rw [← toEuclideanCLM_ket_ofLp (hadamardLayer 3) (qubitZero 3) j, hadamardLayer_ket_zero])
    f zero_lt_one hbound 2 htraj (by norm_num : (0 : ℝ) < 1 / 10) with
    ⟨β, _, _, z, U_T, hU_T⟩
  exact ⟨f, β, inferInstance, inferInstance, z, U_T, hU_T⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `method_anotherquantumalgorithm`:
`q = 3` (`n = 8`), separable objective `F(t) = t² / 4` (`P(t) = t / 2`), `M = 1`, `η = 1 / 8`,
`T = 2` iterations, `U₀ = hadamardLayer 3`, `ε = 1 / 10`. -/
theorem nonvacuity_separable_qgd :
    let P : Polynomial ℝ := C (1 / 2 : ℝ) * X
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (z : β)
      (U_T : Matrix (β × (Fin 3 → Bool)) (β × (Fin 3 → Bool)) ℂ),
      IsBlockEncoding z 1 (1 / 10)
        (Matrix.diagonal fun p ↦
          ((gdIter (fun x i ↦ P.eval (x i)) (1 / 8)
            (fun _ ↦ (Real.sqrt ((2 : ℝ) ^ 3))⁻¹) 2 p : ℝ) : ℂ)) U_T := by
  intro P
  have hP_bdd : ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ 1 := by
    intro t ht
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hηP_bdd : ∀ t : ℝ, |t| ≤ 1 → |(1 / 8 : ℝ) * P.eval t| ≤ 3 / 4 := by
    intro t ht
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have := hP_bdd t ht; linarith
  have hsqrt8 : (1 / Real.sqrt ((2 : ℝ) ^ 3)) + (2 : ℝ) * (1 / 8) * (1 / 4) ≤ 1 / 2 := by
    have h1 : (2.7 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 3) := by
      have hsq : (2.7 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 3 := by norm_num
      calc (2.7 : ℝ) = Real.sqrt ((2.7 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((2 : ℝ) ^ 3) := Real.sqrt_le_sqrt hsq
    have hinv : 1 / Real.sqrt ((2 : ℝ) ^ 3) ≤ 1 / 2.7 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h1
    norm_num at hinv ⊢; linarith
  have hg_tight : ∀ x : (Fin 3 → Bool) → ℝ, (∀ r, |x r| ≤ 1 / 2) →
      ∀ p, |P.eval (x p)| ≤ 1 / 4 := by
    intro x hx p
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := hx p; linarith
  have htraj := hadamardInit_satisfies_bound (q := 3) (fun x i ↦ P.eval (x i))
    (η := 1 / 8) (M := 1 / 4) (by norm_num) (by norm_num) 2 hsqrt8 hg_tight
  exact method_anotherquantumalgorithm (hadamardLayer_mem_unitaryGroup 3)
    (fun j ↦ by
      rw [← toEuclideanCLM_ket_ofLp (hadamardLayer 3) (qubitZero 3) j, hadamardLayer_ket_zero])
    P zero_lt_one (by norm_num) hP_bdd hηP_bdd 2 htraj (by norm_num)

/-- Unconditional non-degenerate joint-hypothesis witness for `lemma_amp_amp` (GSLW19 Theorem 30):
a 2-qubit (`Bool × Bool`) block-encoding unitary with distinct positive singular values
`1 / 4` and `1 / 8`, amplified by `γ = 2` with `δ = 1 / 4` and `ε = 1 / 10`. -/
theorem nonvacuity_lemma_amp_amp :
    ∃ (U P₁ P₂ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
      (ς : Bool → ℝ) (v w : Bool → (Bool × Bool) → ℂ)
      (φ₀ : ℝ) (Φ : List ℝ) (ς_tilde : Bool → ℝ),
      U ∈ unitaryGroup (Bool × Bool) ℂ ∧
      IsOrthProj P₁ ∧ IsOrthProj P₂ ∧
      ς false = 1 / 4 ∧ ς true = 1 / 8 ∧
      Odd Φ.length ∧
      svThresholdProj ς w ((1 - 1 / 4) / 2) *
          topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) *
          svThresholdProj ς v ((1 - 1 / 4) / 2) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ς i ≤ (1 - 1 / 4) / 2),
          (ς_tilde i : ℂ) • Matrix.vecMulVec (w i) (star (v i)) ∧
      (∀ i, |ς_tilde i / (2 * ς i) - 1| ≤ 1 / 10) := by
  let θ₀ : ℝ := 2 * Real.arccos (1 / 4)
  let θ₁ : ℝ := 2 * Real.arccos (1 / 8)
  let U : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.of fun p q ↦
      if p.2 = q.2 then (if p.2 then ryGate θ₁ p.1 q.1 else ryGate θ₀ p.1 q.1) else 0
  have hU_mem : U ∈ unitaryGroup (Bool × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h0 := Matrix.mem_unitaryGroup_iff.mp (ryGate_mem_unitaryGroup θ₀)
    have h1 := Matrix.mem_unitaryGroup_iff.mp (ryGate_mem_unitaryGroup θ₁)
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [Finset.sum_comm, Finset.sum_eq_single b₁]
      · cases b₁
        · have := congr_fun (congr_fun h0 a₁) a₂
          simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        · have := congr_fun (congr_fun h1 a₁) a₂
          simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · intro b _ hbb; refine Finset.sum_eq_zero fun a _ ↦ by simp [U, Ne.symm hbb]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · cases b₁ <;> cases b₂ <;> simp_all [U]
  let P : Matrix (Bool × Bool) (Bool × Bool) ℂ := ancProj false
  have hP : IsOrthProj P := isOrthProj_ancProj false
  let ς : Bool → ℝ := fun b ↦ if b then 1 / 8 else 1 / 4
  let v : Bool → (Bool × Bool) → ℂ := fun b ↦ (ket (false, b)).ofLp
  have hv_orth : ∀ i j, dotProduct (star (v i)) (v j) = if i = j then 1 else 0 := by
    intro i j; cases i <;> cases j <;> simp [v, dotProduct, ket_apply]
  have hv_ran : ∀ i, P *ᵥ v i = v i := by
    intro i
    ext ⟨a, b⟩
    cases i <;> cases a <;> cases b <;>
      simp [P, ancProj_apply, v, Matrix.mulVec, dotProduct, ket_apply]
  have hsvd : P * U * P = ∑ i : Bool, (ς i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) := by
    have hc0 : Real.cos (θ₀ / 2) = 1 / 4 := by
      dsimp only [θ₀]
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact Real.cos_arccos (by norm_num) (by norm_num)
    have hc1 : Real.cos (θ₁ / 2) = 1 / 8 := by
      dsimp only [θ₁]
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact Real.cos_arccos (by norm_num) (by norm_num)
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp [P, ancProj_apply, U, ς, v, Matrix.mul_apply, Fintype.sum_prod_type,
        ket_apply, Matrix.vecMulVec_apply, ryGate_false_false, hc0, hc1]
  rcases lemma_amp_amp hU_mem hP hP (γ := 2) (δ := 1 / 4) (ε := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ς v v (fun b ↦ by cases b <;> norm_num [ς]) hv_orth hv_orth hv_ran hv_ran hsvd with
    ⟨φ₀, Φ, ς_tilde, hodd, _, hamp_eq, _, happ⟩
  refine ⟨U, P, P, ς, v, v, φ₀, Φ, ς_tilde, hU_mem, hP, hP, rfl, rfl, hodd, hamp_eq, fun i ↦ ?_⟩
  cases i
  · exact happ false (by norm_num [ς]) (by norm_num [ς])
  · exact happ true (by norm_num [ς]) (by norm_num [ς])

end JointNonVacuityWitnesses

end

end Papers.arxiv_2412_18309

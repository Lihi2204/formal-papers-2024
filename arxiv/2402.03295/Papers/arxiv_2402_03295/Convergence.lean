module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Yanshuai Cao, Lili Mou,
   "Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural
   Networks", arXiv:2402.03295 (v1), https://arxiv.org/abs/2402.03295. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2402_03295.GingerUpdate

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Convergence Analysis of Ginger

Formalization of Section 3 (`sections/3-theory.tex`, lines 1–131) and Appendix (`supplement.tex`,
lines 1–70) of arXiv:2402.03295v1 ("Ginger: An Efficient Curvature Approximation with Linear
Complexity for General Neural Networks") under standard Lean axioms.

## Main declarations

* **Spectral eigenvalue bounds**: `ginger_lemma1_boundeigs`, `ginger_lemma1_boundeigs_trajectory`,
  `ginger_lemma1_boundeigs_uniform`, `ginger_lemma1_boundeigs_trajectory_uniform`, and
  `norm_gingerMatrix_inv_toEuclideanLin_le`.
* **One-step descent inequalities**: `ginger_lemma2_descent`, `ginger_lemma2_descent_uniform`, and
  `ginger_lemma2_descent_condExp`.
* **Global convergence**: `ginger_thm1_convergence` and `ginger_thm1_convergence_trajectory`,
  establishing both expected and almost-sure summability of weighted squared gradients and
  vanishing of the running-infimum and `liminf` squared gradient norms under Assumptions 1–4.
* **Stochastic joint non-vacuity witness**: `nonvacuity_ginger_convergence`, constructing a
  nontrivial stochastic Ginger trajectory on `ℕ → Bool` equipped with the fair-coin product
  measure and prefix filtration where every hypothesis and conclusion holds simultaneously.

## Source correspondence (`sections/3-theory.tex` & `supplement.tex`)

* Lemma 1 (`restatable boundeigs`, `sections/3-theory.tex` line 37 / `supplement.tex`
  Section 1.1): `ginger_lemma1_boundeigs`, `ginger_lemma1_boundeigs_trajectory`,
  `ginger_lemma1_boundeigs_uniform`.
* Lemma 2 (`\label{lemma:descent}` / `supplement.tex` Section 1.2): `ginger_lemma2_descent`,
  `ginger_lemma2_descent_uniform`, `ginger_lemma2_descent_condExp`.
* Theorem 1 (`\label{thm:convergence}`): `ginger_thm1_convergence`,
  `ginger_thm1_convergence_trajectory`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_03295

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped MatrixOrder InnerProductSpace ENNReal

/-! ### 1. Eigenvalue Bounds and Operator Norm Estimates -/

section SpectralBounds

private lemma isGingerUpdateStep_seq_invariant {d τ : ℕ} {γ α : ℝ}
    {U : ℕ → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Fin τ → ℝ} {d_vec : ℕ → Fin d → ℝ}
    (hU₀ : (U 0)ᵀ * U 0 = 1) (hσ₀ : σ 0 = 0)
    (hstep : ∀ t, IsGingerUpdateStep γ α (U t) (σ t) (d_vec t) (U (t + 1)) (σ (t + 1)))
    (t : ℕ) : (U t)ᵀ * U t = 1 ∧ ∀ i, 0 ≤ σ t i := by
  induction t with
  | zero => exact ⟨hU₀, fun i ↦ by rw [hσ₀]; exact le_rfl⟩
  | succ t _ =>
    rcases hstep t with ⟨_, hU', hσ', _⟩
    exact ⟨hU', hσ'⟩

private lemma isGingerUpdateStep_seq_uniform_invariant {d τ : ℕ} {γ α M_d : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 ≤ M_d)
    {U : ℕ → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Fin τ → ℝ} {d_vec : ℕ → Fin d → ℝ}
    (hU₀ : (U 0)ᵀ * U 0 = 1) (hσ₀ : σ 0 = 0)
    (hstep : ∀ t, IsGingerUpdateStep γ α (U t) (σ t) (d_vec t) (U (t + 1)) (σ (t + 1)))
    (hd : ∀ t, ‖WithLp.toLp 2 (d_vec t)‖ ≤ M_d) (t : ℕ) :
    (U t)ᵀ * U t = 1 ∧ ∀ i, 0 ≤ σ t i ∧ σ t i ≤ M_d ^ 2 := by
  induction t with
  | zero =>
    exact ⟨hU₀, fun i ↦ ⟨by rw [hσ₀]; exact le_rfl, by rw [hσ₀]; exact sq_nonneg M_d⟩⟩
  | succ t ih =>
    rcases ih with ⟨hUt, hσt⟩
    rcases hstep t with ⟨_, hU', _⟩
    refine ⟨hU', fun i ↦ isGingerUpdateStep_preserves_bound hγ hα₀ hα₁ hM hUt
      (fun j ↦ (hσt j).1) (fun j ↦ (hσt j).2) (hd t) (hstep t) i⟩

/-- Euclidean operator norm bound on the Ginger inverse preconditioner: whenever `τ < d`,
`0 < γ`, `Uᵀ * U = 1`, and `∀ i, 0 ≤ σ i`, the linear operator `(gingerMatrix γ U σ)⁻¹`
satisfies `‖((gingerMatrix γ U σ)⁻¹).toEuclideanLin v‖ ≤ γ⁻¹ * ‖v‖`. -/
theorem norm_gingerMatrix_inv_toEuclideanLin_le {d τ : ℕ} (hτ : τ < d) {γ : ℝ} (hγ : 0 < γ)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖((gingerMatrix γ U σ)⁻¹).toEuclideanLin v‖ ≤ γ⁻¹ * ‖v‖ := by
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
  let M : ℝ := Real.sqrt (∑ i : Fin τ, σ i)
  have hsum_nn : 0 ≤ ∑ i : Fin τ, σ i := Finset.sum_nonneg fun i _ ↦ hσ i
  have hσM : ∀ i, σ i ≤ M ^ 2 := fun i ↦ by
    dsimp only [M]
    rw [Real.sq_sqrt hsum_nn]
    exact Finset.single_le_sum (fun j _ ↦ hσ j) (Finset.mem_univ i)
  obtain ⟨_, _, hmax⟩ := eigenvalues₀_gingerMatrix_inv_bounds hτ hγ hU hσ (M_d := M) hσM
  have hPSD : ((gingerMatrix γ U σ)⁻¹).PosSemidef :=
    (gingerMatrix_posDef hγ U hσ).inv.posSemidef
  simpa only [hmax] using hPSD.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm v

/-- Spectral eigenvalue bounds for any sequence of Ginger inverse preconditioners produced via
`IsGingerUpdateStep` starting from orthonormal `U 0` and zero `σ 0` when `τ < d` and `0 < γ`:
for every step `t`, `0 < λ_min(G_{t,γ}^{-1}) ≤ λ_max(G_{t,γ}^{-1}) = γ⁻¹`. -/
theorem ginger_lemma1_boundeigs {d τ : ℕ} (hτ : τ < d) {γ α : ℝ} (hγ : 0 < γ)
    {U : ℕ → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Fin τ → ℝ} {d_vec : ℕ → Fin d → ℝ}
    (hU₀ : (U 0)ᵀ * U 0 = 1) (hσ₀ : σ 0 = 0)
    (hstep : ∀ t, IsGingerUpdateStep γ α (U t) (σ t) (d_vec t) (U (t + 1)) (σ (t + 1)))
    (t : ℕ) :
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    let hInv : ((gingerMatrix γ (U t) (σ t))⁻¹).IsHermitian :=
      (gingerMatrix_isHermitian γ (U t) (σ t)).inv
    let iMin : Fin (Fintype.card (Fin d)) :=
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    0 < hInv.eigenvalues₀ iMin ∧
      hInv.eigenvalues₀ iMin ≤ hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = γ⁻¹ := by
  intro _ hInv _
  obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_invariant hU₀ hσ₀ hstep t
  let M : ℝ := Real.sqrt (∑ i : Fin τ, σ t i)
  have hsum_nn : 0 ≤ ∑ i : Fin τ, σ t i := Finset.sum_nonneg fun i _ ↦ hσt i
  have hσM : ∀ i, σ t i ≤ M ^ 2 := fun i ↦ by
    dsimp only [M]
    rw [Real.sq_sqrt hsum_nn]
    exact Finset.single_le_sum (fun j _ ↦ hσt j) (Finset.mem_univ i)
  obtain ⟨hpos, hmin, hmax⟩ :=
    eigenvalues₀_gingerMatrix_inv_bounds hτ hγ hUt hσt (M_d := M) hσM
  refine ⟨lt_of_lt_of_le hpos hmin, ?_, hmax⟩
  exact hInv.eigenvalues₀_antitone (Fin.zero_le _)

/-- Specialization of the pointwise spectral eigenvalue bounds to an explicit `gingerTrajectory`
under `τ < d`, `0 < γ`, `0 < α < 1`, and `U₀ᵀ * U₀ = 1` without a gradient-norm bound. -/
theorem ginger_lemma1_boundeigs_trajectory {d τ : ℕ} (hτ : τ < d) {γ α : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) {U₀ : Matrix (Fin d) (Fin τ) ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (d_vec : ℕ → Fin d → ℝ) (t : ℕ) :
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    let U_t := (gingerTrajectory γ α U₀ d_vec t).1
    let σ_t := (gingerTrajectory γ α U₀ d_vec t).2
    let hInv : ((gingerMatrix γ U_t σ_t)⁻¹).IsHermitian :=
      (gingerMatrix_isHermitian γ U_t σ_t).inv
    0 < hInv.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      hInv.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = γ⁻¹ := by
  have hstep : ∀ s, IsGingerUpdateStep γ α
      (gingerTrajectory γ α U₀ d_vec s).1 (gingerTrajectory γ α U₀ d_vec s).2 (d_vec s)
      (gingerTrajectory γ α U₀ d_vec (s + 1)).1
      (gingerTrajectory γ α U₀ d_vec (s + 1)).2 := by
    have hinv : ∀ s, (gingerTrajectory γ α U₀ d_vec s).1ᵀ *
        (gingerTrajectory γ α U₀ d_vec s).1 = 1 ∧
        ∀ i, 0 ≤ (gingerTrajectory γ α U₀ d_vec s).2 i := fun s ↦ by
      induction s with
      | zero => exact ⟨hU₀, fun _ ↦ le_rfl⟩
      | succ s ih =>
        have hs := gingerUpd_satisfies_isGingerUpdateStep hτ hγ hα₀ hα₁ ih.1 ih.2 (d_vec s)
        rcases hs with ⟨_, hU', hσ', _⟩
        exact ⟨hU', hσ'⟩
    intro s
    simpa [gingerTrajectory_succ] using
      gingerUpd_satisfies_isGingerUpdateStep hτ hγ hα₀ hα₁ (hinv s).1 (hinv s).2 (d_vec s)
  exact ginger_lemma1_boundeigs hτ hγ hU₀ rfl hstep t

/-- Uniform spectral eigenvalue bounds for any Ginger trajectory satisfying `‖d_vec t‖₂ ≤ M_d`:
for all `t : ℕ`, `0 < (γ + M_d ^ 2)⁻¹ ≤ λ_min(G_{t,γ}^{-1}) ≤ λ_max(G_{t,γ}^{-1}) = γ⁻¹`. -/
theorem ginger_lemma1_boundeigs_uniform {d τ : ℕ} (hτ : τ < d) {γ α M_d : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 ≤ M_d)
    {U : ℕ → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Fin τ → ℝ} {d_vec : ℕ → Fin d → ℝ}
    (hU₀ : (U 0)ᵀ * U 0 = 1) (hσ₀ : σ 0 = 0)
    (hstep : ∀ t, IsGingerUpdateStep γ α (U t) (σ t) (d_vec t) (U (t + 1)) (σ (t + 1)))
    (hd : ∀ t, ‖WithLp.toLp 2 (d_vec t)‖ ≤ M_d) (t : ℕ) :
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    let hInv : ((gingerMatrix γ (U t) (σ t))⁻¹).IsHermitian :=
      (gingerMatrix_isHermitian γ (U t) (σ t)).inv
    let iMin : Fin (Fintype.card (Fin d)) :=
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    0 < (γ + M_d ^ 2)⁻¹ ∧ (γ + M_d ^ 2)⁻¹ ≤ hInv.eigenvalues₀ iMin ∧
      hInv.eigenvalues₀ iMin ≤ hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = γ⁻¹ := by
  intro _ hInv _
  obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_uniform_invariant hγ hα₀ hα₁ hM hU₀ hσ₀ hstep hd t
  obtain ⟨hpos, hmin, hmax⟩ := eigenvalues₀_gingerMatrix_inv_bounds hτ hγ hUt
    (fun i ↦ (hσt i).1) (fun i ↦ (hσt i).2)
  exact ⟨hpos, hmin, hInv.eigenvalues₀_antitone (Fin.zero_le _), hmax⟩

/-- Uniform spectral eigenvalue bounds specialized to `gingerTrajectory` under `‖d_vec t‖₂ ≤ M_d`.
-/
theorem ginger_lemma1_boundeigs_trajectory_uniform {d τ : ℕ} (hτ : τ < d) {γ α M_d : ℝ}
    (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 < M_d)
    {U₀ : Matrix (Fin d) (Fin τ) ℝ} (hU₀ : U₀ᵀ * U₀ = 1) (d_vec : ℕ → Fin d → ℝ)
    (hd : ∀ t, ‖WithLp.toLp 2 (d_vec t)‖ ≤ M_d) (t : ℕ) :
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    let U_t := (gingerTrajectory γ α U₀ d_vec t).1
    let σ_t := (gingerTrajectory γ α U₀ d_vec t).2
    let hInv : ((gingerMatrix γ U_t σ_t)⁻¹).IsHermitian :=
      (gingerMatrix_isHermitian γ U_t σ_t).inv
    0 < (γ + M_d ^ 2)⁻¹ ∧
      (γ + M_d ^ 2)⁻¹ ≤ hInv.eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      hInv.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      hInv.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = γ⁻¹ := by
  intro _ U_t σ_t hInv
  obtain ⟨_, _, _, _, _, hpos, hmin, hmax⟩ :=
    gingerTrajectory_invariant hτ hγ hα₀ hα₁ hM hU₀ d_vec hd t
  exact ⟨hpos, hmin, hInv.eigenvalues₀_antitone (Fin.zero_le _), hmax⟩

end SpectralBounds

/-! ### 2. Measurability, Integrability, and Unbiased Gradient Helpers -/

section StochasticHelpers

private lemma eigenvalues₀_eq_of_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (k : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h; rfl

private lemma measurable_gingerDrTMatrix {d τ : ℕ} {γ : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ gingerDrTMatrix γ (U t ω) (σ t ω)) := by
  refine @Matrix.measurable_iff _ _ _ _ _ (ℱ t) _ |>.mpr fun a b ↦ ?_
  have hU_meas : ∀ i j, Measurable[ℱ t] (fun ω ↦ U t ω i j) := fun i j ↦
    ((continuous_apply j).comp_stronglyMeasurable
      ((continuous_apply i).comp_stronglyMeasurable (hU_adp t))).measurable
  have hσ_meas : ∀ k, Measurable[ℱ t] (fun ω ↦ σ t ω k) := fun k ↦
    ((continuous_apply k).comp_stronglyMeasurable (hσ_adp t)).measurable
  have hK_meas : ∀ k, Measurable[ℱ t] (fun ω ↦ gingerDiagK γ (σ t ω) k) := fun k ↦ by
    simp_rw [gingerDiagK_def]
    exact (hσ_meas k).div (measurable_const.add (measurable_const.mul (hσ_meas k)))
  have hformula : (fun ω ↦ gingerDrTMatrix γ (U t ω) (σ t ω) a b) = fun ω ↦
      (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) a b -
        ∑ k : Fin τ, U t ω a k * gingerDiagK γ (σ t ω) k * U t ω b k := by
    funext ω
    rw [gingerDrTMatrix_def, Matrix.sub_apply, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hformula]
  exact measurable_const.sub (Finset.measurable_sum Finset.univ fun k _ ↦
    ((hU_meas a k).mul (hK_meas k)).mul (hU_meas b k))

private def symmetrizeMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (2⁻¹ : ℝ) • (A + Aᵀ)

private lemma isHermitian_symmetrizeMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (symmetrizeMatrix A).IsHermitian := by
  ext i j
  change (2⁻¹ : ℝ) * (A j i + A i j) = (2⁻¹ : ℝ) * (A i j + A j i)
  ring

private lemma symmetrizeMatrix_eq_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : symmetrizeMatrix A = A := by
  ext i j
  have hsym : A j i = A i j := by
    simpa [conjTranspose_apply, star_trivial] using congrFun (congrFun hA i) j
  change (2⁻¹ : ℝ) * (A i j + A j i) = A i j
  rw [hsym]
  ring

private lemma measurable_symmetrize_eigenvalues₀ {d : ℕ} (k : Fin (Fintype.card (Fin d))) :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      (isHermitian_symmetrizeMatrix A).eigenvalues₀ k) := by
  have hcont_sym : Continuous (symmetrizeMatrix (d := d)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.mul
        (((continuous_apply j).comp
          (continuous_apply i : Continuous fun A : Fin d → Fin d → ℝ ↦ A i)).add
         ((continuous_apply i).comp
          (continuous_apply j : Continuous fun A : Fin d → Fin d → ℝ ↦ A j)))
  have hcont_sub : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      (⟨symmetrizeMatrix A, isHermitian_symmetrizeMatrix A⟩ :
        {M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian})) :=
    Continuous.subtype_mk hcont_sym (fun A ↦ isHermitian_symmetrizeMatrix A)
  have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      (isHermitian_symmetrizeMatrix A).eigenvalues₀ k) :=
    ((continuous_apply k).comp (Matrix.continuous_eigenvalues₀ (n := Fin d) (𝕜 := ℝ))).comp
      hcont_sub
  exact hcont.measurable

private lemma stronglyMeasurable_gingerMatrix_inv_eigenvalues₀ {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω))
    (t : ℕ) (k : Fin (Fintype.card (Fin d))) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ k) := by
  have hDrT_meas := measurable_gingerDrTMatrix (γ := γ) hU_adp hσ_adp t
  have hmeas_sym : Measurable[ℱ t] (fun ω ↦
      (isHermitian_symmetrizeMatrix (gingerDrTMatrix γ (U t ω) (σ t ω))).eigenvalues₀ k) :=
    @Measurable.comp _ _ _ (ℱ t) _ _ _ _ (measurable_symmetrize_eigenvalues₀ (d := d) k)
      hDrT_meas
  have heq : (fun ω ↦
      (isHermitian_symmetrizeMatrix (gingerDrTMatrix γ (U t ω) (σ t ω))).eigenvalues₀ k) =
      fun ω ↦ ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ k := by
    funext ω
    obtain ⟨hUt, hσt⟩ :=
      isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
    have h1 : symmetrizeMatrix (gingerDrTMatrix γ (U t ω) (σ t ω)) =
        (gingerMatrix γ (U t ω) (σ t ω))⁻¹ := by
      rw [symmetrizeMatrix_eq_self (gingerDrTMatrix_isHermitian γ (U t ω) (σ t ω)),
        gingerMatrix_inv_eq_woodbury hγ hUt hσt]
    exact eigenvalues₀_eq_of_eq _ _ h1 k
  exact (heq ▸ hmeas_sym).stronglyMeasurable

private lemma stronglyMeasurable_gingerDrTMatrix_toEuclideanLin {d τ : ℕ} {γ L : ℝ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    (hθ_adp : StronglyAdapted ℱ θ) (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (t : ℕ) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ (gingerDrTMatrix γ (U t ω) (σ t ω)).toEuclideanLin (gradLoss (θ t ω))) := by
  have hgrad_sm : StronglyMeasurable[ℱ t] (fun ω ↦ gradLoss (θ t ω)) :=
    hSmooth.continuous_grad.comp_stronglyMeasurable (hθ_adp t)
  have hgrad_coord : ∀ j : Fin d, Measurable[ℱ t] (fun ω ↦ gradLoss (θ t ω) j) := fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable hgrad_sm).measurable
  have hDrT_meas := measurable_gingerDrTMatrix (γ := γ) hU_adp hσ_adp t
  have hDrT_entry : ∀ i j, Measurable[ℱ t] (fun ω ↦ gingerDrTMatrix γ (U t ω) (σ t ω) i j) :=
    @Matrix.measurable_iff _ _ _ _ _ (ℱ t) _ |>.mp hDrT_meas
  have hcoord : ∀ i : Fin d, Measurable[ℱ t]
      (fun ω ↦ ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * gradLoss (θ t ω) j) :=
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (hDrT_entry i j).mul (hgrad_coord j)
  have hpi : Measurable[ℱ t] (fun ω (i : Fin d) ↦
      ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * gradLoss (θ t ω) j) :=
    @measurable_pi_iff _ _ _ (ℱ t) _ _ |>.mpr hcoord
  have hlp : Measurable[ℱ t] (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦
      ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * gradLoss (θ t ω) j)) :=
    @Measurable.comp _ _ _ (ℱ t) _ _ _ _ (WithLp.measurable_toLp 2 (Fin d → ℝ)) hpi
  have heq : (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦
        ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * gradLoss (θ t ω) j)) =
      fun ω ↦ (gingerDrTMatrix γ (U t ω) (σ t ω)).toEuclideanLin (gradLoss (θ t ω)) := by
    funext ω
    ext i
    change ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * gradLoss (θ t ω) j =
      ((gingerDrTMatrix γ (U t ω) (σ t ω)) *ᵥ (gradLoss (θ t ω)).ofLp) i
    simp only [Matrix.mulVec, dotProduct]
  exact (heq ▸ hlp).stronglyMeasurable

private lemma aestronglyMeasurable_gingerMatrix_inv_toEuclideanLin {d τ : ℕ} {γ α : ℝ}
    (hγ : 0 < γ) {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω))
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : AEStronglyMeasurable g μ) (t : ℕ) :
    AEStronglyMeasurable (fun ω ↦
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (g ω)) μ := by
  let g0 := hg.mk g
  have hDrT_meas : Measurable (fun ω ↦ gingerDrTMatrix γ (U t ω) (σ t ω)) :=
    (measurable_gingerDrTMatrix (γ := γ) hU_adp hσ_adp t).mono (ℱ.le t) le_rfl
  have hg0_coord : ∀ j : Fin d, Measurable (fun ω ↦ g0 ω j) := fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable
      hg.stronglyMeasurable_mk).measurable
  have hcoord : ∀ i : Fin d, Measurable
      (fun ω ↦ ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * g0 ω j) := fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (hDrT_meas.eval_matrix (i := i) (j := j)).mul (hg0_coord j)
  have hsm0 : StronglyMeasurable
      (fun ω ↦ (gingerDrTMatrix γ (U t ω) (σ t ω)).toEuclideanLin (g0 ω)) := by
    have hlp : Measurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦
        ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * g0 ω j)) :=
      (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hcoord)
    have heq : (fun ω ↦ WithLp.toLp 2 (fun i : Fin d ↦
          ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * g0 ω j)) =
        fun ω ↦ (gingerDrTMatrix γ (U t ω) (σ t ω)).toEuclideanLin (g0 ω) := by
      funext ω
      ext i
      change ∑ j : Fin d, gingerDrTMatrix γ (U t ω) (σ t ω) i j * g0 ω j =
        ((gingerDrTMatrix γ (U t ω) (σ t ω)) *ᵥ (g0 ω).ofLp) i
      simp only [Matrix.mulVec, dotProduct]
    exact (heq ▸ hlp).stronglyMeasurable
  refine hsm0.aestronglyMeasurable.congr ?_
  filter_upwards [hg.ae_eq_mk] with ω hω
  obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
  rw [gingerMatrix_inv_eq_woodbury hγ hUt hσt, hω]

private lemma memLp_gradLoss_of_condExp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω)) (t : ℕ) :
    MemLp (fun ω ↦ gradLoss (θ t ω)) 2 μ :=
  ((hGradMem t).condExp (by norm_num : (1 : ℝ≥0∞) ≤ 2)).ae_eq (hUnbiased t)

private lemma integrable_inner_of_memLp_two {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  have hsq : Integrable (fun ω ↦ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2) μ :=
    ((hf.norm.integrable_sq).add (hg.norm.integrable_sq)).div_const 2
  refine hsq.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  have h1 : ‖⟪f ω, g ω⟫_ℝ‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_inner_le_norm (f ω) (g ω)
  have h2 : ‖f ω‖ * ‖g ω‖ ≤ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]
  exact h1.trans h2

private lemma integrable_loss_of_step {d τ : ℕ} (hτ : τ < d) {γ α L : ℝ} (hγ : 0 < γ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss) {η : ℕ → ℝ}
    {θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hθ_adp : StronglyAdapted ℱ θ)
    (hLoss0 : Integrable (fun ω ↦ loss (θ 0 ω)) μ)
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω))
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω))
    (hUpdate : ∀ t ω, θ (t + 1) ω =
      θ t ω - η t • ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω))
    (t : ℕ) : Integrable (fun ω ↦ loss (θ t ω)) μ := by
  induction t with
  | zero => exact hLoss0
  | succ t ih =>
    have hθ_sm : ∀ s, StronglyMeasurable (θ s) := fun s ↦ (hθ_adp s).mono (ℱ.le s)
    have hΔ_aesm : AEStronglyMeasurable (fun ω ↦ θ (t + 1) ω - θ t ω) μ :=
      ((hθ_sm (t + 1)).sub (hθ_sm t)).aestronglyMeasurable
    have hΔ_mem : MemLp (fun ω ↦ θ (t + 1) ω - θ t ω) 2 μ := by
      refine (hGradMem t).of_le_mul (c := |η t| * γ⁻¹) hΔ_aesm (ae_of_all _ fun ω ↦ ?_)
      obtain ⟨hUt, hσt⟩ :=
        isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
      rw [hUpdate t ω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_gingerMatrix_inv_toEuclideanLin_le hτ hγ hUt hσt (gradStoch t ω)) (abs_nonneg _)
    have hgrad_mem : MemLp (fun ω ↦ gradLoss (θ t ω)) 2 μ :=
      memLp_gradLoss_of_condExp hGradMem hUnbiased t
    have hinner_int : Integrable (fun ω ↦ ⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ) μ :=
      integrable_inner_of_memLp_two hgrad_mem hΔ_mem
    have hquad_int : Integrable (fun ω ↦ L / 2 * ‖θ (t + 1) ω - θ t ω‖ ^ 2) μ :=
      (hΔ_mem.norm.integrable_sq).const_mul (L / 2)
    have hdom : Integrable (fun ω ↦ |loss (θ t ω)| +
        |⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ| +
        L / 2 * ‖θ (t + 1) ω - θ t ω‖ ^ 2) μ :=
      (ih.abs.add hinner_int.abs).add hquad_int
    have hmeas : AEStronglyMeasurable (fun ω ↦ loss (θ (t + 1) ω)) μ :=
      (hSmooth.continuous.comp_stronglyMeasurable (hθ_sm (t + 1))).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    have hsand := hSmooth.abs_sub_sub_inner_le (θ t ω) (θ (t + 1) ω)
    have htri1 : |loss (θ (t + 1) ω)| ≤ |loss (θ (t + 1) ω) - loss (θ t ω) -
        ⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ| +
        |loss (θ t ω) + ⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ| := by
      calc |loss (θ (t + 1) ω)|
          = |(loss (θ (t + 1) ω) - loss (θ t ω) - ⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ) +
              (loss (θ t ω) + ⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ)| := by
                congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have htri2 : |loss (θ t ω) + ⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ| ≤
        |loss (θ t ω)| + |⟪gradLoss (θ t ω), θ (t + 1) ω - θ t ω⟫_ℝ| := abs_add_le _ _
    rw [Real.norm_eq_abs]
    linarith

private lemma condExp_inner_gradLoss_gingerMatrix_inv {d τ : ℕ} (hτ : τ < d) {γ α L : ℝ}
    (hγ : 0 < γ) {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss)
    {θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hθ_adp : StronglyAdapted ℱ θ) (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω))
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω)) (t : ℕ) :
    μ[fun ω ↦ ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ | ℱ t] =ᵐ[μ]
      fun ω ↦ ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradLoss (θ t ω))⟫_ℝ := by
  let f : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (gingerDrTMatrix γ (U t ω) (σ t ω)).toEuclideanLin (gradLoss (θ t ω))
  have hf_sm : StronglyMeasurable[ℱ t] f :=
    stronglyMeasurable_gingerDrTMatrix_toEuclideanLin hSmooth hθ_adp hU_adp hσ_adp t
  have hgrad_mem : MemLp (fun ω ↦ gradLoss (θ t ω)) 2 μ :=
    memLp_gradLoss_of_condExp hGradMem hUnbiased t
  have hinv_eq : ∀ ω, (gingerMatrix γ (U t ω) (σ t ω))⁻¹ = gingerDrTMatrix γ (U t ω) (σ t ω) :=
    fun ω ↦ by
      obtain ⟨hUt, hσt⟩ :=
        isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
      exact gingerMatrix_inv_eq_woodbury hγ hUt hσt
  have hf_mem : MemLp f 2 μ := by
    refine hgrad_mem.of_le_mul (c := γ⁻¹) ((hf_sm.mono (ℱ.le t)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨hUt, hσt⟩ :=
      isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
    dsimp only [f]
    rw [← hinv_eq ω]
    exact norm_gingerMatrix_inv_toEuclideanLin_le hτ hγ hUt hσt (gradLoss (θ t ω))
  have hfg_int : Integrable (fun ω ↦ ⟪f ω, gradStoch t ω⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hf_mem (hGradMem t)
  have hsym_eq : ∀ (v : EuclideanSpace ℝ (Fin d)) (ω : Ω),
      ⟪gradLoss (θ t ω), ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin v⟫_ℝ =
        ⟪f ω, v⟫_ℝ := fun v ω ↦ by
    have hH : (gingerDrTMatrix γ (U t ω) (σ t ω)).IsHermitian :=
      gingerDrTMatrix_isHermitian γ (U t ω) (σ t ω)
    have hsym : ((gingerDrTMatrix γ (U t ω) (σ t ω)).toEuclideanLin).IsSymmetric :=
      isSymmetric_toEuclideanLin_iff.mpr hH
    rw [hinv_eq ω]
    exact (hsym (gradLoss (θ t ω)) v).symm
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hf_sm hfg_int
    ((hGradMem t).integrable one_le_two) (μ := μ)
  have hcongr : μ[fun ω ↦ ⟪gradLoss (θ t ω),
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ | ℱ t] =ᵐ[μ]
      μ[fun ω ↦ ⟪f ω, gradStoch t ω⟫_ℝ | ℱ t] :=
    condExp_congr_ae (ae_of_all _ fun ω ↦ hsym_eq (gradStoch t ω) ω)
  refine hcongr.trans (hpull.trans ?_)
  filter_upwards [hUnbiased t] with ω hω
  change (innerSL ℝ (f ω)) (μ[gradStoch t | ℱ t] ω) = _
  rw [hω, innerSL_apply_apply]
  exact (hsym_eq (gradLoss (θ t ω)) ω).symm

end StochasticHelpers

/-! ### 3. One-Step Smooth Descent Lemmas -/

section DescentLemmas

/-- Pointwise-spectrum one-step expected descent inequality: under `L`-smoothness of the loss and
unbiased `L²`-bounded stochastic gradients,
`E[η_t * λ_min(G_{t,γ}^{-1}) * ‖∇L(θ_t)‖²] ≤ E[L(θ_t) - L(θ_{t+1})] + (L/2) η_t² (M_g / γ)²`. -/
theorem ginger_lemma2_descent {d τ : ℕ} (hτ : τ < d) {γ α L M_g : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hMg : 0 < M_g) {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss)
    {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    {θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hθ_adp : StronglyAdapted ℱ θ) (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (hLoss0 : Integrable (fun ω ↦ loss (θ 0 ω)) μ)
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hGradSq : ∀ t, ∫ ω, ‖gradStoch t ω‖ ^ 2 ∂μ ≤ M_g ^ 2)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω))
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω))
    (hUpdate : ∀ t ω, θ (t + 1) ω =
      θ t ω - η t • ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω))
    (t : ℕ) :
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    ∫ ω, η t * ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
      ‖gradLoss (θ t ω)‖ ^ 2 ∂μ ≤
      ∫ ω, (loss (θ t ω) - loss (θ (t + 1) ω)) ∂μ + L / 2 * η t ^ 2 * (M_g / γ) ^ 2 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hgrad_mem : MemLp (fun ω ↦ gradLoss (θ t ω)) 2 μ :=
    memLp_gradLoss_of_condExp hGradMem hUnbiased t
  have hloss_t : Integrable (fun ω ↦ loss (θ t ω)) μ :=
    integrable_loss_of_step hτ hγ hSmooth hθ_adp hLoss0 hGradMem hUnbiased hU₀ hσ₀ hstep hUpdate t
  have hloss_t1 : Integrable (fun ω ↦ loss (θ (t + 1) ω)) μ :=
    integrable_loss_of_step hτ hγ hSmooth hθ_adp hLoss0 hGradMem hUnbiased hU₀ hσ₀ hstep
      hUpdate (t + 1)
  have hinv_mem : MemLp (fun ω ↦
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)) 2 μ := by
    have haesm := aestronglyMeasurable_gingerMatrix_inv_toEuclideanLin hγ hU_adp hσ_adp hU₀
      hσ₀ hstep (hGradMem t).aestronglyMeasurable t
    refine (hGradMem t).of_le_mul (c := γ⁻¹) haesm (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
    exact norm_gingerMatrix_inv_toEuclideanLin_le hτ hγ hUt hσt (gradStoch t ω)
  have hlin_int : Integrable (fun ω ↦ ⟪gradLoss (θ t ω),
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hgrad_mem hinv_mem
  have hquad_int : Integrable (fun ω ↦ ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin
      (gradStoch t ω)‖ ^ 2) μ := hinv_mem.norm.integrable_sq
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradLoss (θ t ω)‖ ^ 2) μ :=
    hgrad_mem.norm.integrable_sq
  have heig_sm : StronglyMeasurable[ℱ t]
      (fun ω ↦ ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin) :=
    stronglyMeasurable_gingerMatrix_inv_eigenvalues₀ hγ hU_adp hσ_adp hU₀ hσ₀ hstep t idxMin
  have hInv_mem : MemLp (fun ω ↦
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradLoss (θ t ω))) 2 μ := by
    have haesm := aestronglyMeasurable_gingerMatrix_inv_toEuclideanLin hγ hU_adp hσ_adp hU₀
      hσ₀ hstep hgrad_mem.aestronglyMeasurable t
    refine hgrad_mem.of_le_mul (c := γ⁻¹) haesm (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
    exact norm_gingerMatrix_inv_toEuclideanLin_le hτ hγ hUt hσt (gradLoss (θ t ω))
  have hquad_loss_int : Integrable (fun ω ↦ ⟪gradLoss (θ t ω),
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradLoss (θ t ω))⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hgrad_mem hInv_mem
  have hlhs_int : Integrable (fun ω ↦ η t *
      ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin *
        ‖gradLoss (θ t ω)‖ ^ 2) μ := by
    refine (hgrad_sq_int.const_mul (η t * γ⁻¹)).mono'
      ((stronglyMeasurable_const.mul (heig_sm.mono (ℱ.le t))).aestronglyMeasurable.mul
        (hgrad_mem.aestronglyMeasurable.norm.pow 2))
      (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨hmin_pos, hmin_le_max, hmax_eq⟩ := ginger_lemma1_boundeigs hτ hγ (hU₀ ω) (hσ₀ ω)
      (fun s ↦ hstep s ω) t
    have heig_nonneg : 0 ≤ ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin :=
      hmin_pos.le
    have heig_le : ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin ≤ γ⁻¹ :=
      hmin_le_max.trans_eq hmax_eq
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hη t) heig_nonneg) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left heig_le (hη t)) (sq_nonneg _)
  have hpt : ∀ ω, loss (θ (t + 1) ω) - loss (θ t ω) ≤
      -(η t * ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ) +
        (L / 2 * η t ^ 2) *
          ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)‖ ^ 2 := by
    intro ω
    have hsm := hSmooth.apply_le_add_inner_add_div_norm_sq (θ t ω) (θ (t + 1) ω)
    have hdiff : θ (t + 1) ω - θ t ω =
        -(η t • ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)) := by
      rw [hUpdate t ω, sub_sub_cancel_left]
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at hsm
    linarith
  have hint_pt := integral_mono (hloss_t1.sub hloss_t)
    ((hlin_int.const_mul (η t)).neg.add (hquad_int.const_mul (L / 2 * η t ^ 2))) hpt
  have hsub_eq : ∫ x, ((fun ω ↦ loss (θ (t + 1) ω)) - fun ω ↦ loss (θ t ω)) x ∂μ =
      ∫ ω, loss (θ (t + 1) ω) ∂μ - ∫ ω, loss (θ t ω) ∂μ :=
    integral_sub hloss_t1 hloss_t
  let f1 : Ω → ℝ := fun ω ↦ η t * ⟪gradLoss (θ t ω),
    ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ
  let f2 : Ω → ℝ := fun ω ↦ (L / 2 * η t ^ 2) *
    ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)‖ ^ 2
  have hrhs_eq : ∫ ω, (-f1 + f2) ω ∂μ = -(η t * ∫ ω, ⟪gradLoss (θ t ω),
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ ∂μ) +
      (L / 2 * η t ^ 2) * ∫ ω, ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin
        (gradStoch t ω)‖ ^ 2 ∂μ := by
    change ∫ ω, (-f1) ω + f2 ω ∂μ = _
    rw [integral_add (hlin_int.const_mul (η t)).neg (hquad_int.const_mul (L / 2 * η t ^ 2))]
    change ∫ ω, -(f1 ω) ∂μ + ∫ ω, f2 ω ∂μ = _
    rw [integral_neg, integral_const_mul, integral_const_mul]
  rw [hsub_eq, hrhs_eq] at hint_pt
  have hunbiased_int : ∫ ω, ⟪gradLoss (θ t ω),
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradLoss (θ t ω))⟫_ℝ ∂μ := by
    have hce := condExp_inner_gradLoss_gingerMatrix_inv hτ hγ hSmooth hθ_adp hU_adp hσ_adp
      hGradMem hUnbiased hU₀ hσ₀ hstep t
    rw [← integral_condExp (ℱ.le t), integral_congr_ae hce]
  have hray_int : ∫ ω, η t * ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀
      idxMin * ‖gradLoss (θ t ω)‖ ^ 2 ∂μ ≤
      η t * ∫ ω, ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradLoss (θ t ω))⟫_ℝ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hlhs_int (hquad_loss_int.const_mul (η t)) fun ω ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (IsHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _ (gradLoss (θ t ω)))
      (hη t)
  have hquad_le : ∫ ω, ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin
      (gradStoch t ω)‖ ^ 2 ∂μ ≤ (γ⁻¹) ^ 2 * M_g ^ 2 := by
    have hpt_sq : ∀ ω, ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin
        (gradStoch t ω)‖ ^ 2 ≤ (γ⁻¹) ^ 2 * ‖gradStoch t ω‖ ^ 2 := fun ω ↦ by
      obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
      have hn := norm_gingerMatrix_inv_toEuclideanLin_le hτ hγ hUt hσt (gradStoch t ω)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h1 := integral_mono hquad_int
      ((hGradMem t).norm.integrable_sq.const_mul ((γ⁻¹) ^ 2)) hpt_sq
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hGradSq t) (sq_nonneg γ⁻¹))
  have hcoeff_nn : 0 ≤ L / 2 * η t ^ 2 := mul_nonneg (div_nonneg hL.le two_pos.le) (sq_nonneg (η t))
  have hquad_mul_le : (L / 2 * η t ^ 2) * ∫ ω, ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin
      (gradStoch t ω)‖ ^ 2 ∂μ ≤ L / 2 * η t ^ 2 * (M_g / γ) ^ 2 := by
    have heq : L / 2 * η t ^ 2 * ((γ⁻¹) ^ 2 * M_g ^ 2) = L / 2 * η t ^ 2 * (M_g / γ) ^ 2 := by
      have _ := hMg.le
      rw [div_pow]; ring
    exact (mul_le_mul_of_nonneg_left hquad_le hcoeff_nn).trans_eq heq
  rw [hunbiased_int] at hint_pt
  rw [integral_sub hloss_t hloss_t1]
  linarith

/-- Uniform one-step expected descent inequality under the norm bound `‖d_vec t ω‖₂ ≤ M_d`:
`η_t (γ + M_d²)⁻¹ E[‖∇L(θ_t)‖²] ≤ E[L(θ_t) - L(θ_{t+1})] + (L/2) η_t² (M_g / γ)²`. -/
theorem ginger_lemma2_descent_uniform {d τ : ℕ} (hτ : τ < d) {γ α L M_g M_d : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 < L) (hMg : 0 < M_g) (hMd : 0 ≤ M_d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss)
    {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    {θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hθ_adp : StronglyAdapted ℱ θ) (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (hLoss0 : Integrable (fun ω ↦ loss (θ 0 ω)) μ)
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hGradSq : ∀ t, ∫ ω, ‖gradStoch t ω‖ ^ 2 ∂μ ≤ M_g ^ 2)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω))
    (hd : ∀ t ω, ‖WithLp.toLp 2 (d_vec t ω)‖ ≤ M_d)
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω))
    (hUpdate : ∀ t ω, θ (t + 1) ω =
      θ t ω - η t • ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω))
    (t : ℕ) :
    η t * (γ + M_d ^ 2)⁻¹ * ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ ≤
      ∫ ω, (loss (θ t ω) - loss (θ (t + 1) ω)) ∂μ + L / 2 * η t ^ 2 * (M_g / γ) ^ 2 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hdesc := ginger_lemma2_descent hτ hγ hL hMg hSmooth hη hθ_adp hU_adp hσ_adp hLoss0 hGradMem
    hGradSq hUnbiased hU₀ hσ₀ hstep hUpdate t
  have hgrad_mem : MemLp (fun ω ↦ gradLoss (θ t ω)) 2 μ :=
    memLp_gradLoss_of_condExp hGradMem hUnbiased t
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradLoss (θ t ω)‖ ^ 2) μ :=
    hgrad_mem.norm.integrable_sq
  have heig_sm : StronglyMeasurable[ℱ t]
      (fun ω ↦ ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin) :=
    stronglyMeasurable_gingerMatrix_inv_eigenvalues₀ hγ hU_adp hσ_adp hU₀ hσ₀ hstep t idxMin
  have hlhs_int : Integrable (fun ω ↦ η t *
      ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin *
        ‖gradLoss (θ t ω)‖ ^ 2) μ := by
    refine (hgrad_sq_int.const_mul (η t * γ⁻¹)).mono'
      ((stronglyMeasurable_const.mul (heig_sm.mono (ℱ.le t))).aestronglyMeasurable.mul
        (hgrad_mem.aestronglyMeasurable.norm.pow 2))
      (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨hmin_pos, hmin_le_max, hmax_eq⟩ := ginger_lemma1_boundeigs hτ hγ (hU₀ ω) (hσ₀ ω)
      (fun s ↦ hstep s ω) t
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hη t) hmin_pos.le) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmin_le_max.trans_eq hmax_eq) (hη t)) (sq_nonneg _)
  have hlow_int : ∫ ω, η t * (γ + M_d ^ 2)⁻¹ * ‖gradLoss (θ t ω)‖ ^ 2 ∂μ ≤
      ∫ ω, η t * ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin *
        ‖gradLoss (θ t ω)‖ ^ 2 ∂μ := by
    refine integral_mono (hgrad_sq_int.const_mul (η t * (γ + M_d ^ 2)⁻¹)) hlhs_int fun ω ↦ ?_
    obtain ⟨_, hmin, _⟩ := ginger_lemma1_boundeigs_uniform hτ hγ hα₀ hα₁ hMd (hU₀ ω) (hσ₀ ω)
      (fun s ↦ hstep s ω) (fun s ↦ hd s ω) t
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (hη t)) (sq_nonneg _)
  rw [integral_const_mul] at hlow_int
  exact hlow_int.trans hdesc

/-- Conditional-expectation one-step descent inequality: if the conditional second moment of the
stochastic gradient given `ℱ t` is bounded a.e. by `M_g²`, then `μ`-almost everywhere
`η_t * λ_min(G_{t,γ}^{-1}) * ‖∇L(θ_t)‖² ≤ E[L(θ_t) - L(θ_{t+1}) | ℱ t] + (L/2) η_t² (M_g / γ)²`. -/
theorem ginger_lemma2_descent_condExp {d τ : ℕ} (hτ : τ < d) {γ α L M_g : ℝ} (hγ : 0 < γ)
    (hL : 0 < L) (hMg : 0 < M_g) {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss)
    {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    {θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hθ_adp : StronglyAdapted ℱ θ) (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (hLoss0 : Integrable (fun ω ↦ loss (θ 0 ω)) μ)
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hGradSqCond : ∀ t, μ[fun ω ↦ ‖gradStoch t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ M_g ^ 2)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω))
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω))
    (hUpdate : ∀ t ω, θ (t + 1) ω =
      θ t ω - η t • ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω))
    (t : ℕ) :
    let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
    (fun ω ↦ η t * ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
      ‖gradLoss (θ t ω)‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ loss (θ t ω') - loss (θ (t + 1) ω') | ℱ t] ω +
        L / 2 * η t ^ 2 * (M_g / γ) ^ 2 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hτ⟩⟩
  let idxMin : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hgrad_mem : MemLp (fun ω ↦ gradLoss (θ t ω)) 2 μ :=
    memLp_gradLoss_of_condExp hGradMem hUnbiased t
  have hloss_t : Integrable (fun ω ↦ loss (θ t ω)) μ :=
    integrable_loss_of_step hτ hγ hSmooth hθ_adp hLoss0 hGradMem hUnbiased hU₀ hσ₀ hstep hUpdate t
  have hloss_t1 : Integrable (fun ω ↦ loss (θ (t + 1) ω)) μ :=
    integrable_loss_of_step hτ hγ hSmooth hθ_adp hLoss0 hGradMem hUnbiased hU₀ hσ₀ hstep
      hUpdate (t + 1)
  have hinv_mem : MemLp (fun ω ↦
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)) 2 μ := by
    have haesm := aestronglyMeasurable_gingerMatrix_inv_toEuclideanLin hγ hU_adp hσ_adp hU₀
      hσ₀ hstep (hGradMem t).aestronglyMeasurable t
    refine (hGradMem t).of_le_mul (c := γ⁻¹) haesm (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
    exact norm_gingerMatrix_inv_toEuclideanLin_le hτ hγ hUt hσt (gradStoch t ω)
  have hlin_int : Integrable (fun ω ↦ ⟪gradLoss (θ t ω),
      ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hgrad_mem hinv_mem
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradStoch t ω‖ ^ 2) μ :=
    (hGradMem t).norm.integrable_sq
  have hc : 0 ≤ L / 2 * η t ^ 2 * (γ⁻¹) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hL.le two_pos.le) (sq_nonneg (η t))) (sq_nonneg γ⁻¹)
  have hpt : (fun ω ↦ loss (θ (t + 1) ω) - loss (θ t ω)) ≤ᵐ[μ]
      ((fun ω ↦ -(η t * ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ)) +
        fun ω ↦ (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2) * ‖gradStoch t ω‖ ^ 2) := ae_of_all _ fun ω ↦ by
    have hsm := hSmooth.apply_le_add_inner_add_div_norm_sq (θ t ω) (θ (t + 1) ω)
    have hdiff : θ (t + 1) ω - θ t ω =
        -(η t • ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)) := by
      rw [hUpdate t ω, sub_sub_cancel_left]
    obtain ⟨hUt, hσt⟩ := isGingerUpdateStep_seq_invariant (hU₀ ω) (hσ₀ ω) (fun s ↦ hstep s ω) t
    have hnorm := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gingerMatrix_inv_toEuclideanLin_le hτ hγ hUt hσt (gradStoch t ω)) 2
    rw [mul_pow] at hnorm
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at hsm
    have hquad_mul : L / 2 * (η t ^ 2 * ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin
        (gradStoch t ω)‖ ^ 2) ≤ (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2) * ‖gradStoch t ω‖ ^ 2 := by
      calc L / 2 * (η t ^ 2 * ‖((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin
              (gradStoch t ω)‖ ^ 2)
          ≤ L / 2 * (η t ^ 2 * (γ⁻¹ ^ 2 * ‖gradStoch t ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))
              (div_nonneg hL.le two_pos.le)
        _ = (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2) * ‖gradStoch t ω‖ ^ 2 := by ring
    change loss (θ (t + 1) ω) - loss (θ t ω) ≤
      -(η t * ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ) +
        (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2) * ‖gradStoch t ω‖ ^ 2
    linarith
  have hmono := condExp_mono (hloss_t1.sub hloss_t)
    ((hlin_int.const_mul (η t)).neg.add (hgrad_sq_int.const_mul (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2)))
    hpt (m := ℱ t)
  have hce_add := condExp_add (m := ℱ t) ((hlin_int.const_mul (η t)).neg)
    (hgrad_sq_int.const_mul (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2))
  have hce_neg := condExp_neg (μ := μ) (fun ω ↦ η t * ⟪gradLoss (θ t ω),
    ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ) (ℱ t)
  have hce_sm1 := condExp_smul (μ := μ) (η t) (fun ω ↦ ⟪gradLoss (θ t ω),
    ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ) (ℱ t)
  have hce_sm2 := condExp_smul (μ := μ) (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2)
    (fun ω ↦ ‖gradStoch t ω‖ ^ 2) (ℱ t)
  have hce_pull := condExp_inner_gradLoss_gingerMatrix_inv hτ hγ hSmooth hθ_adp hU_adp hσ_adp
    hGradMem hUnbiased hU₀ hσ₀ hstep t
  have hce_diff : μ[fun ω ↦ loss (θ t ω) - loss (θ (t + 1) ω) | ℱ t] =ᵐ[μ]
      -(μ[fun ω ↦ loss (θ (t + 1) ω) - loss (θ t ω) | ℱ t]) := by
    have heq : (fun ω ↦ loss (θ t ω) - loss (θ (t + 1) ω)) =
        -(fun ω ↦ loss (θ (t + 1) ω) - loss (θ t ω)) := by
      funext ω; simp
    rw [heq]
    exact condExp_neg _ (ℱ t)
  filter_upwards [hmono, hce_add, hce_neg, hce_sm1, hce_sm2, hce_pull, hGradSqCond t, hce_diff]
    with ω hm ha hn hs1 hs2 hp hsq hd
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hm ha hn hs1 hs2 hp hsq hd
  change μ[fun ω ↦ loss (θ (t + 1) ω) - loss (θ t ω) | ℱ t] ω ≤ _ at hm
  change μ[fun ω ↦ η t * ⟪gradLoss (θ t ω),
    ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)⟫_ℝ | ℱ t] ω = _ at hs1
  change μ[fun ω ↦ L / 2 * η t ^ 2 * (γ⁻¹) ^ 2 * ‖gradStoch t ω‖ ^ 2 | ℱ t] ω = _ at hs2
  rw [ha, hn, hs1, hs2, hp] at hm
  have hray : ((gingerMatrix_isHermitian γ (U t ω) (σ t ω)).inv).eigenvalues₀ idxMin *
      ‖gradLoss (θ t ω)‖ ^ 2 ≤ ⟪gradLoss (θ t ω),
        ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradLoss (θ t ω))⟫_ℝ :=
    IsHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _ (gradLoss (θ t ω))
  have h1 := mul_le_mul_of_nonneg_left hray (hη t)
  rw [← mul_assoc] at h1
  have h2 := mul_le_mul_of_nonneg_left hsq hc
  have h3 : (L / 2 * η t ^ 2 * (γ⁻¹) ^ 2) * M_g ^ 2 = L / 2 * η t ^ 2 * (M_g / γ) ^ 2 := by
    have _ := hMg.le
    rw [div_pow]; ring
  linarith

end DescentLemmas

/-! ### 4. Global Convergence Under Robbins–Monro Step Sizes -/

section ConvergenceTheorem

private lemma tendsto_sInf_and_liminf_eq_zero_of_summable_mul {η u : ℕ → ℝ}
    (hη_nn : ∀ t, 0 ≤ η t) (hη_ns : ¬ Summable η) (hu_nn : ∀ t, 0 ≤ u t)
    (hsum : Summable (fun t ↦ η t * u t)) :
    Tendsto (fun T : ℕ ↦ sInf (u '' Set.Iic T)) atTop (𝓝 0) ∧
      Filter.liminf u atTop = 0 := by
  have hfreq : ∀ ε > 0, ∀ N : ℕ, ∃ t ≥ N, u t < ε := by
    intro ε hε N
    by_contra hcontra
    push Not at hcontra
    have hle : ∀ t, ε * η (t + N) ≤ η (t + N) * u (t + N) := fun t ↦ by
      have ht := hcontra (t + N) (Nat.le_add_left N t)
      rw [mul_comm ε (η (t + N))]
      exact mul_le_mul_of_nonneg_left ht (hη_nn (t + N))
    have hsum_shift : Summable (fun t ↦ η (t + N) * u (t + N)) :=
      (summable_nat_add_iff N).mpr hsum
    have hsum_eps : Summable (fun t ↦ ε * η (t + N)) :=
      Summable.of_nonneg_of_le (fun t ↦ mul_nonneg hε.le (hη_nn (t + N))) hle hsum_shift
    have hsum_tail : Summable (fun t ↦ η (t + N)) :=
      (hsum_eps.mul_left ε⁻¹).congr fun t ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    exact hη_ns ((summable_nat_add_iff N).mp hsum_tail)
  have hsInf_nonneg : ∀ T : ℕ, 0 ≤ sInf (u '' Set.Iic T) := fun T ↦
    le_csInf ⟨u 0, 0, Nat.zero_le T, rfl⟩ fun _ ⟨t, _, ht⟩ ↦ ht ▸ hu_nn t
  have hsInf_anti : Antitone (fun T : ℕ ↦ sInf (u '' Set.Iic T)) := fun T₁ T₂ hT ↦
    csInf_le_csInf ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ hu_nn t⟩ ⟨u 0, 0, Nat.zero_le T₁, rfl⟩
      (Set.image_mono (Set.Iic_subset_Iic.mpr hT))
  have htend : Tendsto (fun T : ℕ ↦ sInf (u '' Set.Iic T)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, _, hT⟩ := hfreq ε hε 0
    refine ⟨T, fun n hn ↦ ?_⟩
    have hle_T : sInf (u '' Set.Iic T) ≤ u T :=
      csInf_le ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ hu_nn t⟩ ⟨T, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hle_n : sInf (u '' Set.Iic n) ≤ u T := (hsInf_anti hn).trans hle_T
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsInf_nonneg n)]
    exact hle_n.trans_lt hT
  have hfreq_ev : ∀ ε > 0, ∃ᶠ t in atTop, u t ≤ ε := fun ε hε ↦ by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨t, htN, htε⟩ := hfreq ε hε N
    exact ⟨t, htN, htε.le⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) u := by
    refine ⟨1, fun b hb ↦ ?_⟩
    rw [Filter.eventually_map] at hb
    obtain ⟨t, hbt, ht1⟩ := (hb.and_frequently (hfreq_ev 1 one_pos)).exists
    exact hbt.trans ht1
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hu_nn)⟩
  have hlim_nonneg : 0 ≤ Filter.liminf u atTop :=
    le_liminf_of_le (u := u) (f := atTop) (a := (0 : ℝ)) hcobdd (Eventually.of_forall hu_nn)
  have hlim_nonpos : Filter.liminf u atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le (hfreq_ev ε hε) hbdd
  exact ⟨htend, le_antisymm hlim_nonpos hlim_nonneg⟩

/-- Global convergence of Ginger: under `L`-smoothness, lower-boundedness of `loss`,
`L²`-bounded unbiased stochastic gradients, Robbins–Monro step sizes, and uniformly bounded update
vectors `‖d_vec t ω‖₂ ≤ M_d`, both the expected squared gradient norm and the almost-sure
sample-path squared gradient norm satisfy weighted summability, vanishing running infimum, and
vanishing `liminf`. -/
theorem ginger_thm1_convergence {d τ : ℕ} (hτ : τ < d) {γ α L M_g M_d : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 < L) (hMg : 0 < M_g) (hMd : 0 < M_d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss)
    (hBdd : ∃ L_min : ℝ, ∀ x, L_min ≤ loss x)
    {η : ℕ → ℝ} (hη : ProbabilityTheory.IsRobbinsMonroStepSize η)
    {θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℕ → Ω → Matrix (Fin d) (Fin τ) ℝ} {σ : ℕ → Ω → Fin τ → ℝ}
    {d_vec : ℕ → Ω → Fin d → ℝ}
    (hθ_adp : StronglyAdapted ℱ θ) (hU_adp : StronglyAdapted ℱ U) (hσ_adp : StronglyAdapted ℱ σ)
    (hLoss0 : Integrable (fun ω ↦ loss (θ 0 ω)) μ)
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hGradSq : ∀ t, ∫ ω, ‖gradStoch t ω‖ ^ 2 ∂μ ≤ M_g ^ 2)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω))
    (hd : ∀ t ω, ‖WithLp.toLp 2 (d_vec t ω)‖ ≤ M_d)
    (hU₀ : ∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) (hσ₀ : ∀ ω, σ 0 ω = 0)
    (hstep : ∀ t ω, IsGingerUpdateStep γ α (U t ω) (σ t ω) (d_vec t ω)
      (U (t + 1) ω) (σ (t + 1) ω))
    (hUpdate : ∀ t ω, θ (t + 1) ω =
      θ t ω - η t • ((gingerMatrix γ (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)) :
    Summable (fun t ↦ η t * ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ) ∧
      Tendsto (fun T : ℕ ↦ sInf ((fun t ↦ ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ) '' Set.Iic T))
        atTop (𝓝 0) ∧
      Filter.liminf (fun t ↦ ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ) atTop = 0 ∧
      (∀ᵐ ω ∂μ, Summable (fun t ↦ η t * ‖gradLoss (θ t ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ sInf ((fun t ↦ ‖gradLoss (θ t ω)‖ ^ 2) '' Set.Iic T))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖gradLoss (θ t ω)‖ ^ 2) atTop = 0) := by
  obtain ⟨L_min, hMin⟩ := hBdd
  let eps : ℝ := (γ + M_d ^ 2)⁻¹
  have heps : 0 < eps := inv_pos.mpr (add_pos_of_pos_of_nonneg hγ (sq_nonneg M_d))
  let gExp : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ
  have hgExp_nn : ∀ t, 0 ≤ gExp t := fun t ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hloss_int : ∀ t, Integrable (fun ω ↦ loss (θ t ω)) μ :=
    integrable_loss_of_step hτ hγ hSmooth hθ_adp hLoss0 hGradMem hUnbiased hU₀ hσ₀ hstep hUpdate
  have hC_nn : 0 ≤ L / 2 * (M_g / γ) ^ 2 :=
    mul_nonneg (div_nonneg hL.le two_pos.le) (sq_nonneg (M_g / γ))
  have hpart : ∀ T : ℕ, ∑ t ∈ Finset.range T, (eps * (η t * gExp t)) ≤
      (∫ ω, loss (θ 0 ω) ∂μ - L_min) + (L / 2 * (M_g / γ) ^ 2) * ∑' t, η t ^ 2 := by
    intro T
    have hstep_le : ∀ t, eps * (η t * gExp t) ≤
        ((∫ ω, loss (θ t ω) ∂μ) - (∫ ω, loss (θ (t + 1) ω) ∂μ)) +
          (L / 2 * (M_g / γ) ^ 2) * η t ^ 2 := fun t ↦ by
      have hd_unif := ginger_lemma2_descent_uniform hτ hγ hα₀ hα₁ hL hMg hMd.le hSmooth
        hη.nonneg hθ_adp hU_adp hσ_adp hLoss0 hGradMem hGradSq hUnbiased hd hU₀ hσ₀ hstep hUpdate t
      rw [integral_sub (hloss_int t) (hloss_int (t + 1))] at hd_unif
      linarith
    have hsum_le : ∑ t ∈ Finset.range T, (eps * (η t * gExp t)) ≤
        ∑ t ∈ Finset.range T, (((∫ ω, loss (θ t ω) ∂μ) - (∫ ω, loss (θ (t + 1) ω) ∂μ)) +
          (L / 2 * (M_g / γ) ^ 2) * η t ^ 2) :=
      Finset.sum_le_sum fun t _ ↦ hstep_le t
    rw [Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun t ↦ ∫ ω, loss (θ t ω) ∂μ) T] at hsum_le
    rw [← Finset.mul_sum (s := Finset.range T) (a := L / 2 * (M_g / γ) ^ 2)] at hsum_le
    have hT_ge : L_min ≤ ∫ ω, loss (θ T ω) ∂μ := by
      have h1 := integral_mono (integrable_const L_min) (hloss_int T) fun ω ↦ hMin (θ T ω)
      simpa using h1
    have hη_sq_le : ∑ t ∈ Finset.range T, η t ^ 2 ≤ ∑' t, η t ^ 2 :=
      hη.summable_sq.sum_le_tsum (Finset.range T) fun t _ ↦ sq_nonneg (η t)
    nlinarith
  have hsum_eps : Summable (fun t ↦ eps * (η t * gExp t)) :=
    summable_of_sum_range_le
      (fun t ↦ mul_nonneg heps.le (mul_nonneg (hη.nonneg t) (hgExp_nn t))) hpart
  have hsum_exp : Summable (fun t ↦ η t * gExp t) :=
    (hsum_eps.mul_left eps⁻¹).congr fun t ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ heps.ne', one_mul]
  obtain ⟨htend_exp, hlim_exp⟩ :=
    tendsto_sInf_and_liminf_eq_zero_of_summable_mul hη.nonneg hη.not_summable hgExp_nn hsum_exp
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun t ↦ η t * ‖gradLoss (θ t ω)‖ ^ 2) := by
    refine ae_summable_of_nonneg_of_summable_integral ?_ ?_ ?_
    · intro t
      exact ((memLp_gradLoss_of_condExp hGradMem hUnbiased t).norm.integrable_sq).const_mul (η t)
    · exact fun t ↦ ae_of_all _ fun ω ↦ mul_nonneg (hη.nonneg t) (sq_nonneg _)
    · simpa only [integral_const_mul] using hsum_exp
  have hae_both : ∀ᵐ ω ∂μ,
      Tendsto (fun T : ℕ ↦ sInf ((fun t ↦ ‖gradLoss (θ t ω)‖ ^ 2) '' Set.Iic T)) atTop (𝓝 0) ∧
        Filter.liminf (fun t ↦ ‖gradLoss (θ t ω)‖ ^ 2) atTop = 0 := by
    filter_upwards [hae_sum] with ω hω
    exact tendsto_sInf_and_liminf_eq_zero_of_summable_mul hη.nonneg hη.not_summable
      (fun t ↦ sq_nonneg _) hω
  exact ⟨hsum_exp, htend_exp, hlim_exp, hae_sum, hae_both.mono fun _ h ↦ h.1,
    hae_both.mono fun _ h ↦ h.2⟩

/-- Global convergence theorem specialized to the explicit `gingerTrajectory` recursion. -/
theorem ginger_thm1_convergence_trajectory {d τ : ℕ} (hτ : τ < d) {γ α L M_g M_d : ℝ} (hγ : 0 < γ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 < L) (hMg : 0 < M_g) (hMd : 0 < M_d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {loss : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradLoss : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad L loss gradLoss)
    (hBdd : ∃ L_min : ℝ, ∀ x, L_min ≤ loss x)
    {η : ℕ → ℝ} (hη : ProbabilityTheory.IsRobbinsMonroStepSize η)
    {U₀ : Matrix (Fin d) (Fin τ) ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    (θ gradStoch : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (d_vec : ℕ → Ω → Fin d → ℝ)
    (hθ_adp : StronglyAdapted ℱ θ)
    (hU_adp : StronglyAdapted ℱ (fun t ω ↦ (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) t).1))
    (hσ_adp : StronglyAdapted ℱ (fun t ω ↦ (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) t).2))
    (hLoss0 : Integrable (fun ω ↦ loss (θ 0 ω)) μ)
    (hGradMem : ∀ t, MemLp (gradStoch t) 2 μ)
    (hGradSq : ∀ t, ∫ ω, ‖gradStoch t ω‖ ^ 2 ∂μ ≤ M_g ^ 2)
    (hUnbiased : ∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ gradLoss (θ t ω))
    (hd : ∀ t ω, ‖WithLp.toLp 2 (d_vec t ω)‖ ≤ M_d)
    (hUpdate : ∀ t ω, θ (t + 1) ω = θ t ω - η t •
      ((gingerMatrix γ (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) t).1
        (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) t).2)⁻¹).toEuclideanLin (gradStoch t ω)) :
    Summable (fun t ↦ η t * ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ) ∧
      Tendsto (fun T : ℕ ↦ sInf ((fun t ↦ ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ) '' Set.Iic T))
        atTop (𝓝 0) ∧
      Filter.liminf (fun t ↦ ∫ ω, ‖gradLoss (θ t ω)‖ ^ 2 ∂μ) atTop = 0 ∧
      (∀ᵐ ω ∂μ, Summable (fun t ↦ η t * ‖gradLoss (θ t ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ sInf ((fun t ↦ ‖gradLoss (θ t ω)‖ ^ 2) '' Set.Iic T))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖gradLoss (θ t ω)‖ ^ 2) atTop = 0) := by
  have hstep : ∀ t ω, IsGingerUpdateStep γ α
      (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) t).1
      (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) t).2 (d_vec t ω)
      (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) (t + 1)).1
      (gingerTrajectory γ α U₀ (fun s ↦ d_vec s ω) (t + 1)).2 := fun t ω ↦ by
    obtain ⟨hUt, hσt, _⟩ :=
      gingerTrajectory_invariant hτ hγ hα₀ hα₁ hMd hU₀ (fun s ↦ d_vec s ω) (fun s ↦ hd s ω) t
    simpa [gingerTrajectory_succ] using
      gingerUpd_satisfies_isGingerUpdateStep hτ hγ hα₀ hα₁ hUt (fun i ↦ (hσt i).1) (d_vec t ω)
  exact ginger_thm1_convergence hτ hγ hα₀ hα₁ hL hMg hMd hSmooth hBdd hη hθ_adp hU_adp hσ_adp
    hLoss0 hGradMem hGradSq hUnbiased hd (fun _ ↦ hU₀) (fun _ ↦ rfl) hstep hUpdate

end ConvergenceTheorem

/-! ### 5. Genuine Stochastic Joint Non-Vacuity Witness -/

section JointNonVacuityWitness

private def witnessCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_witnessCoinMeasure :
    IsProbabilityMeasure witnessCoinMeasure := by
  constructor
  simp only [witnessCoinMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def witnessMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ witnessCoinMeasure)

private instance isProbabilityMeasure_witnessMeasure :
    IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure]
  infer_instance

private def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := TauCeti.Probability.blockSigma (fun k (ω : ℕ → Bool) ↦ ω k) {k : ℕ | k < t}
  mono' _ _ hij := TauCeti.Probability.blockSigma_mono fun _ hk ↦ lt_of_lt_of_le hk hij
  le' _ := TauCeti.Probability.blockSigma_le _ fun k _ ↦ measurable_pi_apply k

private def witnessEta (t : ℕ) : ℝ := 1 / ((t : ℝ) + 2)

private def witnessDVec (t : ℕ) (ω : ℕ → Bool) : Fin 2 → ℝ :=
  if ω t then ![1, 0] else ![0, 1]

private def witnessU₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

private def witnessU (t : ℕ) (ω : ℕ → Bool) : Matrix (Fin 2) (Fin 1) ℝ :=
  (gingerTrajectory (1 : ℝ) (1 / 2) witnessU₀ (fun s ↦ witnessDVec s ω) t).1

private def witnessSigma (t : ℕ) (ω : ℕ → Bool) : Fin 1 → ℝ :=
  (gingerTrajectory (1 : ℝ) (1 / 2) witnessU₀ (fun s ↦ witnessDVec s ω) t).2

private def witnessNoise (t : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if ω t then (1 : ℝ) else -1) • WithLp.toLp 2 ![1, 0]

private def witnessTheta : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => WithLp.toLp 2 ![2, 0]
  | t + 1, ω =>
    let th := witnessTheta t ω
    let g := th + witnessNoise t ω
    th - witnessEta t • ((gingerMatrix 1 (witnessU t ω) (witnessSigma t ω))⁻¹).toEuclideanLin g

private def witnessGradStoch (t : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  witnessTheta t ω + witnessNoise t ω

private lemma stronglyMeasurable_of_prefix {β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (t : ℕ) (f : (ℕ → Bool) → β)
    (hprefix : ∀ ω₁ ω₂ : ℕ → Bool, (∀ k < t, ω₁ k = ω₂ k) → f ω₁ = f ω₂) :
    StronglyMeasurable[witnessFiltration t] f := by
  classical
  let proj : (ℕ → Bool) → (Fin t → Bool) := fun ω k ↦ ω k.1
  have hproj : Measurable[witnessFiltration t] proj := by
    refine @measurable_pi_iff _ _ _ (witnessFiltration t) _ _ |>.mpr fun k ↦ ?_
    change Measurable[TauCeti.Probability.blockSigma (fun j (ω : ℕ → Bool) ↦ ω j)
      {j : ℕ | j < t}] (fun ω ↦ ω k.1)
    exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun j (ω : ℕ → Bool) ↦ ω j) (S := {j : ℕ | j < t}) k.isLt
  let g : (Fin t → Bool) → β := fun v ↦ f (fun k ↦ if hk : k < t then v ⟨k, hk⟩ else false)
  have hsum : f = ∑ u : Fin t → Bool, (proj ⁻¹' {u}).indicator (fun _ ↦ g u) := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (proj ω)]
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _))]
      exact hprefix ω _ fun k hk ↦ by simp [proj, hk]
    · intro u _ hu
      exact Set.indicator_of_notMem (by simp [Ne.symm hu]) _
    · intro hu; exact absurd (Finset.mem_univ _) hu
  rw [hsum]
  exact Finset.stronglyMeasurable_sum _ fun u _ ↦
    stronglyMeasurable_const.indicator (hproj (measurableSet_singleton u))

private lemma witnessU_prefix (t : ℕ) (ω₁ ω₂ : ℕ → Bool) (h : ∀ k < t, ω₁ k = ω₂ k) :
    witnessU t ω₁ = witnessU t ω₂ ∧ witnessSigma t ω₁ = witnessSigma t ω₂ := by
  induction t generalizing ω₁ ω₂ with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hU, hσ⟩ := ih ω₁ ω₂ fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have hd : witnessDVec t ω₁ = witnessDVec t ω₂ := by
      simp [witnessDVec, h t (Nat.lt_succ_self t)]
    dsimp only [witnessU, witnessSigma] at hU hσ ⊢
    rw [gingerTrajectory_succ, gingerTrajectory_succ, hU, hσ, hd]
    exact ⟨rfl, rfl⟩

private lemma witnessTheta_prefix (t : ℕ) (ω₁ ω₂ : ℕ → Bool) (h : ∀ k < t, ω₁ k = ω₂ k) :
    witnessTheta t ω₁ = witnessTheta t ω₂ := by
  induction t generalizing ω₁ ω₂ with
  | zero => rfl
  | succ t ih =>
    have hth := ih ω₁ ω₂ fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    obtain ⟨hU, hσ⟩ := witnessU_prefix t ω₁ ω₂ fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have hn : witnessNoise t ω₁ = witnessNoise t ω₂ := by
      simp [witnessNoise, h t (Nat.lt_succ_self t)]
    simp only [witnessTheta, hth, hU, hσ, hn]

private lemma witnessU₀_orthonormal : witnessU₀ᵀ * witnessU₀ = 1 := by
  ext a b; fin_cases a; fin_cases b; simp [witnessU₀, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessDVec_norm (t : ℕ) (ω : ℕ → Bool) :
    ‖WithLp.toLp 2 (witnessDVec t ω)‖ ≤ 1 := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  rw [EuclideanSpace.norm_sq_eq]
  dsimp only [witnessDVec]
  split_ifs <;> simp [Fin.sum_univ_two]

private lemma witnessNoise_norm (t : ℕ) (ω : ℕ → Bool) : ‖witnessNoise t ω‖ = 1 := by
  dsimp only [witnessNoise]
  rw [norm_smul]
  have h1 : ‖(if ω t then (1 : ℝ) else -1)‖ = 1 := by cases ω t <;> norm_num
  have h2sq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have h2 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))]
  rw [h1, h2, mul_one]

private lemma witnessEta_bounds (t : ℕ) : 0 < witnessEta t ∧ witnessEta t ≤ 1 / 2 := by
  dsimp only [witnessEta]
  have ht : (2 : ℝ) ≤ (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  exact ⟨div_pos one_pos (by linarith), div_le_div_of_nonneg_left zero_le_one (by norm_num) ht⟩

private lemma witnessTheta_norm_le (t : ℕ) (ω : ℕ → Bool) : ‖witnessTheta t ω‖ ≤ 2 := by
  induction t with
  | zero =>
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [witnessTheta, Fin.sum_univ_two]
  | succ t ih =>
    obtain ⟨hUt, hσt, _, hlow, hhigh, _⟩ := gingerTrajectory_invariant (d := 2) (τ := 1) (by omega)
      (γ := 1) one_pos (α := 1 / 2) (by norm_num) (by norm_num) (M_d := 1) one_pos
      witnessU₀_orthonormal (fun s ↦ witnessDVec s ω) (fun s ↦ witnessDVec_norm s ω) t
    let P : Matrix (Fin 2) (Fin 2) ℝ := (gingerMatrix 1 (witnessU t ω) (witnessSigma t ω))⁻¹
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - witnessEta t • P
    obtain ⟨hη_pos, hη_le⟩ := witnessEta_bounds t
    have hP_low : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ P := by
      simpa only [P, witnessU, witnessSigma, show (1 + 1 ^ 2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
        using hlow
    have hP_high : P ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simpa only [P, witnessU, witnessSigma, inv_one, one_smul] using hhigh
    have hA_psd : A.PosSemidef := by
      have h1 : witnessEta t • P ≤ witnessEta t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Matrix.le_iff, ← _root_.smul_sub]
        exact (Matrix.le_iff.mp hP_high).smul hη_pos.le
      have h2 : witnessEta t • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 := by
        rw [Matrix.le_iff, show (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessEta t • 1 =
            (1 - witnessEta t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by rw [sub_smul, one_smul]]
        exact PosSemidef.one.smul (by linarith)
      exact Matrix.le_iff.mp (h1.trans h2)
    have hA_le : A ≤ (1 - witnessEta t / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h1 : (witnessEta t / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ witnessEta t • P := by
        rw [Matrix.le_iff, show witnessEta t • P - (witnessEta t / 2) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            witnessEta t • (P - (1 / 2 : ℝ) • 1) by
          rw [_root_.smul_sub, smul_smul]; congr 2; ring]
        exact (Matrix.le_iff.mp hP_low).smul hη_pos.le
      rw [Matrix.le_iff] at h1 ⊢
      rwa [show (1 - witnessEta t / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A =
          witnessEta t • P - (witnessEta t / 2) • 1 by
        dsimp only [A]; rw [sub_smul, one_smul]; abel]
    have hA_eig : hA_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 - witnessEta t / 2 :=
      eigenvalues₀_le_of_le_smul_one hA_psd.isHermitian hA_le ⟨0, Fintype.card_pos⟩
    have hA_norm : ‖A.toEuclideanLin (witnessTheta t ω)‖ ≤
        (1 - witnessEta t / 2) * ‖witnessTheta t ω‖ :=
      (hA_psd.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm (witnessTheta t ω)).trans
        (mul_le_mul_of_nonneg_right hA_eig (norm_nonneg _))
    have hP_norm : ‖P.toEuclideanLin (witnessNoise t ω)‖ ≤ 1 * ‖witnessNoise t ω‖ := by
      simpa only [P, witnessU, witnessSigma, inv_one] using norm_gingerMatrix_inv_toEuclideanLin_le
        (d := 2) (τ := 1) (by omega) one_pos hUt (fun i ↦ (hσt i).1) (witnessNoise t ω)
    have hsplit : witnessTheta (t + 1) ω =
        A.toEuclideanLin (witnessTheta t ω) -
          witnessEta t • P.toEuclideanLin (witnessNoise t ω) := by
      change witnessTheta t ω - witnessEta t • P.toEuclideanLin
          (witnessTheta t ω + witnessNoise t ω) = _
      rw [map_add, smul_add]
      have hA_app : A.toEuclideanLin (witnessTheta t ω) =
          witnessTheta t ω - witnessEta t • P.toEuclideanLin (witnessTheta t ω) := by
        dsimp only [A]
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
        simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
      rw [hA_app]
      abel
    rw [hsplit]
    have htri := norm_sub_le (A.toEuclideanLin (witnessTheta t ω))
      (witnessEta t • P.toEuclideanLin (witnessNoise t ω))
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le] at htri
    have h1 : (1 - witnessEta t / 2) * ‖witnessTheta t ω‖ ≤ (1 - witnessEta t / 2) * 2 :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h2 : witnessEta t * ‖P.toEuclideanLin (witnessNoise t ω)‖ ≤ witnessEta t * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      rw [witnessNoise_norm, mul_one] at hP_norm
      exact hP_norm
    linarith

private lemma witnessNoise_stronglyMeasurable (t : ℕ) : StronglyMeasurable (witnessNoise t) :=
  ((Measurable.of_discrete (f := fun b : Bool ↦
    (if b then (1 : ℝ) else -1) • WithLp.toLp 2 ![1, 0])).comp
    (measurable_pi_apply t)).stronglyMeasurable

private lemma witness_condExp_gradStoch (t : ℕ) :
    witnessMeasure[witnessGradStoch t | witnessFiltration t] =ᵐ[witnessMeasure]
      witnessTheta t := by
  let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    (if b then (1 : ℝ) else -1) • WithLp.toLp 2 ![1, 0]
  have hθ_sm : StronglyMeasurable[witnessFiltration t] (witnessTheta t) :=
    stronglyMeasurable_of_prefix t (witnessTheta t) (witnessTheta_prefix t)
  have hθ_int : Integrable (witnessTheta t) witnessMeasure :=
    Integrable.of_bound ((hθ_sm.mono (witnessFiltration.le t)).aestronglyMeasurable) 2
      (ae_of_all _ fun ω ↦ witnessTheta_norm_le t ω)
  have hn_int : Integrable (witnessNoise t) witnessMeasure :=
    Integrable.of_bound (witnessNoise_stronglyMeasurable t).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (witnessNoise_norm t ω).le)
  have hmt_le : TauCeti.Probability.blockSigma (fun k (ω : ℕ → Bool) ↦ ω k) {t} ≤
      (inferInstance : MeasurableSpace (ℕ → Bool)) :=
    TauCeti.Probability.blockSigma_le _ fun k _ ↦ measurable_pi_apply k
  have hn_mt : StronglyMeasurable[
      TauCeti.Probability.blockSigma (fun k (ω : ℕ → Bool) ↦ ω k) {t}] (witnessNoise t) :=
    ((Measurable.of_discrete (f := g)).comp (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun k (ω : ℕ → Bool) ↦ ω k) (S := {t}) (Set.mem_singleton t))).stronglyMeasurable
  have hiindep : ProbabilityTheory.iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) witnessMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ witnessCoinMeasure)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hindep : Indep (TauCeti.Probability.blockSigma (fun k (ω : ℕ → Bool) ↦ ω k) {t})
      (witnessFiltration t) witnessMeasure := by
    change Indep (TauCeti.Probability.blockSigma (fun k (ω : ℕ → Bool) ↦ ω k) {t})
      (TauCeti.Probability.blockSigma (fun k (ω : ℕ → Bool) ↦ ω k) {k : ℕ | k < t})
      witnessMeasure
    exact TauCeti.Probability.indep_blockSigma_of_disjoint hiindep
      (fun k ↦ measurable_pi_apply k) (Set.disjoint_singleton_left.mpr (lt_irrefl t))
  have hce_noise : witnessMeasure[witnessNoise t | witnessFiltration t] =ᵐ[witnessMeasure]
      fun _ ↦ ∫ ω, witnessNoise t ω ∂witnessMeasure :=
    condExp_indep_eq hmt_le (witnessFiltration.le t) hn_mt hindep
  have hint_zero : ∫ ω, witnessNoise t ω ∂witnessMeasure = 0 := by
    have hmap : (witnessMeasure.map fun ω : ℕ → Bool ↦ ω t) = witnessCoinMeasure :=
      Measure.infinitePi_map_eval _ t
    have h_eq : ∫ ω, witnessNoise t ω ∂witnessMeasure = ∫ b : Bool, g b ∂witnessCoinMeasure := by
      rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]; rfl
    have hsum : witnessCoinMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac false +
        (1 / 2 : ℝ≥0∞) • Measure.dirac true := by simp [witnessCoinMeasure, smul_add]
    rw [h_eq, hsum, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [g]
    · exact Integrable.of_finite.smul_measure (by norm_num)
    · exact Integrable.of_finite.smul_measure (by norm_num)
  have hce_θ : witnessMeasure[witnessTheta t | witnessFiltration t] = witnessTheta t :=
    condExp_of_stronglyMeasurable (witnessFiltration.le t) hθ_sm hθ_int
  have hgrad_eq : witnessGradStoch t = witnessTheta t + witnessNoise t := rfl
  rw [hgrad_eq]
  filter_upwards [condExp_add hθ_int hn_int (witnessFiltration t), hce_noise] with ω hadd hnz
  simp only [Pi.add_apply] at hadd
  rw [hadd, hce_θ, hnz, hint_zero, add_zero]

private lemma witnessMeasure_coord_zero (b : Bool) :
    witnessMeasure {ω | ω 0 = b} = 1 / 2 := by
  have hmap : (witnessMeasure.map fun ω : ℕ → Bool ↦ ω 0) = witnessCoinMeasure :=
    Measure.infinitePi_map_eval _ 0
  have heq : {ω : ℕ → Bool | ω 0 = b} = (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b} := rfl
  rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b), hmap]
  cases b <;> simp [witnessCoinMeasure]

/-- Genuine joint stochastic non-vacuity witness: on `Ω = ℕ → Bool` with fair-coin product
measure `μ`, prefix filtration `ℱ`, smooth quadratic objective `θ ↦ ‖θ‖² / 2`, harmonic step size
`η t = 1 / (t + 2)`, and non-constant stochastic Ginger trajectory starting at `(2, 0)` with
non-stationary initial gradient and diverging sample paths at `t = 1`, all standing assumptions,
spectral bounds, descent inequalities, and expected and almost-sure convergence conclusions hold
simultaneously. -/
theorem nonvacuity_ginger_convergence :
    ∃ (μ : Measure (ℕ → Bool)) (ℱ : Filtration ℕ inferInstance) (η : ℕ → ℝ)
      (θ gradStoch : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2))
      (d_vec : ℕ → (ℕ → Bool) → Fin 2 → ℝ)
      (U : ℕ → (ℕ → Bool) → Matrix (Fin 2) (Fin 1) ℝ)
      (σ : ℕ → (ℕ → Bool) → Fin 1 → ℝ),
      IsProbabilityMeasure μ ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) id ∧
      ProbabilityTheory.IsRobbinsMonroStepSize η ∧
      η = (fun t : ℕ ↦ 1 / ((t : ℝ) + 2)) ∧
      StronglyAdapted ℱ θ ∧ StronglyAdapted ℱ U ∧ StronglyAdapted ℱ σ ∧
      Integrable (fun ω ↦ ‖θ 0 ω‖ ^ 2 / 2) μ ∧
      (∀ t, MemLp (gradStoch t) 2 μ) ∧
      (∀ t, ∫ ω, ‖gradStoch t ω‖ ^ 2 ∂μ ≤ (3 : ℝ) ^ 2) ∧
      (∀ t, μ[gradStoch t | ℱ t] =ᵐ[μ] fun ω ↦ id (θ t ω)) ∧
      (∀ t ω, ‖WithLp.toLp 2 (d_vec t ω)‖ ≤ (1 : ℝ)) ∧
      (∀ ω, (U 0 ω)ᵀ * U 0 ω = 1) ∧ (∀ ω, σ 0 ω = 0) ∧
      (∀ t ω, IsGingerUpdateStep 1 (1 / 2) (U t ω) (σ t ω) (d_vec t ω)
        (U (t + 1) ω) (σ (t + 1) ω)) ∧
      (∀ t ω, θ (t + 1) ω = θ t ω - η t •
        ((gingerMatrix 1 (U t ω) (σ t ω))⁻¹).toEuclideanLin (gradStoch t ω)) ∧
      id (θ 0 (fun _ ↦ true)) ≠ 0 ∧
      θ 1 (fun _ ↦ true) ≠ θ 1 (fun _ ↦ false) ∧
      μ {ω | ω 0 = true} = 1 / 2 ∧
      μ {ω | ω 0 = false} = 1 / 2 ∧
      Summable (fun t ↦ η t * ∫ ω, ‖id (θ t ω)‖ ^ 2 ∂μ) ∧
      Tendsto (fun T : ℕ ↦ sInf ((fun t ↦ ∫ ω, ‖id (θ t ω)‖ ^ 2 ∂μ) '' Set.Iic T))
        atTop (𝓝 0) ∧
      Filter.liminf (fun t ↦ ∫ ω, ‖id (θ t ω)‖ ^ 2 ∂μ) atTop = 0 ∧
      (∀ᵐ ω ∂μ, Summable (fun t ↦ η t * ‖id (θ t ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ sInf ((fun t ↦ ‖id (θ t ω)‖ ^ 2) '' Set.Iic T))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Filter.liminf (fun t ↦ ‖id (θ t ω)‖ ^ 2) atTop = 0) := by
  have hprob : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hSmooth : TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) id :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  have hη : ProbabilityTheory.IsRobbinsMonroStepSize witnessEta := by
    have heq : witnessEta = ProbabilityTheory.polyStepSize 1 2 1 := by
      ext t; rw [witnessEta, ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
    rw [heq]
    exact ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one one_pos (by norm_num)
  have hθ_adp : StronglyAdapted witnessFiltration witnessTheta := fun t ↦
    stronglyMeasurable_of_prefix t (witnessTheta t) (witnessTheta_prefix t)
  have hU_adp : StronglyAdapted witnessFiltration witnessU := fun t ↦
    stronglyMeasurable_of_prefix t (witnessU t) fun ω₁ ω₂ h ↦ (witnessU_prefix t ω₁ ω₂ h).1
  have hσ_adp : StronglyAdapted witnessFiltration witnessSigma := fun t ↦
    stronglyMeasurable_of_prefix t (witnessSigma t) fun ω₁ ω₂ h ↦ (witnessU_prefix t ω₁ ω₂ h).2
  have hLoss0 : Integrable (fun ω ↦ ‖witnessTheta 0 ω‖ ^ 2 / 2) witnessMeasure := by
    change Integrable (fun _ : ℕ → Bool ↦ ‖WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)‖ ^ 2 / 2)
      witnessMeasure
    exact integrable_const _
  have hGradBdd : ∀ t ω, ‖witnessGradStoch t ω‖ ≤ (3 : ℝ) := fun t ω ↦
    (norm_add_le _ _).trans (by linarith [witnessTheta_norm_le t ω, witnessNoise_norm t ω])
  have hGradMem : ∀ t, MemLp (witnessGradStoch t) 2 witnessMeasure := fun t ↦
    MemLp.of_bound
      (((hθ_adp t).mono (witnessFiltration.le t)).add
        (witnessNoise_stronglyMeasurable t)).aestronglyMeasurable
      3 (ae_of_all _ (hGradBdd t))
  have hGradSq : ∀ t, ∫ ω, ‖witnessGradStoch t ω‖ ^ 2 ∂witnessMeasure ≤ (3 : ℝ) ^ 2 := fun t ↦ by
    calc ∫ ω, ‖witnessGradStoch t ω‖ ^ 2 ∂witnessMeasure
        ≤ ∫ _, (3 : ℝ) ^ 2 ∂witnessMeasure :=
          integral_mono ((hGradMem t).norm.integrable_sq) (integrable_const _) fun ω ↦
            pow_le_pow_left₀ (norm_nonneg _) (hGradBdd t ω) 2
      _ = (3 : ℝ) ^ 2 := by simp
  have hstep : ∀ t ω, IsGingerUpdateStep 1 (1 / 2) (witnessU t ω) (witnessSigma t ω)
      (witnessDVec t ω) (witnessU (t + 1) ω) (witnessSigma (t + 1) ω) := fun t ω ↦ by
    obtain ⟨hUt, hσt, _⟩ := gingerTrajectory_invariant (d := 2) (τ := 1) (by omega)
      (γ := 1) one_pos (α := 1 / 2) (by norm_num) (by norm_num) (M_d := 1) one_pos
      witnessU₀_orthonormal (fun s ↦ witnessDVec s ω) (fun s ↦ witnessDVec_norm s ω) t
    simpa [witnessU, witnessSigma, gingerTrajectory_succ] using
      gingerUpd_satisfies_isGingerUpdateStep (by omega) one_pos (by norm_num) (by norm_num) hUt
        (fun i ↦ (hσt i).1) (witnessDVec t ω)
  have hconv := ginger_thm1_convergence (d := 2) (τ := 1) (by omega) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) one_pos hSmooth ⟨0, fun x ↦ by positivity⟩ hη
    hθ_adp hU_adp hσ_adp hLoss0 hGradMem hGradSq witness_condExp_gradStoch witnessDVec_norm
    (fun _ ↦ witnessU₀_orthonormal) (fun _ ↦ rfl) hstep (fun _ _ ↦ rfl)
  have hinit_nz : id (witnessTheta 0 (fun _ ↦ true)) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [witnessTheta] at hc
  have hdiff_paths : witnessTheta 1 (fun _ ↦ true) ≠ witnessTheta 1 (fun _ ↦ false) := by
    have hM0 : (gingerMatrix 1 witnessU₀ 0)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [gingerMatrix_zero_sigma, one_smul, inv_one]
    have hstep0 : ∀ b : Bool, witnessTheta 1 (fun _ ↦ b) 0 =
        2 - (1 / 2 : ℝ) * (2 + if b then 1 else -1) := fun b ↦ by
      change (witnessTheta 0 (fun _ ↦ b) - witnessEta 0 •
        ((gingerMatrix 1 (witnessU 0 (fun _ ↦ b))
          (witnessSigma 0 (fun _ ↦ b)))⁻¹).toEuclideanLin
          (witnessTheta 0 (fun _ ↦ b) + witnessNoise 0 (fun _ ↦ b))) 0 = _
      have hU0 : witnessU 0 (fun _ ↦ b) = witnessU₀ := rfl
      have hS0 : witnessSigma 0 (fun _ ↦ b) = 0 := rfl
      rw [hU0, hS0, hM0]
      simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, witnessNoise, witnessEta]
      cases b <;> simp [witnessTheta] <;> norm_num
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hstep0 true, hstep0 false] at hc
    norm_num at hc
  exact ⟨witnessMeasure, witnessFiltration, witnessEta, witnessTheta, witnessGradStoch,
    witnessDVec, witnessU, witnessSigma, hprob, hSmooth, hη, rfl, hθ_adp, hU_adp, hσ_adp,
    hLoss0, hGradMem, hGradSq, witness_condExp_gradStoch, witnessDVec_norm,
    fun _ ↦ witnessU₀_orthonormal, fun _ ↦ rfl, hstep, fun _ _ ↦ rfl,
    hinit_nz, hdiff_paths, witnessMeasure_coord_zero true, witnessMeasure_coord_zero false, hconv⟩

end JointNonVacuityWitness

end Papers.arxiv_2402_03295

end

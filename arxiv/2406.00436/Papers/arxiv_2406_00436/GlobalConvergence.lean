module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v1), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00436.ArcSearch
public import Papers.arxiv_2406_00436.BlockInverse
public import Papers.arxiv_2406_00436.Defs
public import Papers.arxiv_2406_00436.IterateBounds
public import Papers.arxiv_2406_00436.StepSizes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UniformSpace.Compact

/-!
# Global Convergence and Finite Termination (`arxiv-2406.00436`)

This module formalizes Theorem 4.1 for all three arc-search interior-point
algorithms of Yaguang Yang's paper, including the single-step transition relation `AlgoNextState`,
inductive `Ω(ε)` and `w = z` invariance, geometric merit contraction, uniform second-order
right-hand side boundedness under `C³` smoothness, finite termination, and a non-degenerate joint
non-vacuity witness on a `2`-variable nonlinear program, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix Gradient Topology
open Filter Matrix Optimization

/-! ### 7. Global Geometric Decrease and Finite Termination (Theorem 4.1) -/

/-- Geometric contraction and finite termination from a uniform positive step-size lower bound
`α_* ∈ (0, π / 2]`. -/
theorem global_convergence_of_stepSize_lower_bound {n m p : ℕ} (P : NLP n m p)
    (v : ℕ → State n m p) (σ α : ℕ → ℝ) {ε ρ σ_max α_star : ℝ}
    (hε : 0 < ε) (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ_max : σ_max ∈ Set.Ico (0 : ℝ) 1)
    (hα_star : α_star ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hstep : ∀ k, (∀ j ≤ k, ε < merit P (v j)) →
      α k ∈ Set.Icc α_star (Real.pi / 2) ∧ σ k ≤ σ_max ∧
      merit P (v (k + 1)) ≤ merit P (v k) * (1 - 2 * ρ * (1 - σ k) * Real.sin (α k))) :
    let r := 1 - 2 * ρ * (1 - σ_max) * Real.sin α_star
    r ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ k, (∀ j ≤ k, ε < merit P (v j)) → merit P (v (k + 1)) ≤ r * merit P (v k)) ∧
    (∀ k, (∀ j < k, ε < merit P (v j)) → merit P (v k) ≤ r ^ k * merit P (v 0)) ∧
    (∃ K : ℕ, merit P (v K) ≤ ε) := by
  intro r
  have hsin_pos : 0 < Real.sin α_star :=
    Real.sin_pos_of_pos_of_lt_pi hα_star.1 (by linarith [hα_star.2, Real.pi_pos])
  have hsin_le1 : Real.sin α_star ≤ 1 := Real.sin_le_one α_star
  have h1σ_pos : 0 < 1 - σ_max := by linarith [hσ_max.2]
  have h1σ_le1 : 1 - σ_max ≤ 1 := by linarith [hσ_max.1]
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · have h2ρ : 2 * ρ < 1 := by linarith [hρ.2]
      have h1 : 2 * ρ * (1 - σ_max) < 1 := by nlinarith
      have hprod : 2 * ρ * (1 - σ_max) * Real.sin α_star < 1 := by nlinarith
      dsimp only [r]; linarith
    · have hpos : 0 < 2 * ρ * (1 - σ_max) * Real.sin α_star := by
        have := hρ.1; positivity
      dsimp only [r]; linarith
  have hcontract : ∀ k, (∀ j ≤ k, ε < merit P (v j)) → merit P (v (k + 1)) ≤ r * merit P (v k) := by
    intro k hk
    obtain ⟨hαk, hσk, hdec⟩ := hstep k hk
    have hsin_ge : Real.sin α_star ≤ Real.sin (α k) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hα_star.1, Real.pi_pos]) hαk.2 hαk.1
    have hrate : 1 - 2 * ρ * (1 - σ k) * Real.sin (α k) ≤ r := by
      have h1 : (1 - σ_max) * Real.sin α_star ≤ (1 - σ k) * Real.sin (α k) := by
        have h1a : 1 - σ_max ≤ 1 - σ k := by linarith
        nlinarith [hsin_pos]
      dsimp only [r]
      nlinarith [hρ.1]
    have hφ_nn : 0 ≤ merit P (v k) := merit_nonneg P (v k)
    calc merit P (v (k + 1))
        ≤ merit P (v k) * (1 - 2 * ρ * (1 - σ k) * Real.sin (α k)) := hdec
      _ ≤ merit P (v k) * r := mul_le_mul_of_nonneg_left hrate hφ_nn
      _ = r * merit P (v k) := mul_comm _ _
  have hpow : ∀ k, (∀ j < k, ε < merit P (v j)) → merit P (v k) ≤ r ^ k * merit P (v 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_prev : ∀ j < k, ε < merit P (v j) := fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
      have hk_le : ∀ j ≤ k, ε < merit P (v j) := fun j hj ↦ hk j (Nat.lt_succ_of_le hj)
      calc merit P (v (k + 1))
          ≤ r * merit P (v k) := hcontract k hk_le
        _ ≤ r * (r ^ k * merit P (v 0)) :=
            mul_le_mul_of_nonneg_left (ih hk_prev) (le_of_lt hr_mem.1)
        _ = r ^ (k + 1) * merit P (v 0) := by rw [pow_succ']; ring
  refine ⟨hr_mem, hcontract, hpow, ?_⟩
  by_contra hno
  push Not at hno
  have htend : Tendsto (fun k ↦ r ^ k * merit P (v 0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_mem.1) hr_mem.2).mul_const
      (merit P (v 0))
  have hev : ∀ᶠ k in atTop, r ^ k * merit P (v 0) < ε := htend.eventually (Iio_mem_nhds hε)
  obtain ⟨K, hK⟩ := hev.exists
  have hle := hpow K (fun j _ ↦ hno j)
  linarith [hno K]

private lemma continuous_gradient_of_contDiff2 {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (∇ φ) := by
  have hf : Continuous (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad : (∇ φ) = toDualInv ∘ fderiv ℝ φ := by ext x; rfl
  rw [hgrad]
  exact toDualInv.continuous.comp hf

private lemma continuous_hessianMatrix_entry_of_contDiff2 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ) (a b : Fin n) :
    Continuous (fun x ↦ hessianMatrix φ x a b) := by
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single a (1 : ℝ)))
  have hfun : (fun x ↦ hessianMatrix φ x a b) = ev ∘ fderiv ℝ (fderiv ℝ φ) := by
    ext x; simp [ev, hessianMatrix_apply]
  rw [hfun]
  exact ev.continuous.comp hf2

private lemma exists_bound_closedBall {n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    {g : EuclideanSpace ℝ (Fin n) → α} (hg : Continuous g) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦ le_trans (hC x hx) (le_max_left _ _)⟩

private lemma hasFDerivAt_hessianEntry_of_contDiff3 {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (a b : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
          (EuclideanSpace.single a (1 : ℝ)))
    HasFDerivAt (fun x' ↦ hessianMatrix φ x' a b)
      (ev.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x)) x := by
  intro ev
  have hf2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ φ)) x :=
    hf2.differentiable one_ne_zero x
  have hfun : (fun x' ↦ hessianMatrix φ x' a b) = fun x' ↦ ev (fderiv ℝ (fderiv ℝ φ) x') := by
    ext x'; simp [ev, hessianMatrix_apply]
  rw [hfun]
  exact ev.hasFDerivAt.comp x hdiff.hasFDerivAt

private lemma norm_fderiv_hessianEntry_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 3 φ) (a b : Fin n) (x d : EuclideanSpace ℝ (Fin n)) :
    |fderiv ℝ (fun x' ↦ hessianMatrix φ x' a b) x d| ≤
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x‖ * ‖d‖ := by
  have hd := hasFDerivAt_hessianEntry_of_contDiff3 hφ a b x
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have h1 : ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x d) (EuclideanSpace.single a (1 : ℝ))
      (EuclideanSpace.single b (1 : ℝ))‖ ≤
      ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x d) (EuclideanSpace.single a (1 : ℝ))‖ *
        ‖EuclideanSpace.single b (1 : ℝ)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x d) (EuclideanSpace.single a (1 : ℝ))‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x d‖ * ‖EuclideanSpace.single a (1 : ℝ)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x d‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x‖ * ‖d‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hea : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [EuclideanSpace.single]
  have heb : ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [EuclideanSpace.single]
  rw [heb, mul_one] at h1
  rw [hea, mul_one] at h2
  rw [← Real.norm_eq_abs]
  linarith

private lemma secondOrderRHS_bounded_of_contDiff {n m p : ℕ} (alg : AlgoVariant) (P : NLP n m p)
    (v vdot : ℕ → State n m p) {M_x M_v M₁ : ℝ}
    (hf : ContDiff ℝ 3 P.obj)
    (hEq : ∀ j, ContDiff ℝ 3 (P.eqCon j))
    (hIneq : ∀ i, ContDiff ℝ 3 (P.ineqCon i))
    (hMx : ∀ k, ‖(v k).x‖ ≤ M_x)
    (hMv : ∀ k idx, |stateToVec (v k) idx| ≤ M_v)
    (hM₁ : ∀ k idx, |stateToVec (vdot k) idx| ≤ M₁) :
    ∃ M_rhs2 : ℝ, ∀ k a, |secondOrderRHS alg P (v k) (vdot k) a| ≤ M_rhs2 := by
  let R : ℝ := max M_x 0
  let Cv : ℝ := max M_v 0
  let C₁ : ℝ := max M₁ 0
  have hCv0 : 0 ≤ Cv := le_max_right M_v 0
  have hC₁0 : 0 ≤ C₁ := le_max_right M₁ 0
  have hx_mem : ∀ k, (v k).x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (hMx k) (le_max_left M_x 0)
  have hcont3 : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 3 φ →
      Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) := fun φ hφ ↦
    (((hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  obtain ⟨Cf3, hCf3_0, hCf3⟩ := exists_bound_closedBall (hcont3 P.obj hf) R
  have hCh3 : ∀ j : Fin m, ∃ C ≥ 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (P.eqCon j))) x‖ ≤ C :=
    fun j ↦ exists_bound_closedBall (hcont3 _ (hEq j)) R
  choose Ch3 hCh3_0 hCh3 using hCh3
  have hCg3 : ∀ i : Fin p, ∃ C ≥ 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (P.ineqCon i))) x‖ ≤ C :=
    fun i ↦ exists_bound_closedBall (hcont3 _ (hIneq i)) R
  choose Cg3 hCg3_0 hCg3 using hCg3
  have hCh2 : ∀ j : Fin m, ∀ a b : Fin n, ∃ C ≥ 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        |hessianMatrix (P.eqCon j) x a b| ≤ C := by
    intro j a b
    obtain ⟨C, hC0, hC⟩ := exists_bound_closedBall
      (continuous_hessianMatrix_entry_of_contDiff2 ((hEq j).of_le (by norm_num)) a b) R
    exact ⟨C, hC0, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx⟩
  choose Ch2 hCh2_0 hCh2 using hCh2
  have hCg2 : ∀ i : Fin p, ∀ a b : Fin n, ∃ C ≥ 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        |hessianMatrix (P.ineqCon i) x a b| ≤ C := by
    intro i a b
    obtain ⟨C, hC0, hC⟩ := exists_bound_closedBall
      (continuous_hessianMatrix_entry_of_contDiff2 ((hIneq i).of_le (by norm_num)) a b) R
    exact ⟨C, hC0, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx⟩
  choose Cg2 hCg2_0 hCg2 using hCg2
  let M_h2 : ℝ := ∑ j : Fin m, ∑ a : Fin n, ∑ b : Fin n, Ch2 j a b
  let M_g2 : ℝ := ∑ i : Fin p, ∑ a : Fin n, ∑ b : Fin n, Cg2 i a b
  have hMh2_0 : 0 ≤ M_h2 := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ hCh2_0 j a b
  have hMg2_0 : 0 ≤ M_g2 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ hCg2_0 i a b
  have hCh2_le : ∀ j a b, ∀ k, |hessianMatrix (P.eqCon j) (v k).x a b| ≤ M_h2 := by
    intro j a b k
    refine le_trans (hCh2 j a b (v k).x (hx_mem k)) ?_
    have h1 : Ch2 j a b ≤ ∑ b' : Fin n, Ch2 j a b' :=
      Finset.single_le_sum (fun b' _ ↦ hCh2_0 j a b') (Finset.mem_univ b)
    have h2 : ∑ b' : Fin n, Ch2 j a b' ≤ ∑ a' : Fin n, ∑ b' : Fin n, Ch2 j a' b' :=
      Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hCh2_0 j a' b')
        (Finset.mem_univ a)
    have h3 : ∑ a' : Fin n, ∑ b' : Fin n, Ch2 j a' b' ≤ M_h2 :=
      Finset.single_le_sum
        (fun j' _ ↦ Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hCh2_0 j' a' b')
        (Finset.mem_univ j)
    linarith
  have hCg2_le : ∀ i a b, ∀ k, |hessianMatrix (P.ineqCon i) (v k).x a b| ≤ M_g2 := by
    intro i a b k
    refine le_trans (hCg2 i a b (v k).x (hx_mem k)) ?_
    have h1 : Cg2 i a b ≤ ∑ b' : Fin n, Cg2 i a b' :=
      Finset.single_le_sum (fun b' _ ↦ hCg2_0 i a b') (Finset.mem_univ b)
    have h2 : ∑ b' : Fin n, Cg2 i a b' ≤ ∑ a' : Fin n, ∑ b' : Fin n, Cg2 i a' b' :=
      Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hCg2_0 i a' b')
        (Finset.mem_univ a)
    have h3 : ∑ a' : Fin n, ∑ b' : Fin n, Cg2 i a' b' ≤ M_g2 :=
      Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hCg2_0 i' a' b')
        (Finset.mem_univ i)
    linarith
  have hvdot_x_norm : ∀ k, ‖(vdot k).x‖ ≤ Real.sqrt (n : ℝ) * C₁ := by
    intro k
    have hsq : ‖(vdot k).x‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * C₁) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ a : Fin n, ‖(vdot k).x.ofLp a‖ ^ 2 ≤ ∑ _a : Fin n, C₁ ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl a))) (le_max_left M₁ 0)) 2
      have h2 : (Real.sqrt (n : ℝ) * C₁) ^ 2 = (n : ℝ) * C₁ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      simpa [h2] using h1
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * C₁ := mul_nonneg (Real.sqrt_nonneg _) hC₁0
    nlinarith [norm_nonneg (vdot k).x, hnn]
  let B3 : ℝ := (n : ℝ) * (Cf3 + (∑ j : Fin m, Ch3 j) * Cv + (∑ i : Fin p, Cg3 i) * Cv) *
      (Real.sqrt (n : ℝ) * C₁) * C₁
  have hB3_0 : 0 ≤ B3 := by
    have h1 : 0 ≤ ∑ j : Fin m, Ch3 j := Finset.sum_nonneg fun j _ ↦ hCh3_0 j
    have h2 : 0 ≤ ∑ i : Fin p, Cg3 i := Finset.sum_nonneg fun i _ ↦ hCg3_0 i
    positivity
  have hlag3 : ∀ k (a : Fin n), |lagThirdDerivVec P (v k) (vdot k) a| ≤ B3 := by
    intro k a
    have hcomp_eq : (fun x' ↦ P.lagrangianHessianMatrix x' (v k).y (v k).w *ᵥ (vdot k).x.ofLp) =
        fun x' a' ↦ ∑ b : Fin n,
          (hessianMatrix P.obj x' a' b -
            (∑ j : Fin m, (v k).y j * hessianMatrix (P.eqCon j) x' a' b) -
            (∑ i : Fin p, (v k).w i * hessianMatrix (P.ineqCon i) x' a' b)) *
            (vdot k).x.ofLp b := by
      ext x' a'
      rw [P.lagrangianHessianMatrix_eq_sub (v k).y (v k).w
        ((hf.of_le (by norm_num)).contDiffAt)
        (fun j ↦ ((hEq j).of_le (by norm_num)).contDiffAt)
        (fun i ↦ ((hIneq i).of_le (by norm_num)).contDiffAt)]
      simp [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
    have hterm_diff : ∀ a' b : Fin n, DifferentiableAt ℝ (fun x' ↦
        (hessianMatrix P.obj x' a' b -
          (∑ j : Fin m, (v k).y j * hessianMatrix (P.eqCon j) x' a' b) -
          (∑ i : Fin p, (v k).w i * hessianMatrix (P.ineqCon i) x' a' b)) *
          (vdot k).x.ofLp b) (v k).x := by
      intro a' b
      have h1 := (hasFDerivAt_hessianEntry_of_contDiff3 hf a' b (v k).x).differentiableAt
      have h2 : DifferentiableAt ℝ
          (fun x' ↦ ∑ j : Fin m, (v k).y j * hessianMatrix (P.eqCon j) x' a' b) (v k).x :=
        DifferentiableAt.fun_sum fun j _ ↦
          ((hasFDerivAt_hessianEntry_of_contDiff3 (hEq j) a' b (v k).x).const_mul
            _).differentiableAt
      have h3 : DifferentiableAt ℝ
          (fun x' ↦ ∑ i : Fin p, (v k).w i * hessianMatrix (P.ineqCon i) x' a' b) (v k).x :=
        DifferentiableAt.fun_sum fun i _ ↦
          ((hasFDerivAt_hessianEntry_of_contDiff3 (hIneq i) a' b (v k).x).const_mul
            _).differentiableAt
      exact ((h1.sub h2).sub h3).mul_const _
    have hcoord_fderiv : ∀ a' : Fin n,
        HasFDerivAt (fun x' ↦ (P.lagrangianHessianMatrix x' (v k).y (v k).w *ᵥ (vdot k).x.ofLp) a')
          (∑ b : Fin n,
            (vdot k).x.ofLp b •
              (fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a' b) (v k).x -
                (∑ j : Fin m, (v k).y j •
                  fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a' b) (v k).x) -
                (∑ i : Fin p, (v k).w i •
                  fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a' b) (v k).x))) (v k).x := by
      intro a'
      have hfun : (fun x' ↦ (P.lagrangianHessianMatrix x' (v k).y (v k).w *ᵥ (vdot k).x.ofLp) a') =
          fun x' ↦ ∑ b : Fin n,
            (hessianMatrix P.obj x' a' b -
              (∑ j : Fin m, (v k).y j * hessianMatrix (P.eqCon j) x' a' b) -
              (∑ i : Fin p, (v k).w i * hessianMatrix (P.ineqCon i) x' a' b)) *
              (vdot k).x.ofLp b := by
        ext x'; exact congr_fun (congr_fun hcomp_eq x') a'
      rw [hfun]
      refine HasFDerivAt.fun_sum fun b _ ↦ ?_
      have hf1 : HasFDerivAt (fun x' ↦ hessianMatrix P.obj x' a' b)
          (fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a' b) (v k).x) (v k).x :=
        (hasFDerivAt_hessianEntry_of_contDiff3 hf a' b (v k).x).differentiableAt.hasFDerivAt
      have hf2 : HasFDerivAt
          (fun x' ↦ ∑ j : Fin m, (v k).y j * hessianMatrix (P.eqCon j) x' a' b)
          (∑ j : Fin m, (v k).y j •
            fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a' b) (v k).x) (v k).x :=
        HasFDerivAt.fun_sum fun j _ ↦
          ((hasFDerivAt_hessianEntry_of_contDiff3 (hEq j) a' b (v k).x).differentiableAt.hasFDerivAt
            ).const_mul _
      have hf3 : HasFDerivAt
          (fun x' ↦ ∑ i : Fin p, (v k).w i * hessianMatrix (P.ineqCon i) x' a' b)
          (∑ i : Fin p, (v k).w i •
            fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a' b) (v k).x) (v k).x :=
        HasFDerivAt.fun_sum fun i _ ↦
          ((hasFDerivAt_hessianEntry_of_contDiff3
              (hIneq i) a' b (v k).x).differentiableAt.hasFDerivAt).const_mul _
      simpa [mul_comm] using ((hf1.fun_sub hf2).fun_sub hf3).mul_const ((vdot k).x.ofLp b)
    have hpi := hasFDerivAt_pi.mpr hcoord_fderiv
    have heval : lagThirdDerivVec P (v k) (vdot k) a =
        ∑ b : Fin n, (vdot k).x.ofLp b *
          (fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a b) (v k).x (vdot k).x -
            (∑ j : Fin m, (v k).y j *
              fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x) -
            (∑ i : Fin p, (v k).w i *
              fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a b) (v k).x (vdot k).x)) := by
      rw [lagThirdDerivVec_def, hpi.fderiv]
      simp [ContinuousLinearMap.pi_apply, smul_eq_mul]
    rw [heval]
    have hterm_le : ∀ b : Fin n,
        |(vdot k).x.ofLp b *
          (fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a b) (v k).x (vdot k).x -
            (∑ j : Fin m, (v k).y j *
              fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x) -
            (∑ i : Fin p, (v k).w i *
              fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a b) (v k).x (vdot k).x))| ≤
          (Cf3 + (∑ j : Fin m, Ch3 j) * Cv + (∑ i : Fin p, Cg3 i) * Cv) *
            (Real.sqrt (n : ℝ) * C₁) * C₁ := by
      intro b
      have hdx : |(vdot k).x.ofLp b| ≤ C₁ :=
        le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl b))) (le_max_left M₁ 0)
      have h1 : |fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a b) (v k).x (vdot k).x| ≤
          Cf3 * (Real.sqrt (n : ℝ) * C₁) := by
        calc |fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a b) (v k).x (vdot k).x|
            ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ P.obj)) (v k).x‖ * ‖(vdot k).x‖ :=
              norm_fderiv_hessianEntry_le hf a b (v k).x (vdot k).x
          _ ≤ Cf3 * (Real.sqrt (n : ℝ) * C₁) :=
              mul_le_mul (hCf3 (v k).x (hx_mem k)) (hvdot_x_norm k) (norm_nonneg _) hCf3_0
      have h2 : |∑ j : Fin m, (v k).y j *
          fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x| ≤
          (∑ j : Fin m, Ch3 j) * Cv * (Real.sqrt (n : ℝ) * C₁) := by
        calc |∑ j : Fin m, (v k).y j *
              fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x|
            ≤ ∑ j : Fin m, |(v k).y j *
                fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, Ch3 j * (Cv * (Real.sqrt (n : ℝ) * C₁)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              have hy : |(v k).y j| ≤ Cv :=
                le_trans (by simpa using hMv k (Sum.inl (Sum.inr j))) (le_max_left M_v 0)
              have hd := le_trans (norm_fderiv_hessianEntry_le (hEq j) a b (v k).x (vdot k).x)
                (mul_le_mul (hCh3 j (v k).x (hx_mem k)) (hvdot_x_norm k) (norm_nonneg _)
                  (hCh3_0 j))
              have := mul_le_mul hy hd (abs_nonneg _) hCv0
              linarith
          _ = (∑ j : Fin m, Ch3 j) * Cv * (Real.sqrt (n : ℝ) * C₁) := by
              rw [← Finset.sum_mul]; ring
      have h3 : |∑ i : Fin p, (v k).w i *
          fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a b) (v k).x (vdot k).x| ≤
          (∑ i : Fin p, Cg3 i) * Cv * (Real.sqrt (n : ℝ) * C₁) := by
        calc |∑ i : Fin p, (v k).w i *
              fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a b) (v k).x (vdot k).x|
            ≤ ∑ i : Fin p, |(v k).w i *
                fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a b) (v k).x (vdot k).x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin p, Cg3 i * (Cv * (Real.sqrt (n : ℝ) * C₁)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hw : |(v k).w i| ≤ Cv :=
                le_trans (by simpa using hMv k (Sum.inr (Sum.inl i))) (le_max_left M_v 0)
              have hd := le_trans (norm_fderiv_hessianEntry_le (hIneq i) a b (v k).x (vdot k).x)
                (mul_le_mul (hCg3 i (v k).x (hx_mem k)) (hvdot_x_norm k) (norm_nonneg _)
                  (hCg3_0 i))
              have := mul_le_mul hw hd (abs_nonneg _) hCv0
              linarith
          _ = (∑ i : Fin p, Cg3 i) * Cv * (Real.sqrt (n : ℝ) * C₁) := by
              rw [← Finset.sum_mul]; ring
      have hinner : |fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a b) (v k).x (vdot k).x -
          (∑ j : Fin m, (v k).y j *
            fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x) -
          (∑ i : Fin p, (v k).w i *
            fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a b) (v k).x (vdot k).x)| ≤
          (Cf3 + (∑ j : Fin m, Ch3 j) * Cv + (∑ i : Fin p, Cg3 i) * Cv) *
            (Real.sqrt (n : ℝ) * C₁) := by
        have ht1 := abs_sub
          (fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a b) (v k).x (vdot k).x -
            ∑ j : Fin m, (v k).y j *
              fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x)
          (∑ i : Fin p, (v k).w i *
            fderiv ℝ (fun x' ↦ hessianMatrix (P.ineqCon i) x' a b) (v k).x (vdot k).x)
        have ht2 := abs_sub
          (fderiv ℝ (fun x' ↦ hessianMatrix P.obj x' a b) (v k).x (vdot k).x)
          (∑ j : Fin m, (v k).y j *
            fderiv ℝ (fun x' ↦ hessianMatrix (P.eqCon j) x' a b) (v k).x (vdot k).x)
        linarith
      rw [abs_mul]
      have hnn : 0 ≤ (Cf3 + (∑ j : Fin m, Ch3 j) * Cv + (∑ i : Fin p, Cg3 i) * Cv) *
          (Real.sqrt (n : ℝ) * C₁) := by
        have : 0 ≤ ∑ j : Fin m, Ch3 j := Finset.sum_nonneg fun j _ ↦ hCh3_0 j
        have : 0 ≤ ∑ i : Fin p, Cg3 i := Finset.sum_nonneg fun i _ ↦ hCg3_0 i
        positivity
      calc |(vdot k).x.ofLp b| * _ ≤ C₁ *
            ((Cf3 + (∑ j : Fin m, Ch3 j) * Cv + (∑ i : Fin p, Cg3 i) * Cv) *
              (Real.sqrt (n : ℝ) * C₁)) := mul_le_mul hdx hinner (abs_nonneg _) hC₁0
        _ = _ := by ring
    calc |∑ b : Fin n, _| ≤ ∑ b : Fin n, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin n, (Cf3 + (∑ j : Fin m, Ch3 j) * Cv + (∑ i : Fin p, Cg3 i) * Cv) *
            (Real.sqrt (n : ℝ) * C₁) * C₁ := Finset.sum_le_sum fun b _ ↦ hterm_le b
      _ = B3 := by simp [B3, mul_assoc]
  have heqMul : ∀ k (a : Fin n),
      |eqHessMulVec P (v k) (vdot k) a| ≤ (m : ℝ) * ((n : ℝ) * M_h2 * C₁ ^ 2) := by
    intro k a
    rw [eqHessMulVec_def]
    calc |∑ j : Fin m, (vdot k).y j * (hessianMatrix (P.eqCon j) (v k).x *ᵥ (vdot k).x.ofLp) a|
        ≤ ∑ j : Fin m, |(vdot k).y j *
            (hessianMatrix (P.eqCon j) (v k).x *ᵥ (vdot k).x.ofLp) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (n : ℝ) * M_h2 * C₁ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hy : |(vdot k).y j| ≤ C₁ :=
            le_trans (by simpa using hM₁ k (Sum.inl (Sum.inr j))) (le_max_left M₁ 0)
          have hmv : |(hessianMatrix (P.eqCon j) (v k).x *ᵥ (vdot k).x.ofLp) a| ≤
              (n : ℝ) * M_h2 * C₁ := by
            rw [Matrix.mulVec, dotProduct]
            calc |∑ b : Fin n, hessianMatrix (P.eqCon j) (v k).x a b * (vdot k).x.ofLp b|
                ≤ ∑ b : Fin n, |hessianMatrix (P.eqCon j) (v k).x a b * (vdot k).x.ofLp b| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin n, M_h2 * C₁ := Finset.sum_le_sum fun b _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hCh2_le j a b k)
                    (le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl b))) (le_max_left M₁ 0))
                    (abs_nonneg _) hMh2_0
              _ = (n : ℝ) * M_h2 * C₁ := by simp [mul_assoc]
          have := mul_le_mul hy hmv (abs_nonneg _) hC₁0
          linarith
      _ = (m : ℝ) * ((n : ℝ) * M_h2 * C₁ ^ 2) := by simp
  have hineqMul : ∀ k (a : Fin n),
      |ineqHessMulVec P (v k) (vdot k) a| ≤ (p : ℝ) * ((n : ℝ) * M_g2 * C₁ ^ 2) := by
    intro k a
    rw [ineqHessMulVec_def]
    calc |∑ i : Fin p, (vdot k).w i * (hessianMatrix (P.ineqCon i) (v k).x *ᵥ (vdot k).x.ofLp) a|
        ≤ ∑ i : Fin p, |(vdot k).w i *
            (hessianMatrix (P.ineqCon i) (v k).x *ᵥ (vdot k).x.ofLp) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin p, (n : ℝ) * M_g2 * C₁ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have hw : |(vdot k).w i| ≤ C₁ :=
            le_trans (by simpa using hM₁ k (Sum.inr (Sum.inl i))) (le_max_left M₁ 0)
          have hmv : |(hessianMatrix (P.ineqCon i) (v k).x *ᵥ (vdot k).x.ofLp) a| ≤
              (n : ℝ) * M_g2 * C₁ := by
            rw [Matrix.mulVec, dotProduct]
            calc |∑ b : Fin n, hessianMatrix (P.ineqCon i) (v k).x a b * (vdot k).x.ofLp b|
                ≤ ∑ b : Fin n, |hessianMatrix (P.ineqCon i) (v k).x a b * (vdot k).x.ofLp b| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin n, M_g2 * C₁ := Finset.sum_le_sum fun b _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hCg2_le i a b k)
                    (le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl b))) (le_max_left M₁ 0))
                    (abs_nonneg _) hMg2_0
              _ = (n : ℝ) * M_g2 * C₁ := by simp [mul_assoc]
          have := mul_le_mul hw hmv (abs_nonneg _) hC₁0
          linarith
      _ = (p : ℝ) * ((n : ℝ) * M_g2 * C₁ ^ 2) := by simp
  have heqQuad : ∀ k (j : Fin m),
      |eqHessQuad P (v k) (vdot k) j| ≤ (n : ℝ) * ((n : ℝ) * M_h2 * C₁ ^ 2) := by
    intro k j
    simp only [eqHessQuad_def, dotProduct]
    calc |∑ a : Fin n, (vdot k).x.ofLp a *
            (hessianMatrix (P.eqCon j) (v k).x *ᵥ (vdot k).x.ofLp) a|
        ≤ ∑ a : Fin n, |(vdot k).x.ofLp a *
            (hessianMatrix (P.eqCon j) (v k).x *ᵥ (vdot k).x.ofLp) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin n, (n : ℝ) * M_h2 * C₁ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul]
          have hx : |(vdot k).x.ofLp a| ≤ C₁ :=
            le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl a))) (le_max_left M₁ 0)
          have hmv : |(hessianMatrix (P.eqCon j) (v k).x *ᵥ (vdot k).x.ofLp) a| ≤
              (n : ℝ) * M_h2 * C₁ := by
            rw [Matrix.mulVec, dotProduct]
            calc |∑ b : Fin n, hessianMatrix (P.eqCon j) (v k).x a b * (vdot k).x.ofLp b|
                ≤ ∑ b : Fin n, |hessianMatrix (P.eqCon j) (v k).x a b * (vdot k).x.ofLp b| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin n, M_h2 * C₁ := Finset.sum_le_sum fun b _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hCh2_le j a b k)
                    (le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl b))) (le_max_left M₁ 0))
                    (abs_nonneg _) hMh2_0
              _ = (n : ℝ) * M_h2 * C₁ := by simp [mul_assoc]
          have := mul_le_mul hx hmv (abs_nonneg _) hC₁0
          linarith
      _ = (n : ℝ) * ((n : ℝ) * M_h2 * C₁ ^ 2) := by simp
  have hineqQuad : ∀ k (i : Fin p),
      |ineqHessQuad P (v k) (vdot k) i| ≤ (n : ℝ) * ((n : ℝ) * M_g2 * C₁ ^ 2) := by
    intro k i
    simp only [ineqHessQuad_def, dotProduct]
    calc |∑ a : Fin n, (vdot k).x.ofLp a *
            (hessianMatrix (P.ineqCon i) (v k).x *ᵥ (vdot k).x.ofLp) a|
        ≤ ∑ a : Fin n, |(vdot k).x.ofLp a *
            (hessianMatrix (P.ineqCon i) (v k).x *ᵥ (vdot k).x.ofLp) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin n, (n : ℝ) * M_g2 * C₁ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul]
          have hx : |(vdot k).x.ofLp a| ≤ C₁ :=
            le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl a))) (le_max_left M₁ 0)
          have hmv : |(hessianMatrix (P.ineqCon i) (v k).x *ᵥ (vdot k).x.ofLp) a| ≤
              (n : ℝ) * M_g2 * C₁ := by
            rw [Matrix.mulVec, dotProduct]
            calc |∑ b : Fin n, hessianMatrix (P.ineqCon i) (v k).x a b * (vdot k).x.ofLp b|
                ≤ ∑ b : Fin n, |hessianMatrix (P.ineqCon i) (v k).x a b * (vdot k).x.ofLp b| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin n, M_g2 * C₁ := Finset.sum_le_sum fun b _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hCg2_le i a b k)
                    (le_trans (by simpa using hM₁ k (Sum.inl (Sum.inl b))) (le_max_left M₁ 0))
                    (abs_nonneg _) hMg2_0
              _ = (n : ℝ) * M_g2 * C₁ := by simp [mul_assoc]
          have := mul_le_mul hx hmv (abs_nonneg _) hC₁0
          linarith
      _ = (n : ℝ) * ((n : ℝ) * M_g2 * C₁ ^ 2) := by simp
  let T1 : ℝ := 2 * (m : ℝ) * ((n : ℝ) * M_h2 * C₁ ^ 2)
  let T2 : ℝ := 2 * (p : ℝ) * ((n : ℝ) * M_g2 * C₁ ^ 2)
  let T3 : ℝ := (n : ℝ) * ((n : ℝ) * M_h2 * C₁ ^ 2)
  let T4 : ℝ := (n : ℝ) * ((n : ℝ) * M_g2 * C₁ ^ 2)
  let T5 : ℝ := 2 * C₁ ^ 2
  have hT1 : 0 ≤ T1 := by positivity
  have hT2 : 0 ≤ T2 := by positivity
  have hT3 : 0 ≤ T3 := by positivity
  have hT4 : 0 ≤ T4 := by positivity
  have hT5 : 0 ≤ T5 := by positivity
  let B_all : ℝ := B3 + T1 + T2 + T3 + T4 + T5
  have hBall_nn : 0 ≤ B_all := by linarith
  refine ⟨B_all, fun k a ↦ ?_⟩
  have hzs_b : ∀ i, |-2 * (vdot k).z i * (vdot k).s i| ≤ T5 := fun i ↦ by
    have hz : |(vdot k).z i| ≤ C₁ :=
      le_trans (by simpa using hM₁ k (Sum.inr (Sum.inr (Sum.inr i)))) (le_max_left M₁ 0)
    have hs : |(vdot k).s i| ≤ C₁ :=
      le_trans (by simpa using hM₁ k (Sum.inr (Sum.inr (Sum.inl i)))) (le_max_left M₁ 0)
    calc |-2 * (vdot k).z i * (vdot k).s i|
        = 2 * (|(vdot k).z i| * |(vdot k).s i|) := by simp [abs_mul, mul_assoc]
      _ ≤ 2 * (C₁ * C₁) := mul_le_mul_of_nonneg_left (mul_le_mul hz hs (abs_nonneg _) hC₁0)
          (by norm_num)
      _ = T5 := by dsimp only [T5]; ring
  cases alg <;> rcases a with (a | j) | (i | (i | i)) <;>
    simp only [secondOrderRHS_def, secondOrderRHSExact_def, secondOrderRHSApprox_def,
      Sum.elim_inl, Sum.elim_inr, abs_neg, abs_zero]
  · have h1 := abs_add_le
      (-(lagThirdDerivVec P (v k) (vdot k) a) + 2 * eqHessMulVec P (v k) (vdot k) a)
      (2 * ineqHessMulVec P (v k) (vdot k) a)
    have h2 := abs_add_le
      (-(lagThirdDerivVec P (v k) (vdot k) a)) (2 * eqHessMulVec P (v k) (vdot k) a)
    simp only [abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h1 h2
    have := hlag3 k a; have := heqMul k a; have := hineqMul k a
    dsimp only [B_all, T1, T2] at *; linarith
  · have := heqQuad k j; dsimp only [B_all, T3] at *; linarith
  · have := hineqQuad k i; dsimp only [B_all, T4] at *; linarith
  · exact hBall_nn
  · have := hzs_b i; dsimp only [B_all] at *; linarith
  · have h1 := abs_add_le
      (-(lagThirdDerivVec P (v k) (vdot k) a) + 2 * eqHessMulVec P (v k) (vdot k) a)
      (2 * ineqHessMulVec P (v k) (vdot k) a)
    have h2 := abs_add_le
      (-(lagThirdDerivVec P (v k) (vdot k) a)) (2 * eqHessMulVec P (v k) (vdot k) a)
    simp only [abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h1 h2
    have := hlag3 k a; have := heqMul k a; have := hineqMul k a
    dsimp only [B_all, T1, T2] at *; linarith
  · have := heqQuad k j; dsimp only [B_all, T3] at *; linarith
  · have := hineqQuad k i; dsimp only [B_all, T4] at *; linarith
  · exact hBall_nn
  · have := hzs_b i; dsimp only [B_all] at *; linarith
  · have h1 : |2 * (ineqHessMulVec P (v k) (vdot k) a + eqHessMulVec P (v k) (vdot k) a)| ≤
        2 * |ineqHessMulVec P (v k) (vdot k) a| + 2 * |eqHessMulVec P (v k) (vdot k) a| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith [abs_add_le (ineqHessMulVec P (v k) (vdot k) a) (eqHessMulVec P (v k) (vdot k) a)]
    have := heqMul k a; have := hineqMul k a
    dsimp only [B_all, T1, T2] at *; linarith
  · have := heqQuad k j; dsimp only [B_all, T3] at *; linarith
  · have := hineqQuad k i; dsimp only [B_all, T4] at *; linarith
  · exact hBall_nn
  · have := hzs_b i; dsimp only [B_all] at *; linarith

/-- Single-step state transition relation from `(v, vdot, vddot, α)` to `v_next` for each
algorithm variant: Algorithm 1 takes the elliptic arc point `v(α)` directly, while Algorithms 2
and 3 also permit post-arc updates (such as least-squares updates of `y`) preserving `w = z`,
positivity, non-increasing merit, and the wide-neighborhood complementarity bound. -/
def AlgoNextState {n m p : ℕ} [NeZero p] (alg : AlgoVariant) (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) (v_next : State n m p) : Prop :=
  let v_arc := arcEval v vdot vddot α
  match alg with
  | .algo1 => v_next = v_arc
  | .algo2 | .algo3 =>
      v_next.w = v_next.z ∧
      IsStrictlyPositive v_next ∧
      merit P v_next ≤ merit P v_arc ∧
      (1 / 2 : ℝ) * minCompl v₀ * (merit P v_next / merit P v₀) ≤ minCompl v_next

theorem algoNextState_def {n m p : ℕ} [NeZero p] (alg : AlgoVariant) (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) (v_next : State n m p) :
    AlgoNextState alg P v₀ v vdot vddot α v_next =
      let v_arc := arcEval v vdot vddot α
      match alg with
      | .algo1 => v_next = v_arc
      | .algo2 | .algo3 =>
          v_next.w = v_next.z ∧
          IsStrictlyPositive v_next ∧
          merit P v_next ≤ merit P v_arc ∧
          (1 / 2 : ℝ) * minCompl v₀ * (merit P v_next / merit P v₀) ≤ minCompl v_next := by
  rfl

@[simp] theorem algoNextState_algo1 {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) (v_next : State n m p) :
    AlgoNextState .algo1 P v₀ v vdot vddot α v_next ↔
      v_next = arcEval v vdot vddot α := by
  rfl

theorem algoNextState_algo2 {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) (v_next : State n m p) :
    AlgoNextState .algo2 P v₀ v vdot vddot α v_next ↔
      v_next.w = v_next.z ∧
      IsStrictlyPositive v_next ∧
      merit P v_next ≤ merit P (arcEval v vdot vddot α) ∧
      (1 / 2 : ℝ) * minCompl v₀ * (merit P v_next / merit P v₀) ≤ minCompl v_next := by
  rfl

theorem algoNextState_algo3 {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) (v_next : State n m p) :
    AlgoNextState .algo3 P v₀ v vdot vddot α v_next ↔
      v_next.w = v_next.z ∧
      IsStrictlyPositive v_next ∧
      merit P v_next ≤ merit P (arcEval v vdot vddot α) ∧
      (1 / 2 : ℝ) * minCompl v₀ * (merit P v_next / merit P v₀) ≤ minCompl v_next := by
  rfl

/-- Accepting an elliptic-arc step directly yields a valid `AlgoNextState` transition for
all three algorithm variants. -/
theorem algoNextState_of_arcEval {n m p : ℕ} [NeZero p] (alg : AlgoVariant) (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) {δ₁ ρ σ α : ℝ}
    (hv : IsStrictlyPositive v) (hwz : v.w = v.z)
    (h1 : FirstOrderSystem P v σ vdot) (h2 : SecondOrderSystem alg P v vdot vddot)
    (hδ₁ : 0 < δ₁) (hacc : ArcStepAccepted P v₀ v vdot vddot δ₁ ρ σ α) :
    AlgoNextState alg P v₀ v vdot vddot α (arcEval v vdot vddot α) := by
  have hacc' := (arcStepAccepted_iff P v₀ v vdot vddot δ₁ ρ σ α).mp hacc
  have hv' := (isStrictlyPositive_iff v).mp hv
  have hwz_arc : (arcEval v vdot vddot α).w = (arcEval v vdot vddot α).z :=
    arcEval_w_eq_z hwz h1 h2 α
  have hpos_arc : IsStrictlyPositive (arcEval v vdot vddot α) := by
    rw [isStrictlyPositive_iff]
    exact ⟨fun i ↦ lt_of_lt_of_le (mul_pos hδ₁ (hv'.1 i)) (hacc'.1 i).1,
      fun i ↦ lt_of_lt_of_le (mul_pos hδ₁ (hv'.2.1 i)) (hacc'.1 i).2.1,
      fun i ↦ lt_of_lt_of_le (mul_pos hδ₁ (hv'.2.2 i)) (hacc'.1 i).2.2⟩
  have hmin_arc : (1 / 2 : ℝ) * minCompl v₀ *
      (merit P (arcEval v vdot vddot α) / merit P v₀) ≤
      minCompl (arcEval v vdot vddot α) := by
    have hhat := hacc'.2.2.2
    rwa [hatMeasure_def, sub_nonneg] at hhat
  cases alg with
  | algo1 => rfl
  | algo2 => rw [algoNextState_algo2]; exact ⟨hwz_arc, hpos_arc, le_rfl, hmin_arc⟩
  | algo3 => rw [algoNextState_algo3]; exact ⟨hwz_arc, hpos_arc, le_rfl, hmin_arc⟩

/-- For Algorithms 2 and 3, updating only the equality multiplier `y` along an accepted elliptic
arc point without increasing the first KKT block residual norm yields a valid `AlgoNextState`
transition. -/
theorem algoNextState_of_leastSquares_y {n m p : ℕ} [NeZero p] (alg : AlgoVariant)
    (halg : alg = .algo2 ∨ alg = .algo3) (P : NLP n m p)
    (v₀ v vdot vddot : State n m p) (α : ℝ) (y_new : Fin m → ℝ)
    (hwz : (arcEval v vdot vddot α).w = (arcEval v vdot vddot α).z)
    (hpos : IsStrictlyPositive (arcEval v vdot vddot α))
    (hφ₀ : 0 < merit P v₀)
    (hhat : 0 ≤ hatMeasure P v₀ v vdot vddot α)
    (hgrad : ∑ i : Fin n, (lagGradX P { arcEval v vdot vddot α with y := y_new } i) ^ 2 ≤
      ∑ i : Fin n, (lagGradX P (arcEval v vdot vddot α) i) ^ 2) :
    AlgoNextState alg P v₀ v vdot vddot α { arcEval v vdot vddot α with y := y_new } := by
  let v_arc := arcEval v vdot vddot α
  have hmerit : merit P { v_arc with y := y_new } ≤ merit P v_arc :=
    merit_le_of_leastSquares_y P v_arc y_new hgrad
  have hpos' : IsStrictlyPositive { v_arc with y := y_new } :=
    (isStrictlyPositive_with_y_iff v_arc y_new).mpr hpos
  have hwz' : ({ v_arc with y := y_new } : State n m p).w =
      ({ v_arc with y := y_new } : State n m p).z := hwz
  have hmin : (1 / 2 : ℝ) * minCompl v₀ * (merit P { v_arc with y := y_new } / merit P v₀) ≤
      minCompl { v_arc with y := y_new } := by
    rw [minCompl_with_y v_arc y_new]
    rw [hatMeasure_def, sub_nonneg] at hhat
    by_cases h0 : 0 ≤ minCompl v₀
    · have hdiv : merit P { v_arc with y := y_new } / merit P v₀ ≤ merit P v_arc / merit P v₀ :=
        div_le_div_of_nonneg_right hmerit (le_of_lt hφ₀)
      have hmul : (1 / 2 : ℝ) * minCompl v₀ * (merit P { v_arc with y := y_new } / merit P v₀) ≤
          (1 / 2 : ℝ) * minCompl v₀ * (merit P v_arc / merit P v₀) :=
        mul_le_mul_of_nonneg_left hdiv (by linarith)
      exact le_trans hmul hhat
    · push Not at h0
      have hdiv_nn : 0 ≤ merit P { v_arc with y := y_new } / merit P v₀ :=
        div_nonneg (merit_nonneg P _) (le_of_lt hφ₀)
      have hlhs_le : (1 / 2 : ℝ) * minCompl v₀ * (merit P { v_arc with y := y_new } / merit P v₀) ≤
          0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hdiv_nn
      exact le_trans hlhs_le (le_of_lt (minCompl_pos hpos))
  rcases halg with rfl | rfl
  · rw [algoNextState_algo2]; exact ⟨hwz', hpos', hmerit, hmin⟩
  · rw [algoNextState_algo3]; exact ⟨hwz', hpos', hmerit, hmin⟩

theorem AlgoNextState.merit_le_arcEval {n m p : ℕ} [NeZero p] {alg : AlgoVariant}
    {P : NLP n m p} {v₀ v vdot vddot v_next : State n m p} {α : ℝ}
    (hnext : AlgoNextState alg P v₀ v vdot vddot α v_next) :
    merit P v_next ≤ merit P (arcEval v vdot vddot α) := by
  cases alg with
  | algo1 => rw [algoNextState_algo1] at hnext; rw [hnext]
  | algo2 => rw [algoNextState_algo2] at hnext; exact hnext.2.2.1
  | algo3 => rw [algoNextState_algo3] at hnext; exact hnext.2.2.1

theorem AlgoNextState.w_eq_z {n m p : ℕ} [NeZero p] {alg : AlgoVariant}
    {P : NLP n m p} {v₀ v vdot vddot v_next : State n m p} {σ α : ℝ}
    (hwz : v.w = v.z) (h1 : FirstOrderSystem P v σ vdot)
    (h2 : SecondOrderSystem alg P v vdot vddot)
    (hnext : AlgoNextState alg P v₀ v vdot vddot α v_next) :
    v_next.w = v_next.z := by
  cases alg with
  | algo1 =>
    rw [algoNextState_algo1] at hnext
    rw [hnext]
    exact arcEval_w_eq_z hwz h1 h2 α
  | algo2 => rw [algoNextState_algo2] at hnext; exact hnext.1
  | algo3 => rw [algoNextState_algo3] at hnext; exact hnext.1

theorem AlgoNextState.mem_omegaSet {n m p : ℕ} [NeZero p] {alg : AlgoVariant}
    {P : NLP n m p} {v₀ v vdot vddot v_next : State n m p} {ε δ₁ ρ σ α : ℝ}
    (hv_pos : IsStrictlyPositive v) (hv_le : merit P v ≤ merit P v₀)
    (hδ₁ : 0 < δ₁) (hρ : 0 < ρ) (hσ : σ < 1) (hα : α ∈ Set.Ioc (0 : ℝ) (Real.pi / 2))
    (hacc : ArcStepAccepted P v₀ v vdot vddot δ₁ ρ σ α)
    (hnext : AlgoNextState alg P v₀ v vdot vddot α v_next)
    (hε : ε ≤ merit P v_next) :
    v_next ∈ omegaSet P v₀ ε := by
  rw [mem_omegaSet_iff]
  have hacc' := (arcStepAccepted_iff P v₀ v vdot vddot δ₁ ρ σ α).mp hacc
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hα.1) (by linarith [hα.2, Real.pi_pos])
  have h1σ : 0 < 1 - σ := by linarith
  have hfac : 1 - 2 * ρ * (1 - σ) * Real.sin α ≤ 1 := by
    have : 0 ≤ 2 * ρ * (1 - σ) * Real.sin α := by positivity
    linarith
  have harc_le : merit P (arcEval v vdot vddot α) ≤ merit P v :=
    le_trans hacc'.2.2.1.2 (by
      calc merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α)
          ≤ merit P v * 1 := mul_le_mul_of_nonneg_left hfac (merit_nonneg P v)
        _ = merit P v := mul_one _)
  have hle0 : merit P v_next ≤ merit P v₀ :=
    le_trans hnext.merit_le_arcEval (le_trans harc_le hv_le)
  cases alg with
  | algo1 =>
    rw [algoNextState_algo1] at hnext
    subst hnext
    have hv' := (isStrictlyPositive_iff v).mp hv_pos
    have hpos_arc : IsStrictlyPositive (arcEval v vdot vddot α) := by
      rw [isStrictlyPositive_iff]
      exact ⟨fun i ↦ lt_of_lt_of_le (mul_pos hδ₁ (hv'.1 i)) (hacc'.1 i).1,
        fun i ↦ lt_of_lt_of_le (mul_pos hδ₁ (hv'.2.1 i)) (hacc'.1 i).2.1,
        fun i ↦ lt_of_lt_of_le (mul_pos hδ₁ (hv'.2.2 i)) (hacc'.1 i).2.2⟩
    have hmin_arc : (1 / 2 : ℝ) * minCompl v₀ *
        (merit P (arcEval v vdot vddot α) / merit P v₀) ≤
        minCompl (arcEval v vdot vddot α) := by
      have hhat := hacc'.2.2.2
      rwa [hatMeasure_def, sub_nonneg] at hhat
    exact ⟨hpos_arc, hε, hle0, hmin_arc⟩
  | algo2 =>
    rw [algoNextState_algo2] at hnext
    exact ⟨hnext.2.1, hε, hle0, hnext.2.2.2⟩
  | algo3 =>
    rw [algoNextState_algo3] at hnext
    exact ⟨hnext.2.1, hε, hle0, hnext.2.2.2⟩

/-- End-to-end global convergence theorem for all three arc-search interior-point algorithms:
under `C³` smoothness, Assumptions `(B1)`–`(B4)`, initial conditions `v 0 = v₀` and `v₀.w = v₀.z`,
and the step-size and iterate-transition rules, `v^k ∈ Ω(ε)` and `w^k = z^k` hold inductively
prior to termination, the merit function contracts at a uniform geometric rate `r ∈ (0, 1)`, and
`φ(v^K) ≤ ε` is reached in finitely many iterations. -/
theorem global_convergence_algorithms {n m p : ℕ} [NeZero p] (alg : AlgoVariant) (P : NLP n m p)
    (v₀ : State n m p) (v vdot vddot : ℕ → State n m p) (σ α : ℕ → ℝ)
    {ε δ₁ ρ σ_max : ℝ}
    (hf : ContDiff ℝ 3 P.obj)
    (hEq : ∀ j, ContDiff ℝ 3 (P.eqCon j))
    (hIneq : ∀ i, ContDiff ℝ 3 (P.ineqCon i))
    (hv₀ : IsStrictlyPositive v₀) (hφ₀ : 0 < merit P v₀) (hε : 0 < ε)
    (hδ₁ : δ₁ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ_max : σ_max ∈ Set.Ico (0 : ℝ) 1)
    (hσ_bounds : ∀ k, 0 ≤ σ k ∧ σ k ≤ σ_max)
    (hB1 : AssumptionB1 v)
    (hB2 : AssumptionB2LimitLICQ P v)
    (hL : ∀ k, IsUnit (schurMatrixL P (v k)))
    (hLinv : ∃ M_Linv, ∀ k i j, |((schurMatrixL P (v k))⁻¹) i j| ≤ M_Linv)
    (hH : ∀ k, IsUnit (schurMatrixH P (v k)))
    (hHinv : ∃ M_Hinv, ∀ k i j, |((schurMatrixH P (v k))⁻¹) i j| ≤ M_Hinv)
    (hB4 : AssumptionB4 P v vdot vddot)
    (hv_init : v 0 = v₀)
    (hwz₀ : v₀.w = v₀.z)
    (hs_le_g : ∀ k, (∀ j ≤ k, ε < merit P (v j)) → ∀ i, (v k).s i ≤ P.ineqCon i (v k).x)
    (hSys : ∀ k, (∀ j ≤ k, ε < merit P (v j)) →
      FirstOrderSystem P (v k) (σ k) (vdot k) ∧
      SecondOrderSystem alg P (v k) (vdot k) (vddot k))
    (hStepRule : ∀ k, (∀ j ≤ k, ε < merit P (v j)) →
      (∀ α_s ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        (∀ β ∈ Set.Ioc (0 : ℝ) α_s,
          ArcStepAccepted P v₀ (v k) (vdot k) (vddot k) δ₁ ρ (σ k) β) → α_s ≤ α k) ∧
      α k ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
      ArcStepAccepted P v₀ (v k) (vdot k) (vddot k) δ₁ ρ (σ k) (α k) ∧
      AlgoNextState alg P v₀ (v k) (vdot k) (vddot k) (α k) (v (k + 1))) :
    (∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k, (∀ j ≤ k, ε < merit P (v j)) → merit P (v (k + 1)) ≤ r * merit P (v k)) ∧
    (∃ K : ℕ, merit P (v K) ≤ ε) := by
  have hInvar : ∀ k, (∀ j ≤ k, ε < merit P (v j)) →
      v k ∈ omegaSet P v₀ ε ∧ (v k).w = (v k).z := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : ε < merit P v₀ := by simpa [hv_init] using hk 0 le_rfl
      exact ⟨by simpa [hv_init] using init_mem_omegaSet P hv₀ hε (le_of_lt h0),
        by simpa [hv_init] using hwz₀⟩
    | succ k ih =>
      intro hk1
      have hk : ∀ j ≤ k, ε < merit P (v j) := fun j hj ↦ hk1 j (Nat.le_succ_of_le hj)
      obtain ⟨hΩk, hwzk⟩ := ih hk
      have hΩk' := (mem_omegaSet_iff P v₀ ε (v k)).mp hΩk
      obtain ⟨h1k, h2k⟩ := hSys k hk
      obtain ⟨_, hαk_mem, hacc_k, hnext_k⟩ := hStepRule k hk
      have hσ_lt : σ k < 1 := lt_of_le_of_lt (hσ_bounds k).2 hσ_max.2
      exact ⟨hnext_k.mem_omegaSet hΩk'.1 hΩk'.2.2.1 hδ₁.1 hρ.1 hσ_lt hαk_mem hacc_k
          (le_of_lt (hk1 (k + 1) le_rfl)),
        hnext_k.w_eq_z hwzk h1k h2k⟩
  have hterm : ∃ K : ℕ, merit P (v K) ≤ ε := by
    by_contra hinf
    push Not at hinf
    have hΩ : ∀ k, v k ∈ omegaSet P v₀ ε := fun k ↦ (hInvar k (fun j _ ↦ hinf j)).1
    have hwz : ∀ k, (v k).w = (v k).z := fun k ↦ (hInvar k (fun j _ ↦ hinf j)).2
    have hs_le_g' : ∀ k i, (v k).s i ≤ P.ineqCon i (v k).x :=
      fun k ↦ hs_le_g k (fun j _ ↦ hinf j)
    have h1 : ∀ k, FirstOrderSystem P (v k) (σ k) (vdot k) :=
      fun k ↦ (hSys k (fun j _ ↦ hinf j)).1
    have h2 : ∀ k, SecondOrderSystem alg P (v k) (vdot k) (vddot k) :=
      fun k ↦ (hSys k (fun j _ ↦ hinf j)).2
    have hContF : Continuous (∇ P.obj) :=
      continuous_gradient_of_contDiff2 (hf.of_le (by norm_num))
    have hContH : ∀ j, Continuous (∇ (P.eqCon j)) :=
      fun j ↦ continuous_gradient_of_contDiff2 ((hEq j).of_le (by norm_num))
    have hContG : ∀ i, Continuous (∇ (P.ineqCon i)) :=
      fun i ↦ continuous_gradient_of_contDiff2 ((hIneq i).of_le (by norm_num))
    have hContGVal : ∀ i, Continuous (P.ineqCon i) := fun i ↦ (hIneq i).continuous
    obtain ⟨M_v, hMv_pos, ζ₀, hζ₀_pos, hMv, hlow⟩ :=
      iterates_bounded_and_bounded_below P v v₀ ε hε hφ₀ hv₀ hΩ hB1 hB2
        hContF hContH hContG hContGVal hwz
    obtain ⟨M_x, hMx⟩ := (assumptionB1_iff v).mp hB1
    let R_x : ℝ := max M_x 0
    have hx_mem : ∀ k, (v k).x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hMx k) (le_max_left M_x 0)
    have hCh_ex : ∀ j : Fin m, ∃ C ≥ 0,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x, ‖∇ (P.eqCon j) x‖ ≤ C :=
      fun j ↦ exists_bound_closedBall (hContH j) R_x
    choose Ch hCh0 hCh using hCh_ex
    have hCg_ex : ∀ i : Fin p, ∃ C ≥ 0,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x, ‖∇ (P.ineqCon i) x‖ ≤ C :=
      fun i ↦ exists_bound_closedBall (hContG i) R_x
    choose Cg hCg0 hCg using hCg_ex
    let M_h : ℝ := ∑ j : Fin m, Ch j
    let M_g : ℝ := ∑ i : Fin p, Cg i
    have hMh : ∀ k i j, |eqJac P (v k).x i j| ≤ M_h := fun k i j ↦ by
      rw [eqJac_apply]
      have hcoord : |(∇ (P.eqCon j) (v k).x).ofLp i| ≤ ‖∇ (P.eqCon j) (v k).x‖ := by
        have hsq : ((∇ (P.eqCon j) (v k).x).ofLp i) ^ 2 ≤ ‖∇ (P.eqCon j) (v k).x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Real.norm_eq_abs, sq_abs] using
            Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖(∇ (P.eqCon j) (v k).x).ofLp r‖)
              (Finset.mem_univ i)
        nlinarith [norm_nonneg (∇ (P.eqCon j) (v k).x), sq_abs ((∇ (P.eqCon j) (v k).x).ofLp i),
          abs_nonneg ((∇ (P.eqCon j) (v k).x).ofLp i)]
      exact le_trans (le_trans hcoord (hCh j (v k).x (hx_mem k)))
        (Finset.single_le_sum (fun r _ ↦ hCh0 r) (Finset.mem_univ j))
    have hMg : ∀ k i j, |ineqJac P (v k).x i j| ≤ M_g := fun k i j ↦ by
      rw [ineqJac_apply]
      have hcoord : |(∇ (P.ineqCon j) (v k).x).ofLp i| ≤ ‖∇ (P.ineqCon j) (v k).x‖ := by
        have hsq : ((∇ (P.ineqCon j) (v k).x).ofLp i) ^ 2 ≤ ‖∇ (P.ineqCon j) (v k).x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Real.norm_eq_abs, sq_abs] using
            Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖(∇ (P.ineqCon j) (v k).x).ofLp r‖)
              (Finset.mem_univ i)
        nlinarith [norm_nonneg (∇ (P.ineqCon j) (v k).x),
          sq_abs ((∇ (P.ineqCon j) (v k).x).ofLp i), abs_nonneg ((∇ (P.ineqCon j) (v k).x).ofLp i)]
      exact le_trans (le_trans hcoord (hCg j (v k).x (hx_mem k)))
        (Finset.single_le_sum (fun r _ ↦ hCg0 r) (Finset.mem_univ j))
    obtain ⟨M_Linv, hLinv⟩ := hLinv
    obtain ⟨M_Hinv, hHinv⟩ := hHinv
    obtain ⟨M_inv, hMinv0, hJinv⟩ := kktJacobian_inv_bounded P v hζ₀_pos
      (fun k i ↦ (hlow k i).2.1) (fun k i ↦ by simpa using hMv k (Sum.inr (Sum.inr (Sum.inr i))))
      hL hH hMh hMg hLinv hHinv
    have hJ : ∀ k, IsUnit (kktJacobian P (v k)) := fun k ↦
      isUnit_kktJacobian_of_schur P (v k)
        (fun i ↦ ne_of_gt (lt_of_lt_of_le hζ₀_pos (hlow k i).2.1)) (hL k) (hH k)
    have hk_bound : ∀ k a, |kktMap P (v k) a| ≤ Real.sqrt (merit P v₀) := fun k a ↦
      le_trans (abs_kktMap_le_sqrt_merit P (v k) a)
        (Real.sqrt_le_sqrt ((mem_omegaSet_iff P v₀ ε (v k)).mp (hΩ k)).2.2.1)
    have hσ_abs : ∀ k, |σ k| ≤ 1 := fun k ↦ by
      rw [abs_of_nonneg (hσ_bounds k).1]
      exact le_of_lt (lt_of_le_of_lt (hσ_bounds k).2 hσ_max.2)
    have hμ_abs : ∀ k, |dualMeasure (v k)| ≤ M_v ^ 2 := fun k ↦ by
      rw [dualMeasure_def, abs_div, abs_of_pos (a := (p : ℝ)) (Nat.cast_pos.mpr (NeZero.pos p)),
        div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))]
      calc |(v k).z ⬝ᵥ (v k).s| ≤ ∑ i : Fin p, |(v k).z i * (v k).s i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin p, M_v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul
              (by simpa using hMv k (Sum.inr (Sum.inr (Sum.inr i))))
              (by simpa using hMv k (Sum.inr (Sum.inr (Sum.inl i))))
              (abs_nonneg _) (le_of_lt hMv_pos)
        _ = M_v ^ 2 * (p : ℝ) := by simp [mul_comm]
    have hM₁_ex : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ k a, |stateToVec (vdot k) a| ≤ M₁ := by
      let M_rhs1 : ℝ := Real.sqrt (merit P v₀) + M_v ^ 2
      have hMrhs1_0 : 0 ≤ M_rhs1 := by positivity
      refine ⟨(Fintype.card (BlockIdx n m p) : ℝ) * M_inv * M_rhs1, by positivity, fun k a ↦ ?_⟩
      rw [firstOrder_eq_inv_mulVec (hJ k) (h1 k), Matrix.mulVec, dotProduct]
      calc
        |∑ b : BlockIdx n m p, ((kktJacobian P (v k))⁻¹) a b * firstOrderRHS P (v k) (σ k) b|
            ≤ ∑ b : BlockIdx n m p,
                |((kktJacobian P (v k))⁻¹) a b * firstOrderRHS P (v k) (σ k) b| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : BlockIdx n m p, M_inv * M_rhs1 := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              rw [abs_mul]
              have hcb : |centeringVec n m p b| ≤ 1 := by
                rcases b with (i | j) | (i | (i | i)) <;> simp
              have hrhs1 : |firstOrderRHS P (v k) (σ k) b| ≤ M_rhs1 := by
                rw [firstOrderRHS_def]
                calc
                  |kktMap P (v k) b - σ k * dualMeasure (v k) * centeringVec n m p b|
                      ≤ |kktMap P (v k) b| +
                          |σ k * dualMeasure (v k) * centeringVec n m p b| := abs_sub _ _
                  _ = |kktMap P (v k) b| +
                          |σ k| * |dualMeasure (v k)| * |centeringVec n m p b| := by
                        simp [abs_mul]
                  _ ≤ Real.sqrt (merit P v₀) + 1 * M_v ^ 2 * 1 := by
                        refine add_le_add (hk_bound k b) ?_
                        have hprod : |σ k| * |dualMeasure (v k)| ≤ 1 * M_v ^ 2 :=
                          mul_le_mul (hσ_abs k) (hμ_abs k) (abs_nonneg _) zero_le_one
                        exact mul_le_mul hprod hcb (abs_nonneg _) (by positivity)
                  _ = M_rhs1 := by simp [M_rhs1]
              exact mul_le_mul (hJinv k a b) hrhs1 (abs_nonneg _) hMinv0
        _ = (Fintype.card (BlockIdx n m p) : ℝ) * M_inv * M_rhs1 := by simp [mul_assoc]
    obtain ⟨M₁, _, hM₁⟩ := hM₁_ex
    obtain ⟨M_rhs2, hrhs2⟩ :=
      secondOrderRHS_bounded_of_contDiff alg P v vdot hf hEq hIneq hMx hMv hM₁
    obtain ⟨⟨M₁', _, hM₁'⟩, ⟨M₂, _, hM₂⟩⟩ :=
      firstOrder_and_secondOrder_bounded alg P v vdot vddot σ hJ hJinv h1 h2
        hk_bound hσ_abs hμ_abs hrhs2
    obtain ⟨α_star, hα_pos, hα_pi, hacc⟩ :=
      exists_uniform_stepSize alg P v₀ v vdot vddot σ hv₀ hφ₀ hε hδ₁ hρ
        (fun k ↦ (hσ_bounds k).1) (fun k ↦ (hσ_bounds k).2) hσ_max.2 hΩ hB1
        hζ₀_pos hlow hs_le_g' hM₁' hM₂ h1 h2 hContGVal
        (fun k ↦ (hf.of_le (by norm_num)).contDiffAt)
        (fun k j ↦ ((hEq j).of_le (by norm_num)).contDiffAt)
        (fun k i ↦ ((hIneq i).of_le (by norm_num)).contDiffAt) hB4
    have hconv := global_convergence_of_stepSize_lower_bound P v σ α hε hρ hσ_max
      ⟨hα_pos, hα_pi⟩ fun k hk ↦ by
        obtain ⟨hmax, hαk_mem, hαk_acc, hnext⟩ := hStepRule k hk
        have hge : α_star ≤ α k := hmax α_star ⟨hα_pos, hα_pi⟩ (hacc k)
        have hdec := ((arcStepAccepted_iff P v₀ (v k) (vdot k) (vddot k) δ₁ ρ (σ k)
          (α k)).mp hαk_acc).2.2.1.2
        exact ⟨⟨hge, hαk_mem.2⟩, (hσ_bounds k).2, le_trans hnext.merit_le_arcEval hdec⟩
    obtain ⟨K, hK⟩ := hconv.2.2.2
    exact not_lt_of_ge hK (hinf K)
  refine ⟨?_, hterm⟩
  obtain ⟨K, hK⟩ := hterm
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun k hk ↦ ?_⟩
    exact absurd (hk 0 (Nat.zero_le k)) (not_lt_of_ge hK)
  · classical
    have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)⟩
    let α_eff : ℕ → ℝ := fun k ↦ if ∀ j ≤ k, ε < merit P (v j) then α k else Real.pi / 2
    let α_min : ℝ := (Finset.range K).inf' hne α_eff
    have hα_min_pos : 0 < α_min := by
      rw [Finset.lt_inf'_iff]
      intro k _
      dsimp only [α_eff]
      split_ifs with h
      · exact (hStepRule k h).2.1.1
      · positivity
    have hα_min_pi : α_min ≤ Real.pi / 2 := by
      have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)
      refine le_trans (Finset.inf'_le α_eff h0) ?_
      dsimp only [α_eff]
      split_ifs with h
      · exact (hStepRule 0 h).2.1.2
      · exact le_rfl
    have hconv := global_convergence_of_stepSize_lower_bound P v σ α hε hρ hσ_max
      ⟨hα_min_pos, hα_min_pi⟩ fun k hk ↦ by
        have hk_lt : k < K := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge hK (hk K hge)
        have hmem : k ∈ Finset.range K := Finset.mem_range.mpr hk_lt
        have hle : α_min ≤ α k := by
          have h1 : α_min ≤ α_eff k := Finset.inf'_le α_eff hmem
          have h2 : α_eff k = α k := by
            dsimp only [α_eff]
            split_ifs
            rfl
          exact h2 ▸ h1
        obtain ⟨_, hαk_mem, hαk_acc, hnext⟩ := hStepRule k hk
        have hdec := ((arcStepAccepted_iff P v₀ (v k) (vdot k) (vddot k) δ₁ ρ (σ k)
          (α k)).mp hαk_acc).2.2.1.2
        exact ⟨⟨hle, hαk_mem.2⟩, (hσ_bounds k).2, le_trans hnext.merit_le_arcEval hdec⟩
    exact ⟨1 - 2 * ρ * (1 - σ_max) * Real.sin α_min, hconv.1, hconv.2.1⟩

/-! ### 8. Joint Non-Vacuity Witness on a Concrete Nontrivial NLP -/

/-- Joint non-vacuity witness on the strictly convex constrained program
`min (x₀² + (x₁ + 3)²) / 2` subject to `x₀ = 0`, `x₁ ≥ 0`, and `2 x₁ ≥ 0` (`n = 2 > m = 1 ≥ 1`,
`p = 2 ≥ 1`, `minCompl v₀ < dualMeasure v₀`), jointly inhabiting all hypotheses of
`global_convergence_algorithms` (for every `alg : AlgoVariant`) with `ε < merit P (v 0)`. -/
theorem theorem4_1_nonvacuous (alg : AlgoVariant) :
    ∃ (P : NLP 2 1 2) (v₀ : State 2 1 2) (v vdot vddot : ℕ → State 2 1 2) (σ α : ℕ → ℝ)
      (ε δ₁ ρ σ_max : ℝ),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      IsStrictlyPositive v₀ ∧ 0 < merit P v₀ ∧ 0 < ε ∧ ε < merit P (v 0) ∧
      minCompl v₀ < dualMeasure v₀ ∧
      δ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      σ_max ∈ Set.Ico (0 : ℝ) 1 ∧ (∀ k, 0 ≤ σ k ∧ σ k ≤ σ_max) ∧
      AssumptionB1 v ∧ AssumptionB2LimitLICQ P v ∧
      (∀ k, IsUnit (schurMatrixL P (v k))) ∧
      (∃ M_Linv, ∀ k i j, |((schurMatrixL P (v k))⁻¹) i j| ≤ M_Linv) ∧
      (∀ k, IsUnit (schurMatrixH P (v k))) ∧
      (∃ M_Hinv, ∀ k i j, |((schurMatrixH P (v k))⁻¹) i j| ≤ M_Hinv) ∧
      AssumptionB4 P v vdot vddot ∧
      v 0 = v₀ ∧
      v₀.w = v₀.z ∧
      (∀ k, (∀ j ≤ k, ε < merit P (v j)) → ∀ i, (v k).s i ≤ P.ineqCon i (v k).x) ∧
      (∀ k, (∀ j ≤ k, ε < merit P (v j)) →
        FirstOrderSystem P (v k) (σ k) (vdot k) ∧
        SecondOrderSystem alg P (v k) (vdot k) (vddot k)) ∧
      (∀ k, (∀ j ≤ k, ε < merit P (v j)) →
        (∀ α_s ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
          (∀ β ∈ Set.Ioc (0 : ℝ) α_s,
            ArcStepAccepted P v₀ (v k) (vdot k) (vddot k) δ₁ ρ (σ k) β) → α_s ≤ α k) ∧
        α k ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
        ArcStepAccepted P v₀ (v k) (vdot k) (vddot k) δ₁ ρ (σ k) (α k) ∧
        AlgoNextState alg P v₀ (v k) (vdot k) (vddot k) (α k) (v (k + 1))) := by
  let P : NLP 2 1 2 :=
    { obj := fun x ↦ ((x.ofLp 0) ^ 2 + (x.ofLp 1 + 3) ^ 2) / 2
      eqCon := fun _ x ↦ x.ofLp 0
      ineqCon := fun i x ↦ if i = 0 then x.ofLp 1 else 2 * x.ofLp 1 }
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let v₀ : State 2 1 2 :=
    ⟨WithLp.toLp 2 ![0, 1], fun _ ↦ 0, fun _ ↦ 1, ![1, 2], fun _ ↦ 1⟩
  let v₁ : State 2 1 2 :=
    ⟨WithLp.toLp 2 ![0, 1 / 2], fun _ ↦ 0, fun _ ↦ 1, ![1 / 2, 1], fun _ ↦ 1⟩
  let d₀ : State 2 1 2 :=
    ⟨WithLp.toLp 2 ![0, 1], fun _ ↦ 0, fun _ ↦ 0, ![1, 2], fun _ ↦ 0⟩
  let z0 : State 2 1 2 := ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  let v : ℕ → State 2 1 2 := fun k ↦ if k = 0 then v₀ else v₁
  let vdot : ℕ → State 2 1 2 := fun k ↦ if k = 0 then d₀ else z0
  let vddot : ℕ → State 2 1 2 := fun _ ↦ z0
  let σ : ℕ → ℝ := fun _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ Real.pi / 6
  have hp0_cd : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1_cd : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hf_cd : ContDiff ℝ 3 P.obj :=
    (((hp0_cd.pow 2).add ((hp1_cd.add contDiff_const).pow 2)).div_const 2)
  have hEq_cd : ∀ j : Fin 1, ContDiff ℝ 3 (P.eqCon j) := fun _ ↦ hp0_cd
  have hIneq_cd : ∀ i : Fin 2, ContDiff ℝ 3 (P.ineqCon i) := fun i ↦ by
    fin_cases i
    · exact hp1_cd
    · exact contDiff_const.mul hp1_cd
  have hgrad_of_inner : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
      (g0 g1 : ℝ) (hfd : HasFDerivAt φ (g0 • p0 + g1 • p1) x),
      ∇ φ x = WithLp.toLp 2 ![g0, g1] := by
    intro φ x g0 g1 hfd
    have hinner : ∀ d, inner ℝ (∇ φ x) d = g0 * d.ofLp 0 + g1 * d.ofLp 1 := fun d ↦ by
      rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
      simp [p0, p1]
    ext i; fin_cases i
    · have h := hinner e0; rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct, Fin.sum_univ_two, e0, EuclideanSpace.single, PiLp.ofLp_single] using h
    · have h := hinner e1; rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct, Fin.sum_univ_two, e1, EuclideanSpace.single, PiLp.ofLp_single] using h
  have hgrad_obj : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ P.obj x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 + 3] := by
    intro x
    refine hgrad_of_inner P.obj x (x.ofLp 0) (x.ofLp 1 + 3) ?_
    have hp0_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2)
        ((2 * x.ofLp 0) • p0) x := by
      have h := (p0.hasFDerivAt (x := x)).fun_mul (p0.hasFDerivAt (x := x))
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2) = fun y ↦ p0 y * p0 y by
        ext y; simp [p0, sq]]
      rw [show (2 * x.ofLp 0) • p0 = p0 x • p0 + p0 x • p0 by
        ext d; change (2 * x.ofLp 0) * d.ofLp 0 = x.ofLp 0 * d.ofLp 0 + x.ofLp 0 * d.ofLp 0; ring]
      exact h
    have hp1_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 1 + 3) ^ 2)
        ((2 * (x.ofLp 1 + 3)) • p1) x := by
      have h := ((p1.hasFDerivAt (x := x)).add_const 3).fun_mul
        ((p1.hasFDerivAt (x := x)).add_const 3)
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 1 + 3) ^ 2) =
          fun y ↦ (p1 y + 3) * (p1 y + 3) by ext y; simp [p1, sq]]
      rw [show (2 * (x.ofLp 1 + 3)) • p1 = (p1 x + 3) • p1 + (p1 x + 3) • p1 by
        ext d; change (2 * (x.ofLp 1 + 3)) * d.ofLp 1 =
          (x.ofLp 1 + 3) * d.ofLp 1 + (x.ofLp 1 + 3) * d.ofLp 1; ring]
      exact h
    have hsum := (hp0_fd.fun_add hp1_fd).const_mul (2 : ℝ)⁻¹
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 : ℝ)⁻¹ * ((y.ofLp 0) ^ 2 + (y.ofLp 1 + 3) ^ 2)) = P.obj := by
      ext y; simp [P, div_eq_inv_mul]
    rw [hfun] at hsum
    convert hsum using 1; ext d; simp [p0, p1]; ring
  have hgrad_eq : ∀ (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)),
      ∇ (P.eqCon j) x = WithLp.toLp 2 ![1, 0] := fun j x ↦
    hgrad_of_inner (P.eqCon j) x 1 0
      (by rw [show (1 : ℝ) • p0 + (0 : ℝ) • p1 = p0 by simp]; exact p0.hasFDerivAt)
  have hgrad_ineq : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      ∇ (P.ineqCon i) x = if i = 0 then WithLp.toLp 2 ![0, 1] else WithLp.toLp 2 ![0, 2] := by
    intro i x
    fin_cases i
    · change ∇ (P.ineqCon 0) x = WithLp.toLp 2 ![0, 1]
      refine hgrad_of_inner (P.ineqCon 0) x 0 1 ?_
      rw [show (0 : ℝ) • p0 + (1 : ℝ) • p1 = p1 by simp]
      exact p1.hasFDerivAt
    · change ∇ (P.ineqCon 1) x = WithLp.toLp 2 ![0, 2]
      refine hgrad_of_inner (P.ineqCon 1) x 0 2 ?_
      rw [show (0 : ℝ) • p0 + (2 : ℝ) • p1 = (2 : ℝ) • p1 by simp]
      exact p1.hasFDerivAt.const_mul 2
  have hhess_obj : ∀ x : EuclideanSpace ℝ (Fin 2), hessianMatrix P.obj x = 1 := by
    intro x
    have hfdiff : DifferentiableAt ℝ (fderiv ℝ P.obj) x :=
      ((hf_cd.of_le (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero x
    have hgf : HasFDerivAt (∇ P.obj) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
      have hfun : (∇ P.obj) = fun y ↦ y + WithLp.toLp 2 ![0, 3] := by
        ext y i; fin_cases i <;> simp [hgrad_obj]
      rw [hfun]; exact (hasFDerivAt_id x).add_const _
    ext a b
    rw [hessianMatrix_eq_fderiv_gradient hfdiff, hgf.fderiv]
    fin_cases a <;> fin_cases b <;> simp [EuclideanSpace.single]
  have hhess_const : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hcd : ContDiff ℝ 3 φ)
      (c : EuclideanSpace ℝ (Fin 2)) (hc : ∀ y, ∇ φ y = c) (x : EuclideanSpace ℝ (Fin 2)),
      hessianMatrix φ x = 0 := by
    intro φ hcd c hc x
    have hfdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hcd.of_le (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero x
    ext a b
    rw [hessianMatrix_eq_fderiv_gradient hfdiff, show (∇ φ) = fun _ ↦ c from funext hc,
      (hasFDerivAt_const c x).fderiv]
    simp
  have hhess_eq : ∀ (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)),
      hessianMatrix (P.eqCon j) x = 0 :=
    fun j x ↦ hhess_const (P.eqCon j) (hEq_cd j) _ (hgrad_eq j) x
  have hhess_ineq : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      hessianMatrix (P.ineqCon i) x = 0 := fun i x ↦
    hhess_const (P.ineqCon i) (hIneq_cd i) _ (hgrad_ineq i) x
  have hlagHess : ∀ (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 1 → ℝ) (w : Fin 2 → ℝ),
      P.lagrangianHessianMatrix x y w = 1 := by
    intro x y w
    rw [P.lagrangianHessianMatrix_eq_sub y w
      ((hf_cd.of_le (by norm_num)).contDiffAt) (fun j ↦ ((hEq_cd j).of_le (by norm_num)).contDiffAt)
      (fun i ↦ ((hIneq_cd i).of_le (by norm_num)).contDiffAt)]
    simp [hhess_obj, hhess_eq, hhess_ineq]
  have hmerit_eval : ∀ s : State 2 1 2,
      merit P s = (s.x.ofLp 0 - s.y 0) ^ 2 + (s.x.ofLp 1 + 3 - s.w 0 - 2 * s.w 1) ^ 2 +
        (s.x.ofLp 0) ^ 2 + (s.x.ofLp 1 - s.s 0) ^ 2 + (2 * s.x.ofLp 1 - s.s 1) ^ 2 +
        (s.w 0 - s.z 0) ^ 2 + (s.w 1 - s.z 1) ^ 2 +
        (s.z 0 * s.s 0) ^ 2 + (s.z 1 * s.s 1) ^ 2 := by
    intro s
    rw [merit_eq_sum_blocks]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, lagGradX_apply, hgrad_obj, hgrad_eq, hgrad_ineq]
    simp [P]; ring
  have hmerit_v₀ : merit P v₀ = 6 := by rw [hmerit_eval]; norm_num [v₀]
  have hmerit_v₁ : merit P v₁ = 3 / 2 := by rw [hmerit_eval]; norm_num [v₁]
  have hmerit_arc0 : ∀ t : ℝ, merit P (arcEval v₀ d₀ z0 t) = 6 * (1 - Real.sin t) ^ 2 := by
    intro t; rw [hmerit_eval]
    simp only [arcEval_x, arcEval_y, arcEval_w, arcEval_s, arcEval_z, v₀, d₀, z0, PiLp.zero_apply]
    norm_num; ring
  have harc_pi6 : arcEval v₀ d₀ z0 (Real.pi / 6) = v₁ := by
    ext i <;> fin_cases i <;>
      simp [arcEval_x, arcEval_y, arcEval_w, arcEval_s, arcEval_z,
        v₀, d₀, z0, v₁, Real.sin_pi_div_six] <;> norm_num
  have hv₀_pos : IsStrictlyPositive v₀ := by
    rw [isStrictlyPositive_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [v₀], fun i ↦ by fin_cases i <;> norm_num [v₀],
      fun i ↦ by fin_cases i <;> norm_num [v₀]⟩
  have hmin_lt_dual : minCompl v₀ < dualMeasure v₀ := by
    rw [minCompl_def, dualMeasure_def]
    simp [Fin.sum_univ_two, dotProduct, v₀]
    norm_num
  have hschurL : ∀ k, schurMatrixL P (v k) =
      Matrix.diagonal ![1, 1 + 1 / (v k).s 0 + 4 / (v k).s 1] := by
    intro k; ext a b; rw [schurMatrixL_def, hlagHess]
    have hzk : (v k).z 0 = 1 ∧ (v k).z 1 = 1 := by
      dsimp only [v]; split_ifs <;> simp [v₀, v₁]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ineqJac_apply, hgrad_ineq,
        Matrix.diagonal_apply, hzk.1, hzk.2, div_eq_inv_mul]; ring
  have hschurL_val : ∀ k, schurMatrixL P (v k) =
      if k = 0 then Matrix.diagonal ![1, (4 : ℝ)] else Matrix.diagonal ![1, (7 : ℝ)] := by
    intro k; rw [hschurL]; dsimp only [v]; split_ifs <;> ext a b <;>
      fin_cases a <;> fin_cases b <;> simp <;> norm_num [v₀, v₁]
  have hschurL_inv : ∀ k, (schurMatrixL P (v k))⁻¹ =
      if k = 0 then Matrix.diagonal ![1, (1 / 4 : ℝ)]
      else Matrix.diagonal ![1, (1 / 7 : ℝ)] := by
    intro k; apply Matrix.inv_eq_right_inv; rw [hschurL_val]
    split_ifs <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hschurH : ∀ k, schurMatrixH P (v k) = 1 := by
    intro k; ext a b; fin_cases a; fin_cases b
    rw [schurMatrixH_def, hschurL_inv]
    split_ifs <;> simp [Matrix.mul_apply, Fin.sum_univ_two, eqJac_apply, hgrad_eq,
      Matrix.diagonal_apply]
  have h1_0 : FirstOrderSystem P v₀ 0 d₀ := by
    rw [firstOrderSystem_def]
    ext (⟨i | j⟩ | ⟨i | ⟨i | i⟩⟩)
    · fin_cases i <;> rw [kktJacobian_mulVec_x, hlagHess, Matrix.one_mulVec] <;>
        simp only [v₀, d₀, firstOrderRHS_def, eqJac_apply, ineqJac_apply, hgrad_obj, hgrad_eq,
          hgrad_ineq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          kktMap_x, lagGradX_apply, centeringVec_x, mul_zero, sub_zero, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply,
          add_zero, mul_one, ↓reduceIte, one_ne_zero]; norm_num
    · fin_cases j; rw [kktJacobian_mulVec_y]
      simp only [firstOrderRHS_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        eqJac_apply, hgrad_eq, Fin.sum_univ_two, kktMap_y, centeringVec_y, mul_zero, sub_zero,
        v₀, d₀]
      simp [P]
    · fin_cases i <;> rw [kktJacobian_mulVec_w] <;>
        (simp only [firstOrderRHS_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          ineqJac_apply, hgrad_ineq, Fin.sum_univ_two, kktMap_w, centeringVec_w, mul_zero,
          sub_zero, v₀, d₀];
         simp [P])
    · fin_cases i <;> rw [kktJacobian_mulVec_s] <;> simp [v₀, d₀, firstOrderRHS_def]
    · fin_cases i <;> rw [kktJacobian_mulVec_z] <;> simp [v₀, d₀, firstOrderRHS_def]
  have h2_0 : SecondOrderSystem alg P v₀ d₀ z0 := by
    rw [secondOrderSystem_def]
    have hlag3_zero : lagThirdDerivVec P v₀ d₀ = 0 := by
      rw [lagThirdDerivVec_def]
      have hconst : (fun x' ↦ P.lagrangianHessianMatrix x' v₀.y v₀.w *ᵥ d₀.x.ofLp) =
          fun _ ↦ d₀.x.ofLp := funext fun x' ↦ by rw [hlagHess, Matrix.one_mulVec]
      rw [hconst, fderiv_const_apply]; rfl
    have heq_quad0 : eqHessQuad P v₀ d₀ = 0 := by
      ext j; simp [eqHessQuad_def, hhess_eq]
    have hineq_quad0 : ineqHessQuad P v₀ d₀ = 0 := by
      ext i; simp [ineqHessQuad_def, hhess_ineq]
    have heq_mul0 : eqHessMulVec P v₀ d₀ = 0 := by
      ext a; simp [eqHessMulVec_def, hhess_eq]
    have hineq_mul0 : ineqHessMulVec P v₀ d₀ = 0 := by
      ext a; simp [ineqHessMulVec_def, hhess_ineq]
    ext (⟨i | j⟩ | ⟨i | ⟨i | i⟩⟩) <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      (try rw [kktJacobian_mulVec_x]) <;> (try rw [kktJacobian_mulVec_y]) <;>
      (try rw [kktJacobian_mulVec_w]) <;> (try rw [kktJacobian_mulVec_s]) <;>
      (try rw [kktJacobian_mulVec_z]) <;>
      cases alg <;> simp [v₀, d₀, z0, secondOrderRHS_def, secondOrderRHSExact_def,
        secondOrderRHSApprox_def, hlag3_zero, heq_mul0, hineq_mul0, heq_quad0, hineq_quad0,
        Matrix.mulVec, dotProduct]
  refine ⟨P, v₀, v, vdot, vddot, σ, α, 3, 1 / 2, 1 / 4, 0,
    hf_cd, hEq_cd, hIneq_cd, hv₀_pos, by rw [hmerit_v₀]; norm_num, by norm_num,
    by simp [v, hmerit_v₀]; norm_num, hmin_lt_dual, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · rw [assumptionB1_iff]; refine ⟨1, fun k ↦ ?_⟩; dsimp only [v]; split_ifs
    · rw [← Real.sqrt_sq (norm_nonneg v₀.x), EuclideanSpace.norm_sq_eq]
      simp [v₀, Fin.sum_univ_two]
    · rw [← Real.sqrt_sq (norm_nonneg v₁.x), EuclideanSpace.norm_sq_eq]
      have hsq : ∑ i : Fin 2, ‖v₁.x.ofLp i‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        simp [v₁, Fin.sum_univ_two]
      rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [assumptionB2LimitLICQ_iff]
    refine ⟨?_, ⟨1, zero_lt_one, fun _ y ↦ ?_⟩⟩
    · intro φ xBar sBar hφ _ hts y w hw hlin
      have hconst : ∀ k ≥ 1, (v (φ k)).s = v₁.s := fun k hk ↦ by
        have hge : 1 ≤ φ k := le_trans hk (hφ.id_le k)
        have hne : φ k ≠ 0 := by omega
        simp [v, hne]
      have hsbar : sBar = v₁.s := tendsto_nhds_unique hts (tendsto_atTop_of_eventually_const hconst)
      have hw0 : w = 0 := funext fun i ↦ by
        fin_cases i <;> exact hw _ (by rw [hsbar]; norm_num [v₁])
      refine ⟨funext fun j ↦ ?_, hw0⟩
      fin_cases j
      have h0 := congr_fun hlin 0
      simpa [hw0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, eqJac_apply, hgrad_eq] using h0
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eqJac_apply, hgrad_eq]
  · intro k; rw [hschurL_val, Matrix.isUnit_iff_isUnit_det]
    split_ifs <;> simp
  · refine ⟨1, fun k i j ↦ ?_⟩; rw [hschurL_inv]
    split_ifs <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · exact fun k ↦ by rw [hschurH k]; exact isUnit_one
  · refine ⟨1, fun k i j ↦ ?_⟩
    have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one _)
    rw [hschurH k, h1inv]; fin_cases i; fin_cases j; norm_num
  · rw [assumptionB4_iff]; refine ⟨24, by norm_num, fun k ↦ ?_⟩
    by_cases hk : k = 0
    · subst hk
      refine ⟨fun t ↦ -12 * (1 - Real.sin t) * Real.cos t, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
      · have hfun : (fun s ↦ merit P (arcEval (v 0) (vdot 0) (vddot 0) s)) =
            fun s ↦ 6 * (1 - Real.sin s) ^ 2 :=
          funext fun s ↦ by simpa [v, vdot, vddot] using hmerit_arc0 s
        rw [hfun]
        have h1 : HasDerivAt (fun s ↦ 1 - Real.sin s) (0 - Real.cos t) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_sin t)
        convert (h1.pow 2).const_mul 6 using 1; ring
      · simp only [Real.sin_zero, Real.cos_zero, sub_zero, mul_one]
        have hsin_nn : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
        have hsin_le : Real.sin t ≤ t := Real.sin_le ht.1
        have hsin_le1 : Real.sin t ≤ 1 := Real.sin_le_one t
        have hcos_nn : 0 ≤ Real.cos t :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
        have hcos_le1 : Real.cos t ≤ 1 := Real.cos_le_one t
        have h1 : 1 - Real.cos t ≤ Real.sin t := by
          have ha : 1 - Real.cos t ≤ (1 - Real.cos t) * (1 + Real.cos t) := by nlinarith
          have hb : (1 - Real.cos t) * (1 + Real.cos t) = Real.sin t ^ 2 := by
            nlinarith [Real.sin_sq_add_cos_sq t]
          nlinarith
        nlinarith
    · refine ⟨fun _ ↦ 0, fun t _ ↦ ?_, fun t ht ↦ by linarith [ht.1]⟩
      have hfun : (fun s ↦ merit P (arcEval (v k) (vdot k) (vddot k) s)) =
          fun _ ↦ merit P v₁ := funext fun s ↦ by
        have harc : arcEval (v k) (vdot k) (vddot k) s = v₁ := by
          ext i <;> fin_cases i <;>
            simp [arcEval_x, arcEval_y, arcEval_w, arcEval_s, arcEval_z, v, vdot, vddot, hk, z0]
        rw [harc]
      rw [hfun]; exact hasDerivAt_const t _
  · intro k hk
    have hk0 : k = 0 := by
      by_contra hne; have := hk 1 (Nat.one_le_iff_ne_zero.mpr hne)
      simp [v, hmerit_v₁] at this; linarith
    subst hk0; intro i; fin_cases i <;> simp [v, v₀, P]
  · intro k hk
    have hk0 : k = 0 := by
      by_contra hne; have := hk 1 (Nat.one_le_iff_ne_zero.mpr hne)
      simp [v, hmerit_v₁] at this; linarith
    subst hk0
    exact ⟨by simpa [v, vdot, σ] using h1_0, by simpa [v, vdot, vddot] using h2_0⟩
  · intro k hk
    have hk0 : k = 0 := by
      by_contra hne; have := hk 1 (Nat.one_le_iff_ne_zero.mpr hne)
      simp [v, hmerit_v₁] at this; linarith
    subst hk0
    have hacc0 : ArcStepAccepted P v₀ v₀ d₀ z0 (1 / 2) (1 / 4) 0 (Real.pi / 6) := by
      rw [arcStepAccepted_iff]
      simp only [harc_pi6, hmerit_v₀, hmerit_v₁, Real.sin_pi_div_six]
      refine ⟨fun i ↦ by fin_cases i <;> simp [v₀, v₁] <;> norm_num,
        fun i ↦ by fin_cases i <;> simp [v₀, v₁, P],
        ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hatMeasure_def, harc_pi6, hmerit_v₀, hmerit_v₁, sub_nonneg, le_minCompl_iff]
      have hmin0 : minCompl v₀ ≤ 1 := by simpa [v₀] using minCompl_le v₀ 0
      intro i; fin_cases i <;> simp [v₁] <;> nlinarith
    refine ⟨?_, ⟨by dsimp only [α]; positivity, by dsimp only [α]; linarith [Real.pi_pos]⟩,
      by simpa [v, vdot, vddot, σ, α] using hacc0, ?_⟩
    · intro α_s hα_s hacc
      have hpos_s := ((arcStepAccepted_iff P v₀ (v 0) (vdot 0) (vddot 0) (1 / 2) (1 / 4) (σ 0)
        α_s).mp (hacc α_s ⟨hα_s.1, le_rfl⟩)).1 0
      simp only [v, vdot, vddot, arcEval_s, v₀, d₀, z0, ↓reduceIte, zero_mul, add_zero,
        Matrix.cons_val_zero] at hpos_s
      have hsin_le : Real.sin α_s ≤ Real.sin (Real.pi / 6) := by
        rw [Real.sin_pi_div_six]; linarith [hpos_s.2.1]
      by_contra hgt; push Not at hgt
      have hlt : Real.sin (Real.pi / 6) < Real.sin α_s :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hα_s.1, Real.pi_pos], hα_s.2⟩ hgt
      linarith
    · simp only [v, vdot, vddot, α, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [← harc_pi6]
      exact algoNextState_of_arcEval alg P v₀ v₀ d₀ z0 hv₀_pos rfl h1_0 h2_0
        (by norm_num) hacc0

end Papers.arxiv_2406_00436

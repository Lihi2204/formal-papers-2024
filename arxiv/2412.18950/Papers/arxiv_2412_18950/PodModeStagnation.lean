module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2412_18950.FomControl
public import Papers.arxiv_2412_18950.PodOptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# POD-Galerkin Mode-Truncation Stagnation Helpers

Supporting lemmas for the concrete two-mode versus one-mode POD-Galerkin surrogate line-search
stagnation witness of Remarks 4.4 and 5.2 in Breiten, Burela, and Schulze (`arXiv:2412.18950v1`).

## Main declarations

- `isPodSVDApprox_diagonal_fin2`: factored 2-mode and 1-mode POD SVD of `diag(σ₀, σ₁)` for
  `0 ≤ σ₁ ≤ σ₀`.
- `podCost_sub_podCost_eq`: interval-integral difference formula for `podCost`.
- `satisfiesArmijo_iff_of_quad_sub`: Armijo characterization for quadratic-increment slices.
- `podStagnation_twoMode_vs_oneMode_cost_formulas`: exact FOM/POD-G state, adjoint, snapshot SVD,
  and quadratic cost-increment formulas on `[0, 1]` for the concrete 2-mode vs. 1-mode witness.
-/

public section

namespace Papers.arxiv_2412_18950

open MeasureTheory Set
open scoped Matrix

private lemma continuousOn_sum_univ {k : Type*} [Fintype k] {F : k → ℝ → ℝ} {s : Set ℝ}
    (hF : ∀ j, ContinuousOn (F j) s) : ContinuousOn (fun t ↦ ∑ j : k, F j t) s := by
  classical
  induction (Finset.univ : Finset k) using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert j S hj ih =>
    refine ((hF j).add ih).congr fun t _ ↦ ?_
    simp [Finset.sum_insert hj]

private lemma continuousOn_mulVec {k l : Type*} [Fintype l]
    (M : Matrix k l ℝ) {f : ℝ → l → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ M *ᵥ f t) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_sum_univ fun j ↦
    (continuousOn_const (c := M i j)).mul ((continuous_apply j).comp_continuousOn hf)

private lemma continuousOn_dotProduct {k : Type*} [Fintype k] {f g : ℝ → k → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ dotProduct (f t) (g t)) s :=
  continuousOn_sum_univ fun j ↦
    ((continuous_apply j).comp_continuousOn hf).mul ((continuous_apply j).comp_continuousOn hg)

private lemma hasDerivAt_fin2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s : ℝ ↦ (![f₀ s, f₁ s] : Fin 2 → ℝ)) ![d₀, d₁] t := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · simpa using h0
  · simpa using h1

private lemma hasDerivAt_fin1 {f₀ : ℝ → ℝ} {d₀ t : ℝ} (h0 : HasDerivAt f₀ d₀ t) :
    HasDerivAt (fun s : ℝ ↦ (![f₀ s] : Fin 1 → ℝ)) ![d₀] t := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  simpa using h0

private lemma continuousOn_fin2 {f₀ f₁ : ℝ → ℝ} {s : Set ℝ}
    (h0 : ContinuousOn f₀ s) (h1 : ContinuousOn f₁ s) :
    ContinuousOn (fun t : ℝ ↦ (![f₀ t, f₁ t] : Fin 2 → ℝ)) s := by
  rw [continuousOn_pi]
  intro i; fin_cases i
  · simpa using h0
  · simpa using h1

private lemma continuousOn_fin1 {f₀ : ℝ → ℝ} {s : Set ℝ} (h0 : ContinuousOn f₀ s) :
    ContinuousOn (fun t : ℝ ↦ (![f₀ t] : Fin 1 → ℝ)) s := by
  rw [continuousOn_pi]
  intro i; fin_cases i
  simpa using h0

/-- Factored 2-mode and 1-mode POD SVD of a `2 × 2` diagonal matrix `diag(σ₀, σ₁)` with
`0 ≤ σ₁ ≤ σ₀`. -/
theorem isPodSVDApprox_diagonal_fin2 {σ₀ σ₁ : ℝ} (h1 : 0 ≤ σ₁) (h01 : σ₁ ≤ σ₀) :
    IsPodSVDApprox (Matrix.diagonal ![σ₀, σ₁]) (1 : Matrix (Fin 2) (Fin 2) ℝ) ![σ₀, σ₁] 1 ∧
      IsPodSVDApprox (Matrix.diagonal ![σ₀, σ₁])
        (Matrix.of ![![1], ![0]]) ![σ₀] (Matrix.of ![![1], ![0]]) := by
  have h0 : 0 ≤ σ₀ := h1.trans h01
  have hd_anti : Antitone fun i : Fin 2 ↦ ‖(![σ₀, σ₁] : Fin 2 → ℝ) i‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simpa [abs_of_nonneg h0, abs_of_nonneg h1] using h01
    · exact absurd hij (by decide)
    · exact le_rfl
  have hσ (j : Fin 2) :
      (Matrix.toEuclideanLin (Matrix.diagonal ![σ₀, σ₁])).singularValues j = ![σ₀, σ₁] j := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
      ![σ₀, σ₁] (Equiv.refl (Fin 2)) hd_anti j]
    fin_cases j
    · simpa using Real.norm_of_nonneg h0
    · simpa using Real.norm_of_nonneg h1
  refine ⟨⟨by simp, by simp, by simp, by simp, fun i ↦ (hσ i).symm⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, fun i ↦ ?_⟩
  · rw [isOrthonormalPodBasis_iff]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [isOrthonormalPodBasis_iff]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases i; simpa using (hσ 0).symm

/-- Difference of two `podCost` evaluations written as a single interval integral. -/
theorem podCost_sub_podCost_eq {m n_c p : Type*} [Fintype m] [Fintype n_c] [Fintype p]
    (C : Matrix m m ℝ) (U_p : Matrix m p ℝ) (q_d : ℝ → m → ℝ) (μ t_f : ℝ)
    {a a₀ : ℝ → p → ℝ} {u u₀ : ℝ → n_c → ℝ} (htf : 0 ≤ t_f)
    (hqd : ContinuousOn q_d (Icc 0 t_f)) (ha : ContinuousOn a (Icc 0 t_f))
    (ha₀ : ContinuousOn a₀ (Icc 0 t_f)) (hu : ContinuousOn u (Icc 0 t_f))
    (hu₀ : ContinuousOn u₀ (Icc 0 t_f)) :
    podCost C U_p q_d μ t_f a u - podCost C U_p q_d μ t_f a₀ u₀ =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
        ((dotProduct (C *ᵥ (U_p *ᵥ a t - q_d t)) (C *ᵥ (U_p *ᵥ a t - q_d t)) -
          dotProduct (C *ᵥ (U_p *ᵥ a₀ t - q_d t)) (C *ᵥ (U_p *ᵥ a₀ t - q_d t))) +
          μ * (dotProduct (u t) (u t) - dotProduct (u₀ t) (u₀ t))) := by
  have hint : ∀ {a' : ℝ → p → ℝ} {u' : ℝ → n_c → ℝ},
      ContinuousOn a' (Icc 0 t_f) → ContinuousOn u' (Icc 0 t_f) →
      IntervalIntegrable (fun t ↦
        dotProduct (C *ᵥ (U_p *ᵥ a' t - q_d t)) (C *ᵥ (U_p *ᵥ a' t - q_d t)) +
          μ * dotProduct (u' t) (u' t)) volume 0 t_f := by
    intro a' u' ha' hu'
    have hres : ContinuousOn (fun t ↦ C *ᵥ (U_p *ᵥ a' t - q_d t)) (Icc 0 t_f) :=
      continuousOn_mulVec C ((continuousOn_mulVec U_p ha').sub hqd)
    exact ((continuousOn_dotProduct hres hres).add
      (continuousOn_const.mul (continuousOn_dotProduct hu' hu'))).intervalIntegrable_of_Icc htf
  rw [podCost_apply, podCost_apply, ← mul_sub,
    ← intervalIntegral.integral_sub (hint ha hu) (hint ha₀ hu₀)]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Armijo condition characterization for a scalar slice `φ` with exact quadratic increment
`φ ω - φ 0 = d * ω + c * ω ^ 2`. -/
theorem satisfiesArmijo_iff_of_quad_sub {φ : ℝ → ℝ} {d c c₁ α : ℝ}
    (hφ : ∀ ω : ℝ, φ ω - φ 0 = d * ω + c * ω ^ 2) :
    Optimization.SatisfiesArmijo φ c₁ α ↔ 0 < α ∧ d * α + c * α ^ 2 ≤ c₁ * α * d := by
  have h1 : HasDerivAt (fun ω : ℝ ↦ d * ω) d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul d
  have h2 : HasDerivAt (fun ω : ℝ ↦ c * ω ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c
  have hderiv : HasDerivAt φ d 0 := by
    have h3 : HasDerivAt (fun ω : ℝ ↦ φ 0 + (d * ω + c * ω ^ 2)) d 0 := by
      simpa using (h1.fun_add h2).const_add (φ 0)
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by linarith [hφ ω])
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hderiv, ← sub_le_iff_le_add', hφ α]

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
  ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)

private lemma hasDerivAt_two_one_sub_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) ^ 2) (4 * (t - 1)) t :=
  (((hasDerivAt_one_sub t).pow 2).const_mul 2).congr_deriv (by norm_num; ring)

private lemma cont_two_one_sub_sq : Continuous fun t : ℝ ↦ 2 * (1 - t) ^ 2 :=
  continuous_const.mul ((continuous_const.sub continuous_id).pow 2)

private lemma cont_four_sub_one : Continuous fun t : ℝ ↦ 4 * (t - 1) :=
  continuous_const.mul (continuous_id.sub continuous_const)

private lemma podStagnation_fom_adj_snap :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q₀ : Fin 2 → ℝ := ![2, 0]
    let q_d : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * (1 - t) ^ 2 - 4, t + 2]
    let u₀ : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (t - 1), 1]
    let q : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * (1 - t) ^ 2, t]
    let p : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (1 - t), 2 * (t - 1)]
    let g : ℝ → Fin 2 → ℝ := fomReducedGrad B 1 u₀ p
    IsFomStateSol A B q₀ 1 q u₀ ∧
      IsFomAdjointSol A C q_d 1 q p ∧
      (∫ t in (0 : ℝ)..1, dotProduct (g t) (g t)) = 1 / 3 ∧
      podSnapshotMatrix q ![0, 1] = Matrix.diagonal ![2, 1] := by
  intro A B C q₀ q_d u₀ q p g
  have hq_cont : ContinuousOn q (Icc 0 1) :=
    continuousOn_fin2 cont_two_one_sub_sq.continuousOn continuousOn_id
  have hu₀_cont : ContinuousOn u₀ (Icc 0 1) :=
    continuousOn_fin2 cont_four_sub_one.continuousOn continuousOn_const
  have hp_cont : ContinuousOn p (Icc 0 1) :=
    continuousOn_fin2
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hg_eq : ∀ t : ℝ, g t = ![0, 2 * t - 1] := fun t ↦ by
    ext i; fin_cases i <;> simp [g, B, u₀, p] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isFomStateSol_iff]
    refine ⟨by ext i; fin_cases i <;> simp [q, q₀], hq_cont, hu₀_cont, fun t _ ↦ ?_⟩
    simpa [A, B, u₀] using hasDerivAt_fin2 (hasDerivAt_two_one_sub_sq t) (hasDerivAt_id t)
  · rw [isFomAdjointSol_iff]
    refine ⟨by ext i; fin_cases i <;> simp [p], hp_cont, fun t _ ↦ ?_⟩
    have hd0 : HasDerivAt (fun s : ℝ ↦ 4 * (1 - s)) (-4) t :=
      ((hasDerivAt_one_sub t).const_mul 4).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t :=
      (((hasDerivAt_id t).fun_sub (hasDerivAt_const t (1 : ℝ))).const_mul 2).congr_deriv (by ring)
    have hrhs : -(Aᵀ *ᵥ p t + (Cᵀ * C) *ᵥ (q t - q_d t)) = ![-4, 2] := by
      ext i; fin_cases i <;> simp [A, C, q, q_d]
    rw [hrhs]
    exact hasDerivAt_fin2 hd0 hd1
  · have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1, dotProduct (g t) (g t) = (2 * t - 1) ^ 2 := fun t _ ↦ by
      simp [hg_eq, dotProduct, Fin.sum_univ_two, sq]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t ↦ (4 / 3 : ℝ) * t ^ 3 - 2 * t ^ 2 + t
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((2 * t - 1) ^ 2) t := fun t _ ↦ by
      have h3 := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
      exact ((h3.fun_sub h2).fun_add (hasDerivAt_id t)).congr_deriv (by norm_num; ring)
    have hcont : Continuous fun t : ℝ ↦ (2 * t - 1) ^ 2 :=
      ((continuous_const.mul continuous_id).sub continuous_const).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
    dsimp [F]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [q]

private lemma podStagnation_pod_sols :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q₀ : Fin 2 → ℝ := ![2, 0]
    let u₀ : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (t - 1), 1]
    let p : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (1 - t), 2 * (t - 1)]
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let a₂ : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ ![2 * (1 - t) ^ 2, t + ω * t * (1 - t)]
    let a₁ : ℝ → ℝ → Fin 1 → ℝ := fun _ t ↦ ![2 * (1 - t) ^ 2]
    let g : ℝ → Fin 2 → ℝ := fomReducedGrad B 1 u₀ p
    let uStep : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ u₀ t - ω • g t
    (∀ ω : ℝ, IsPodStateSol U₂ A B q₀ 1 (a₂ ω) (uStep ω)) ∧
      (∀ ω : ℝ, IsPodStateSol U₁ A B q₀ 1 (a₁ ω) (uStep ω)) := by
  intro A B q₀ u₀ p U₂ U₁ a₂ a₁ g uStep
  have hg_eq : ∀ t : ℝ, g t = ![0, 2 * t - 1] := fun t ↦ by
    ext i; fin_cases i <;> simp [g, B, u₀, p] <;> ring
  have huStep_eq : ∀ ω t : ℝ, uStep ω t = ![4 * (t - 1), 1 - ω * (2 * t - 1)] := fun ω t ↦ by
    ext i; fin_cases i <;> simp [uStep, hg_eq, u₀]
  have huStep_cont : ∀ ω : ℝ, ContinuousOn (uStep ω) (Icc 0 1) := fun ω ↦ by
    have heq : uStep ω = fun t ↦ ![4 * (t - 1), 1 - ω * (2 * t - 1)] := funext (huStep_eq ω)
    rw [heq]
    exact continuousOn_fin2 cont_four_sub_one.continuousOn
      (continuous_const.sub (continuous_const.mul
        ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
  have ha₂_cont : ∀ ω : ℝ, ContinuousOn (a₂ ω) (Icc 0 1) := fun ω ↦
    continuousOn_fin2 cont_two_one_sub_sq.continuousOn
      (continuous_id.add ((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id))).continuousOn
  have ha₁_cont : ∀ ω : ℝ, ContinuousOn (a₁ ω) (Icc 0 1) := fun _ ↦
    continuousOn_fin1 cont_two_one_sub_sq.continuousOn
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
  · rw [isPodStateSol_iff]
    refine ⟨by ext i; fin_cases i <;> simp [a₂, U₂, q₀], ha₂_cont ω, huStep_cont ω, fun t _ ↦ ?_⟩
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + ω * s * (1 - s)) (1 - ω * (2 * t - 1)) t := by
      have hws : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have hmul : HasDerivAt (fun s : ℝ ↦ ω * s * (1 - s)) (ω * (1 - 2 * t)) t :=
        (hws.fun_mul (hasDerivAt_one_sub t)).congr_deriv (by ring)
      exact ((hasDerivAt_id t).fun_add hmul).congr_deriv (by ring)
    have hrhs : (podReducedA U₂ A) *ᵥ a₂ ω t + (podReducedB U₂ B) *ᵥ uStep ω t =
        ![4 * (t - 1), 1 - ω * (2 * t - 1)] := by
      rw [podReducedA_def, podReducedB_def, huStep_eq]
      ext i; fin_cases i <;> simp [A, B, U₂]
    rw [hrhs]
    exact hasDerivAt_fin2 (hasDerivAt_two_one_sub_sq t) hd1
  · rw [isPodStateSol_iff]
    refine ⟨by ext i; fin_cases i; simp [a₁, U₁, q₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      ha₁_cont ω, huStep_cont ω, fun t _ ↦ ?_⟩
    have hrhs : (podReducedA U₁ A) *ᵥ a₁ ω t + (podReducedB U₁ B) *ᵥ uStep ω t =
        ![4 * (t - 1)] := by
      rw [podReducedA_def, podReducedB_def, huStep_eq]
      ext i; fin_cases i
      simp [A, B, U₁]
    rw [hrhs]
    exact hasDerivAt_fin1 (hasDerivAt_two_one_sub_sq t)

private lemma podStagnation_cost_twoMode (ω : ℝ) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q_d : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * (1 - t) ^ 2 - 4, t + 2]
    let u₀ : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (t - 1), 1]
    let p : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (1 - t), 2 * (t - 1)]
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let a₂ : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ ![2 * (1 - t) ^ 2, t + ω * t * (1 - t)]
    let uStep : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ u₀ t - ω • fomReducedGrad B 1 u₀ p t
    podCost C U₂ q_d 1 1 (a₂ ω) (uStep ω) -
      podCost C U₂ q_d 1 1 (a₂ 0) (uStep 0) = -(1 / 3) * ω + (11 / 60) * ω ^ 2 := by
  intro B C q_d u₀ p U₂ a₂ uStep
  have hg_eq : ∀ t : ℝ, fomReducedGrad B 1 u₀ p t = ![0, 2 * t - 1] := fun t ↦ by
    ext i; fin_cases i <;> simp [B, u₀, p] <;> ring
  have huStep_eq : ∀ ω' t : ℝ, uStep ω' t = ![4 * (t - 1), 1 - ω' * (2 * t - 1)] := fun ω' t ↦ by
    dsimp only [uStep]; rw [hg_eq]; ext i; fin_cases i <;> simp [u₀]
  have hqd_cont : ContinuousOn q_d (Icc 0 1) :=
    continuousOn_fin2 (cont_two_one_sub_sq.sub continuous_const).continuousOn
      (continuous_id.add continuous_const).continuousOn
  have ha₂_cont : ∀ ω' : ℝ, ContinuousOn (a₂ ω') (Icc 0 1) := fun ω' ↦
    continuousOn_fin2 cont_two_one_sub_sq.continuousOn
      (continuous_id.add ((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id))).continuousOn
  have huStep_cont : ∀ ω' : ℝ, ContinuousOn (uStep ω') (Icc 0 1) := fun ω' ↦ by
    have heq : uStep ω' = fun t ↦ ![4 * (t - 1), 1 - ω' * (2 * t - 1)] := funext (huStep_eq ω')
    rw [heq]
    exact continuousOn_fin2 cont_four_sub_one.continuousOn
      (continuous_const.sub (continuous_const.mul
        ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
  rw [podCost_sub_podCost_eq C U₂ q_d 1 1 zero_le_one hqd_cont (ha₂_cont ω) (ha₂_cont 0)
    (huStep_cont ω) (huStep_cont 0)]
  let f₂ : ℝ → ℝ := fun t ↦
    ω * (2 - 8 * t + 4 * t ^ 2) + ω ^ 2 * (1 - 4 * t + 5 * t ^ 2 - 2 * t ^ 3 + t ^ 4)
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
      (dotProduct (C *ᵥ (U₂ *ᵥ a₂ ω t - q_d t)) (C *ᵥ (U₂ *ᵥ a₂ ω t - q_d t)) -
        dotProduct (C *ᵥ (U₂ *ᵥ a₂ 0 t - q_d t)) (C *ᵥ (U₂ *ᵥ a₂ 0 t - q_d t))) +
        1 * (dotProduct (uStep ω t) (uStep ω t) - dotProduct (uStep 0 t) (uStep 0 t)) =
        f₂ t := fun t _ ↦ by
    simp [C, U₂, huStep_eq, a₂, q_d, dotProduct, Fin.sum_univ_two, f₂]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  let F₂ : ℝ → ℝ := fun t ↦
    ω * (2 * t - 4 * t ^ 2 + (4 / 3 : ℝ) * t ^ 3) +
      ω ^ 2 * (t - 2 * t ^ 2 + (5 / 3 : ℝ) * t ^ 3 - (1 / 2 : ℝ) * t ^ 4 + (1 / 5 : ℝ) * t ^ 5)
  have hF₂ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F₂ (f₂ t) t := fun t _ ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * s - 4 * s ^ 2 + (4 / 3 : ℝ) * s ^ 3)
        (2 - 8 * t + 4 * t ^ 2) t := by
      have h1 := (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (4 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)
      exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by norm_num; ring)
    have hb : HasDerivAt (fun s : ℝ ↦ s - 2 * s ^ 2 + (5 / 3 : ℝ) * s ^ 3 -
        (1 / 2 : ℝ) * s ^ 4 + (1 / 5 : ℝ) * s ^ 5)
        (1 - 4 * t + 5 * t ^ 2 - 2 * t ^ 3 + t ^ 4) t := by
      have h1 := hasDerivAt_id t
      have h2 := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).const_mul (5 / 3 : ℝ)
      have h4 := (hasDerivAt_pow 4 t).const_mul (1 / 2 : ℝ)
      have h5 := (hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ)
      exact ((((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_add h5).congr_deriv (by norm_num; ring)
    exact (ha.const_mul ω).fun_add (hb.const_mul (ω ^ 2))
  have hf₂_cont : Continuous f₂ :=
    (continuous_const.mul (((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))))).add
      (continuous_const.mul (((((continuous_const.sub (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.pow 2))).sub
        (continuous_const.mul (continuous_id.pow 3))).add (continuous_id.pow 4))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂ (hf₂_cont.intervalIntegrable 0 1)]
  dsimp [F₂]; ring

private lemma podStagnation_cost_oneMode (ω : ℝ) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q_d : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * (1 - t) ^ 2 - 4, t + 2]
    let u₀ : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (t - 1), 1]
    let p : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (1 - t), 2 * (t - 1)]
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let a₁ : ℝ → ℝ → Fin 1 → ℝ := fun _ t ↦ ![2 * (1 - t) ^ 2]
    let uStep : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ u₀ t - ω • fomReducedGrad B 1 u₀ p t
    podCost C U₁ q_d 1 1 (a₁ ω) (uStep ω) -
      podCost C U₁ q_d 1 1 (a₁ 0) (uStep 0) = 0 * ω + (1 / 6) * ω ^ 2 := by
  intro B C q_d u₀ p U₁ a₁ uStep
  have hg_eq : ∀ t : ℝ, fomReducedGrad B 1 u₀ p t = ![0, 2 * t - 1] := fun t ↦ by
    ext i; fin_cases i <;> simp [B, u₀, p] <;> ring
  have huStep_eq : ∀ ω' t : ℝ, uStep ω' t = ![4 * (t - 1), 1 - ω' * (2 * t - 1)] := fun ω' t ↦ by
    dsimp only [uStep]; rw [hg_eq]; ext i; fin_cases i <;> simp [u₀]
  have hqd_cont : ContinuousOn q_d (Icc 0 1) :=
    continuousOn_fin2 (cont_two_one_sub_sq.sub continuous_const).continuousOn
      (continuous_id.add continuous_const).continuousOn
  have ha₁_cont : ∀ ω' : ℝ, ContinuousOn (a₁ ω') (Icc 0 1) := fun _ ↦
    continuousOn_fin1 cont_two_one_sub_sq.continuousOn
  have huStep_cont : ∀ ω' : ℝ, ContinuousOn (uStep ω') (Icc 0 1) := fun ω' ↦ by
    have heq : uStep ω' = fun t ↦ ![4 * (t - 1), 1 - ω' * (2 * t - 1)] := funext (huStep_eq ω')
    rw [heq]
    exact continuousOn_fin2 cont_four_sub_one.continuousOn
      (continuous_const.sub (continuous_const.mul
        ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
  rw [podCost_sub_podCost_eq C U₁ q_d 1 1 zero_le_one hqd_cont (ha₁_cont ω) (ha₁_cont 0)
    (huStep_cont ω) (huStep_cont 0)]
  let f₁ : ℝ → ℝ := fun t ↦ ω * (2 - 4 * t) + ω ^ 2 * (4 * t ^ 2 - 4 * t + 1)
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
      (dotProduct (C *ᵥ (U₁ *ᵥ a₁ ω t - q_d t)) (C *ᵥ (U₁ *ᵥ a₁ ω t - q_d t)) -
        dotProduct (C *ᵥ (U₁ *ᵥ a₁ 0 t - q_d t)) (C *ᵥ (U₁ *ᵥ a₁ 0 t - q_d t))) +
        1 * (dotProduct (uStep ω t) (uStep ω t) - dotProduct (uStep 0 t) (uStep 0 t)) =
        f₁ t := fun t _ ↦ by
    simp [C, huStep_eq, a₁, dotProduct, Fin.sum_univ_two, f₁]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  let F₁ : ℝ → ℝ := fun t ↦
    ω * (2 * t - 2 * t ^ 2) + ω ^ 2 * ((4 / 3 : ℝ) * t ^ 3 - 2 * t ^ 2 + t)
  have hF₁ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F₁ (f₁ t) t := fun t _ ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * s - 2 * s ^ 2) (2 - 4 * t) t := by
      have h1 := (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
      exact (h1.fun_sub h2).congr_deriv (by norm_num; ring)
    have hb : HasDerivAt (fun s : ℝ ↦ (4 / 3 : ℝ) * s ^ 3 - 2 * s ^ 2 + s)
        (4 * t ^ 2 - 4 * t + 1) t := by
      have h3 := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
      exact ((h3.fun_sub h2).fun_add (hasDerivAt_id t)).congr_deriv (by norm_num; ring)
    exact (ha.const_mul ω).fun_add (hb.const_mul (ω ^ 2))
  have hf₁_cont : Continuous f₁ :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).add
      (continuous_const.mul (((continuous_const.mul (continuous_id.pow 2)).sub
        (continuous_const.mul continuous_id)).add continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ (hf₁_cont.intervalIntegrable 0 1)]
  dsimp [F₁]; ring

/-- Exact FOM/POD-G ODE solutions, snapshot matrix, reduced gradient norm squared, and quadratic
cost-increment formulas on `[0, 1]` for the concrete 2-mode vs. 1-mode stagnation system. -/
theorem podStagnation_twoMode_vs_oneMode_cost_formulas :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let q₀ : Fin 2 → ℝ := ![2, 0]
    let q_d : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * (1 - t) ^ 2 - 4, t + 2]
    let u₀ : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (t - 1), 1]
    let q : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * (1 - t) ^ 2, t]
    let p : ℝ → Fin 2 → ℝ := fun t ↦ ![4 * (1 - t), 2 * (t - 1)]
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let a₂ : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ ![2 * (1 - t) ^ 2, t + ω * t * (1 - t)]
    let a₁ : ℝ → ℝ → Fin 1 → ℝ := fun _ t ↦ ![2 * (1 - t) ^ 2]
    let g : ℝ → Fin 2 → ℝ := fomReducedGrad B 1 u₀ p
    let uStep : ℝ → ℝ → Fin 2 → ℝ := fun ω t ↦ u₀ t - ω • g t
    IsFomStateSol A B q₀ 1 q u₀ ∧
      IsFomAdjointSol A C q_d 1 q p ∧
      (∫ t in (0 : ℝ)..1, dotProduct (g t) (g t)) = 1 / 3 ∧
      podSnapshotMatrix q ![0, 1] = Matrix.diagonal ![2, 1] ∧
      (∀ ω : ℝ, IsPodStateSol U₂ A B q₀ 1 (a₂ ω) (uStep ω)) ∧
      (∀ ω : ℝ, IsPodStateSol U₁ A B q₀ 1 (a₁ ω) (uStep ω)) ∧
      (∀ ω : ℝ, podCost C U₂ q_d 1 1 (a₂ ω) (uStep ω) -
        podCost C U₂ q_d 1 1 (a₂ 0) (uStep 0) = -(1 / 3) * ω + (11 / 60) * ω ^ 2) ∧
      (∀ ω : ℝ, podCost C U₁ q_d 1 1 (a₁ ω) (uStep ω) -
        podCost C U₁ q_d 1 1 (a₁ 0) (uStep 0) = 0 * ω + (1 / 6) * ω ^ 2) := by
  have ⟨h1, h2, h3, h4⟩ := podStagnation_fom_adj_snap
  have ⟨h5, h6⟩ := podStagnation_pod_sols
  exact ⟨h1, h2, h3, h4, h5, h6, podStagnation_cost_twoMode, podStagnation_cost_oneMode⟩

end Papers.arxiv_2412_18950

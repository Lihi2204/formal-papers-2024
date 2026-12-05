module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01548.LyapunovRefinement

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Case Studies: Box Clamping and Mountain Car Control Problem

Formalization of coordinatewise box clamping and the Mountain Car benchmark (Section VIII-A) from
`main.tex` (`arXiv:2406.01548v1`) under standard Lean axioms:

1. **Coordinate box clamping and symbolic box-partition helpers**:
   - Coordinatewise box projection `clampBox` with box-invariance `clampBox_mem_box` and global
     1-Lipschitz contraction `norm_clampBox_sub_le`.
2. **Mountain Car control problem (Section VIII-A)**:
   - Continuous state box `mountainCarState` ($[-1.2, 0.6] \times [-0.07, 0.07]$), action box
     `mountainCarAction` ($[-1, 1]$), discrete-time nonlinear dynamics `mountainCarDyn` and
     box-clamped dynamics `mountainCarClampedDyn`, indicator reward `mountainCarGoalReward` and
     smooth quadratic goal reward `mountainCarSmoothReward`.
   - Global and box-restricted Lipschitz bounds `mountainCar_isDynamicsLipschitz`,
     `mountainCarClamped_isDynamicsLipschitz`, state invariance `mountainCarClampedDyn_mem_state`,
     and reward Lipschitz regularity `mountainCarSmoothReward_isRewardLipschitz`.
   - Policy non-similarity ratio `nonSimilarRatio` ($\rho$) with `nonSimilarRatio_nonneg`,
     `nonSimilarRatio_le_one`, and `nonSimilarRatio_eq_zero_iff`.
   - Boundary reachable-ball analysis `mountainCar_boundary_symEnabled_empty` and full uniform box
     partition witness `mountainCar_caseStudy_witness` ($N_S = 40$, $N_A = 3$).

## Main declarations

* Clamping: `clampBox`, `clampBox_mem_box`, `norm_clampBox_sub_le`.
* Mountain Car: `mountainCarLo`, `mountainCarHi`, `mountainCarState`, `mountainCarAction`,
  `mountainCarDyn`, `mountainCarClampedDyn`, `mountainCarGoalReward`, `mountainCarSmoothReward`,
  `mountainCar_isDynamicsLipschitz`, `mountainCarClamped_isDynamicsLipschitz`,
  `mountainCarClampedDyn_mem_state`, `mountainCarSmoothReward_isRewardLipschitz`,
  `nonSimilarRatio`, `nonSimilarRatio_nonneg`, `nonSimilarRatio_le_one`,
  `nonSimilarRatio_eq_zero_iff`, `mountainCar_boundary_symEnabled_empty`,
  `mountainCar_caseStudy_witness`.

## Source correspondence

* Section VIII-A (`\label{DynamicMontainCar}`, Experiments 1–3, non-similarity ratio $\rho$):
  `mountainCarLo`, `mountainCarHi`, `mountainCarState`, `mountainCarAction`, `mountainCarDyn`,
  `mountainCarClampedDyn`, `mountainCarGoalReward`, `mountainCarSmoothReward`,
  `mountainCar_isDynamicsLipschitz`, `mountainCarClamped_isDynamicsLipschitz`,
  `mountainCarSmoothReward_isRewardLipschitz`, `nonSimilarRatio`,
  `mountainCar_caseStudy_witness`.

## Formalization Notes

None beyond those documented in the imported modules.
-/

@[expose] public section
noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2406_01548

/-! ### Coordinate Box Clamping and Symbolic Box Helpers -/

section BoxClampingAndHelpers

/-- Coordinatewise projection (clamping) of `x : Fin n → ℝ` onto the coordinate box `[lo, hi]`.
-/
def clampBox {n : ℕ} (lo hi x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max (lo i) (min (hi i) (x i))

/-- Definitional unfolding of `clampBox`. -/
theorem clampBox_def {n : ℕ} (lo hi x : Fin n → ℝ) :
    clampBox lo hi x = fun i ↦ max (lo i) (min (hi i) (x i)) := rfl

/-- Coordinatewise evaluation of `clampBox`. -/
@[simp, grind =]
theorem clampBox_apply {n : ℕ} (lo hi x : Fin n → ℝ) (i : Fin n) :
    clampBox lo hi x i = max (lo i) (min (hi i) (x i)) := rfl

/-- Whenever `lo i ≤ hi i` for every coordinate `i`, `clampBox lo hi x` lies in the coordinate box
$\prod_i [\mathrm{lo}_i, \mathrm{hi}_i]$. -/
theorem clampBox_mem_box {n : ℕ} {lo hi : Fin n → ℝ} (hbox : ∀ i, lo i ≤ hi i)
    (x : Fin n → ℝ) :
    clampBox lo hi x ∈ Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i) := by
  refine Set.mem_univ_pi.mpr fun i ↦ ⟨le_max_left _ _, max_le (hbox i) (min_le_left _ _)⟩

private lemma abs_min_sub_min_le (b u v : ℝ) : |min b u - min b v| ≤ |u - v| := by
  rcases le_total b u with h1 | h1 <;> rcases le_total b v with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (sub_nonneg.mpr h2)]
    exact le_trans (by linarith) (le_abs_self (u - v))
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    exact le_trans (by linarith) (neg_le_abs (u - v))
  · simp [min_eq_right h1, min_eq_right h2]

private lemma abs_max_sub_max_le (a u v : ℝ) : |max a u - max a v| ≤ |u - v| := by
  rcases le_total a u with h1 | h1 <;> rcases le_total a v with h2 | h2
  · simp [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact le_trans (by linarith) (le_abs_self (u - v))
  · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]
    exact le_trans (by linarith) (neg_le_abs (u - v))
  · simp [max_eq_left h1, max_eq_left h2]

/-- Coordinatewise clamping `clampBox lo hi` is nonexpansive ($1$-Lipschitz) with respect to the
supremum norm on `Fin n → ℝ`. -/
theorem norm_clampBox_sub_le {n : ℕ} (lo hi x y : Fin n → ℝ) :
    ‖clampBox lo hi x - clampBox lo hi y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, clampBox_apply, clampBox_apply]
  exact ((abs_max_sub_max_le (lo i) _ _).trans (abs_min_sub_min_le (hi i) (x i) (y i))).trans
    (by simpa using norm_le_pi_norm (x - y) i)

private lemma paddedBox_reachBall_subset {n m : ℕ} {ιS ιA : Type*}
    {lo hi : Fin n → ℝ} {pad Lfξ Lfv η μ : ℝ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hf_box : ∀ i j, f (centerS i) (centerA j) ∈ Set.univ.pi fun k ↦ Set.Icc (lo k) (hi k))
    (hrad : Lfξ * η + Lfv * μ ≤ pad) (i : ιS) (j : ιA) :
    reachBall f Lfξ Lfv η μ centerS centerA i j ⊆
      Set.univ.pi fun k ↦ Set.Icc (lo k - pad) (hi k + pad) := by
  intro y hy
  rw [mem_reachBall_iff_norm] at hy
  have hc := Set.mem_univ_pi.mp (hf_box i j)
  refine Set.mem_univ_pi.mpr fun k ↦ ?_
  have hk : |y k - f (centerS i) (centerA j) k| ≤ pad := by
    have h1 := norm_le_pi_norm (y - f (centerS i) (centerA j)) k
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans (hy.trans hrad)
  have hle := abs_le.mp hk
  exact ⟨by linarith [(hc k).1], by linarith [(hc k).2]⟩

private lemma paddedBox_symTrans_nonempty {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {cellS : ιS → Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hrad : 0 ≤ Lfξ * η + Lfv * μ)
    (hf_cov : ∀ i j, ∃ i', f (centerS i) (centerA j) ∈ cellS i') :
    ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerS centerA i,
      (symTrans cellS f Lfξ Lfv η μ centerS centerA i j).Nonempty := by
  intro i j _
  obtain ⟨i', hi'⟩ := hf_cov i j
  exact ⟨i', mem_symTrans_iff.mpr
    ⟨f (centerS i) (centerA j), hi', Metric.mem_closedBall_self hrad⟩⟩

private lemma paddedBox_step_cov {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellS : ιS → Set (Fin n → ℝ)} {cellA : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hsubS : ∀ i, cellS i ⊆ S) (hsubA : ∀ j, cellA j ⊆ A)
    (hcenterS : ∀ i, centerS i ∈ cellS i) (hcenterA : ∀ j, centerA j ∈ cellA j)
    (hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ μ)
    (hf_mem : ∀ ξ v, ∃ i', f ξ v ∈ cellS i') :
    ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerS centerA i}),
      ∀ ξ ∈ cellS i, ∀ v ∈ cellA j.1,
        ∃ i' ∈ symTrans cellS f Lfξ Lfv η μ centerS centerA i j.1, f ξ v ∈ cellS i' := by
  intro i j ξ hξ v hv
  have hreach := f_mem_reachBall hf (hsubS i hξ) (hsubS i (hcenterS i))
    (hsubA j.1 hv) (hsubA j.1 (hcenterA j.1)) (hradS i ξ hξ) (hradA j.1 v hv)
  obtain ⟨i', hi'⟩ := hf_mem ξ v
  exact ⟨i', mem_symTrans_iff.mpr ⟨f ξ v, hi', hreach⟩, hi'⟩

private lemma paddedBox_closedLoop_worstCase {n m : ℕ} {ιS ιA : Type*} [Fintype ιS] [Fintype ιA]
    {S S_inner : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellS : ιS → Set (Fin n → ℝ)} {cellA : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv Lgξ Lgv η μ γ : ℝ}
    {centerS : ιS → Fin n → ℝ} {centerA : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hsubS : ∀ i, cellS i ⊆ S) (hcompS : ∀ i, IsCompact (cellS i))
    (hcompA : ∀ j, IsCompact (cellA j)) (hsubA : ∀ j, cellA j ⊆ A)
    (hcenterS : ∀ i, centerS i ∈ cellS i) (hcenterA : ∀ j, centerA j ∈ cellA j)
    (hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerS centerA i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerS centerA i,
      (symTrans cellS f Lfξ Lfv η μ centerS centerA i j).Nonempty)
    (hf_inner : ∀ ξ v, f ξ v ∈ S_inner)
    (selectCell : (Fin n → ℝ) → ιS) (hsel : ∀ ξ ∈ S_inner, ξ ∈ cellS (selectCell ξ))
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S_inner) :
    let cMin := refinedMinController S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hE hΔ hγ₀ hγ₁ selectCell
    let ξ : ℕ → Fin n → ℝ := fun t ↦ closedLoopTraj f cMin t ξ₀
    let v : ℕ → Fin m → ℝ := fun t ↦ cMin (ξ t)
    (∀ t : ℕ, ξ t ∈ S_inner) ∧
    symMinOptValue S cellS cellA f g Lfξ Lfv η μ centerS centerA
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) ≤ contDiscountedReturn g γ ξ v ∧
      contDiscountedReturn g γ ξ v ≤
        symMaxOptValue S cellS cellA f g Lfξ Lfv η μ centerS centerA
          hE hΔ hγ₀ hγ₁ (selectCell ξ₀) := by
  intro cMin ξ v
  have hξ_mem : ∀ t : ℕ, ξ t ∈ S_inner := by
    intro t
    induction t with
    | zero => exact hξ₀
    | succ t _ =>
        change f (ξ t) (cMin (ξ t)) ∈ S_inner
        exact hf_inner (ξ t) (cMin (ξ t))
  let piMin := symMinGreedyPolicy S cellS cellA f g Lfξ Lfv η μ centerS centerA hE hΔ hγ₀ hγ₁
  let s : ℕ → ιS := fun t ↦ selectCell (ξ t)
  have hs_step : ∀ t : ℕ,
      s (t + 1) ∈ symTrans cellS f Lfξ Lfv η μ centerS centerA (s t) (piMin (s t)).1 := by
    intro t
    have hcell_t : ξ t ∈ cellS (s t) := hsel (ξ t) (hξ_mem t)
    have hact_t : v t ∈ cellA (piMin (s t)).1 := hcenterA (piMin (s t)).1
    have hreach := f_mem_reachBall hf (hsubS (s t) hcell_t) (hsubS (s t) (hcenterS (s t)))
      (hsubA (piMin (s t)).1 hact_t) (hsubA (piMin (s t)).1 (hcenterA (piMin (s t)).1))
      (hradS (s t) (ξ t) hcell_t) (hradA (piMin (s t)).1 (v t) hact_t)
    exact mem_symTrans_iff.mpr ⟨ξ (t + 1), hsel (ξ (t + 1)) (hξ_mem (t + 1)), hreach⟩
  obtain ⟨Mg, _, hMg⟩ := exists_reward_bound_of_compact hS hAcomp hg
  have hγabs : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hsum_cont : Summable (fun t : ℕ ↦ γ ^ t * g (ξ t) (v t)) :=
    summable_contDiscountedReturn g hγabs fun t ↦
      hMg (ξ t) (hsubS (s t) (hsel (ξ t) (hξ_mem t))) (v t) (hsubA _ (hcenterA (piMin (s t)).1))
  have hsum_min : Summable (fun t : ℕ ↦
      γ ^ t * symRewardMin cellS cellA g (s (0 + t)) (piMin (s (0 + t))).1) :=
    ProbabilityTheory.summable_ndReturn_policy
      (symEnabled S f Lfξ Lfv η μ centerS centerA) (symRewardMin cellS cellA g) hγabs piMin s 0
  have hsum_max : Summable (fun t : ℕ ↦
      γ ^ t * symRewardMax cellS cellA g (s (0 + t)) (piMin (s (0 + t))).1) :=
    ProbabilityTheory.summable_ndReturn_policy
      (symEnabled S f Lfξ Lfv η μ centerS centerA) (symRewardMax cellS cellA g) hγabs piMin s 0
  have hrew : ∀ t : ℕ,
      symRewardMin cellS cellA g (s t) (piMin (s t)).1 ≤ g (ξ t) (v t) ∧
      g (ξ t) (v t) ≤ symRewardMax cellS cellA g (s t) (piMin (s t)).1 := fun t ↦
    symRewardMin_le_reward_le_symRewardMax hg (hcompS (s t)) (hcompA (piMin (s t)).1)
      (hsubS (s t)) (fun _ _ ↦ hsubA (piMin (s t)).1) (hsel (ξ t) (hξ_mem t))
      (hcenterA (piMin (s t)).1)
  have htsum_lo :
      ProbabilityTheory.ndReturn (symRewardMin cellS cellA g) γ s
          (fun t ↦ (piMin (s t)).1) 0 ≤ contDiscountedReturn g γ ξ v := by
    rw [ProbabilityTheory.ndReturn_def, contDiscountedReturn_def]
    refine hsum_min.tsum_le_tsum (fun t ↦ ?_) hsum_cont
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hrew t).1 (pow_nonneg hγ₀ t)
  have htsum_hi :
      contDiscountedReturn g γ ξ v ≤
        ProbabilityTheory.ndReturn (symRewardMax cellS cellA g) γ s
          (fun t ↦ (piMin (s t)).1) 0 := by
    rw [contDiscountedReturn_def, ProbabilityTheory.ndReturn_def]
    refine hsum_cont.tsum_le_tsum (fun t ↦ ?_) hsum_max
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hrew t).2 (pow_nonneg hγ₀ t)
  have hpol_lo := ProbabilityTheory.ndMinPolicyValue_le_ndReturn
    (symEnabled S f Lfξ Lfv η μ centerS centerA)
    (symTrans cellS f Lfξ Lfv η μ centerS centerA) hΔ
    (symRewardMin cellS cellA g) hγ₀ hγ₁ piMin hs_step 0
  have hpol_hi := ProbabilityTheory.ndReturn_le_ndMaxPolicyValue
    (symEnabled S f Lfξ Lfv η μ centerS centerA)
    (symTrans cellS f Lfξ Lfv η μ centerS centerA) hΔ
    (symRewardMax cellS cellA g) hγ₀ hγ₁ piMin hs_step 0
  have hcor := cor2_symGreedyPolicies S cellS cellA f g Lfξ Lfv η μ
    centerS centerA hE hΔ hγ₀ hγ₁
  have hmin_eq : symMinPolicyValue S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) =
      symMinOptValue S cellS cellA f g Lfξ Lfv η μ centerS centerA
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) :=
    congr_fun hcor.2.1 (selectCell ξ₀)
  have hmax_le : symMaxPolicyValue S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) ≤
      symMaxOptValue S cellS cellA f g Lfξ Lfv η μ centerS centerA
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) :=
    ProbabilityTheory.ndMaxPolicyValue_le_ndMaxOptValue
      (symEnabled S f Lfξ Lfv η μ centerS centerA) hE
      (symTrans cellS f Lfξ Lfv η μ centerS centerA) hΔ
      (symRewardMax cellS cellA g) hγ₀ hγ₁ piMin (selectCell ξ₀)
  change symMinPolicyValue S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) ≤ _ at hpol_lo
  change _ ≤ symMaxPolicyValue S cellS cellA f g Lfξ Lfv η μ
      centerS centerA hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) at hpol_hi
  exact ⟨hξ_mem, hmin_eq ▸ (hpol_lo.trans htsum_lo), (htsum_hi.trans hpol_hi).trans hmax_le⟩

end BoxClampingAndHelpers

/-! ### Section VIII-A: Mountain Car Control Problem and Non-Similarity Ratio -/

section MountainCarCaseStudy

/-- Lower state-space bounds $(-1.2, -0.07)$ for the Mountain Car control problem. -/
def mountainCarLo : Fin 2 → ℝ := fun i ↦ if i = 0 then -6 / 5 else -7 / 100

/-- Definitional unfolding of `mountainCarLo`. -/
theorem mountainCarLo_def :
    mountainCarLo = fun i : Fin 2 ↦ if i = 0 then (-6 / 5 : ℝ) else -7 / 100 := rfl

/-- Coordinatewise evaluation of `mountainCarLo`. -/
@[simp, grind =]
theorem mountainCarLo_apply (i : Fin 2) :
    mountainCarLo i = if i = 0 then (-6 / 5 : ℝ) else -7 / 100 := rfl

/-- Upper state-space bounds $(0.6, 0.07)$ for the Mountain Car control problem. -/
def mountainCarHi : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 5 else 7 / 100

/-- Definitional unfolding of `mountainCarHi`. -/
theorem mountainCarHi_def :
    mountainCarHi = fun i : Fin 2 ↦ if i = 0 then (3 / 5 : ℝ) else 7 / 100 := rfl

/-- Coordinatewise evaluation of `mountainCarHi`. -/
@[simp, grind =]
theorem mountainCarHi_apply (i : Fin 2) :
    mountainCarHi i = if i = 0 then (3 / 5 : ℝ) else 7 / 100 := rfl

private lemma mountainCarLo_le_hi : ∀ i : Fin 2, mountainCarLo i ≤ mountainCarHi i := by
  intro i
  fin_cases i <;> norm_num

/-- Continuous state box $\mathcal{S} = [-1.2, 0.6] \times [-0.07, 0.07]$ for the Mountain Car
problem. -/
def mountainCarState : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (mountainCarLo i) (mountainCarHi i)

/-- Definitional unfolding of `mountainCarState`. -/
theorem mountainCarState_def :
    mountainCarState = Set.univ.pi fun i ↦ Set.Icc (mountainCarLo i) (mountainCarHi i) := rfl

/-- Membership characterization for `mountainCarState`. -/
@[simp, grind =]
theorem mem_mountainCarState_iff (ξ : Fin 2 → ℝ) :
    ξ ∈ mountainCarState ↔ ∀ i, mountainCarLo i ≤ ξ i ∧ ξ i ≤ mountainCarHi i :=
  Set.mem_univ_pi

/-- Continuous control-input box $\mathcal{A} = [-1, 1]$ for the Mountain Car problem. -/
def mountainCarAction : Set (Fin 1 → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `mountainCarAction`. -/
theorem mountainCarAction_def :
    mountainCarAction = Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1 := rfl

/-- Membership characterization for `mountainCarAction`. -/
@[simp, grind =]
theorem mem_mountainCarAction_iff (v : Fin 1 → ℝ) :
    v ∈ mountainCarAction ↔ ∀ i, (-1 : ℝ) ≤ v i ∧ v i ≤ 1 :=
  Set.mem_univ_pi

/-- Discrete-time nonlinear Mountain Car dynamics
$f(\xi, v) = (\xi_0 + \xi_1,\, \xi_1 - 0.0025 \cos(3 \xi_0) + 0.001 v_0)$. -/
def mountainCarDyn (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then ξ 0 + ξ 1 else ξ 1 - (1 / 400) * Real.cos (3 * ξ 0) + (1 / 1000) * v 0

/-- Definitional unfolding of `mountainCarDyn`. -/
theorem mountainCarDyn_def (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    mountainCarDyn ξ v = fun i ↦
      if i = 0 then ξ 0 + ξ 1 else ξ 1 - (1 / 400) * Real.cos (3 * ξ 0) + (1 / 1000) * v 0 :=
  rfl

/-- Coordinatewise evaluation of `mountainCarDyn`. -/
@[simp, grind =]
theorem mountainCarDyn_apply (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) (i : Fin 2) :
    mountainCarDyn ξ v i =
      if i = 0 then ξ 0 + ξ 1 else ξ 1 - (1 / 400) * Real.cos (3 * ξ 0) + (1 / 1000) * v 0 :=
  rfl

/-- Box-clamped discrete-time Mountain Car dynamics projecting `mountainCarDyn ξ v` onto
`mountainCarState`. -/
def mountainCarClampedDyn (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) : Fin 2 → ℝ :=
  clampBox mountainCarLo mountainCarHi (mountainCarDyn ξ v)

/-- Definitional unfolding of `mountainCarClampedDyn`. -/
theorem mountainCarClampedDyn_def (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    mountainCarClampedDyn ξ v = clampBox mountainCarLo mountainCarHi (mountainCarDyn ξ v) := rfl

/-- Coordinatewise evaluation of `mountainCarClampedDyn`. -/
@[simp, grind =]
theorem mountainCarClampedDyn_apply (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) (i : Fin 2) :
    mountainCarClampedDyn ξ v i = clampBox mountainCarLo mountainCarHi (mountainCarDyn ξ v) i :=
  rfl

/-- Gym goal-indicator reward for the Mountain Car problem: $0$ once position reaches
$\xi_0 \ge 0.6$, and $-1$ otherwise. -/
def mountainCarGoalReward (ξ : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  if (3 / 5 : ℝ) ≤ ξ 0 then 0 else -1

/-- Definitional unfolding of `mountainCarGoalReward`. -/
theorem mountainCarGoalReward_def (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    mountainCarGoalReward ξ v = if (3 / 5 : ℝ) ≤ ξ 0 then 0 else -1 := rfl

/-- Evaluation formula for `mountainCarGoalReward`. -/
@[simp, grind =]
theorem mountainCarGoalReward_apply (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    mountainCarGoalReward ξ v = if (3 / 5 : ℝ) ≤ ξ 0 then 0 else -1 := rfl

/-- Smooth quadratic goal-distance reward $g(\xi, v) = -(0.6 - \xi_0)^2$ for the Mountain Car
problem. -/
def mountainCarSmoothReward (ξ : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  -((3 / 5 : ℝ) - ξ 0) ^ 2

/-- Definitional unfolding of `mountainCarSmoothReward`. -/
theorem mountainCarSmoothReward_def (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    mountainCarSmoothReward ξ v = -((3 / 5 : ℝ) - ξ 0) ^ 2 := rfl

/-- Evaluation formula for `mountainCarSmoothReward`. -/
@[simp, grind =]
theorem mountainCarSmoothReward_apply (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    mountainCarSmoothReward ξ v = -((3 / 5 : ℝ) - ξ 0) ^ 2 := rfl

private lemma mountainCar_global_lipschitz (ξ ξ' : Fin 2 → ℝ) (v v' : Fin 1 → ℝ) :
    ‖mountainCarDyn ξ v - mountainCarDyn ξ' v'‖ ≤
      2 * ‖ξ - ξ'‖ + (1 / 1000) * ‖v - v'‖ := by
  have h0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have h1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have hv : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  fin_cases i
  · change |(ξ 0 + ξ 1) - (ξ' 0 + ξ' 1)| ≤ 2 * ‖ξ - ξ'‖ + 1 / 1000 * ‖v - v'‖
    have habs := abs_add_le (ξ 0 - ξ' 0) (ξ 1 - ξ' 1)
    rw [show (ξ 0 + ξ 1) - (ξ' 0 + ξ' 1) = (ξ 0 - ξ' 0) + (ξ 1 - ξ' 1) by ring]
    linarith [norm_nonneg (v - v')]
  · change |(ξ 1 - 1 / 400 * Real.cos (3 * ξ 0) + 1 / 1000 * v 0) -
        (ξ' 1 - 1 / 400 * Real.cos (3 * ξ' 0) + 1 / 1000 * v' 0)| ≤
      2 * ‖ξ - ξ'‖ + 1 / 1000 * ‖v - v'‖
    have hcos : |Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)| ≤ 3 * |ξ 0 - ξ' 0| := by
      simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (3 * ξ 0) (3 * ξ' 0)
    have habs1 := abs_add_le (ξ 1 - ξ' 1)
      (-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)) + 1 / 1000 * (v 0 - v' 0))
    have habs2 := abs_add_le (-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)))
      (1 / 1000 * (v 0 - v' 0))
    have hm1 : |-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0))| ≤
        3 / 400 * ‖ξ - ξ'‖ := by
      rw [abs_mul, show |(-1 / 400 : ℝ)| = 1 / 400 by norm_num]
      linarith
    have hm2 : |1 / 1000 * (v 0 - v' 0)| ≤ 1 / 1000 * ‖v - v'‖ := by
      rw [abs_mul, show |(1 / 1000 : ℝ)| = 1 / 1000 by norm_num]
      linarith
    rw [show (ξ 1 - 1 / 400 * Real.cos (3 * ξ 0) + 1 / 1000 * v 0) -
        (ξ' 1 - 1 / 400 * Real.cos (3 * ξ' 0) + 1 / 1000 * v' 0) =
        (ξ 1 - ξ' 1) + (-1 / 400 * (Real.cos (3 * ξ 0) - Real.cos (3 * ξ' 0)) +
          1 / 1000 * (v 0 - v' 0)) by ring]
    linarith [norm_nonneg (ξ - ξ')]

/-- Global $\ell_\infty$ dynamics Lipschitz bound for `mountainCarDyn` with constants
$L_{f\xi} = 2$ and $L_{fv} = 1 / 1000$. -/
theorem mountainCar_isDynamicsLipschitz :
    IsDynamicsLipschitz Set.univ (fun _ ↦ mountainCarAction) mountainCarDyn 2 (1 / 1000) :=
  ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦ mountainCar_global_lipschitz ξ ξ' v v'⟩

private lemma mountainCarClamped_global_lipschitz (ξ ξ' : Fin 2 → ℝ) (v v' : Fin 1 → ℝ) :
    ‖mountainCarClampedDyn ξ v - mountainCarClampedDyn ξ' v'‖ ≤
      2 * ‖ξ - ξ'‖ + (1 / 1000) * ‖v - v'‖ :=
  (norm_clampBox_sub_le mountainCarLo mountainCarHi (mountainCarDyn ξ v)
    (mountainCarDyn ξ' v')).trans (mountainCar_global_lipschitz ξ ξ' v v')

/-- Dynamics Lipschitz bound for `mountainCarClampedDyn` on `mountainCarState × mountainCarAction`
with constants $L_{f\xi} = 2$ and $L_{fv} = 1 / 1000$. -/
theorem mountainCarClamped_isDynamicsLipschitz :
    IsDynamicsLipschitz mountainCarState (fun _ ↦ mountainCarAction)
      mountainCarClampedDyn 2 (1 / 1000) :=
  ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦
    mountainCarClamped_global_lipschitz ξ ξ' v v'⟩

/-- Every step of `mountainCarClampedDyn` maps into `mountainCarState`. -/
theorem mountainCarClampedDyn_mem_state (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    mountainCarClampedDyn ξ v ∈ mountainCarState :=
  clampBox_mem_box mountainCarLo_le_hi (mountainCarDyn ξ v)

/-- Reward Lipschitz bound for `mountainCarSmoothReward` on `mountainCarState` with constants
$L_{g\xi} = 18 / 5$ and $L_{gv} = 0$. -/
theorem mountainCarSmoothReward_isRewardLipschitz :
    IsRewardLipschitz mountainCarState (fun _ ↦ mountainCarAction)
      mountainCarSmoothReward (18 / 5) 0 := by
  refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' v _ v' _ ↦ ?_⟩
  have hξ0 := (mem_mountainCarState_iff ξ).mp hξ 0
  have hξ'0 := (mem_mountainCarState_iff ξ').mp hξ' 0
  simp only [mountainCarLo_apply, mountainCarHi_apply, ↓reduceIte] at hξ0 hξ'0
  have hsum : |(3 / 5 - ξ 0) + (3 / 5 - ξ' 0)| ≤ 18 / 5 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have hmul := mul_le_mul hd0 hsum (abs_nonneg _) (norm_nonneg _)
  simp only [mountainCarSmoothReward_apply]
  rw [show -((3 / 5 : ℝ) - ξ 0) ^ 2 - -((3 / 5 : ℝ) - ξ' 0) ^ 2 =
      (ξ 0 - ξ' 0) * ((3 / 5 - ξ 0) + (3 / 5 - ξ' 0)) by ring, abs_mul]
  linarith

/-- Non-similarity ratio $\rho = |\{i \in \iota_S \mid \pi_{\min}(i) \ne \pi_{\max}(i)\}| /
|\iota_S|$ measuring disagreement between minimal and maximal optimal symbolic policies. -/
def nonSimilarRatio {ιS ιA : Type*} [Fintype ιS] [DecidableEq ιA] (piMin piMax : ιS → ιA) : ℝ :=
  ((Finset.univ.filter fun i ↦ piMin i ≠ piMax i).card : ℝ) / (Fintype.card ιS : ℝ)

/-- Definitional unfolding of `nonSimilarRatio`. -/
theorem nonSimilarRatio_def {ιS ιA : Type*} [Fintype ιS] [DecidableEq ιA]
    (piMin piMax : ιS → ιA) :
    nonSimilarRatio piMin piMax =
      ((Finset.univ.filter fun i ↦ piMin i ≠ piMax i).card : ℝ) / (Fintype.card ιS : ℝ) := rfl

/-- Evaluation formula for `nonSimilarRatio`. -/
@[simp, grind =]
theorem nonSimilarRatio_apply {ιS ιA : Type*} [Fintype ιS] [DecidableEq ιA]
    (piMin piMax : ιS → ιA) :
    nonSimilarRatio piMin piMax =
      ((Finset.univ.filter fun i ↦ piMin i ≠ piMax i).card : ℝ) / (Fintype.card ιS : ℝ) := rfl

/-- The policy non-similarity ratio $\rho$ is nonnegative. -/
theorem nonSimilarRatio_nonneg {ιS ιA : Type*} [Fintype ιS] [DecidableEq ιA]
    (piMin piMax : ιS → ιA) : 0 ≤ nonSimilarRatio piMin piMax :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The policy non-similarity ratio $\rho$ is bounded above by $1$. -/
theorem nonSimilarRatio_le_one {ιS ιA : Type*} [Fintype ιS] [DecidableEq ιA]
    (piMin piMax : ιS → ιA) : nonSimilarRatio piMin piMax ≤ 1 := by
  rw [nonSimilarRatio_apply]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le Finset.univ (fun i ↦ piMin i ≠ piMax i)).trans_eq
    Finset.card_univ

/-- The policy non-similarity ratio $\rho$ vanishes if and only if $\pi_{\min} = \pi_{\max}$. -/
theorem nonSimilarRatio_eq_zero_iff {ιS ιA : Type*} [Fintype ιS] [DecidableEq ιA]
    (piMin piMax : ιS → ιA) : nonSimilarRatio piMin piMax = 0 ↔ piMin = piMax := by
  by_cases hne : Nonempty ιS
  · have hpos : (0 : ℝ) < Fintype.card ιS := Nat.cast_pos.mpr Fintype.card_pos
    rw [nonSimilarRatio_apply, div_eq_zero_iff, or_iff_left hpos.ne', Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp [funext_iff]
  · have hem : IsEmpty ιS := not_nonempty_iff.mp hne
    have hcard : Fintype.card ιS = 0 := Fintype.card_eq_zero
    simp only [nonSimilarRatio_apply, hcard, CharP.cast_eq_zero, div_zero, true_iff]
    exact funext fun i ↦ hem.elim i

/-- On the unpadded state box `mountainCarState`, clamping `mountainCarDyn` at the upper-right
boundary cell $(39, 39)$ places the center image on the boundary $\xi_0 = 0.6$, so every positive-
radius over-approximated reachable ball exits `mountainCarState` and `symEnabled` is empty at
$(39, 39)$. -/
theorem mountainCar_boundary_symEnabled_empty :
    let NS : Fin 2 → ℕ := fun _ ↦ 40
    let NA : Fin 1 → ℕ := fun _ ↦ 3
    let centerS := uniformBoxCenter mountainCarLo mountainCarHi NS
    let centerA := uniformBoxCenter (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) NA
    let iBdy : ∀ k : Fin 2, Fin (NS k) := fun _ ↦ ⟨39, by decide⟩
    symEnabled mountainCarState mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
      centerS centerA iBdy = ∅ := by
  intro NS NA centerS centerA iBdy
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_symEnabled_iff] at hj
  have hc0 : centerS iBdy 0 = 231 / 400 := by
    simp only [centerS, uniformBoxCenter_apply, iBdy, NS, mountainCarLo_apply, mountainCarHi_apply,
      ↓reduceIte]
    norm_num
  have hc1 : centerS iBdy 1 = 273 / 4000 := by
    simp only [centerS, uniformBoxCenter_apply, iBdy, NS, mountainCarLo_apply, mountainCarHi_apply,
      one_ne_zero, ↓reduceIte]
    norm_num
  have hdyn0 : mountainCarClampedDyn (centerS iBdy) (centerA j) 0 = 3 / 5 := by
    simp only [mountainCarClampedDyn_apply, clampBox_apply, mountainCarDyn_apply, ↓reduceIte,
      mountainCarLo_apply, mountainCarHi_apply, hc0, hc1]
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
  let y : Fin 2 → ℝ := fun k ↦
    if k = 0 then 3 / 5 + (2 * (9 / 400) + (1 / 1000) * (1 / 3))
    else mountainCarClampedDyn (centerS iBdy) (centerA j) 1
  have hy_ball : y ∈ reachBall mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
      centerS centerA iBdy j := by
    rw [mem_reachBall_iff_norm]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ ?_
    fin_cases k
    · change |y 0 - mountainCarClampedDyn (centerS iBdy) (centerA j) 0| ≤
        2 * (9 / 400) + 1 / 1000 * (1 / 3)
      have hy0 : y 0 = 3 / 5 + (2 * (9 / 400) + (1 / 1000) * (1 / 3)) := by
        simp only [y, ↓reduceIte]
      rw [hy0, hdyn0, add_sub_cancel_left, abs_of_pos (by norm_num)]
    · change |y 1 - mountainCarClampedDyn (centerS iBdy) (centerA j) 1| ≤
        2 * (9 / 400) + 1 / 1000 * (1 / 3)
      have hy1 : y 1 = mountainCarClampedDyn (centerS iBdy) (centerA j) 1 := by
        simp only [y, one_ne_zero, ↓reduceIte]
      rw [hy1, sub_self, abs_zero]
      norm_num
  have hy_mem := ((mem_mountainCarState_iff y).mp (hj hy_ball) 0).2
  simp only [y, ↓reduceIte, mountainCarHi_apply] at hy_mem
  norm_num at hy_mem

/-- Mountain Car case-study witness (Section VIII-A): instantiating the $40 \times 40$ state and
$3$-action uniform box partitions (`N_S = fun _ ↦ 40`, `N_A = fun _ ↦ 3`) on
`mountainCarState × mountainCarAction` (and on the padded invariant box accommodating boundary
reachable balls) verifies `prop1_altSimulation`, `thm2_symOptimalValues`,
`thm3_optQValue_sandwich`, `repaired_thm5_qGap_bound`, `alg3_symQLearning_det_tendsto`, and
`refinedMinController_worstCase_guarantee` on `mountainCarClampedDyn` with
`mountainCarSmoothReward`. -/
theorem mountainCar_caseStudy_witness :
    let NS : Fin 2 → ℕ := fun _ ↦ 40
    let NA : Fin 1 → ℕ := fun _ ↦ 3
    let loA : Fin 1 → ℝ := fun _ ↦ -1
    let hiA : Fin 1 → ℝ := fun _ ↦ 1
    let cellS := uniformBoxCell mountainCarLo mountainCarHi NS
    let centerS := uniformBoxCenter mountainCarLo mountainCarHi NS
    let cellA := uniformBoxCell loA hiA NA
    let centerA := uniformBoxCenter loA hiA NA
    let loPad : Fin 2 → ℝ := fun k ↦ mountainCarLo k - 1 / 10
    let hiPad : Fin 2 → ℝ := fun k ↦ mountainCarHi k + 1 / 10
    let SPad : Set (Fin 2 → ℝ) := Set.univ.pi fun k ↦ Set.Icc (loPad k) (hiPad k)
    let cellSPad := uniformBoxCell loPad hiPad NS
    let centerSPad := uniformBoxCenter loPad hiPad NS
    SetRel.IsFullAltSimulation
      (symTransRel cellS mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA)
      (symEnabledSet mountainCarState mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
        centerS centerA)
      (concreteTransRel mountainCarState mountainCarAction mountainCarClampedDyn)
      (enabledInputs mountainCarState mountainCarAction mountainCarClampedDyn)
      (symAltRel mountainCarState cellS) ∧
    (∃ (hE : ∀ i,
        (symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
          centerS centerA i).Nonempty)
      (hΔ : ∀ i, ∀ j ∈ symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
          centerS centerA i,
        (symTrans cellS mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
          centerS centerA i j).Nonempty)
      (hγ₀ : (0 : ℝ) ≤ 99 / 100) (hγ₁ : (99 / 100 : ℝ) < 1)
      (qStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (qMax qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)),
        {j // j ∈ symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
          centerS centerA i}) → ℝ)
      (selectCell : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k))),
      let E := symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
        centerS centerA
      let cMin := refinedMinController SPad cellS cellA mountainCarClampedDyn
        mountainCarSmoothReward 2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA
        hE hΔ hγ₀ hγ₁ selectCell
      symMinOptValue SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
          2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁ ≤
        symMaxOptValue SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
          2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁ ∧
      (∀ i (j : {j // j ∈ E i}), ∀ ξ ∈ cellS i, ∀ v ∈ cellA j.1,
        symMinOptQValue SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁ ⟨i, j⟩ ≤
          qStar ξ v ∧
        qStar ξ v ≤
          symMaxOptQValue SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁ ⟨i, j⟩) ∧
      (∀ k : ℕ, ∀ i, ∀ j : {j // j ∈ E i},
        |symMinQIter SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ
            (99 / 100) (fun _ ↦ 0) k ⟨i, j⟩ -
          symMaxQIter SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ
            (99 / 100) (fun _ ↦ 0) k ⟨i, j⟩| ≤
          2 * (symQGapState (99 / 100) 2 (1 / 1000) 0 4 0 0 0 0 k * (9 / 400) +
            symQGapAction (99 / 100) 2 (1 / 1000) 0 4 0 0 0 0 k * (1 / 3))) ∧
      Tendsto qMax atTop (𝓝 (symMaxOptQValue SPad cellS cellA mountainCarClampedDyn
        mountainCarSmoothReward 2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁)) ∧
      Tendsto qMin atTop (𝓝 (symMinOptQValue SPad cellS cellA mountainCarClampedDyn
        mountainCarSmoothReward 2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁)) ∧
      (∀ ξ ∈ mountainCarState, ξ ∈ cellS (selectCell ξ)) ∧
      (∀ ξ₀ ∈ mountainCarState,
        (∀ t : ℕ, closedLoopTraj mountainCarClampedDyn cMin t ξ₀ ∈ mountainCarState) ∧
        symMinOptValue SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁ (selectCell ξ₀) ≤
          contDiscountedReturn mountainCarSmoothReward (99 / 100)
            (fun t ↦ closedLoopTraj mountainCarClampedDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj mountainCarClampedDyn cMin t ξ₀)) ∧
        contDiscountedReturn mountainCarSmoothReward (99 / 100)
            (fun t ↦ closedLoopTraj mountainCarClampedDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj mountainCarClampedDyn cMin t ξ₀)) ≤
          symMaxOptValue SPad cellS cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA hE hΔ hγ₀ hγ₁ (selectCell ξ₀))) ∧
    (∃ (hEPad : ∀ i,
        (symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (1 / 40) (1 / 3)
          centerSPad centerA i).Nonempty)
      (hΔPad : ∀ i, ∀ j ∈ symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (1 / 40) (1 / 3)
          centerSPad centerA i,
        (symTrans cellSPad mountainCarClampedDyn 2 (1 / 1000) (1 / 40) (1 / 3)
          centerSPad centerA i j).Nonempty)
      (hγ₀ : (0 : ℝ) ≤ 99 / 100) (hγ₁ : (99 / 100 : ℝ) < 1)
      (selectPad : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k))),
      let cMinPad := refinedMinController SPad cellSPad cellA mountainCarClampedDyn
        mountainCarSmoothReward 2 (1 / 1000) (1 / 40) (1 / 3) centerSPad centerA
        hEPad hΔPad hγ₀ hγ₁ selectPad
      ∀ ξ₀ ∈ SPad,
        symMinOptValue SPad cellSPad cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (1 / 40) (1 / 3) centerSPad centerA hEPad hΔPad hγ₀ hγ₁
            (selectPad ξ₀) ≤
          contDiscountedReturn mountainCarSmoothReward (99 / 100)
            (fun t ↦ closedLoopTraj mountainCarClampedDyn cMinPad t ξ₀)
            (fun t ↦ cMinPad (closedLoopTraj mountainCarClampedDyn cMinPad t ξ₀)) ∧
        contDiscountedReturn mountainCarSmoothReward (99 / 100)
            (fun t ↦ closedLoopTraj mountainCarClampedDyn cMinPad t ξ₀)
            (fun t ↦ cMinPad (closedLoopTraj mountainCarClampedDyn cMinPad t ξ₀)) ≤
          symMaxOptValue SPad cellSPad cellA mountainCarClampedDyn mountainCarSmoothReward
            2 (1 / 1000) (1 / 40) (1 / 3) centerSPad centerA hEPad hΔPad hγ₀ hγ₁
            (selectPad ξ₀)) := by
  intro NS NA loA hiA cellS centerS cellA centerA loPad hiPad SPad cellSPad centerSPad
  have hNS : ∀ k : Fin 2, 0 < NS k := fun _ ↦ by decide
  have hNA : ∀ k : Fin 1, 0 < NA k := fun _ ↦ by decide
  have hboxA : ∀ k : Fin 1, loA k ≤ hiA k := fun _ ↦ by norm_num [loA, hiA]
  have hboxPad : ∀ k : Fin 2, loPad k ≤ hiPad k := fun k ↦ by
    have hk := mountainCarLo_le_hi k
    dsimp [loPad, hiPad]
    fin_cases k <;> norm_num at hk ⊢
  have hcovS : mountainCarState = ⋃ i, cellS i :=
    iUnion_uniformBoxCell_eq_box mountainCarLo mountainCarHi NS hNS mountainCarLo_le_hi
  have hcovA : mountainCarAction = ⋃ j, cellA j :=
    iUnion_uniformBoxCell_eq_box loA hiA NA hNA hboxA
  have hcovPad : SPad = ⋃ i, cellSPad i :=
    iUnion_uniformBoxCell_eq_box loPad hiPad NS hNS hboxPad
  have hsubA : ∀ j, cellA j ⊆ mountainCarAction :=
    fun j ↦ uniformBoxCell_subset_box loA hiA NA j hNA hboxA
  have hcenterS : ∀ i, centerS i ∈ cellS i :=
    fun i ↦ uniformBoxCenter_mem_uniformBoxCell mountainCarLo mountainCarHi NS i mountainCarLo_le_hi
  have hcenterA : ∀ j, centerA j ∈ cellA j :=
    fun j ↦ uniformBoxCenter_mem_uniformBoxCell loA hiA NA j hboxA
  have hcenterPad : ∀ i, centerSPad i ∈ cellSPad i :=
    fun i ↦ uniformBoxCenter_mem_uniformBoxCell loPad hiPad NS i hboxPad
  have hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ 9 / 400 :=
    fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le mountainCarLo mountainCarHi NS i (by norm_num)
      (fun k ↦ by fin_cases k <;> simp [NS] <;> norm_num) hξ
  have hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ 1 / 3 :=
    fun j v hv ↦ norm_sub_uniformBoxCenter_le loA hiA NA j (by norm_num)
      (fun _ ↦ by simp [loA, hiA, NA]; norm_num) hv
  have hradPad : ∀ i, ∀ ξ ∈ cellSPad i, ‖ξ - centerSPad i‖ ≤ 1 / 40 :=
    fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le loPad hiPad NS i (by norm_num)
      (fun k ↦ by
        dsimp [loPad, hiPad, NS]
        fin_cases k <;> simp <;> norm_num) hξ
  have halt := prop1_altSimulation mountainCarClamped_isDynamicsLipschitz hcovS
    hcenterS hcenterA hsubA hradS hradA
  have hinner_sub : mountainCarState ⊆ SPad := by
    intro ξ hξ
    have hξm := (mem_mountainCarState_iff ξ).mp hξ
    refine Set.mem_univ_pi.mpr fun k ↦ ?_
    have hk := hξm k
    dsimp [loPad, hiPad]
    fin_cases k <;> norm_num at hk ⊢ <;> constructor <;> linarith
  have hsubS : ∀ i, cellS i ⊆ SPad := fun i ↦
    (uniformBoxCell_subset_box mountainCarLo mountainCarHi NS i hNS mountainCarLo_le_hi).trans
      hinner_sub
  have hsubSPad : ∀ i, cellSPad i ⊆ SPad :=
    fun i ↦ uniformBoxCell_subset_box loPad hiPad NS i hNS hboxPad
  have hf_pad : IsDynamicsLipschitz SPad (fun _ ↦ mountainCarAction)
      mountainCarClampedDyn 2 (1 / 1000) :=
    ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦
      mountainCarClamped_global_lipschitz ξ ξ' v v'⟩
  have hg_pad : IsRewardLipschitz SPad (fun _ ↦ mountainCarAction)
      mountainCarSmoothReward 4 0 := by
    refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' v _ v' _ ↦ ?_⟩
    have hξ0 := Set.mem_Icc.mp (Set.mem_univ_pi.mp hξ 0)
    have hξ'0 := Set.mem_Icc.mp (Set.mem_univ_pi.mp hξ' 0)
    dsimp [loPad, hiPad, mountainCarLo, mountainCarHi] at hξ0 hξ'0
    norm_num at hξ0 hξ'0
    have hsum : |(3 / 5 - ξ 0) + (3 / 5 - ξ' 0)| ≤ 4 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
    have hmul := mul_le_mul hd0 hsum (abs_nonneg _) (norm_nonneg _)
    rw [mountainCarSmoothReward_apply, mountainCarSmoothReward_apply]
    rw [show -((3 / 5 : ℝ) - ξ 0) ^ 2 - -((3 / 5 : ℝ) - ξ' 0) ^ 2 =
        (ξ 0 - ξ' 0) * ((3 / 5 - ξ 0) + (3 / 5 - ξ' 0)) by ring, abs_mul]
    linarith
  have hreach_sub : ∀ i j,
      reachBall mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA i j ⊆
        SPad :=
    paddedBox_reachBall_subset (fun i j ↦ mountainCarClampedDyn_mem_state (centerS i) (centerA j))
      (by norm_num)
  have hE : ∀ i,
      (symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
        centerS centerA i).Nonempty :=
    symEnabled_nonempty_of_invariant hreach_sub
  have hΔ : ∀ i, ∀ j ∈ symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
        centerS centerA i,
      (symTrans cellS mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
        centerS centerA i j).Nonempty :=
    paddedBox_symTrans_nonempty (by norm_num)
      (fun i j ↦ Set.mem_iUnion.mp
        (hcovS ▸ mountainCarClampedDyn_mem_state (centerS i) (centerA j)))
  have hstep_cov := paddedBox_step_cov hf_pad hsubS hsubA hcenterS hcenterA hradS hradA
    (fun ξ v ↦ Set.mem_iUnion.mp (hcovS ▸ mountainCarClampedDyn_mem_state ξ v))
  have hact_cov := symEnabled_act_cov_of_const hsubS (fun _ _ ↦ rfl) hcovA
    (symEnabled_eq_univ_of_invariant hreach_sub)
  have hScomp : IsCompact SPad := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAcomp : IsCompact mountainCarAction := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hneA_set : mountainCarAction.Nonempty :=
    ⟨0, (mem_mountainCarAction_iff 0).mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hinv_pad : ∀ ξ ∈ SPad, ∀ v ∈ mountainCarAction, mountainCarClampedDyn ξ v ∈ SPad :=
    fun ξ _ v _ ↦ hinner_sub (mountainCarClampedDyn_mem_state ξ v)
  obtain ⟨qStar, _, _, _, hsand⟩ := thm3_optQValue_sandwich
    (S := SPad) (A := mountainCarAction) (A_adm := fun _ ↦ mountainCarAction)
    (cellState := cellS) (cellAction := cellA)
    (f := mountainCarClampedDyn) (g := mountainCarSmoothReward)
    (Lfξ := 2) (Lfv := 1 / 1000) (LA := 0) (Lgξ := 4) (Lgv := 0)
    (η := 9 / 400) (μ := 1 / 3) (γ := 99 / 100)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) (by norm_num) hScomp hAcomp (fun _ _ ↦ Set.Subset.rfl) hinv_pad
    (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp) hf_pad
    (isAdmissibleHausdorffLipschitz_const SPad mountainCarAction) hg_pad hsubS
    (fun i ↦ isCompact_uniformBoxCell mountainCarLo mountainCarHi NS i)
    (fun j ↦ uniformBoxCell_nonempty loA hiA NA j hboxA)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hE hΔ hstep_cov hact_cov
  have hgap := repaired_thm5_qGap_bound
    (S := SPad) (A_adm := fun _ ↦ mountainCarAction)
    (cellState := cellS) (cellAction := cellA)
    (f := mountainCarClampedDyn) (g := mountainCarSmoothReward) (q₀ := fun _ _ ↦ 0)
    (Lfξ := 2) (Lfv := 1 / 1000) (LA := 0) (Lgξ := 4) (Lgv := 0)
    (Lξ₀ := 0) (Lv₀ := 0) (Mξ₀ := 0) (Mv₀ := 0)
    (η := 9 / 400) (μ := 1 / 3) (γ := 99 / 100)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) hinv_pad (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp) hf_pad
    (isAdmissibleHausdorffLipschitz_const SPad mountainCarAction) hg_pad
    (isQInitLipschitz_zero SPad _) hsubS
    (fun i ↦ isCompact_uniformBoxCell mountainCarLo mountainCarHi NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
    (isQInitOrdered_zero SPad cellS cellA mountainCarClampedDyn 2 (1 / 1000)
      (9 / 400) (1 / 3) centerS centerA)
    (fun _ _ ↦ by norm_num)
  let α : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)),
      {j // j ∈ symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3)
        centerS centerA i}) → ℝ :=
    fun k _ ↦ 1 / ((k : ℝ) + 1)
  have hα₀ : ∀ k ij, 0 ≤ α k ij := fun k _ ↦ by positivity
  have hα₁ : ∀ k ij, α k ij ≤ 1 := fun k _ ↦ by
    dsimp [α]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hα_ns : ∀ ij, ¬ Summable (fun k ↦ α k ij) := fun _ ↦
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.not_summable
  let E := symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA
  let Δ := symTrans cellS mountainCarClampedDyn 2 (1 / 1000) (9 / 400) (1 / 3) centerS centerA
  let qMax : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMaxOptQBellmanOp E hE Δ hΔ
        (symRewardMax cellS cellA mountainCarSmoothReward) (99 / 100) prev ij)
  let qMin : ℕ → (Σ i : (∀ k : Fin 2, Fin (NS k)), {j // j ∈ E i}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun k prev ij ↦ (1 - α k ij) * prev ij + α k ij *
      ProbabilityTheory.ndMinOptQBellmanOp E hE Δ hΔ
        (symRewardMin cellS cellA mountainCarSmoothReward) (99 / 100) prev ij)
  obtain ⟨hqMax_conv, hqMin_conv⟩ := alg3_symQLearning_det_tendsto SPad cellS cellA
    mountainCarClampedDyn mountainCarSmoothReward 2 (1 / 1000) (9 / 400) (1 / 3)
    centerS centerA hE hΔ (γ := 99 / 100) (by norm_num) (by norm_num)
    (qMax := qMax) (qMin := qMin)
    (fun _ _ ↦ by dsimp [qMax, E, Δ]; simp only [add_zero])
    (fun _ _ ↦ by dsimp [qMin, E, Δ]; simp only [add_zero])
    hα₀ hα₁ hα₀ hα₁ hα_ns hα_ns (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
  classical
  let selectCell : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)) := fun ξ ↦
    if h : ξ ∈ mountainCarState then (Set.mem_iUnion.mp (hcovS ▸ h)).choose
    else fun _ ↦ ⟨0, by decide⟩
  have hsel : ∀ ξ ∈ mountainCarState, ξ ∈ cellS (selectCell ξ) := by
    intro ξ hξ
    simp only [selectCell, hξ, ↓reduceDIte]
    exact (Set.mem_iUnion.mp (hcovS ▸ hξ)).choose_spec
  have hreach_pad : ∀ i j,
      reachBall mountainCarClampedDyn 2 (1 / 1000) (1 / 40) (1 / 3)
        centerSPad centerA i j ⊆ SPad :=
    paddedBox_reachBall_subset
      (fun i j ↦ mountainCarClampedDyn_mem_state (centerSPad i) (centerA j)) (by norm_num)
  have hEPad : ∀ i,
      (symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (1 / 40) (1 / 3)
        centerSPad centerA i).Nonempty :=
    symEnabled_nonempty_of_invariant hreach_pad
  have hΔPad : ∀ i, ∀ j ∈ symEnabled SPad mountainCarClampedDyn 2 (1 / 1000) (1 / 40) (1 / 3)
        centerSPad centerA i,
      (symTrans cellSPad mountainCarClampedDyn 2 (1 / 1000) (1 / 40) (1 / 3)
        centerSPad centerA i j).Nonempty :=
    fun _ _ hj ↦ symTrans_nonempty_of_enabled (by norm_num) hcovPad hj
  let selectPad : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)) := fun ξ ↦
    if h : ξ ∈ SPad then (Set.mem_iUnion.mp (hcovPad ▸ h)).choose
    else fun _ ↦ ⟨0, by decide⟩
  have hselPad : ∀ ξ ∈ SPad, ξ ∈ cellSPad (selectPad ξ) := by
    intro ξ hξ
    simp only [selectPad, hξ, ↓reduceDIte]
    exact (Set.mem_iUnion.mp (hcovPad ▸ hξ)).choose_spec
  refine ⟨halt, ?_, ?_⟩
  · exact ⟨hE, hΔ, by norm_num, by norm_num, qStar, qMax, qMin, selectCell,
      (symMinOptValue_le_symMaxOptValue hg_pad
        (fun i ↦ uniformBoxCell_nonempty mountainCarLo mountainCarHi NS i mountainCarLo_le_hi)
        (fun i ↦ isCompact_uniformBoxCell mountainCarLo mountainCarHi NS i)
        (fun j ↦ uniformBoxCell_nonempty loA hiA NA j hboxA)
        (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
        hsubS (fun _ j _ _ ↦ hsubA j) hE hΔ (by norm_num) (by norm_num)).1,
      hsand, fun k i j ↦ (hgap k i j).1, hqMax_conv, hqMin_conv, hsel,
      fun ξ₀ hξ₀ ↦ paddedBox_closedLoop_worstCase
        (S := SPad) (S_inner := mountainCarState) (A := mountainCarAction)
        (cellS := cellS) (cellA := cellA)
        (f := mountainCarClampedDyn) (g := mountainCarSmoothReward)
        (Lfξ := 2) (Lfv := 1 / 1000) (Lgξ := 4) (Lgv := 0)
        (η := 9 / 400) (μ := 1 / 3) (γ := 99 / 100)
        (centerS := centerS) (centerA := centerA)
        (by norm_num) (by norm_num) hScomp hAcomp hf_pad hg_pad hsubS
        (fun i ↦ isCompact_uniformBoxCell mountainCarLo mountainCarHi NS i)
        (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
        hsubA hcenterS hcenterA hradS hradA hE hΔ
        mountainCarClampedDyn_mem_state selectCell hsel hξ₀⟩
  · exact ⟨hEPad, hΔPad, by norm_num, by norm_num, selectPad, fun ξ₀ hξ₀ ↦
      refinedMinController_worstCase_guarantee (by norm_num) (by norm_num) hScomp hAcomp
        hf_pad hg_pad hsubSPad (fun i ↦ isCompact_uniformBoxCell loPad hiPad NS i)
        (fun j ↦ isCompact_uniformBoxCell loA hiA NA j) hsubA hcenterPad hcenterA
        hradPad hradA hEPad hΔPad selectPad hselPad hξ₀⟩

end MountainCarCaseStudy

end Papers.arxiv_2406_01548

end

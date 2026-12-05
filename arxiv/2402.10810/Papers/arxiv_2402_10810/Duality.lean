/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Boyi Liu, Zhuoran Yang, Zhaoran
   Wang, Mengdi Wang, "Double Duality: Variational Primal-Dual Policy Optimization for
   Constrained Reinforcement Learning", arXiv:2402.10810 (v1), https://arxiv.org/abs/2402.10810v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_10810/README.md.
-/

public import Papers.arxiv_2402_10810.Visitation
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.BregmanIteration
import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Optimization.FirstOrder.StrictFejer
import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Slater Duality, Constrained Optimization Bounds, and Double Duality

Slater multiplier bounds (`ass:slater`, `lem:bound-mu`), constrained optimization appendix
(`thm:beck-theorem`, `thm:vio-bound`, `thm:bound-up`, `coro:bound-slater`), domain-restricted
Fenchel/perspective conjugates, and Sion Double Duality (`eq:minimax-prob`, `eq:maxmin-prob`) for
`main.tex` (`arXiv:2402.10810v1`, Section 3.1 & Appendix A.2).

## Main declarations & source repairs

* `slaterMultiplierBound`, `scalar_dual_level_bound_of_slater`,
  `exists_lagrangianSaddle_and_bound_of_slater`, `exists_lagrangianSaddle_visitationSet_of_slater`:
  Slater bounds (`lem:bound-mu`).
* `dualFunc`, `dualLevelSet`, `norm_dual_le_of_slater`, `norm_dual_opt_le_of_slater`: dual `ℓ₁`
  bounds (`thm:bound-up` with unrestricted `γ ∈ ℝ^p`; `coro:bound-slater` with `fOpt`).
* `perturbationValueFun`, `beck_dual_opt_iff_neg_mem_subdiff`, `vio_bound_of_dual_opt`,
  `c2mdp_violation_le_of_coupled`: `thm:beck-theorem` & repaired `2 * δ / ρ` `thm:vio-bound`.
* `restrictedConjugate`, `perspConj`, `bddAbove_restrictedConjugate_of_lipschitz`,
  `bddAbove_restrictedConjugate_of_isCompact`, `doubleDualSet`, `doubleDualKernel`,
  `doubleDuality_minimax_eq`, `doubleDuality_eq_constrained_opt`: Fenchel & Sion Double Duality.
-/
public section
noncomputable section
open BigOperators InnerProductSpace Set Topology
open scoped NNReal
namespace Papers.arxiv_2402_10810
section SlaterDuality
section Basic
variable {E : Type*}
/-- Slater multiplier upper bound `-(f x' - f xStar) / g x'` (`lem:bound-mu`, `main.tex:627`). -/
def slaterMultiplierBound (f g : E → ℝ) (x' xStar : E) : ℝ := -(f x' - f xStar) / g x'
theorem slaterMultiplierBound_def (f g : E → ℝ) (x' xStar : E) :
    slaterMultiplierBound f g x' xStar = -(f x' - f xStar) / g x' := by
  unfold slaterMultiplierBound; rfl
theorem scalarSlater_iff {X : Set E} {g : E → ℝ} :
    TauCeti.HasSlaterCondition X (fun _ : Fin 1 ↦ g) ↔ ∃ x' ∈ X, g x' < 0 := by
  simp only [TauCeti.hasSlaterCondition_iff, Fin.forall_fin_one]
theorem saddle_multiplier_le_slaterBound {X : Set E} {f g : E → ℝ} {xStar x' : E} {γStar : ℝ}
    (hx' : x' ∈ X) (hgx' : g x' < 0)
    (hsad : TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ γStar)) :
    γStar ≤ slaterMultiplierBound f g x' xStar := by
  obtain ⟨_, _, hcompl, hmin⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  have hle := hmin x' hx'
  simp only [TauCeti.ineqLagrangian_def, Fin.sum_univ_one, hcompl 0, add_zero] at hle
  rw [slaterMultiplierBound_def, show -(f x' - f xStar) / g x' = (f x' - f xStar) / (-g x') by
    rw [neg_div, div_neg], le_div_iff₀ (neg_pos.2 hgx')]; linarith
theorem scalar_dual_level_bound_of_slater {X : Set E} {f g : E → ℝ} {x' : E} {M γ : ℝ}
    (hx' : x' ∈ X) (hgx' : g x' < 0) (hlag : ∀ x ∈ X, M ≤ f x + γ * g x) :
    γ ≤ -(f x' - M) / g x' := by
  rw [show -(f x' - M) / g x' = (f x' - M) / (-g x') by rw [neg_div, div_neg],
    le_div_iff₀ (neg_pos.2 hgx')]; linarith [hlag x' hx']
theorem lagrangianSaddle_of_compl_and_min {X : Set E} {f g : E → ℝ} {xStar : E} {γStar : ℝ}
    (hxStar : xStar ∈ X) (hgxStar : g xStar ≤ 0) (hγ : 0 ≤ γStar) (hcompl : γStar * g xStar = 0)
    (hmin : ∀ x ∈ X, f xStar ≤ f x + γStar * g x) :
    TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ γStar) ∧
      IsMinOn f {x ∈ X | g x ≤ 0} xStar := by
  have hsad : TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ γStar) :=
    TauCeti.isLagrangianSaddleOn_iff_feasible_compl.2
      ⟨TauCeti.mem_ineqFeasibleSet_iff.2 ⟨hxStar, fun _ ↦ hgxStar⟩, fun _ ↦ hγ, fun _ ↦ hcompl,
        fun x hx ↦ by simpa [TauCeti.ineqLagrangian_def, hcompl] using hmin x hx⟩
  exact ⟨hsad, fun x hx ↦ TauCeti.isMinOn_of_isLagrangianSaddleOn hsad
    (TauCeti.mem_ineqFeasibleSet_iff.2 ⟨hx.1, fun _ ↦ hx.2⟩)⟩
end Basic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **Existence and Slater bound for scalar Lagrangian saddle multipliers (`lem:bound-mu`)**. -/
theorem exists_lagrangianSaddle_and_bound_of_slater {X : Set E} {f g : E → ℝ} {x' xStar : E}
    (hX : Convex ℝ X) (hf : ConvexOn ℝ X f) (hg : ConvexOn ℝ X g) (hx' : x' ∈ X) (hgx' : g x' < 0)
    (hxStar : xStar ∈ X) (hgxStar : g xStar ≤ 0) (hmin : IsMinOn f {x ∈ X | g x ≤ 0} xStar) :
    ∃ γStar : ℝ, 0 ≤ γStar ∧ γStar ≤ slaterMultiplierBound f g x' xStar ∧
      TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ γStar) := by
  have hfeas := TauCeti.mem_ineqFeasibleSet_iff (g := fun _ : Fin 1 ↦ g).2 ⟨hxStar, fun _ ↦ hgxStar⟩
  have hmin' : IsMinOn f (TauCeti.ineqFeasibleSet X (fun _ : Fin 1 ↦ g)) xStar := fun x hx ↦
    hmin ⟨(TauCeti.mem_ineqFeasibleSet_iff.1 hx).1, (TauCeti.mem_ineqFeasibleSet_iff.1 hx).2 0⟩
  obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    hX hf (fun _ ↦ hg) (scalarSlater_iff.2 ⟨x', hx', hgx'⟩) hfeas hmin'
  have hsad' : TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ lamBar 0) :=
    (show (fun _ : Fin 1 ↦ lamBar 0) = lamBar by ext i; fin_cases i; rfl) ▸ hsad
  exact ⟨lamBar 0, (TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad').2.1 0,
    saddle_multiplier_le_slaterBound hx' hgx' hsad', hsad'⟩
/-- Specialization of `exists_lagrangianSaddle_and_bound_of_slater` to `visitationSet`. -/
theorem exists_lagrangianSaddle_visitationSet_of_slater
    {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ} (P : EpisodicKernel S A H)
    (ψ : Fin H → S × A → EuclideanSpace ℝ (Fin d)) (sBar : S)
    {f g : EuclideanSpace ℝ (Fin H × Fin d) → ℝ} {psi' psiStar : EuclideanSpace ℝ (Fin H × Fin d)}
    (hf : ConvexOn ℝ (visitationSet P ψ sBar) f) (hg : ConvexOn ℝ (visitationSet P ψ sBar) g)
    (hpsi' : psi' ∈ visitationSet P ψ sBar) (hgpsi' : g psi' < 0)
    (hpsiStar : psiStar ∈ visitationSet P ψ sBar) (hgpsiStar : g psiStar ≤ 0)
    (hmin : IsMinOn f {x ∈ visitationSet P ψ sBar | g x ≤ 0} psiStar) :
    ∃ γStar : ℝ, 0 ≤ γStar ∧ γStar ≤ slaterMultiplierBound f g psi' psiStar ∧
      TauCeti.IsLagrangianSaddleOn (visitationSet P ψ sBar) f (fun _ : Fin 1 ↦ g)
        psiStar (fun _ ↦ γStar) :=
  exists_lagrangianSaddle_and_bound_of_slater (convex_visitationSet P ψ sBar) hf hg
    hpsi' hgpsi' hpsiStar hgpsiStar hmin
end SlaterDuality
section ConstrainedOptimizationAppendix
section MarginAndScalarVio
variable {E : Type*} {m : ℕ}
/-- Minimum strict feasibility margin `min_j (-g_j xBar)` for `0 < m`. -/
def slaterMargin (hm : 0 < m) (g : Fin m → E → ℝ) (xBar : E) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) fun j ↦ -g j xBar
theorem slaterMargin_def (hm : 0 < m) (g : Fin m → E → ℝ) (xBar : E) : slaterMargin hm g xBar =
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) fun j ↦ -g j xBar :=
  by unfold slaterMargin; rfl
theorem slaterMargin_pos_of_lt {hm : 0 < m} {g : Fin m → E → ℝ} {xBar : E}
    (hg : ∀ j, g j xBar < 0) : 0 < slaterMargin hm g xBar := by
  rw [slaterMargin_def, Finset.lt_inf'_iff]; exact fun j _ ↦ neg_pos.2 (hg j)
theorem slaterMargin_le (hm : 0 < m) (g : Fin m → E → ℝ) (xBar : E) (j : Fin m) :
    slaterMargin hm g xBar ≤ -g j xBar := by
  rw [slaterMargin_def]; exact Finset.inf'_le (fun i ↦ -g i xBar) (Finset.mem_univ j)
/-- Positive-part supremum norm `‖[v]_+‖_∞` on `Fin m → ℝ` (`main.tex:1483`). -/
def posPartSupNorm (v : Fin m → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin m)).sup (fun j ↦ Real.toNNReal (v j))).toReal
theorem posPartSupNorm_def (v : Fin m → ℝ) : posPartSupNorm v =
    ((Finset.univ : Finset (Fin m)).sup (fun j ↦ Real.toNNReal (v j))).toReal := by
  unfold posPartSupNorm; rfl
theorem posPartSupNorm_nonneg (v : Fin m → ℝ) : 0 ≤ posPartSupNorm v := by
  rw [posPartSupNorm_def]; exact NNReal.coe_nonneg _
theorem max_zero_le_posPartSupNorm (v : Fin m → ℝ) (j : Fin m) :
    max (v j) 0 ≤ posPartSupNorm v := by
  rw [posPartSupNorm_def, ← Real.coe_toNNReal' (v j)]
  exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i ↦ Real.toNNReal (v i)) (Finset.mem_univ j))
/-- Scalar C²MDP violation bound from coupled `max (g xTil) 0` residual (`thm:vio-bound`). -/
theorem c2mdp_violation_le_of_coupled_posPart {X : Set E} {f g : E → ℝ} {xStar xTil : E}
    {γStar ρ δ : ℝ} (hlag : ∀ x ∈ X, f xStar ≤ f x + γStar * g x) (hγ : 0 ≤ γStar)
    (hρ_pos : 0 < ρ) (hρ : 2 * γStar ≤ ρ) (hxTil : xTil ∈ X)
    (hdelta : f xTil - f xStar + ρ * max (g xTil) 0 ≤ δ) :
    (ρ - γStar) * max (g xTil) 0 ≤ δ ∧ max (g xTil) 0 ≤ 2 * δ / ρ ∧ g xTil ≤ 2 * δ / ρ := by
  have hlag_x : f xStar ≤ f xTil + γStar * max (g xTil) 0 :=
    (hlag xTil hxTil).trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hγ) _)
  have hhalf := mul_le_mul_of_nonneg_right (show ρ / 2 ≤ ρ - γStar by linarith)
    (le_max_right (g xTil) 0)
  have hbound : max (g xTil) 0 ≤ 2 * δ / ρ := by rw [le_div_iff₀ hρ_pos]; linarith
  exact ⟨by linarith, hbound, (le_max_left _ _).trans hbound⟩
/-- Scalar C²MDP violation bound from coupled `g xTil` residual with `0 ≤ δ` (`thm:vio-bound`). -/
theorem c2mdp_violation_le_of_coupled {X : Set E} {f g : E → ℝ} {xStar xTil : E} {γStar ρ δ : ℝ}
    (hlag : ∀ x ∈ X, f xStar ≤ f x + γStar * g x) (hγ : 0 ≤ γStar) (hρ_pos : 0 < ρ)
    (hρ : 2 * γStar ≤ ρ) (hxTil : xTil ∈ X) (hδ : 0 ≤ δ)
    (hdelta : f xTil - f xStar + ρ * g xTil ≤ δ) : g xTil ≤ 2 * δ / ρ := by
  rcases le_total 0 (g xTil) with hg_nn | hg_neg
  · exact (c2mdp_violation_le_of_coupled_posPart hlag hγ hρ_pos hρ hxTil
      (by simpa [max_eq_left hg_nn] using hdelta)).2.2
  · exact hg_neg.trans (div_nonneg (mul_nonneg (by norm_num) hδ) hρ_pos.le)
/-- Scalar C²MDP violation bound directly from `TauCeti.IsLagrangianSaddleOn`. -/
theorem c2mdp_violation_le_of_saddle {X : Set E} {f g : E → ℝ} {xStar xTil : E} {γStar ρ δ : ℝ}
    (hsad : TauCeti.IsLagrangianSaddleOn X f (fun _ : Fin 1 ↦ g) xStar (fun _ ↦ γStar))
    (hρ_pos : 0 < ρ) (hρ : 2 * γStar ≤ ρ) (hxTil : xTil ∈ X) (hδ : 0 ≤ δ)
    (hdelta : f xTil - f xStar + ρ * g xTil ≤ δ) : g xTil ≤ 2 * δ / ρ := by
  obtain ⟨_, hγ, hcompl, hmin⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  refine c2mdp_violation_le_of_coupled (fun x hx ↦ ?_) (hγ 0) hρ_pos hρ hxTil hδ hdelta
  have hm := hmin x hx
  simp only [TauCeti.ineqLagrangian_def, Fin.sum_univ_one, hcompl 0, add_zero] at hm; exact hm
end MarginAndScalarVio
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m p : ℕ}
/-- Lagrangian dual function `q(lam, γ) = inf_{x ∈ X} (f x + lamᵀ g x + γᵀ (A x + b))`. -/
def dualFunc (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (A : E →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin p → ℝ) (lam : Fin m → ℝ) (γ : Fin p → ℝ) : EReal :=
  ⨅ x : X, ((f x.1 + (∑ j, lam j * g j x.1) + ∑ k, γ k * (A x.1 k + b k) : ℝ) : EReal)
theorem dualFunc_def (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (A : E →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin p → ℝ) (lam : Fin m → ℝ) (γ : Fin p → ℝ) : dualFunc X f g A b lam γ = ⨅ x : X,
      ((f x.1 + (∑ j, lam j * g j x.1) + ∑ k, γ k * (A x.1 k + b k) : ℝ) : EReal) := by
  unfold dualFunc; rfl
theorem dualFunc_le {X : Set E} (f : E → ℝ) (g : Fin m → E → ℝ) (A : E →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin p → ℝ) (lam : Fin m → ℝ) (γ : Fin p → ℝ) {x : E} (hx : x ∈ X) :
    dualFunc X f g A b lam γ ≤
      ((f x + (∑ j, lam j * g j x) + ∑ k, γ k * (A x k + b k) : ℝ) : EReal) := by
  rw [dualFunc_def]; exact iInf_le (fun y : X ↦ ((f y.1 + (∑ j, lam j * g j y.1) +
    ∑ k, γ k * (A y.1 k + b k) : ℝ) : EReal)) ⟨x, hx⟩
theorem le_dualFunc_iff {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {A : E →ₗ[ℝ] (Fin p → ℝ)}
    {b : Fin p → ℝ} {lam : Fin m → ℝ} {γ : Fin p → ℝ} {M : ℝ} :
    (M : EReal) ≤ dualFunc X f g A b lam γ ↔
      ∀ x ∈ X, M ≤ f x + (∑ j, lam j * g j x) + ∑ k, γ k * (A x k + b k) := by
  simp only [dualFunc_def, le_iInf_iff, EReal.coe_le_coe_iff, Subtype.forall]
/-- Repaired dual superlevel set `S_M = {(lam, γ) | lam ≥ 0 ∧ M ≤ q(lam, γ)}` (`thm:bound-up`). -/
def dualLevelSet (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (A : E →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin p → ℝ) (M : ℝ) : Set ((Fin m → ℝ) × (Fin p → ℝ)) :=
  {q | (∀ j, 0 ≤ q.1 j) ∧ (M : EReal) ≤ dualFunc X f g A b q.1 q.2}
theorem dualLevelSet_def (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (A : E →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin p → ℝ) (M : ℝ) : dualLevelSet X f g A b M =
      {q | (∀ j, 0 ≤ q.1 j) ∧ (M : EReal) ≤ dualFunc X f g A b q.1 q.2} := by
  unfold dualLevelSet; rfl
@[simp] theorem mem_dualLevelSet_iff {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {M : ℝ} {lam : Fin m → ℝ} {γ : Fin p → ℝ} :
    (lam, γ) ∈ dualLevelSet X f g A b M ↔
      (∀ j, 0 ≤ lam j) ∧ (M : EReal) ≤ dualFunc X f g A b lam γ := by rw [dualLevelSet_def]; rfl
/-- **Repaired `thm:bound-up` (`main.tex:1523-1550`)**. -/
theorem norm_dual_le_of_slater (hm : 0 < m) {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {xBar : E} {M : ℝ} (hxBar : xBar ∈ X)
    (hgxBar : ∀ j, g j xBar < 0) (hAxBar : A xBar + b = 0) {lam : Fin m → ℝ} {γ : Fin p → ℝ}
    (hmem : (lam, γ) ∈ dualLevelSet X f g A b M) :
    ∑ j, |lam j| ≤ (f xBar - M) / slaterMargin hm g xBar := by
  obtain ⟨hlam, hq⟩ := mem_dualLevelSet_iff.1 hmem
  have hx := le_dualFunc_iff.1 hq xBar hxBar
  have hAx0 : ∑ k, γ k * (A xBar k + b k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [show A xBar k + b k = 0 from congr_fun hAxBar k, mul_zero]
  rw [hAx0, add_zero] at hx
  have hmul : slaterMargin hm g xBar * ∑ j, lam j ≤ ∑ j, lam j * (-g j xBar) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (slaterMargin_le hm g xBar j) (hlam j)
  rw [Finset.sum_congr rfl (fun j _ ↦ abs_of_nonneg (hlam j)),
    le_div_iff₀ (slaterMargin_pos_of_lt hgxBar), mul_comm]
  exact hmul.trans (by simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
/-- **Repaired `coro:bound-slater` (`main.tex:1552-1560`)**. -/
theorem norm_dual_opt_le_of_slater (hm : 0 < m) {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {xBar : E} {fOpt : ℝ} (hxBar : xBar ∈ X)
    (hgxBar : ∀ j, g j xBar < 0) (hAxBar : A xBar + b = 0) {lamStar : Fin m → ℝ}
    {γStar : Fin p → ℝ} (hlam : ∀ j, 0 ≤ lamStar j)
    (hopt : (fOpt : EReal) ≤ dualFunc X f g A b lamStar γStar) :
    ∑ j, |lamStar j| ≤ (f xBar - fOpt) / slaterMargin hm g xBar :=
  norm_dual_le_of_slater hm hxBar hgxBar hAxBar (mem_dualLevelSet_iff.2 ⟨hlam, hopt⟩)
/-- Perturbation value function `v(u, t) = inf_{x ∈ X} {f x : g x ≤ u, A x + b = t}`. -/
def perturbationValueFun (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (A : E →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin p → ℝ) (ut : (Fin m → ℝ) × (Fin p → ℝ)) : EReal :=
  ⨅ x : {x : E // x ∈ X ∧ (∀ j, g j x ≤ ut.1 j) ∧ A x + b = ut.2}, (f x.1 : EReal)
theorem perturbationValueFun_def (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ)
    (A : E →ₗ[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) (ut : (Fin m → ℝ) × (Fin p → ℝ)) :
    perturbationValueFun X f g A b ut =
      ⨅ x : {x : E // x ∈ X ∧ (∀ j, g j x ≤ ut.1 j) ∧ A x + b = ut.2}, (f x.1 : EReal) := by
  unfold perturbationValueFun; rfl
theorem perturbationValueFun_le {X : Set E} (f : E → ℝ) {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {ut : (Fin m → ℝ) × (Fin p → ℝ)} {x : E}
    (hx : x ∈ X) (hgx : ∀ j, g j x ≤ ut.1 j) (hAx : A x + b = ut.2) :
    perturbationValueFun X f g A b ut ≤ (f x : EReal) := by
  rw [perturbationValueFun_def]; exact iInf_le (fun y : {y : E // y ∈ X ∧
    (∀ j, g j y ≤ ut.1 j) ∧ A y + b = ut.2} ↦ (f y.1 : EReal)) ⟨x, hx, hgx, hAx⟩
/-- Standard Euclidean bilinear pairing on `(Fin m → ℝ) × (Fin p → ℝ)`. -/
def prodFinPairing (m p : ℕ) :
    ((Fin m → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] ((Fin m → ℝ) × (Fin p → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (∑ j, u.1 j * v.1 j) + ∑ k, u.2 k * v.2 k)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun c _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ c, ← Finset.mul_sum]; ring)
@[simp] theorem prodFinPairing_apply (m p : ℕ) (u v : (Fin m → ℝ) × (Fin p → ℝ)) :
    prodFinPairing m p u v = (∑ j, u.1 j * v.1 j) + ∑ k, u.2 k * v.2 k := by
  unfold prodFinPairing; rfl
theorem dualFunc_le_perturbationValueFun_zero {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {lam : Fin m → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (γ : Fin p → ℝ) : dualFunc X f g A b lam γ ≤ perturbationValueFun X f g A b 0 := by
  rw [perturbationValueFun_def]
  refine le_iInf fun x ↦ (dualFunc_le f g A b lam γ x.2.1).trans (EReal.coe_le_coe_iff.2 ?_)
  have h1 := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦
    mul_nonpos_of_nonneg_of_nonpos (hlam j) (x.2.2.1 j)
  have h2 : ∑ k, γ k * (A x.1 k + b k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [show A x.1 k + b k = 0 from congr_fun x.2.2.2 k, mul_zero]
  linarith
/-- **Subdifferential characterization of dual optimality (`thm:beck-theorem`)**. -/
theorem beck_dual_opt_iff_neg_mem_subdiff {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {fOpt : ℝ}
    (hv0 : perturbationValueFun X f g A b 0 = (fOpt : EReal))
    (hstrong : (⨆ q : {lam : Fin m → ℝ // ∀ j, 0 ≤ lam j} × (Fin p → ℝ),
      dualFunc X f g A b q.1.1 q.2) = (fOpt : EReal))
    (lamStar : Fin m → ℝ) (γStar : Fin p → ℝ) :
    ((∀ j, 0 ≤ lamStar j) ∧ ∀ (lam : Fin m → ℝ) (γ : Fin p → ℝ), (∀ j, 0 ≤ lam j) →
      dualFunc X f g A b lam γ ≤ dualFunc X f g A b lamStar γStar) ↔
      -(lamStar, γStar) ∈
        TauCeti.subdifferential (prodFinPairing m p) (perturbationValueFun X f g A b) 0 := by
  classical
  constructor
  · rintro ⟨hlam, hmax⟩
    have hq_ge : (fOpt : EReal) ≤ dualFunc X f g A b lamStar γStar :=
      hstrong ▸ iSup_le fun q ↦ hmax q.1.1 q.2 q.1.2
    rw [TauCeti.mem_subdifferential_iff, hv0]
    refine ⟨EReal.coe_ne_bot fOpt, EReal.coe_ne_top fOpt, fun ut ↦ ?_⟩
    rw [sub_zero, prodFinPairing_apply, perturbationValueFun_def]
    refine le_iInf fun x ↦ EReal.coe_le_coe_iff.2 ?_
    have hdx := EReal.coe_le_coe_iff.1 (hq_ge.trans (dualFunc_le f g A b lamStar γStar x.2.1))
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (x.2.2.1 j) (hlam j)
    have h2 : ∑ k, γStar k * (A x.1 k + b k) = ∑ k, γStar k * ut.2 k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show A x.1 k + b k = ut.2 k from congr_fun x.2.2.2 k]
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    simp_rw [mul_comm _ (lamStar _), mul_comm _ (γStar _)]; linarith
  · intro hsub
    have hfeas0 : ∃ x₀ : E, x₀ ∈ X ∧ (∀ j, g j x₀ ≤ 0) ∧ A x₀ + b = 0 := by
      by_contra hnone; push Not at hnone
      have htop : perturbationValueFun X f g A b 0 = ⊤ := by
        rw [perturbationValueFun_def, iInf_eq_top]
        rintro ⟨x, hx, hgx, hAx⟩; exact absurd hAx (hnone x hx hgx)
      exact EReal.coe_ne_top fOpt (hv0 ▸ htop)
    obtain ⟨x₀, hx₀, hgx₀, hAx₀⟩ := hfeas0
    rw [TauCeti.mem_subdifferential_iff, hv0] at hsub
    have hlam : ∀ j, 0 ≤ lamStar j := fun j ↦ by
      by_contra! hj
      have hneg : 0 < -lamStar j := neg_pos.2 hj
      let c : ℝ := (f x₀ - fOpt + 1) / (-lamStar j)
      have hc_nn : 0 ≤ c := div_nonneg (by
        have := EReal.coe_le_coe_iff.1 (hv0 ▸ perturbationValueFun_le f hx₀ hgx₀ hAx₀)
        linarith) hneg.le
      have hu_ge : ∀ i, g i x₀ ≤ (Pi.single j c : Fin m → ℝ) i := fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp [(hgx₀ i).trans hc_nn]
        · simp [Pi.single_eq_of_ne hi, hgx₀ i]
      have hle := (hsub.2.2 (Pi.single j c, 0)).trans (perturbationValueFun_le f hx₀ hu_ge hAx₀)
      simp only [sub_zero, prodFinPairing_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
        Pi.zero_apply, mul_neg, zero_mul, Finset.sum_neg_distrib, Finset.sum_const_zero,
        neg_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, Pi.single_apply, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hle
      have hcm : c * (-lamStar j) = f x₀ - fOpt + 1 := div_mul_cancel₀ _ hneg.ne'
      linarith
    refine ⟨hlam, fun lam γ hlam' ↦ (dualFunc_le_perturbationValueFun_zero hlam' γ).trans
      (hv0.le.trans ?_)⟩
    rw [dualFunc_def]; refine le_iInf fun x ↦ EReal.coe_le_coe_iff.2 ?_
    have hle := (hsub.2.2 (fun j ↦ g j x.1, A x.1 + b)).trans
      (perturbationValueFun_le f x.2 (fun _ ↦ le_rfl) rfl)
    simp only [sub_zero, prodFinPairing_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
      mul_neg, Finset.sum_neg_distrib, ← EReal.coe_add, EReal.coe_le_coe_iff, Pi.add_apply] at hle
    simp_rw [mul_comm _ (lamStar _), mul_comm _ (γStar _)] at hle; linarith
/-- **Repaired `thm:vio-bound` (`main.tex:1480-1520`)**, subdifferential form. -/
theorem vio_bound_of_neg_mem_subdiff {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {fOpt ρ δ : ℝ}
    {lamStar : Fin m → ℝ} {γStar : Fin p → ℝ} {xTil : E}
    (hv0 : perturbationValueFun X f g A b 0 = (fOpt : EReal))
    (hsub : -(lamStar, γStar) ∈
      TauCeti.subdifferential (prodFinPairing m p) (perturbationValueFun X f g A b) 0)
    (hlam : ∀ j, 0 ≤ lamStar j) (hρ_pos : 0 < ρ) (hρ : 2 * ∑ j, lamStar j ≤ ρ)
    (hxTil : xTil ∈ X) (hAxTil : A xTil + b = 0)
    (hdelta : f xTil - fOpt + ρ * posPartSupNorm (fun j ↦ g j xTil) ≤ δ) :
    (ρ - ∑ j, lamStar j) * posPartSupNorm (fun j ↦ g j xTil) ≤ δ ∧
      posPartSupNorm (fun j ↦ g j xTil) ≤ 2 * δ / ρ := by
  let u : Fin m → ℝ := fun j ↦ max (g j xTil) 0
  rw [TauCeti.mem_subdifferential_iff, hv0] at hsub
  have hstep := (hsub.2.2 (u, 0)).trans
    (perturbationValueFun_le f hxTil (ut := (u, 0)) (fun j ↦ le_max_left _ _) hAxTil)
  simp only [sub_zero, prodFinPairing_apply, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
    Pi.zero_apply, mul_neg, zero_mul, Finset.sum_neg_distrib, Finset.sum_const_zero,
    neg_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
  have hsum_le : ∑ j, u j * lamStar j ≤ (∑ j, lamStar j) * posPartSupNorm (fun j ↦ g j xTil) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (max_zero_le_posPartSupNorm (fun i ↦ g i xTil) j) (hlam j)
  have hhalf := mul_le_mul_of_nonneg_right (show ρ / 2 ≤ ρ - ∑ j, lamStar j by linarith)
    (posPartSupNorm_nonneg (fun j ↦ g j xTil))
  refine ⟨by linarith, ?_⟩; rw [le_div_iff₀ hρ_pos]; linarith
/-- **Repaired `thm:vio-bound` (`main.tex:1480-1520`)**, dual-optimality form. -/
theorem vio_bound_of_dual_opt {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {A : E →ₗ[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ} {fOpt ρ δ : ℝ}
    {lamStar : Fin m → ℝ} {γStar : Fin p → ℝ} {xTil : E}
    (hv0 : perturbationValueFun X f g A b 0 = (fOpt : EReal))
    (hstrong : (⨆ q : {lam : Fin m → ℝ // ∀ j, 0 ≤ lam j} × (Fin p → ℝ),
      dualFunc X f g A b q.1.1 q.2) = (fOpt : EReal))
    (hlam : ∀ j, 0 ≤ lamStar j)
    (hopt : ∀ (lam : Fin m → ℝ) (γ : Fin p → ℝ), (∀ j, 0 ≤ lam j) →
      dualFunc X f g A b lam γ ≤ dualFunc X f g A b lamStar γStar)
    (hρ_pos : 0 < ρ) (hρ : 2 * ∑ j, lamStar j ≤ ρ)
    (hxTil : xTil ∈ X) (hAxTil : A xTil + b = 0)
    (hdelta : f xTil - fOpt + ρ * posPartSupNorm (fun j ↦ g j xTil) ≤ δ) :
    (ρ - ∑ j, lamStar j) * posPartSupNorm (fun j ↦ g j xTil) ≤ δ ∧
      posPartSupNorm (fun j ↦ g j xTil) ≤ 2 * δ / ρ :=
  vio_bound_of_neg_mem_subdiff hv0
    ((beck_dual_opt_iff_neg_mem_subdiff hv0 hstrong lamStar γStar).1 ⟨hlam, hopt⟩)
    hlam hρ_pos hρ hxTil hAxTil hdelta
end ConstrainedOptimizationAppendix
section RestrictedFenchel
section Triples
variable {E : Type*}
/-- Helper constructor for double-dual triples in `WithLp 2 (E × WithLp 2 (E × ℝ))`. -/
def dualTriple (α β : E) (γ : ℝ) : WithLp 2 (E × WithLp 2 (E × ℝ)) :=
  WithLp.toLp 2 (α, WithLp.toLp 2 (β, γ))
@[simp] theorem dualTriple_fst (α β : E) (γ : ℝ) : (dualTriple α β γ).fst = α := by
  unfold dualTriple; rfl
@[simp] theorem dualTriple_snd_fst (α β : E) (γ : ℝ) : (dualTriple α β γ).snd.fst = β := by
  unfold dualTriple; rfl
@[simp] theorem dualTriple_snd_snd (α β : E) (γ : ℝ) : (dualTriple α β γ).snd.snd = γ := by
  unfold dualTriple; rfl
end Triples
section DoubleDualSetGeo
variable {E : Type*} [NormedAddCommGroup E]
/-- Compact convex double-dual feasible set `{(α, β, γ) : ‖α‖ ≤ 1, ‖β‖ ≤ γ, 0 ≤ γ ≤ Γ'}`. -/
def doubleDualSet (Γ' : ℝ) : Set (WithLp 2 (E × WithLp 2 (E × ℝ))) :=
  {q | ‖q.fst‖ ≤ 1 ∧ ‖q.snd.fst‖ ≤ q.snd.snd ∧ 0 ≤ q.snd.snd ∧ q.snd.snd ≤ Γ'}
theorem doubleDualSet_def (Γ' : ℝ) : doubleDualSet (E := E) Γ' =
    {q | ‖q.fst‖ ≤ 1 ∧ ‖q.snd.fst‖ ≤ q.snd.snd ∧ 0 ≤ q.snd.snd ∧ q.snd.snd ≤ Γ'} := by
  unfold doubleDualSet; rfl
@[simp] theorem mem_doubleDualSet_iff {Γ' : ℝ} {q : WithLp 2 (E × WithLp 2 (E × ℝ))} :
    q ∈ doubleDualSet Γ' ↔
      ‖q.fst‖ ≤ 1 ∧ ‖q.snd.fst‖ ≤ q.snd.snd ∧ 0 ≤ q.snd.snd ∧ q.snd.snd ≤ Γ' := by
  rw [doubleDualSet_def]; rfl
theorem nonempty_doubleDualSet {Γ' : ℝ} (hΓ' : 0 ≤ Γ') :
    (doubleDualSet (E := E) Γ').Nonempty := ⟨0, by simp [hΓ']⟩
theorem isClosed_doubleDualSet (Γ' : ℝ) : IsClosed (doubleDualSet (E := E) Γ') := by
  have heq : doubleDualSet (E := E) Γ' = {q | ‖q.fst‖ ≤ 1} ∩ ({q | ‖q.snd.fst‖ ≤ q.snd.snd} ∩
      ({q | 0 ≤ q.snd.snd} ∩ {q | q.snd.snd ≤ Γ'})) := by ext q; simp [mem_doubleDualSet_iff]
  have hc1 := continuous_norm.comp (WithLp.continuous_fst 2 E (WithLp 2 (E × ℝ)))
  have hc2 := continuous_norm.comp
    ((WithLp.continuous_fst 2 E ℝ).comp (WithLp.continuous_snd 2 E (WithLp 2 (E × ℝ))))
  have hc3 := (WithLp.continuous_snd 2 E ℝ).comp (WithLp.continuous_snd 2 E (WithLp 2 (E × ℝ)))
  rw [heq]; exact (isClosed_le hc1 continuous_const).inter ((isClosed_le hc2 hc3).inter
    ((isClosed_le continuous_const hc3).inter (isClosed_le hc3 continuous_const)))
/-- Diameter bound on `doubleDualSet Γ'`: `‖q₁ - q₂‖ ≤ √(4 + 5 * Γ'^2)`. -/
theorem norm_sub_le_of_mem_doubleDualSet {Γ' : ℝ} (hΓ' : 0 ≤ Γ')
    {q₁ q₂ : WithLp 2 (E × WithLp 2 (E × ℝ))}
    (hq₁ : q₁ ∈ doubleDualSet Γ') (hq₂ : q₂ ∈ doubleDualSet Γ') :
    ‖q₁ - q₂‖ ≤ Real.sqrt (4 + 5 * Γ' ^ 2) := by
  have h1 : ‖q₁.fst - q₂.fst‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hq₁.1, hq₂.1])
  have h2 : ‖q₁.snd.fst - q₂.snd.fst‖ ≤ 2 * Γ' :=
    (norm_sub_le _ _).trans (by linarith [hq₁.2.1, hq₂.2.1, hq₁.2.2.2, hq₂.2.2.2])
  have h3 : |q₁.snd.snd - q₂.snd.snd| ≤ Γ' :=
    abs_le.2 ⟨by linarith [hq₁.2.2.1, hq₂.2.2.2], by linarith [hq₁.2.2.2, hq₂.2.2.1]⟩
  have hsq1 : ‖q₁.fst - q₂.fst‖ ^ 2 ≤ 4 := by
    have h := sq_le_sq' (by linarith [norm_nonneg (q₁.fst - q₂.fst)]) h1; norm_num at h ⊢; exact h
  have hsq2 := sq_le_sq' (by linarith [norm_nonneg (q₁.snd.fst - q₂.snd.fst), hΓ']) h2
  have hsq3 : (q₁.snd.snd - q₂.snd.snd) ^ 2 ≤ Γ' ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (q₁.snd.snd - q₂.snd.snd), hΓ']) h3
  have ha := WithLp.prod_norm_sq_eq_of_L2 (q₁ - q₂)
  have hb : ‖q₁.snd - q₂.snd‖ ^ 2 =
      ‖q₁.snd.fst - q₂.snd.fst‖ ^ 2 + (q₁.snd.snd - q₂.snd.snd) ^ 2 := by
    simpa [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs, sq_abs] using
      WithLp.prod_norm_sq_eq_of_L2 (q₁.snd - q₂.snd)
  rw [WithLp.sub_fst, WithLp.sub_snd, hb] at ha
  exact (Real.le_sqrt_of_sq_le (by linarith))
theorem convex_doubleDualSet [NormedSpace ℝ E] (Γ' : ℝ) : Convex ℝ (doubleDualSet (E := E) Γ') := by
  rintro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_doubleDualSet_iff, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
    WithLp.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  have hn : ∀ {u v : E} {ru rv : ℝ}, ‖u‖ ≤ ru → ‖v‖ ≤ rv → ‖a • u + b • v‖ ≤ a * ru + b * rv :=
    fun {u v _ _} hu hv ↦ by
      have h := norm_add_le (a • u) (b • v)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
      linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  exact ⟨(hn hq₁.1 hq₂.1).trans (by linarith), hn hq₁.2.1 hq₂.2.1,
    add_nonneg (mul_nonneg ha hq₁.2.2.1) (mul_nonneg hb hq₂.2.2.1),
    by nlinarith [hq₁.2.2.2, hq₂.2.2.2]⟩
theorem isCompact_doubleDualSet [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Γ' : ℝ) :
    IsCompact (doubleDualSet (E := E) Γ') := by
  let e : WithLp 2 (E × WithLp 2 (E × ℝ)) ≃ₜ (E × (E × ℝ)) :=
    (WithLp.homeomorphProd 2 E (WithLp 2 (E × ℝ))).trans
      (Homeomorph.prodCongr (Homeomorph.refl E) (WithLp.homeomorphProd 2 E ℝ))
  have hK := (isCompact_closedBall (0 : E) 1).prod
    ((isCompact_closedBall (0 : E) Γ').prod (isCompact_Icc (a := (0 : ℝ)) (b := Γ')))
  refine (hK.image e.symm.continuous).of_isClosed_subset (isClosed_doubleDualSet Γ') fun q hq ↦
    ⟨e q, ⟨mem_closedBall_zero_iff.2 hq.1, mem_closedBall_zero_iff.2 (hq.2.1.trans hq.2.2.2),
      hq.2.2.1, hq.2.2.2⟩, e.symm_apply_apply q⟩
end DoubleDualSetGeo
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Domain-restricted Fenchel conjugate `f_D^*(α) = sup_{x ∈ D} (⟪α, x⟫ - f x)`. -/
def restrictedConjugate (D : Set E) (f : E → ℝ) (α : E) : ℝ := ⨆ x : D, (⟪α, x.1⟫_ℝ - f x.1)
/-- Domain-restricted perspective conjugate `sup_{x ∈ D} (⟪β, x⟫ - γ * g x)`. -/
def perspConj (D : Set E) (g : E → ℝ) (β : E) (γ : ℝ) : ℝ := ⨆ x : D, (⟪β, x.1⟫_ℝ - γ * g x.1)
theorem restrictedConjugate_def (D : Set E) (f : E → ℝ) (α : E) :
    restrictedConjugate D f α = ⨆ x : D, (⟪α, x.1⟫_ℝ - f x.1) := by unfold restrictedConjugate; rfl
theorem perspConj_def (D : Set E) (g : E → ℝ) (β : E) (γ : ℝ) :
    perspConj D g β γ = ⨆ x : D, (⟪β, x.1⟫_ℝ - γ * g x.1) := by unfold perspConj; rfl
theorem restrictedConjugate_eq_perspConj_one (D : Set E) (f : E → ℝ) (α : E) :
    restrictedConjugate D f α = perspConj D f α 1 := by
  simp [restrictedConjugate_def, perspConj_def]
theorem bddAbove_perspConj_of_lipschitz {D : Set E} (g : E → ℝ) {K : ℝ≥0}
    (hg : LipschitzWith K g) {M : ℝ} (hD : ∀ x ∈ D, ‖x‖ ≤ M) (β : E) (γ : ℝ) :
    BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1) := by
  by_cases hne : D.Nonempty
  · obtain ⟨x₀, _⟩ := hne
    refine ⟨‖β‖ * M - γ * g x₀ + |γ| * (K : ℝ) * (M + ‖x₀‖), ?_⟩; rintro _ ⟨x, rfl⟩
    have h1 := (real_inner_le_norm β x.1).trans
      (mul_le_mul_of_nonneg_left (hD x.1 x.2) (norm_nonneg _))
    have hd := hg.dist_le_mul x₀ x.1; rw [Real.dist_eq, dist_eq_norm] at hd
    have htri : ‖x₀ - x.1‖ ≤ M + ‖x₀‖ := (norm_sub_le _ _).trans (by linarith [hD x.1 x.2])
    have hmul : |γ * (g x₀ - g x.1)| ≤ |γ| * (K : ℝ) * (M + ‖x₀‖) := by
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left
        (hd.trans (mul_le_mul_of_nonneg_left htri K.coe_nonneg)) (abs_nonneg γ)
    have h2 : γ * g x₀ - γ * g x.1 ≤ |γ * (g x₀ - g x.1)| := by rw [← mul_sub]; exact le_abs_self _
    linarith
  · have : IsEmpty D := Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 hne)
    rw [Set.range_eq_empty]; exact bddAbove_empty
theorem bddAbove_restrictedConjugate_of_lipschitz {D : Set E} (f : E → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) {M : ℝ} (hD : ∀ x ∈ D, ‖x‖ ≤ M) (α : E) :
    BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1) := by
  simpa using bddAbove_perspConj_of_lipschitz f hf hD α 1
theorem bddAbove_perspConj_of_isCompact {D : Set E} (hD : IsCompact D)
    {g : E → ℝ} (hg : ContinuousOn g D) (β : E) (γ : ℝ) :
    BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  exact (isCompact_range ((continuous_const.inner continuous_subtype_val).sub
    (continuous_const.mul hg.domRestrict))).bddAbove
theorem bddAbove_restrictedConjugate_of_isCompact {D : Set E} (hD : IsCompact D)
    {f : E → ℝ} (hf : ContinuousOn f D) (α : E) :
    BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1) := by
  simpa using bddAbove_perspConj_of_isCompact hD hf α 1
theorem le_perspConj {D : Set E} {g : E → ℝ} {β x : E} {γ : ℝ} (hx : x ∈ D)
    (hbdd : BddAbove (Set.range fun y : D ↦ ⟪β, y.1⟫_ℝ - γ * g y.1)) :
    ⟪β, x⟫_ℝ - γ * g x ≤ perspConj D g β γ := by rw [perspConj_def]; exact le_ciSup hbdd ⟨x, hx⟩
theorem le_restrictedConjugate {D : Set E} {f : E → ℝ} {α x : E} (hx : x ∈ D)
    (hbdd : BddAbove (Set.range fun y : D ↦ ⟪α, y.1⟫_ℝ - f y.1)) :
    ⟪α, x⟫_ℝ - f x ≤ restrictedConjugate D f α := by
  rw [restrictedConjugate_def]; exact le_ciSup hbdd ⟨x, hx⟩
@[simp] theorem perspConj_zero_zero {D : Set E} (hD : D.Nonempty) (g : E → ℝ) :
    perspConj D g 0 0 = 0 := by have : Nonempty D := hD.to_subtype; simp [perspConj_def]
theorem perspConj_eq_mul_restrictedConjugate {D : Set E} (hD : D.Nonempty) (g : E → ℝ)
    (β : E) {γ : ℝ} (hγ : 0 < γ)
    (hbdd : BddAbove (Set.range fun y : D ↦ ⟪γ⁻¹ • β, y.1⟫_ℝ - g y.1)) :
    perspConj D g β γ = γ * restrictedConjugate D g (γ⁻¹ • β) := by
  have : Nonempty D := hD.to_subtype
  have hrw : ∀ x : D, ⟪β, x.1⟫_ℝ - γ * g x.1 = γ * (⟪γ⁻¹ • β, x.1⟫_ℝ - g x.1) := fun x ↦ by
    rw [real_inner_smul_left, mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
  have hbdd' : BddAbove (Set.range fun y : D ↦ ⟪β, y.1⟫_ℝ - γ * g y.1) := by
    obtain ⟨B, hB⟩ := hbdd; refine ⟨γ * B, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only; rw [hrw x]
    exact mul_le_mul_of_nonneg_left (hB ⟨x, rfl⟩) hγ.le
  refine le_antisymm (by
    rw [perspConj_def]; exact ciSup_le fun x ↦ by
      rw [hrw x]; exact mul_le_mul_of_nonneg_left (le_restrictedConjugate x.2 hbdd) hγ.le) ?_
  rw [← le_div_iff₀' hγ, restrictedConjugate_def]
  exact ciSup_le fun x ↦ by rw [le_div_iff₀' hγ, ← hrw x]; exact le_perspConj x.2 hbdd'
private lemma convexOn_iSup_affine {ι I : Type*} [Nonempty ι] [AddCommGroup I] [Module ℝ I]
    (L : I →ₗ[ℝ] ι → ℝ) (c : ι → ℝ) (hbdd : ∀ z : I, BddAbove (Set.range fun x : ι ↦ L z x - c x)) :
    ConvexOn ℝ Set.univ (fun z : I ↦ ⨆ x : ι, (L z x - c x)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ciSup_le fun x ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  rw [show a * L z₁ x + b * L z₂ x - c x = a * (L z₁ x - c x) + b * (L z₂ x - c x) by
    linear_combination c x * hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd z₁) x) ha)
    (mul_le_mul_of_nonneg_left (le_ciSup (hbdd z₂) x) hb)
theorem convexOn_perspConj {D : Set E} (hD : D.Nonempty) (g : E → ℝ)
    (hbdd : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1)) :
    ConvexOn ℝ Set.univ (fun p : WithLp 2 (E × ℝ) ↦ perspConj D g p.fst p.snd) := by
  have : Nonempty D := hD.to_subtype
  let L : WithLp 2 (E × ℝ) →ₗ[ℝ] D → ℝ :=
    { toFun := fun p x ↦ ⟪p.fst, x.1⟫_ℝ - p.snd * g x.1
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [WithLp.smul_fst, WithLp.smul_snd, real_inner_smul_left, smul_eq_mul,
          RingHom.id_apply, Pi.smul_apply]; ring }
  simpa [perspConj_def, L] using convexOn_iSup_affine L 0
    (fun p ↦ by simpa [L] using hbdd p.fst p.snd)
theorem convexOn_restrictedConjugate {D : Set E} (hD : D.Nonempty) (f : E → ℝ)
    (hbdd : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1)) :
    ConvexOn ℝ Set.univ (restrictedConjugate D f) := by
  have : Nonempty D := hD.to_subtype
  let L : E →ₗ[ℝ] D → ℝ :=
    { toFun := fun α x ↦ ⟪α, x.1⟫_ℝ
      map_add' := fun α₁ α₂ ↦ funext fun x ↦ inner_add_left α₁ α₂ x.1
      map_smul' := fun a α ↦ funext fun x ↦ real_inner_smul_left α x.1 a }
  have h := convexOn_iSup_affine L (fun x ↦ f x.1) hbdd
  rwa [show (fun z : E ↦ ⨆ x : D, (L z x - f x.1)) = restrictedConjugate D f by
    ext α; rw [restrictedConjugate_def]; rfl] at h
private lemma abs_iSup_sub_le {ι : Type*} [Nonempty ι] (u v : ι → ℝ) {B : ℝ}
    (huv : ∀ i, |u i - v i| ≤ B) (hu : BddAbove (Set.range u)) (hv : BddAbove (Set.range v)) :
    |(⨆ i, u i) - ⨆ i, v i| ≤ B :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 <| ciSup_le fun i ↦ by
      linarith [(abs_sub_le_iff.1 (huv i)).1, le_ciSup hv i],
    sub_le_iff_le_add'.2 <| ciSup_le fun i ↦ by
      linarith [(abs_sub_le_iff.1 (huv i)).2, le_ciSup hu i]⟩
theorem abs_perspConj_sub_le {D : Set E} (hD_ne : D.Nonempty) (g : E → ℝ)
    {M G_g : ℝ} (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    (hbdd : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1))
    (β₁ β₂ : E) (γ₁ γ₂ : ℝ) :
    |perspConj D g β₁ γ₁ - perspConj D g β₂ γ₂| ≤ M * ‖β₁ - β₂‖ + G_g * |γ₁ - γ₂| := by
  have : Nonempty D := hD_ne.to_subtype
  rw [perspConj_def, perspConj_def]
  refine abs_iSup_sub_le _ _ (fun x ↦ ?_) (hbdd β₁ γ₁) (hbdd β₂ γ₂)
  rw [show (⟪β₁, x.1⟫_ℝ - γ₁ * g x.1) - (⟪β₂, x.1⟫_ℝ - γ₂ * g x.1) =
    ⟪β₁ - β₂, x.1⟫_ℝ - (γ₁ - γ₂) * g x.1 by rw [inner_sub_left]; ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ?_)
  · linarith [mul_le_mul_of_nonneg_left (hD_bd x.1 x.2) (norm_nonneg (β₁ - β₂))]
  · rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (hg_bd x.1 x.2) (abs_nonneg (γ₁ - γ₂))]
theorem abs_restrictedConjugate_sub_le {D : Set E} (hD_ne : D.Nonempty) (f : E → ℝ)
    {M : ℝ} (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M)
    (hbdd : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1)) (α₁ α₂ : E) :
    |restrictedConjugate D f α₁ - restrictedConjugate D f α₂| ≤ M * ‖α₁ - α₂‖ := by
  have : Nonempty D := hD_ne.to_subtype
  rw [restrictedConjugate_def, restrictedConjugate_def]
  refine abs_iSup_sub_le _ _ (fun x ↦ ?_) (hbdd α₁) (hbdd α₂)
  rw [show (⟪α₁, x.1⟫_ℝ - f x.1) - (⟪α₂, x.1⟫_ℝ - f x.1) = ⟪α₁ - α₂, x.1⟫_ℝ by
    rw [inner_sub_left]; ring]
  exact (abs_real_inner_le_norm _ _).trans
    (by linarith [mul_le_mul_of_nonneg_left (hD_bd x.1 x.2) (norm_nonneg (α₁ - α₂))])
theorem lipschitzWith_restrictedConjugate {D : Set E} (hD_ne : D.Nonempty) (f : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M)
    (hbdd : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1)) :
    LipschitzWith (⟨M, hM⟩ : ℝ≥0) (restrictedConjugate D f) :=
  LipschitzWith.of_dist_le_mul fun α₁ α₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact abs_restrictedConjugate_sub_le hD_ne f hD_bd hbdd α₁ α₂
theorem lipschitzWith_perspConj {D : Set E} (hD_ne : D.Nonempty) (g : E → ℝ)
    {M G_g : ℝ} (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    (hbdd : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1)) :
    LipschitzWith (⟨Real.sqrt (M ^ 2 + G_g ^ 2), Real.sqrt_nonneg _⟩ : ℝ≥0)
      (fun p : WithLp 2 (E × ℝ) ↦ perspConj D g p.fst p.snd) := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have habs := abs_perspConj_sub_le hD_ne g hD_bd hg_bd hbdd p₁.fst p₂.fst p₁.snd p₂.snd
  have hnorm : ‖p₁ - p₂‖ ^ 2 = ‖p₁.fst - p₂.fst‖ ^ 2 + |p₁.snd - p₂.snd| ^ 2 := by
    simpa [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs] using
      WithLp.prod_norm_sq_eq_of_L2 (p₁ - p₂)
  have hsq : (M * ‖p₁.fst - p₂.fst‖ + G_g * |p₁.snd - p₂.snd|) ^ 2 ≤
      (Real.sqrt (M ^ 2 + G_g ^ 2) * ‖p₁ - p₂‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
    nlinarith [sq_nonneg (M * |p₁.snd - p₂.snd| - G_g * ‖p₁.fst - p₂.fst‖)]
  exact habs.trans (show _ ≤ Real.sqrt (M ^ 2 + G_g ^ 2) * ‖p₁ - p₂‖ by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (M ^ 2 + G_g ^ 2)) (norm_nonneg (p₁ - p₂)),
      sq_nonneg (M * ‖p₁.fst - p₂.fst‖ + G_g * |p₁.snd - p₂.snd| -
        Real.sqrt (M ^ 2 + G_g ^ 2) * ‖p₁ - p₂‖)])
section CompleteHilbertFenchel
variable [CompleteSpace E]
/-- **Perspective Fenchel representation on `D`** (`main.tex:639`). -/
theorem persp_representation_of_convex_lipschitz {D : Set E} {g : E → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g)
    {x : E} (hx : x ∈ D) {γ : ℝ} (hγ : 0 ≤ γ)
    (hbdd : ∀ β : E, BddAbove (Set.range fun y : D ↦ ⟪β, y.1⟫_ℝ - γ * g y.1)) :
    (∃ βStar ∈ Metric.closedBall (0 : E) 1, βStar ∈ Optimization.hilbertSubdiff g x ∧
      γ • βStar ∈ Metric.closedBall (0 : E) γ ∧
      IsMaxOn (fun β ↦ ⟪β, x⟫_ℝ - perspConj D g β γ) (Metric.closedBall 0 γ) (γ • βStar) ∧
      ⟪γ • βStar, x⟫_ℝ - perspConj D g (γ • βStar) γ = γ * g x) ∧
    sSup ((fun β ↦ ⟪β, x⟫_ℝ - perspConj D g β γ) '' Metric.closedBall (0 : E) γ) = γ * g x := by
  have : Nonempty D := ⟨⟨x, hx⟩⟩
  obtain ⟨βStar, hβStar⟩ := Optimization.nonempty_hilbertSubdiff hg_conv
    hg_lip.continuous.continuousAt (x₀ := x)
  have hnorm : ‖βStar‖ ≤ 1 := by
    simpa using Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith hg_lip x (Set.mem_univ x)
      βStar hβStar
  have hγβ_ball : γ • βStar ∈ Metric.closedBall (0 : E) γ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hγ]
    exact mul_le_of_le_one_right hγ hnorm
  have hle_g : ∀ β : E, ⟪β, x⟫_ℝ - perspConj D g β γ ≤ γ * g x := fun β ↦ by
    linarith [le_perspConj hx (hbdd β)]
  have hconj_eq : perspConj D g (γ • βStar) γ = ⟪γ • βStar, x⟫_ℝ - γ * g x := by
    refine le_antisymm ?_ (le_perspConj hx (hbdd (γ • βStar)))
    rw [perspConj_def]; refine ciSup_le fun y ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (Optimization.mem_hilbertSubdiff_iff.1 hβStar y.1) hγ
    rw [mul_add, ← real_inner_smul_left, inner_sub_right] at hmul; linarith
  have heq_x : ⟪γ • βStar, x⟫_ℝ - perspConj D g (γ • βStar) γ = γ * g x := by linarith
  refine ⟨⟨βStar, mem_closedBall_zero_iff.2 hnorm, hβStar, hγβ_ball,
    fun β _ ↦ (hle_g β).trans_eq heq_x.symm, heq_x⟩, le_antisymm
      (csSup_le ⟨γ * g x, γ • βStar, hγβ_ball, heq_x⟩ (by rintro _ ⟨β, _, rfl⟩; exact hle_g β))
      (le_csSup ⟨γ * g x, by rintro _ ⟨β, _, rfl⟩; exact hle_g β⟩ ⟨γ • βStar, hγβ_ball, heq_x⟩)⟩
/-- **Fenchel representation on `D`** (`main.tex:638`). -/
theorem fenchel_representation_of_convex_lipschitz {D : Set E} {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    {x : E} (hx : x ∈ D) (hbdd : ∀ α : E, BddAbove (Set.range fun y : D ↦ ⟪α, y.1⟫_ℝ - f y.1)) :
    (∃ αStar ∈ Metric.closedBall (0 : E) 1, αStar ∈ Optimization.hilbertSubdiff f x ∧
      IsMaxOn (fun α ↦ ⟪α, x⟫_ℝ - restrictedConjugate D f α) (Metric.closedBall 0 1) αStar ∧
      ⟪αStar, x⟫_ℝ - restrictedConjugate D f αStar = f x) ∧
    sSup ((fun α ↦ ⟪α, x⟫_ℝ - restrictedConjugate D f α) '' Metric.closedBall (0 : E) 1) = f x := by
  obtain ⟨⟨αStar, hα_ball, hα_sub, _, hmax, heq⟩, hsup⟩ :=
    persp_representation_of_convex_lipschitz hf_conv hf_lip hx zero_le_one (by simpa using hbdd)
  simp only [one_smul, one_mul, ← restrictedConjugate_eq_perspConj_one] at hmax heq hsup
  exact ⟨⟨αStar, hα_ball, hα_sub, hmax, heq⟩, hsup⟩
end CompleteHilbertFenchel
/-- Double-dual Lagrangian kernel `⟪α + β, Ψ⟫ - f_D^*(α) - perspConj D g β γ`. -/
def doubleDualKernel (D : Set E) (f g : E → ℝ) (Ψ : E) (q : WithLp 2 (E × WithLp 2 (E × ℝ))) : ℝ :=
  ⟪q.fst + q.snd.fst, Ψ⟫_ℝ - restrictedConjugate D f q.fst - perspConj D g q.snd.fst q.snd.snd
theorem doubleDualKernel_def (D : Set E) (f g : E → ℝ) (Ψ : E)
    (q : WithLp 2 (E × WithLp 2 (E × ℝ))) : doubleDualKernel D f g Ψ q =
      ⟪q.fst + q.snd.fst, Ψ⟫_ℝ - restrictedConjugate D f q.fst -
        perspConj D g q.snd.fst q.snd.snd := by unfold doubleDualKernel; rfl
theorem convexOn_doubleDualKernel_fst (D : Set E) (f g : E → ℝ) {V : Set E} (hV : Convex ℝ V)
    (q : WithLp 2 (E × WithLp 2 (E × ℝ))) :
    ConvexOn ℝ V (fun Ψ ↦ doubleDualKernel D f g Ψ q) := by
  refine ⟨hV, fun Ψ₁ _ Ψ₂ _ a b _ _ hab ↦ ?_⟩
  simp only [doubleDualKernel_def, smul_eq_mul, inner_add_right, real_inner_smul_right]
  linear_combination (restrictedConjugate D f q.fst + perspConj D g q.snd.fst q.snd.snd) * hab
theorem concaveOn_doubleDualKernel_snd {D : Set E} (hD : D.Nonempty) (f g : E → ℝ)
    (hbddf : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1))
    (hbddg : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1))
    (Ψ : E) : ConcaveOn ℝ Set.univ
      (fun q : WithLp 2 (E × WithLp 2 (E × ℝ)) ↦ doubleDualKernel D f g Ψ q) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  simp only [doubleDualKernel_def, smul_eq_mul]
  have hlin : ⟪(a • q₁ + b • q₂).fst + (a • q₁ + b • q₂).snd.fst, Ψ⟫_ℝ =
      a * ⟪q₁.fst + q₁.snd.fst, Ψ⟫_ℝ + b * ⟪q₂.fst + q₂.snd.fst, Ψ⟫_ℝ := by
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd]
    rw [show (a • q₁.fst + b • q₂.fst) + (a • q₁.snd.fst + b • q₂.snd.fst) =
      a • (q₁.fst + q₁.snd.fst) + b • (q₂.fst + q₂.snd.fst) by module,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hf := (convexOn_restrictedConjugate hD f hbddf).2 (mem_univ q₁.fst)
    (mem_univ q₂.fst) ha hb hab
  have hg := (convexOn_perspConj hD g hbddg).2 (mem_univ q₁.snd) (mem_univ q₂.snd) ha hb hab
  simp only [smul_eq_mul] at hf hg
  rw [hlin, show (a • q₁ + b • q₂).fst = a • q₁.fst + b • q₂.fst from rfl,
    show (a • q₁ + b • q₂).snd = a • q₁.snd + b • q₂.snd from rfl]; linarith
theorem continuous_doubleDualKernel_snd {D : Set E} (hD_ne : D.Nonempty) (f g : E → ℝ)
    {M G_g : ℝ} (hM : 0 ≤ M) (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    (hbddf : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1))
    (hbddg : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1)) (Ψ : E) :
    Continuous (fun q : WithLp 2 (E × WithLp 2 (E × ℝ)) ↦ doubleDualKernel D f g Ψ q) := by
  simp_rw [doubleDualKernel_def]
  have hc_lin : Continuous fun q : WithLp 2 (E × WithLp 2 (E × ℝ)) ↦ ⟪q.fst + q.snd.fst, Ψ⟫_ℝ :=
    ((WithLp.continuous_fst 2 E (WithLp 2 (E × ℝ))).add
      ((WithLp.continuous_fst 2 E ℝ).comp (WithLp.continuous_snd 2 E (WithLp 2 (E × ℝ))))).inner
      continuous_const
  exact (hc_lin.sub ((lipschitzWith_restrictedConjugate hD_ne f hM hD_bd hbddf).continuous.comp
    (WithLp.continuous_fst 2 E (WithLp 2 (E × ℝ))))).sub
    ((lipschitzWith_perspConj hD_ne g hD_bd hg_bd hbddg).continuous.comp
      (WithLp.continuous_snd 2 E (WithLp 2 (E × ℝ))))
section SionDoubleDuality
variable [FiniteDimensional ℝ E]
/-- **Sion Double Duality (`eq:minimax-prob`, `eq:maxmin-prob`, `main.tex:642-650`)**. -/
theorem doubleDuality_minimax_eq {D V : Set E} (hD_ne : D.Nonempty) (hV : Convex ℝ V)
    {f g : E → ℝ} {M G_g Γ' : ℝ} (hM : 0 ≤ M) (hΓ' : 0 ≤ Γ')
    (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g)
    (hbddf : ∀ α : E, BddAbove (Set.range fun x : D ↦ ⟪α, x.1⟫_ℝ - f x.1))
    (hbddg : ∀ (β : E) (γ : ℝ), BddAbove (Set.range fun x : D ↦ ⟪β, x.1⟫_ℝ - γ * g x.1)) :
    (⨆ q ∈ doubleDualSet (E := E) Γ', ⨅ Ψ ∈ V, (doubleDualKernel D f g Ψ q : EReal)) =
      (⨅ Ψ ∈ V, ⨆ q ∈ doubleDualSet (E := E) Γ', (doubleDualKernel D f g Ψ q : EReal)) ∧
    ∃ qStar ∈ doubleDualSet (E := E) Γ',
      (⨅ Ψ ∈ V, (doubleDualKernel D f g Ψ qStar : EReal)) =
        ⨅ Ψ ∈ V, ⨆ q ∈ doubleDualSet (E := E) Γ', (doubleDualKernel D f g Ψ q : EReal) := by
  have hY_conv := convex_doubleDualSet (E := E) Γ'
  have hcont_x : ∀ q ∈ doubleDualSet (E := E) Γ',
      ContinuousOn (fun Ψ ↦ doubleDualKernel D f g Ψ q) V := fun q _ ↦ by
    simp_rw [doubleDualKernel_def]
    exact (((continuous_const.inner continuous_id).sub continuous_const).sub
      continuous_const).continuousOn
  have hconv := fun q (_ : q ∈ doubleDualSet (E := E) Γ') ↦ convexOn_doubleDualKernel_fst D f g hV q
  have hcont_y := fun Ψ (_ : Ψ ∈ V) ↦
    (continuous_doubleDualKernel_snd hD_ne f g hM hD_bd hg_bd hbddf hbddg Ψ).continuousOn
      (s := doubleDualSet (E := E) Γ')
  have hconc := fun Ψ (_ : Ψ ∈ V) ↦
    (concaveOn_doubleDualKernel_snd hD_ne f g hbddf hbddg Ψ).subset (subset_univ _) hY_conv
  exact ⟨Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn (nonempty_doubleDualSet hΓ')
    hY_conv (isCompact_doubleDualSet Γ') hcont_x hconv hcont_y hconc,
    Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn (nonempty_doubleDualSet hΓ')
      hY_conv (isCompact_doubleDualSet Γ') hcont_x hconv hcont_y hconc⟩
/-- **Double Duality Equivalence with Constrained Optimization (`main.tex:636-650`)**. -/
theorem doubleDuality_eq_constrained_opt {D V : Set E} (hD_ne : D.Nonempty) (hV : Convex ℝ V)
    (hVD : V ⊆ D) {f g : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith 1 f)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lip : LipschitzWith 1 g) {M G_g Γ' : ℝ} (hM : 0 ≤ M)
    (hD_bd : ∀ x ∈ D, ‖x‖ ≤ M) (hg_bd : ∀ x ∈ D, |g x| ≤ G_g) {ΨStar : E} {γStar : ℝ}
    (hsad : TauCeti.IsLagrangianSaddleOn V f (fun _ : Fin 1 ↦ g) ΨStar (fun _ ↦ γStar))
    (hΓ' : γStar ≤ Γ') :
    (⨆ q ∈ doubleDualSet (E := E) Γ', ⨅ Ψ ∈ V, (doubleDualKernel D f g Ψ q : EReal)) =
      (f ΨStar : EReal) ∧
    (⨅ Ψ ∈ V, ⨆ q ∈ doubleDualSet (E := E) Γ', (doubleDualKernel D f g Ψ q : EReal)) =
      (f ΨStar : EReal) ∧
    (f ΨStar : EReal) = ⨅ Ψ ∈ {Ψ ∈ V | g Ψ ≤ 0}, (f Ψ : EReal) ∧
    ∃ qStar ∈ doubleDualSet (E := E) Γ',
      (⨅ Ψ ∈ V, (doubleDualKernel D f g Ψ qStar : EReal)) = (f ΨStar : EReal) := by
  have hbddf := bddAbove_restrictedConjugate_of_lipschitz f hf_lip hD_bd
  have hbddg := bddAbove_perspConj_of_lipschitz g hg_lip hD_bd
  obtain ⟨hΨ_feas, hγ_nn, hcompl, hmin⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hΨ_feas
  obtain ⟨hminimax, qStar, hqStar, hqStar_eq⟩ :=
    doubleDuality_minimax_eq hD_ne hV hM ((hγ_nn 0).trans hΓ') hD_bd hg_bd hbddf hbddg
  have hinner_eq : (⨅ Ψ ∈ V, ⨆ q ∈ doubleDualSet (E := E) Γ',
      (doubleDualKernel D f g Ψ q : EReal)) = (f ΨStar : EReal) := by
    refine le_antisymm (iInf₂_le_of_le ΨStar hΨ_feas.1 <| iSup₂_le fun q hq ↦
      EReal.coe_le_coe_iff.2 ?_) (le_iInf₂ fun Ψ hΨ ↦ ?_)
    · rw [doubleDualKernel_def, inner_add_left]
      linarith [le_restrictedConjugate (hVD hΨ_feas.1) (hbddf q.fst),
        le_perspConj (hVD hΨ_feas.1) (hbddg q.snd.fst q.snd.snd),
        mul_nonpos_of_nonneg_of_nonpos hq.2.2.1 (hΨ_feas.2 0)]
    · obtain ⟨⟨αStar, hα_ball, _, _, hα_eq⟩, _⟩ :=
        fenchel_representation_of_convex_lipschitz hf_conv hf_lip (hVD hΨ) hbddf
      obtain ⟨⟨βStar, _, _, hγβ_ball, _, hβ_eq⟩, _⟩ :=
        persp_representation_of_convex_lipschitz hg_conv hg_lip (hVD hΨ) (hγ_nn 0) (hbddg · γStar)
      have hq_mem : dualTriple αStar (γStar • βStar) γStar ∈ doubleDualSet (E := E) Γ' :=
        mem_doubleDualSet_iff.2 ⟨mem_closedBall_zero_iff.1 hα_ball,
          mem_closedBall_zero_iff.1 hγβ_ball, hγ_nn 0, hΓ'⟩
      have hm := hmin Ψ hΨ
      simp only [TauCeti.ineqLagrangian_def, Fin.sum_univ_one, hcompl 0, add_zero] at hm
      refine le_iSup₂_of_le _ hq_mem (EReal.coe_le_coe_iff.2 ?_)
      rw [doubleDualKernel_def, dualTriple_fst, dualTriple_snd_fst, dualTriple_snd_snd,
        inner_add_left]; linarith
  have hfeas_eq : (f ΨStar : EReal) = ⨅ Ψ ∈ {Ψ ∈ V | g Ψ ≤ 0}, (f Ψ : EReal) :=
    le_antisymm (le_iInf₂ fun Ψ ⟨hΨV, hΨg⟩ ↦ EReal.coe_le_coe_iff.2
      (TauCeti.isMinOn_of_isLagrangianSaddleOn hsad
        (TauCeti.mem_ineqFeasibleSet_iff.2 ⟨hΨV, fun _ ↦ hΨg⟩)))
      (iInf₂_le ΨStar ⟨hΨ_feas.1, hΨ_feas.2 0⟩)
  exact ⟨hminimax.trans hinner_eq, hinner_eq, hfeas_eq, qStar, hqStar, hqStar_eq.trans hinner_eq⟩
end SionDoubleDuality
end RestrictedFenchel
end Papers.arxiv_2402_10810

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.OperatorProperties
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Discrete Estimates, Compact Support, and Exponential Moment Tightness

This module formalizes Section 5 of `arXiv:2403.02785v2` beyond Lemma 5.1:
mass conservation and positivity (Lemma 5.2(i)), uniform value bounds on compact intervals and
global spatial Lipschitz continuity with constant $L_u + T L_V$ (Lemma 5.2(ii)), unique price
solvability and grid-independent price bounds (Lemma 5.2(iii)), uniform optimal control bounds
$|\alpha^*_{i,k}| \le C^*$ (Lemma 5.3), uniform time-Lipschitz continuity $|u_{i,k} - u_{i,l}| \le
C |t_k - t_l|$ over compact sets (Lemma 5.4), finite-speed propagation and compact support of
discrete densities under $\rho / h \le C_0$ (Lemma 5.5), and discrete exponential moment and
Chernoff tail bounds for tightness, together with an explicit counterexample showing that Lemma
5.2(ii) fails to yield a global $|u_{i,k}| \le C$ bound for non-constant convex $V$ or $\bar{u}$,
all proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2403_02785.tsum_slTransportStep_mul`,
  `Papers.arxiv_2403_02785.slDensityGrid_nonneg_and_mass_one`,
  `Papers.arxiv_2403_02785.IsDiscreteMFGSolution.m_nonneg_and_mass_one`: discrete mass
  conservation $\sum_{i \in \mathbb{Z}} m_{i, k} \rho = 1$ and nonnegativity $m_{i, k} \ge 0$
  (Lemma 5.2(i)).
* `Papers.arxiv_2403_02785.slStepOp_gridLipschitz`,
  `Papers.arxiv_2403_02785.slValueGrid_gridLipschitz`,
  `Papers.arxiv_2403_02785.slValueGrid_gridLipschitz_horizon`,
  `Papers.arxiv_2403_02785.slValueGrid_le_zero_control`,
  `Papers.arxiv_2403_02785.slValueGrid_ge_linear_lower`,
  `Papers.arxiv_2403_02785.slValueGrid_abs_le_on_Icc`: global spatial Lipschitz estimate
  $\mathrm{Lip}(u_k) \le L_u + (N - k) h L_V \le L_u + T L_V$, uniform upper/lower bounds, and
  uniform bounds on every compact interval `[-R, R]` (Lemma 5.2(ii)).
* `Papers.arxiv_2403_02785.priceBalanceMap`,
  `Papers.arxiv_2403_02785.existsUnique_priceBalanceMap_eq`,
  `Papers.arxiv_2403_02785.abs_price_le_of_discreteMFGSolution`: strict monotonicity, unique
  solvability, and uniform grid-independent price bound $\|\varpi\|_\infty \le C$ (Lemma 5.2(iii)).
* `Papers.arxiv_2403_02785.abs_optimalControl_le_of_slMinimizerSet`,
  `Papers.arxiv_2403_02785.abs_slMinSelector_le`: uniform optimal control bound
  $|\alpha^*_{i,k}| \le C^*$ (Lemma 5.3).
* `Papers.arxiv_2403_02785.abs_slValueGrid_step_sub_le`,
  `Papers.arxiv_2403_02785.abs_slValueGrid_sub_le`: uniform time-Lipschitz continuity
  $|u_{i,k} - u_{i,l}| \le C(R) |t_k - t_l|$ over compact intervals `[-R, R]` (Lemma 5.4).
* `Papers.arxiv_2403_02785.slDensityGrid_eq_zero_of_abs_gt`,
  `Papers.arxiv_2403_02785.slDensityGrid_compact_support`: compact support propagation
  $\mathrm{supp}(m_k) \subseteq [-R, R]$ under $\rho / h \le C_0$ (Lemma 5.5).
* `Papers.arxiv_2403_02785.tsum_exp_mul_slTransportStep_le`,
  `Papers.arxiv_2403_02785.tsum_exp_mul_slDensityGrid_le`,
  `Papers.arxiv_2403_02785.slDensityGrid_tail_chernoff_le`: exponential moment propagation and
  quantitative Chernoff tail decay.
* `Papers.arxiv_2403_02785.slValueGrid_unbounded_linear_counterexample`,
  `Papers.arxiv_2403_02785.exists_uniform_estimates_witness`: global-boundedness counterexample
  for non-constant convex potentials and non-degenerate inhabitation witness for all uniform
  estimates.

## Source correspondence

* Section `\label{sec:prop_est}`, Lemma `\label{lem:disc_estimates}`:
  `tsum_slTransportStep_mul`, `slDensityGrid_nonneg_and_mass_one`, `slValueGrid_gridLipschitz`,
  `slValueGrid_le_zero_control`, `slValueGrid_abs_le_on_Icc`, `existsUnique_priceBalanceMap_eq`,
  `abs_price_le_of_discreteMFGSolution`.
* Section `\label{sec:prop_est}`, Lemma `\label{lem:unique_minimizer}`:
  `abs_optimalControl_le_of_slMinimizerSet`, `abs_slMinSelector_le`.
* Section `\label{sec:prop_est}`, Lemma `\label{lem:time_lipschitz}`:
  `abs_slValueGrid_step_sub_le`, `abs_slValueGrid_sub_le`.
* Section `\label{sec:prop_est}`, Lemma `\label{lem:compactness}`:
  `slDensityGrid_eq_zero_of_abs_gt`, `slDensityGrid_compact_support`.

## Formalization Notes

* In `arXiv:2403.02785v2`, Lemma 5.2(ii) (`\label{lem:disc_estimates}`, line 627) states
  $|u_k| \le C$ uniformly over compact sets while citing Lemma 5.1(i) (`BddBelow`) and Assumption 4
  (global Lipschitz convexity of $V, \bar{u}$); over all of $\mathbb{R}$, non-constant convex $V$ or
  $\bar{u}$ are unbounded (`convexOn_univ_const_of_bddAbove`), and for $V = \bar{u} =
  \sqrt{1 + x^2}$ the discrete value grows linearly without bound
  (`slValueGrid_unbounded_linear_counterexample`). The repaired statement establishes uniform
  bounds on every compact interval `[-R, R]` (`slValueGrid_abs_le_on_Icc`) and global spatial
  Lipschitz continuity (`slValueGrid_gridLipschitz`).
* In `arXiv:2403.02785v2`, Lemma 5.2(iii) (`\label{lem:disc_estimates}`, lines 685–701) derives the
  price bound from $J(\varpi) = \sum_i D_p H(\varpi + U_i) m_{i,k} \Delta x = -Q_k$ assuming $U_i$
  bounded; in the balance scheme, $U_i = D_p H^{-1}(-\alpha_{i,k}) = -l_0'(\alpha_{i,k})$ is
  bounded independently of $\varpi$ only at a coupled solution (`ϖNext = ϖ`), where the coupled
  first-order discrete optimality condition plus market clearing yields the grid-independent bound
  `abs_price_le_of_discreteMFGSolution` without circularity.
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

/-! ### Section 1: Mass Conservation and Nonnegativity of Discrete Densities -/

/-- One-step mass conservation for `slTransportStep`: if `0 < ρ` and `Summable (fun j ↦ |mk j|)`,
then $\sum_{i \in \mathbb{Z}} (\mathrm{slTransportStep}\;\rho\;h\;\alpha_k\;m_k\;i) \rho =
\sum_{j \in \mathbb{Z}} m_k(j) \rho$. -/
theorem tsum_slTransportStep_mul {ρ : ℝ} (hρ : 0 < ρ) (h : ℝ) (αk : ℤ → ℝ) {mk : ℤ → ℝ}
    (hmk : Summable (fun j : ℤ ↦ |mk j|)) :
    Summable (fun i : ℤ ↦ slTransportStep ρ h αk mk i * ρ) ∧
      (∑' i : ℤ, slTransportStep ρ h αk mk i * ρ) = ∑' j : ℤ, mk j * ρ := by
  let g : ℤ → ℤ → ℝ := fun j i ↦ p1Basis ρ i (charFoot ρ h j (αk j)) * mk j
  have hg_norm : Summable (fun p : ℤ × ℤ ↦ ‖Function.uncurry g p‖) := by
    rw [summable_prod_of_nonneg fun p ↦ norm_nonneg _]
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine ((summable_p1Basis hρ (charFoot ρ h j (αk j))).mul_right |mk j|).congr fun i ↦ ?_
      dsimp only [Function.uncurry, g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p1Basis_nonneg ρ i _)]
    · have htsum : (fun j : ℤ ↦ ∑' i : ℤ, ‖Function.uncurry g (j, i)‖) = fun j : ℤ ↦ |mk j| := by
        ext j
        have heq : (fun i : ℤ ↦ ‖Function.uncurry g (j, i)‖) =
            fun i : ℤ ↦ p1Basis ρ i (charFoot ρ h j (αk j)) * |mk j| := by
          ext i; dsimp only [Function.uncurry, g]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p1Basis_nonneg ρ i _)]
        rw [heq, tsum_mul_right, tsum_p1Basis hρ, one_mul]
      rw [htsum]
      exact hmk
  have hg_summ : Summable (Function.uncurry g) := hg_norm.of_norm
  have hswap : (∑' i : ℤ, slTransportStep ρ h αk mk i) = ∑' j : ℤ, mk j := by
    calc (∑' i : ℤ, slTransportStep ρ h αk mk i)
        = ∑' i : ℤ, ∑' j : ℤ, g j i := by simp only [slTransportStep_apply, g]
      _ = ∑' j : ℤ, ∑' i : ℤ, g j i := hg_summ.tsum_comm
      _ = ∑' j : ℤ, mk j := by
          congr 1; ext j
          simp only [g, tsum_mul_right, tsum_p1Basis hρ, one_mul]
  have hs_trans : Summable (fun i : ℤ ↦ slTransportStep ρ h αk mk i) :=
    hg_summ.prod_symm.prod
  refine ⟨hs_trans.mul_right ρ, ?_⟩
  rw [tsum_mul_right, hswap, tsum_mul_right]

/-- Discrete probability mass and nonnegativity preservation across all steps `k : ℕ` for
`slDensityGrid`: if `0 < ρ`, `∀ x, 0 ≤ mBar x`, `Summable (fun i ↦ mBar (gridX ρ i))`, and
`∑' i, mBar (gridX ρ i) * ρ = 1`, then for every `k : ℕ`, `slDensityGrid mBar ρ h α k i ≥ 0` and
$\sum_{i \in \mathbb{Z}} m_{i, k} \rho = 1$. -/
theorem slDensityGrid_nonneg_and_mass_one {ρ : ℝ} (hρ : 0 < ρ) (h : ℝ) (mBar : ℝ → ℝ)
    (α : ℕ → ℤ → ℝ) (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1) (k : ℕ) :
    (∀ i : ℤ, 0 ≤ slDensityGrid mBar ρ h α k i) ∧
      Summable (fun i : ℤ ↦ slDensityGrid mBar ρ h α k i * ρ) ∧
      (∑' i : ℤ, slDensityGrid mBar ρ h α k i * ρ) = 1 := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ hmBar_nn (gridX ρ i), hmBar_sum.mul_right ρ, ?_⟩
    simpa only [slDensityGrid_zero] using hmBar_mass
  | succ k ih =>
    rcases ih with ⟨hnn, hsum_mul, hmass⟩
    have hsum : Summable (fun i : ℤ ↦ slDensityGrid mBar ρ h α k i) := by
      have hdiv := hsum_mul.mul_right ρ⁻¹
      refine hdiv.congr fun i ↦ ?_
      rw [mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one]
    have habs : Summable (fun i : ℤ ↦ |slDensityGrid mBar ρ h α k i|) := by
      simpa only [abs_of_nonneg (hnn _)] using hsum
    have hstep := tsum_slTransportStep_mul hρ h (α k) habs
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · rw [slDensityGrid_succ]; exact slTransportStep_nonneg ρ h (α k) hnn i
    · simpa only [slDensityGrid_succ] using hstep.1
    · simpa only [slDensityGrid_succ, hmass] using hstep.2

/-- Mass conservation and nonnegativity for any `IsDiscreteMFGSolution` on `k ≤ N` whenever initial
grid density is nonnegative and sums to `1`. -/
theorem IsDiscreteMFGSolution.m_nonneg_and_mass_one {H : ℝ → ℝ → ℝ}
    {l₀ V uBar mBar Q : ℝ → ℝ} {T ρ h : ℝ} {N : ℕ} {m u α : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ}
    (hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ)
    (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x) (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1) {k : ℕ} (hk : k ≤ N) :
    (∀ i : ℤ, 0 ≤ m k i) ∧
      Summable (fun i : ℤ ↦ m k i * ρ) ∧ (∑' i : ℤ, m k i * ρ) = 1 := by
  have hm_eq : m k = slDensityGrid mBar ρ h α k := funext (hsol.m_eq_slDensityGrid hk)
  rw [hm_eq]
  exact slDensityGrid_nonneg_and_mass_one hsol.1 h mBar α hmBar_nn hmBar_sum hmBar_mass k

/-! ### Section 2: Spatial Lipschitz and Value Bounds for `slValueGrid` -/

/-- One-step spatial Lipschitz propagation through `slStepOp`: if `uNext` is `LuNext`-grid
Lipschitz and `V` is `LV`-Lipschitz on `gridX ρ`, then `slStepOp l₀ V ρ h ϖk uNext` is
`(LuNext + h * LV)`-grid Lipschitz. -/
theorem slStepOp_gridLipschitz {l₀ V : ℝ → ℝ} {κ ρ h ϖk LuNext LV : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : ∀ i j : ℤ, |uNext i - uNext j| ≤ LuNext * |gridX ρ i - gridX ρ j|)
    (hV : ∀ i j : ℤ, |V (gridX ρ i) - V (gridX ρ j)| ≤ LV * |gridX ρ i - gridX ρ j|) :
    ∀ i j : ℤ,
      |slStepOp l₀ V ρ h ϖk uNext i - slStepOp l₀ V ρ h ϖk uNext j| ≤
        (LuNext + h * LV) * |gridX ρ i - gridX ρ j| := by
  have hbound : ∀ i j : ℤ,
      slStepOp l₀ V ρ h ϖk uNext j - slStepOp l₀ V ρ h ϖk uNext i ≤
        (LuNext + h * LV) * |gridX ρ i - gridX ρ j| := fun i j ↦ by
    obtain ⟨αi, hαi⟩ := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖk)
      hl₀ hρ hh hu i).2
    have hbdd_j := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖk)
      hl₀ hρ hh hu j).1
    have hstep_i : slObjective l₀ V ρ h ϖk uNext i αi = slStepOp l₀ V ρ h ϖk uNext i :=
      (mem_slMinimizerSet_iff_eq_slStepOp.mp hαi).2
    have hstep_j : slStepOp l₀ V ρ h ϖk uNext j ≤ slObjective l₀ V ρ h ϖk uNext j αi :=
      slStepOp_le_slObjective hbdd_j αi
    have hI_diff := abs_p1Interp_sub_le_of_gridLipschitz hρ hu
      (charFoot ρ h j αi) (charFoot ρ h i αi)
    rw [charFoot_sub_charFoot_same_control] at hI_diff
    have hI_le := (abs_le.mp hI_diff).2
    have hV_le := (abs_le.mp (hV j i)).2
    rw [abs_sub_comm (gridX ρ j) (gridX ρ i)] at hV_le
    have hmul_V := mul_le_mul_of_nonneg_left hV_le hh.le
    rw [← hstep_i]
    have hobj_diff : slObjective l₀ V ρ h ϖk uNext j αi - slObjective l₀ V ρ h ϖk uNext i αi =
        (p1Interp ρ uNext (charFoot ρ h j αi) - p1Interp ρ uNext (charFoot ρ h i αi)) +
          h * (V (gridX ρ j) - V (gridX ρ i)) := by
      simp only [slObjective_apply]; ring
    rw [abs_sub_comm (gridX ρ j) (gridX ρ i)] at hI_le
    linarith
  intro i j
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hbound i j]
  · have hji := hbound j i
    rw [abs_sub_comm (gridX ρ j) (gridX ρ i)] at hji
    linarith

/-- Backward spatial Lipschitz estimate along `slValueGrid`: under `IsUniformlyConvexCost l₀ κ` and
`HasLipschitzConvexData V uBar Lv Lu`, for every `k ≤ N` and `i, j : ℤ`,
$|u_{i,k} - u_{j,k}| \le (L_u + (N - k) h L_V) |x_i - x_j| \le (L_u + T L_V) |x_i - x_j|$. -/
theorem slValueGrid_gridLipschitz {l₀ V uBar : ℝ → ℝ} {κ ρ h : ℝ} {Lv Lu : NNReal}
    (N : ℕ) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h) (ϖ : ℕ → ℝ) :
    ∀ k ≤ N, ∀ i j : ℤ,
      |slValueGrid l₀ V uBar ρ h N ϖ k i - slValueGrid l₀ V uBar ρ h N ϖ k j| ≤
        ((Lu : ℝ) + ((N - k : ℕ) : ℝ) * h * (Lv : ℝ)) * |gridX ρ i - gridX ρ j| := by
  have hV_lip : ∀ i j : ℤ, |V (gridX ρ i) - V (gridX ρ j)| ≤ (Lv : ℝ) * |gridX ρ i - gridX ρ j| :=
    fun i j ↦ by simpa only [Real.dist_eq] using hData.1.dist_le_mul (gridX ρ i) (gridX ρ j)
  have hu_lip : ∀ i j : ℤ,
      |uBar (gridX ρ i) - uBar (gridX ρ j)| ≤ (Lu : ℝ) * |gridX ρ i - gridX ρ j| :=
    fun i j ↦ by simpa only [Real.dist_eq] using hData.2.2.1.dist_le_mul (gridX ρ i) (gridX ρ j)
  suffices hback : ∀ d ≤ N, ∀ i j : ℤ,
      |slValueGrid l₀ V uBar ρ h N ϖ (N - d) i - slValueGrid l₀ V uBar ρ h N ϖ (N - d) j| ≤
        ((Lu : ℝ) + (d : ℝ) * h * (Lv : ℝ)) * |gridX ρ i - gridX ρ j| by
    intro k hk i j
    have hd := hback (N - k) (Nat.sub_le N k) i j
    have hNk : N - (N - k) = k := by omega
    rwa [hNk] at hd
  intro d hd
  induction d with
  | zero =>
    intro i j
    simpa only [Nat.sub_zero, slValueGrid_terminal, Nat.cast_zero, zero_mul, add_zero] using
      hu_lip i j
  | succ d ih =>
    intro i j
    have hlt : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    rw [slValueGrid_step l₀ V uBar ρ h hlt ϖ i, slValueGrid_step l₀ V uBar ρ h hlt ϖ j, hsucc]
    have hstep := slStepOp_gridLipschitz (ϖk := ϖ (N - (d + 1))) hl₀ hρ hh
      (ih (Nat.le_of_succ_le hd)) hV_lip i j
    refine hstep.trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one]; ring

/-- Uniform spatial Lipschitz estimate with horizon bound `(Lu + T * Lv)` for `slValueGrid` when
`(N : ℝ) * h = T`. -/
theorem slValueGrid_gridLipschitz_horizon {l₀ V uBar : ℝ → ℝ} {κ T ρ h : ℝ} {Lv Lu : NNReal}
    {N : ℕ} (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h) (ϖ : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ N) (i j : ℤ) :
    |slValueGrid l₀ V uBar ρ h N ϖ k i - slValueGrid l₀ V uBar ρ h N ϖ k j| ≤
      ((Lu : ℝ) + T * (Lv : ℝ)) * |gridX ρ i - gridX ρ j| := by
  have h1 := slValueGrid_gridLipschitz N hl₀ hData hρ hh ϖ k hk i j
  have hle : ((N - k : ℕ) : ℝ) * h ≤ T := by
    rw [← hT]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) hh.le
  have hmul : ((Lu : ℝ) + ((N - k : ℕ) : ℝ) * h * (Lv : ℝ)) ≤ (Lu : ℝ) + T * (Lv : ℝ) := by
    nlinarith [NNReal.coe_nonneg Lv]
  exact h1.trans (mul_le_mul_of_nonneg_right hmul (abs_nonneg _))

/-- Zero-control upper bound along `slValueGrid`: for every `k ≤ N`,
`u k i ≤ uBar (gridX ρ i) + ((N - k : ℕ) : ℝ) * h * (l₀ 0 + V (gridX ρ i))`. -/
theorem slValueGrid_le_zero_control {l₀ V uBar : ℝ → ℝ} {κ ρ h : ℝ} {Lv Lu : NNReal} (N : ℕ)
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (ϖ : ℕ → ℝ) :
    ∀ k ≤ N, ∀ i : ℤ,
      slValueGrid l₀ V uBar ρ h N ϖ k i ≤
        uBar (gridX ρ i) + ((N - k : ℕ) : ℝ) * h * (l₀ 0 + V (gridX ρ i)) := by
  suffices hback : ∀ d ≤ N, ∀ i : ℤ,
      slValueGrid l₀ V uBar ρ h N ϖ (N - d) i ≤
        uBar (gridX ρ i) + (d : ℝ) * h * (l₀ 0 + V (gridX ρ i)) by
    intro k hk i
    have hd := hback (N - k) (Nat.sub_le N k) i
    have hNk : N - (N - k) = k := by omega
    rwa [hNk] at hd
  intro d hd
  induction d with
  | zero =>
    intro i
    simp only [Nat.sub_zero, slValueGrid_terminal, Nat.cast_zero, zero_mul, add_zero, le_rfl]
  | succ d ih =>
    intro i
    have hd_le : d ≤ N := Nat.le_of_succ_le hd
    have hlt : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    have hlip := slValueGrid_gridLipschitz N hl₀ hData hρ hh ϖ (N - d) (Nat.sub_le N d)
    have hbdd := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ (N - (d + 1)))
      hl₀ hρ hh hlip i).1
    rw [slValueGrid_step l₀ V uBar ρ h hlt ϖ i, hsucc]
    have h0 := slStepOp_le_zero_control hρ hbdd
    have hid := ih hd_le i
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by norm_num
    rw [hcast, add_mul, one_mul, add_mul]
    linarith

/-- Lower bound along `slValueGrid` from `BddBelow (Set.range V)`, Lipschitz `uBar` and `V`, and
bounded prices `|ϖ k| ≤ Cϖ` for `k < N`: every step satisfies a linear-in-`|x_i|` lower bound
and is bounded uniformly on compact intervals. -/
theorem slValueGrid_ge_linear_lower {l₀ V uBar : ℝ → ℝ} {κ ρ h Cϖ : ℝ} {Lv Lu : NNReal}
    (N : ℕ) (hl₀ : IsUniformlyConvexCost l₀ κ) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (hV_bdd : BddBelow (Set.range V))
    (ϖ : ℕ → ℝ) (hϖ : ∀ k < N, |ϖ k| ≤ Cϖ) :
    ∀ k ≤ N, ∀ i : ℤ,
      uBar 0 - (Lu : ℝ) * |gridX ρ i| +
          ((N - k : ℕ) : ℝ) * h *
            (hV_bdd.some + l₀ 0 -
              (|deriv l₀ 0| + max Cϖ 0 + ((Lu : ℝ) + ((N : ℝ) * h) * (Lv : ℝ))) ^ 2 /
                (2 * κ)) ≤
        slValueGrid l₀ V uBar ρ h N ϖ k i := by
  have hcV : ∀ x : ℝ, hV_bdd.some ≤ V x := fun x ↦ hV_bdd.some_mem ⟨x, rfl⟩
  set cV : ℝ := hV_bdd.some
  set Cw : ℝ := max Cϖ 0
  set Lmax : ℝ := (Lu : ℝ) + (N : ℝ) * h * (Lv : ℝ)
  set M₀ : ℝ := |deriv l₀ 0| + Cw + Lmax
  have hκ : 0 < κ := hl₀.2.1
  have hu0_lb : ∀ i : ℤ, uBar 0 - (Lu : ℝ) * |gridX ρ i| ≤ uBar (gridX ρ i) := fun i ↦ by
    have hd := hData.2.2.1.dist_le_mul (gridX ρ i) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    linarith [(abs_le.mp hd).1]
  have hL_quad : ∀ ϖk : ℝ, |ϖk| ≤ Cw → ∀ α : ℝ,
      l₀ 0 - M₀ ^ 2 / (2 * κ) ≤ l₀ α + ϖk * α - Lmax * |α| := fun ϖk hϖk α ↦ by
    have hq := hl₀.quadratic_lower_bound α
    have hd0 : -(|deriv l₀ 0| * |α|) ≤ deriv l₀ 0 * α := by
      simpa only [abs_mul] using neg_abs_le (deriv l₀ 0 * α)
    have hw0 : -(Cw * |α|) ≤ ϖk * α := by
      have h1 : -(|ϖk| * |α|) ≤ ϖk * α := by
        simpa only [abs_mul] using neg_abs_le (ϖk * α)
      nlinarith [abs_nonneg α]
    have hnonneg : 0 ≤ (κ * |α| - M₀) ^ 2 / (2 * κ) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (κ * |α| - M₀) ^ 2 / (2 * κ) - M₀ ^ 2 / (2 * κ) =
        -M₀ * |α| + (κ / 2) * |α| ^ 2 := by field_simp [hκ.ne']; ring
    rw [sq_abs] at hid
    dsimp only [M₀] at hid
    linarith
  suffices hback : ∀ d ≤ N, ∀ i : ℤ,
      uBar 0 - (Lu : ℝ) * |gridX ρ i| +
          (d : ℝ) * h * (cV + l₀ 0 - M₀ ^ 2 / (2 * κ)) ≤
        slValueGrid l₀ V uBar ρ h N ϖ (N - d) i by
    intro k hk i
    have hd := hback (N - k) (Nat.sub_le N k) i
    have hNk : N - (N - k) = k := by omega
    rwa [hNk] at hd
  intro d hd
  induction d with
  | zero =>
    intro i
    simpa only [Nat.sub_zero, slValueGrid_terminal, Nat.cast_zero, zero_mul, add_zero] using
      hu0_lb i
  | succ d ih =>
    intro i
    have hd_le : d ≤ N := Nat.le_of_succ_le hd
    have hlt : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    have hlip := slValueGrid_gridLipschitz N hl₀ hData hρ hh ϖ (N - d) (Nat.sub_le N d)
    rw [slValueGrid_step l₀ V uBar ρ h hlt ϖ i, hsucc, slStepOp_apply]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩
    rw [slObjective_apply]
    have hI_diff := abs_p1Interp_sub_le_of_gridLipschitz hρ hlip (charFoot ρ h i α) (gridX ρ i)
    rw [p1Interp_gridX hρ, charFoot_apply, add_sub_cancel_left, abs_mul, abs_of_pos hh] at hI_diff
    have hlip_le : ((Lu : ℝ) + ((N - (N - d) : ℕ) : ℝ) * h * (Lv : ℝ)) ≤ Lmax := by
      dsimp only [Lmax]
      have hcast : ((N - (N - d) : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N (N - d))
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hh.le)
        (NNReal.coe_nonneg Lv)
      linarith
    have hI_lb : slValueGrid l₀ V uBar ρ h N ϖ (N - d) i - Lmax * (h * |α|) ≤
        p1Interp ρ (slValueGrid l₀ V uBar ρ h N ϖ (N - d)) (charFoot ρ h i α) := by
      have h1 := (abs_le.mp hI_diff).1
      have h2 : ((Lu : ℝ) + ((N - (N - d) : ℕ) : ℝ) * h * (Lv : ℝ)) * (h * |α|) ≤
          Lmax * (h * |α|) :=
        mul_le_mul_of_nonneg_right hlip_le (mul_nonneg hh.le (abs_nonneg α))
      rw [charFoot_apply]
      linarith
    have hLq := hL_quad (ϖ (N - (d + 1))) ((hϖ _ hlt).trans (le_max_left _ _)) α
    have hV_lb : cV ≤ V (gridX ρ i) := hcV (gridX ρ i)
    have hmul_h := mul_le_mul_of_nonneg_left (by linarith : cV + l₀ 0 - M₀ ^ 2 / (2 * κ) ≤
      l₀ α + V (gridX ρ i) + ϖ (N - (d + 1)) * α - Lmax * |α|) hh.le
    have hih := ih hd_le i
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by norm_num
    rw [hcast, add_mul, one_mul, add_mul]
    linarith

/-- Uniform compact-set bound `|slValueGrid ... k i| ≤ C(R)` for `|gridX ρ i| ≤ R` and `k ≤ N`
over compact intervals `[-R, R]`. -/
theorem slValueGrid_abs_le_on_Icc {l₀ V uBar : ℝ → ℝ} {κ T ρ h Cϖ R : ℝ} {Lv Lu : NNReal}
    {N : ℕ} (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h)
    (hV_bdd : BddBelow (Set.range V)) (ϖ : ℕ → ℝ) (hϖ : ∀ k < N, |ϖ k| ≤ Cϖ) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ k ≤ N, ∀ i : ℤ, |gridX ρ i| ≤ R →
      |slValueGrid l₀ V uBar ρ h N ϖ k i| ≤ C := by
  set cV : ℝ := hV_bdd.some
  set Cw : ℝ := max Cϖ 0
  set Lmax : ℝ := (Lu : ℝ) + T * (Lv : ℝ)
  set M₀ : ℝ := |deriv l₀ 0| + Cw + Lmax
  have hκ : 0 < κ := hl₀.2.1
  have hT0 : 0 ≤ T := by rw [← hT]; exact mul_nonneg (Nat.cast_nonneg N) hh.le
  set C_ub : ℝ := |uBar 0| + (Lu : ℝ) * R + T * (|l₀ 0| + |V 0| + (Lv : ℝ) * R)
  set C_lb : ℝ := |uBar 0| + (Lu : ℝ) * R + T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))
  refine ⟨max C_ub C_lb, by positivity, fun k hk i hiR ↦ ?_⟩
  have h_ub := slValueGrid_le_zero_control N hl₀ hData hρ hh ϖ k hk i
  have h_lb := slValueGrid_ge_linear_lower N hl₀ hData hρ hh hV_bdd ϖ hϖ k hk i
  have hu_abs : |uBar (gridX ρ i)| ≤ |uBar 0| + (Lu : ℝ) * R := by
    have hd := hData.2.2.1.dist_le_mul (gridX ρ i) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 := (abs_le.mp hd).2
    have h2 : (Lu : ℝ) * |gridX ρ i| ≤ (Lu : ℝ) * R :=
      mul_le_mul_of_nonneg_left hiR (NNReal.coe_nonneg Lu)
    have h3 := abs_sub_abs_le_abs_sub (uBar (gridX ρ i)) (uBar 0)
    linarith [abs_nonneg (uBar 0), le_abs_self (uBar 0)]
  have hV_abs : |V (gridX ρ i)| ≤ |V 0| + (Lv : ℝ) * R := by
    have hd := hData.1.dist_le_mul (gridX ρ i) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 := (abs_le.mp hd).2
    have h2 : (Lv : ℝ) * |gridX ρ i| ≤ (Lv : ℝ) * R :=
      mul_le_mul_of_nonneg_left hiR (NNReal.coe_nonneg Lv)
    have h3 := abs_sub_abs_le_abs_sub (V (gridX ρ i)) (V 0)
    linarith [abs_nonneg (V 0), le_abs_self (V 0)]
  have hdt_le : ((N - k : ℕ) : ℝ) * h ≤ T := by
    rw [← hT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) hh.le
  have hdt_nn : 0 ≤ ((N - k : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have h_upper : slValueGrid l₀ V uBar ρ h N ϖ k i ≤ C_ub := by
    have hsum_le : l₀ 0 + V (gridX ρ i) ≤ |l₀ 0| + |V 0| + (Lv : ℝ) * R := by
      linarith [le_abs_self (l₀ 0), le_abs_self (V (gridX ρ i))]
    have hmul_le : ((N - k : ℕ) : ℝ) * h * (l₀ 0 + V (gridX ρ i)) ≤
        T * (|l₀ 0| + |V 0| + (Lv : ℝ) * R) := by
      rcases le_total 0 (l₀ 0 + V (gridX ρ i)) with hpos | hneg
      · exact mul_le_mul hdt_le hsum_le hpos (by positivity)
      · exact (mul_nonpos_of_nonneg_of_nonpos hdt_nn hneg).trans (by positivity)
    have hu_le : uBar (gridX ρ i) ≤ |uBar 0| + (Lu : ℝ) * R :=
      (le_abs_self _).trans hu_abs
    dsimp only [C_ub]; linarith
  have h_lower : -C_lb ≤ slValueGrid l₀ V uBar ρ h N ϖ k i := by
    have hu_ge : -(|uBar 0| + (Lu : ℝ) * R) ≤ uBar 0 - (Lu : ℝ) * |gridX ρ i| := by
      have h1 : -(uBar 0) ≤ |uBar 0| := neg_le_abs (uBar 0)
      have h2 : (Lu : ℝ) * |gridX ρ i| ≤ (Lu : ℝ) * R :=
        mul_le_mul_of_nonneg_left hiR (NNReal.coe_nonneg Lu)
      linarith
    have hterm_ge : -(|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ)) ≤
        cV + l₀ 0 - M₀ ^ 2 / (2 * κ) := by
      linarith [neg_abs_le cV, neg_abs_le (l₀ 0)]
    have hmul_ge : -(T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))) ≤
        ((N - k : ℕ) : ℝ) * h * (cV + l₀ 0 - M₀ ^ 2 / (2 * κ)) := by
      have hpos : 0 ≤ |cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ) := by positivity
      have h1 : -(((N - k : ℕ) : ℝ) * h * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ))) ≤
          ((N - k : ℕ) : ℝ) * h * (cV + l₀ 0 - M₀ ^ 2 / (2 * κ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hterm_ge hdt_nn]
      have h2 : ((N - k : ℕ) : ℝ) * h * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ)) ≤
          T * (|cV| + |l₀ 0| + M₀ ^ 2 / (2 * κ)) :=
        mul_le_mul_of_nonneg_right hdt_le hpos
      linarith
    rw [hT] at h_lb
    dsimp only [C_lb, M₀, Lmax, Cw, cV] at hmul_ge ⊢
    linarith
  rw [abs_le]
  exact ⟨by linarith [le_max_right C_ub C_lb], h_upper.trans (le_max_left C_ub C_lb)⟩

/-! ### Section 3: Price Balance Solvability and Uniform Price Bound (Lemma 5.2(iii)) -/

/-- Discrete market-clearing price map $J(\varpi) = \sum_{i \in \mathbb{Z}} D_p H(x_i, \varpi + U_i)
m_i \rho$. -/
noncomputable def priceBalanceMap (H : ℝ → ℝ → ℝ) (ρ : ℝ) (U m : ℤ → ℝ) (ϖ : ℝ) : ℝ :=
  ∑' i : ℤ, deriv (H (gridX ρ i)) (ϖ + U i) * m i * ρ
theorem priceBalanceMap_def (H : ℝ → ℝ → ℝ) (ρ : ℝ) (U m : ℤ → ℝ) :
    priceBalanceMap H ρ U m = fun ϖ ↦ ∑' i : ℤ, deriv (H (gridX ρ i)) (ϖ + U i) * m i * ρ :=
  rfl
@[simp, grind =] theorem priceBalanceMap_apply (H : ℝ → ℝ → ℝ) (ρ : ℝ) (U m : ℤ → ℝ) (ϖ : ℝ) :
    priceBalanceMap H ρ U m ϖ = ∑' i : ℤ, deriv (H (gridX ρ i)) (ϖ + U i) * m i * ρ := rfl

/-- Connection between `IsPriceUpdateStep` and `priceBalanceMap`. -/
theorem isPriceUpdateStep_iff_priceBalanceMap (H : ℝ → ℝ → ℝ) (l₀ Q : ℝ → ℝ) (ρ h : ℝ)
    (αk mk : ℤ → ℝ) (ϖPrev ϖNext : ℝ) (k : ℕ) :
    IsPriceUpdateStep H l₀ Q ρ h αk mk ϖPrev ϖNext k ↔
      Summable (fun i : ℤ ↦ deriv (H (gridX ρ i)) ((ϖNext - ϖPrev) + (-deriv l₀ (αk i))) *
          mk i * ρ) ∧
        priceBalanceMap H ρ (fun i ↦ -deriv l₀ (αk i)) mk (ϖNext - ϖPrev) = -Q (gridT h k) := by
  simp only [isPriceUpdateStep_iff, priceBalanceMap_apply, sub_eq_add_neg (ϖNext - ϖPrev)]

/-- Under `IsLegendreMFGHamiltonian l₀ V H κ`, `HasHamiltonianDerivBounds H θ C_H`, uniform bound
`∀ i, |U i| ≤ B_U`, and a discrete probability density `m` (`0 ≤ m i`, `∑' i, m i * ρ = 1`),
`priceBalanceMap H ρ U m` is strictly increasing with uniform slope `≥ θ`, continuous, and uniquely
solves `priceBalanceMap H ρ U m ϖ = -Qk` with explicit uniform bound on `|ϖ|`. -/
theorem existsUnique_priceBalanceMap_eq {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H ρ B_U : ℝ} {U m : ℤ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hH : HasHamiltonianDerivBounds H θ C_H)
    (hρ : 0 < ρ) (hU : ∀ i : ℤ, |U i| ≤ B_U) (hm_nn : ∀ i : ℤ, 0 ≤ m i)
    (hm_sum : Summable (fun i : ℤ ↦ m i * ρ)) (hm_mass : (∑' i : ℤ, m i * ρ) = 1) (Qk : ℝ) :
    (∃! ϖ : ℝ, priceBalanceMap H ρ U m ϖ = -Qk) ∧
      (∀ ϖ₁ ϖ₂ : ℝ, ϖ₁ ≤ ϖ₂ →
        θ * (ϖ₂ - ϖ₁) ≤ priceBalanceMap H ρ U m ϖ₂ - priceBalanceMap H ρ U m ϖ₁) ∧
      (∀ ϖ : ℝ, priceBalanceMap H ρ U m ϖ = -Qk →
        |ϖ| ≤ (|deriv (H 0) 0| + κ⁻¹ * B_U + |Qk|) / θ) := by
  have hB0 : 0 ≤ B_U := (abs_nonneg (U 0)).trans (hU 0)
  have hκ0 : 0 ≤ κ⁻¹ := inv_nonneg.mpr hLeg.1.2.1.le
  have hdp_indep : ∀ i : ℤ, ∀ p : ℝ, deriv (H (gridX ρ i)) p = deriv (H 0) p := fun i p ↦
    hLeg.deriv_p_indep_x (gridX ρ i) 0 p
  have hdp_lip : ∀ p q : ℝ, |deriv (H 0) p - deriv (H 0) q| ≤ κ⁻¹ * |p - q| := fun p q ↦ by
    rw [hLeg.deriv_p 0 p, hLeg.deriv_p 0 q, neg_sub_neg, abs_sub_comm]
    have hl := hLeg.1.lipschitzWith_marginalCostInv.dist_le_mul (-p) (-q)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hκ0,
      show -p - -q = -(p - q) by ring, abs_neg] at hl
    exact hl
  have hsumm : ∀ ϖ : ℝ,
      Summable (fun i : ℤ ↦ deriv (H (gridX ρ i)) (ϖ + U i) * m i * ρ) := fun ϖ ↦ by
    refine Summable.of_norm_bounded
      (g := fun i : ℤ ↦ (|deriv (H 0) 0| + κ⁻¹ * (|ϖ| + B_U)) * (m i * ρ))
      (hm_sum.mul_left _) fun i ↦ ?_
    have hm_i : 0 ≤ m i * ρ := mul_nonneg (hm_nn i) hρ.le
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hm_i, hdp_indep]
    have htri := abs_sub_abs_le_abs_sub (deriv (H 0) (ϖ + U i)) (deriv (H 0) 0)
    have hlip := hdp_lip (ϖ + U i) 0
    rw [sub_zero] at hlip
    have habs : |ϖ + U i| ≤ |ϖ| + B_U := by linarith [abs_add_le ϖ (U i), hU i]
    have hbound : |deriv (H 0) (ϖ + U i)| ≤ |deriv (H 0) 0| + κ⁻¹ * (|ϖ| + B_U) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hbound hm_i
  have hslope : ∀ ϖ₁ ϖ₂ : ℝ, ϖ₁ ≤ ϖ₂ →
      θ * (ϖ₂ - ϖ₁) ≤ priceBalanceMap H ρ U m ϖ₂ - priceBalanceMap H ρ U m ϖ₁ := by
    intro ϖ₁ ϖ₂ hle
    rw [priceBalanceMap_apply, priceBalanceMap_apply, ← (hsumm ϖ₂).tsum_sub (hsumm ϖ₁)]
    have hterm : ∀ i : ℤ,
        θ * (ϖ₂ - ϖ₁) * (m i * ρ) ≤
          deriv (H (gridX ρ i)) (ϖ₂ + U i) * m i * ρ -
            deriv (H (gridX ρ i)) (ϖ₁ + U i) * m i * ρ := fun i ↦ by
      have hm_i : 0 ≤ m i * ρ := mul_nonneg (hm_nn i) hρ.le
      have hs := hH.deriv_sub_ge_of_le (gridX ρ i) (by linarith : ϖ₁ + U i ≤ ϖ₂ + U i)
      rw [show (ϖ₂ + U i) - (ϖ₁ + U i) = ϖ₂ - ϖ₁ by ring] at hs
      have hmul := mul_le_mul_of_nonneg_right hs hm_i
      linarith
    have hsum_le := ((hm_sum.mul_left (θ * (ϖ₂ - ϖ₁))).tsum_le_tsum hterm
      ((hsumm ϖ₂).sub (hsumm ϖ₁)))
    rw [tsum_mul_left, hm_mass, mul_one] at hsum_le
    exact hsum_le
  have hcont : Continuous (priceBalanceMap H ρ U m) := by
    rw [Metric.continuous_iff]
    intro ϖ₀ ε hε
    refine ⟨ε / (κ⁻¹ + 1), div_pos hε (by positivity), fun ϖ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rw [priceBalanceMap_apply, priceBalanceMap_apply, ← (hsumm ϖ).tsum_sub (hsumm ϖ₀)]
    have habs_summ : Summable (fun i : ℤ ↦
        ‖deriv (H (gridX ρ i)) (ϖ + U i) * m i * ρ -
          deriv (H (gridX ρ i)) (ϖ₀ + U i) * m i * ρ‖) :=
      ((hsumm ϖ).sub (hsumm ϖ₀)).norm
    have hle_sum : |∑' i : ℤ, (deriv (H (gridX ρ i)) (ϖ + U i) * m i * ρ -
          deriv (H (gridX ρ i)) (ϖ₀ + U i) * m i * ρ)| ≤
        ∑' i : ℤ, κ⁻¹ * |ϖ - ϖ₀| * (m i * ρ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm habs_summ).trans ?_
      refine habs_summ.tsum_le_tsum (fun i ↦ ?_) (hm_sum.mul_left _)
      have hm_i : 0 ≤ m i * ρ := mul_nonneg (hm_nn i) hρ.le
      rw [Real.norm_eq_abs, show deriv (H (gridX ρ i)) (ϖ + U i) * m i * ρ -
            deriv (H (gridX ρ i)) (ϖ₀ + U i) * m i * ρ =
          (deriv (H 0) (ϖ + U i) - deriv (H 0) (ϖ₀ + U i)) * (m i * ρ) by
        rw [hdp_indep, hdp_indep]; ring]
      rw [abs_mul, abs_of_nonneg hm_i]
      refine mul_le_mul_of_nonneg_right ?_ hm_i
      simpa only [show (ϖ + U i) - (ϖ₀ + U i) = ϖ - ϖ₀ by ring] using
        hdp_lip (ϖ + U i) (ϖ₀ + U i)
    rw [tsum_mul_left, hm_mass, mul_one] at hle_sum
    have h1 : κ⁻¹ * |ϖ - ϖ₀| < (κ⁻¹ + 1) * (ε / (κ⁻¹ + 1)) := by
      nlinarith [abs_nonneg (ϖ - ϖ₀)]
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    exact hle_sum.trans_lt h1
  have h0_bound : |priceBalanceMap H ρ U m 0| ≤ |deriv (H 0) 0| + κ⁻¹ * B_U := by
    rw [priceBalanceMap_apply, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hsumm 0).norm).trans ?_
    have hts : (∑' i : ℤ, ‖deriv (H (gridX ρ i)) (0 + U i) * m i * ρ‖) ≤
        ∑' i : ℤ, (|deriv (H 0) 0| + κ⁻¹ * B_U) * (m i * ρ) := by
      refine (hsumm 0).norm.tsum_le_tsum (fun i ↦ ?_) (hm_sum.mul_left _)
      have hm_i : 0 ≤ m i * ρ := mul_nonneg (hm_nn i) hρ.le
      rw [Real.norm_eq_abs, zero_add, mul_assoc, abs_mul, abs_of_nonneg hm_i, hdp_indep]
      have htri := abs_sub_abs_le_abs_sub (deriv (H 0) (U i)) (deriv (H 0) 0)
      have hlip := hdp_lip (U i) 0
      rw [sub_zero] at hlip
      have hle : |deriv (H 0) (U i)| ≤ |deriv (H 0) 0| + κ⁻¹ * B_U := by
        nlinarith [hU i]
      exact mul_le_mul_of_nonneg_right hle hm_i
    rw [tsum_mul_left, hm_mass, mul_one] at hts
    exact hts
  have hθ : 0 < θ := hH.1
  have hstrict : StrictMono (priceBalanceMap H ρ U m) := fun a b hab ↦ by
    linarith [hslope a b hab.le, mul_pos hθ (sub_pos.mpr hab)]
  have huniq : ∀ ϖ₁ ϖ₂ : ℝ, priceBalanceMap H ρ U m ϖ₁ = -Qk →
      priceBalanceMap H ρ U m ϖ₂ = -Qk → ϖ₁ = ϖ₂ := fun ϖ₁ ϖ₂ h1 h2 ↦
    hstrict.injective (h1.trans h2.symm)
  have hbound : ∀ ϖ : ℝ, priceBalanceMap H ρ U m ϖ = -Qk →
      |ϖ| ≤ (|deriv (H 0) 0| + κ⁻¹ * B_U + |Qk|) / θ := fun ϖ hϖ ↦ by
    have hdiff : θ * |ϖ| ≤ |priceBalanceMap H ρ U m ϖ - priceBalanceMap H ρ U m 0| := by
      rcases le_total 0 ϖ with h0 | h0
      · have hs := hslope 0 ϖ h0
        rw [abs_of_nonneg h0]
        linarith [le_abs_self (priceBalanceMap H ρ U m ϖ - priceBalanceMap H ρ U m 0)]
      · have hs := hslope ϖ 0 h0
        rw [abs_of_nonpos h0, abs_sub_comm]
        linarith [le_abs_self (priceBalanceMap H ρ U m 0 - priceBalanceMap H ρ U m ϖ)]
    have htri : |priceBalanceMap H ρ U m ϖ - priceBalanceMap H ρ U m 0| ≤
        |deriv (H 0) 0| + κ⁻¹ * B_U + |Qk| := by
      rw [hϖ]
      calc |-Qk - priceBalanceMap H ρ U m 0|
          ≤ |-Qk| + |priceBalanceMap H ρ U m 0| := abs_sub _ _
        _ = |Qk| + |priceBalanceMap H ρ U m 0| := by rw [abs_neg]
        _ ≤ |deriv (H 0) 0| + κ⁻¹ * B_U + |Qk| := by linarith
    exact (le_div_iff₀' hθ).mpr (hdiff.trans htri)
  have hex : ∃ ϖ : ℝ, priceBalanceMap H ρ U m ϖ = -Qk := by
    let R : ℝ := (|deriv (H 0) 0| + κ⁻¹ * B_U + |Qk|) / θ + 1
    have hR : 0 < R := by positivity
    have hlo : priceBalanceMap H ρ U m (-R) ≤ -Qk := by
      have hs := hslope (-R) 0 (neg_nonpos.mpr hR.le)
      have heq : θ * (0 - -R) = |deriv (H 0) 0| + κ⁻¹ * B_U + |Qk| + θ := by
        dsimp only [R]; field_simp [hθ.ne']; ring
      linarith [(abs_le.mp h0_bound).1, (abs_le.mp h0_bound).2, le_abs_self Qk]
    have hhi : -Qk ≤ priceBalanceMap H ρ U m R := by
      have hs := hslope 0 R hR.le
      have heq : θ * (R - 0) = |deriv (H 0) 0| + κ⁻¹ * B_U + |Qk| + θ := by
        dsimp only [R]; field_simp [hθ.ne']; ring
      linarith [(abs_le.mp h0_bound).1, (abs_le.mp h0_bound).2, neg_abs_le Qk]
    obtain ⟨ϖ₀, _, hϖ₀⟩ :=
      intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨ϖ₀, hϖ₀⟩
  refine ⟨?_, hslope, hbound⟩
  obtain ⟨ϖ₀, hϖ₀⟩ := hex
  exact ⟨ϖ₀, hϖ₀, fun ϖ hϖ ↦ huniq ϖ ϖ₀ hϖ hϖ₀⟩

/-- First-order discrete optimality condition for a Lipschitz continuation grid `uNext`: if
`α₀ ∈ slMinimizerSet l₀ V ρ h ϖk uNext i` and `uNext` is `L`-grid Lipschitz, then
$|l_0'(\alpha_0) + \varpi_k| \le L$. -/
theorem abs_deriv_add_price_le_of_slMinimizerSet {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ}
    {uNext : ℤ → ℝ} {i : ℤ} {α₀ : ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ)
    (hh : 0 < h)
    (hu : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|)
    (hmin : α₀ ∈ slMinimizerSet l₀ V ρ h ϖk uNext i) :
    |deriv l₀ α₀ + ϖk| ≤ L := by
  have hI_lip : ∀ x y : ℝ, |p1Interp ρ uNext x - p1Interp ρ uNext y| ≤ L * |x - y| :=
    abs_p1Interp_sub_le_of_gridLipschitz hρ hu
  have hpos : ∀ δ : ℝ, 0 < δ → ∃ c ∈ Set.Ioo α₀ (α₀ + δ), -L ≤ deriv l₀ c + ϖk := fun δ hδ ↦ by
    have hg := hmin (α₀ + δ)
    rw [slObjective_apply, slObjective_apply, charFoot_apply, charFoot_apply] at hg
    have hI := (abs_le.mp (hI_lip (charFoot ρ h i α₀) (charFoot ρ h i (α₀ + δ)))).1
    rw [charFoot_apply, charFoot_apply, show gridX ρ i + h * α₀ - (gridX ρ i + h * (α₀ + δ)) =
      -(h * δ) by ring, abs_neg, abs_mul, abs_of_pos hh, abs_of_pos hδ] at hI
    have hmul : -L * (h * δ) ≤ h * ((l₀ (α₀ + δ) - l₀ α₀) + ϖk * δ) := by
      have hring : h * (l₀ (α₀ + δ) + V (gridX ρ i) + ϖk * (α₀ + δ)) -
          h * (l₀ α₀ + V (gridX ρ i) + ϖk * α₀) =
          h * ((l₀ (α₀ + δ) - l₀ α₀) + ϖk * δ) := by ring
      linarith
    have hdiv := (div_le_div_iff_of_pos_right (mul_pos hh hδ)).mpr hmul
    have hne_h := hh.ne'; have hne_d := hδ.ne'
    have hquot : -L ≤ (l₀ (α₀ + δ) - l₀ α₀) / δ + ϖk :=
      calc -L = (-L * (h * δ)) / (h * δ) := by field_simp
        _ ≤ (h * ((l₀ (α₀ + δ) - l₀ α₀) + ϖk * δ)) / (h * δ) := hdiv
        _ = (l₀ (α₀ + δ) - l₀ α₀) / δ + ϖk := by field_simp
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope l₀ (deriv l₀)
      (by linarith : α₀ < α₀ + δ) hl₀.continuous.continuousOn
      fun x _ ↦ (hl₀.differentiable x).hasDerivAt
    rw [add_sub_cancel_left] at hc_eq
    exact ⟨c, hc_mem, by linarith⟩
  have hneg : ∀ δ : ℝ, 0 < δ → ∃ d ∈ Set.Ioo (α₀ - δ) α₀, deriv l₀ d + ϖk ≤ L := fun δ hδ ↦ by
    have hg := hmin (α₀ - δ)
    rw [slObjective_apply, slObjective_apply, charFoot_apply, charFoot_apply] at hg
    have hI := (abs_le.mp (hI_lip (charFoot ρ h i α₀) (charFoot ρ h i (α₀ - δ)))).1
    rw [charFoot_apply, charFoot_apply, show gridX ρ i + h * α₀ - (gridX ρ i + h * (α₀ - δ)) =
      h * δ by ring, abs_mul, abs_of_pos hh, abs_of_pos hδ] at hI
    have hmul : h * ((l₀ α₀ - l₀ (α₀ - δ)) + ϖk * δ) ≤ L * (h * δ) := by
      have hring : h * (l₀ α₀ + V (gridX ρ i) + ϖk * α₀) -
          h * (l₀ (α₀ - δ) + V (gridX ρ i) + ϖk * (α₀ - δ)) =
          h * ((l₀ α₀ - l₀ (α₀ - δ)) + ϖk * δ) := by ring
      linarith
    have hdiv := (div_le_div_iff_of_pos_right (mul_pos hh hδ)).mpr hmul
    have hne_h := hh.ne'; have hne_d := hδ.ne'
    have hquot : (l₀ α₀ - l₀ (α₀ - δ)) / δ + ϖk ≤ L :=
      calc (l₀ α₀ - l₀ (α₀ - δ)) / δ + ϖk
          = (h * ((l₀ α₀ - l₀ (α₀ - δ)) + ϖk * δ)) / (h * δ) := by field_simp
        _ ≤ (L * (h * δ)) / (h * δ) := hdiv
        _ = L := by field_simp
    obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope l₀ (deriv l₀)
      (by linarith : α₀ - δ < α₀) hl₀.continuous.continuousOn
      fun x _ ↦ (hl₀.differentiable x).hasDerivAt
    rw [show α₀ - (α₀ - δ) = δ by ring] at hd_eq
    exact ⟨d, hd_mem, by linarith⟩
  let δseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δseq n := fun n ↦ by dsimp [δseq]; positivity
  have hδ_lim : Filter.Tendsto δseq Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose c hc_mem hc_ge using fun n ↦ hpos (δseq n) (hδ_pos n)
  choose d hd_mem hd_le using fun n ↦ hneg (δseq n) (hδ_pos n)
  have hc_lim : Filter.Tendsto c Filter.atTop (nhds α₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hδ_lim)
      (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le)
  have hd_lim : Filter.Tendsto d Filter.atTop (nhds α₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hδ_lim) tendsto_const_nhds
      (fun n ↦ (hd_mem n).1.le) (fun n ↦ (hd_mem n).2.le)
  have h_lo : -L ≤ deriv l₀ α₀ + ϖk :=
    ge_of_tendsto ((hl₀.continuous_deriv.tendsto α₀ |>.comp hc_lim).add_const ϖk)
      (Filter.Eventually.of_forall hc_ge)
  have h_hi : deriv l₀ α₀ + ϖk ≤ L :=
    le_of_tendsto ((hl₀.continuous_deriv.tendsto α₀ |>.comp hd_lim).add_const ϖk)
      (Filter.Eventually.of_forall hd_le)
  exact abs_le.mpr ⟨h_lo, h_hi⟩

/-- Uniform grid-independent bound on any `IsDiscreteMFGSolution` price `ϖ k` (`k < N`) under
`IsLegendreMFGHamiltonian`, `HasLipschitzConvexData`, and bounded supply `|Q(t_k)| ≤ C_Q`:
at each `k < N`, first-order optimality plus market clearing yields
$|l_0'(\alpha_{i,k}) + \varpi_k| \le L_u + T L_V$ and $\sum_i \alpha_{i,k} m_{i,k} \rho = Q_k$,
giving an explicit grid-independent bound on $|\varpi_k|$. -/
theorem abs_price_le_of_discreteMFGSolution {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T ρ h C_Q : ℝ} {Lv Lu : NNReal} {N : ℕ} {m u α : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ}
    (hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ)
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x) (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1)
    (hQ : ∀ k < N, |Q (gridT h k)| ≤ C_Q) :
    ∀ k < N,
      |ϖ k| ≤ max (|deriv l₀ (-C_Q)| + ((Lu : ℝ) + T * (Lv : ℝ)))
        (|deriv l₀ C_Q| + ((Lu : ℝ) + T * (Lv : ℝ))) := by
  intro k hk
  have hρ : 0 < ρ := hsol.1
  have hh : 0 < h := hsol.2.1
  have hT : (N : ℝ) * h = T := hsol.2.2.2.1
  have hm_props := hsol.m_nonneg_and_mass_one hmBar_nn hmBar_sum hmBar_mass hk.le
  rcases hm_props with ⟨hm_nn, hm_sum, hm_mass⟩
  have hbal :=
    (isPriceUpdateStep_self_iff hLeg (α k) (m k) (ϖ k) k).mp (hsol.2.2.2.2.2.2.2.2.2 k hk)
  have hu_eq : u (k + 1) = slValueGrid l₀ V uBar ρ h N ϖ (k + 1) :=
    funext (hsol.u_eq_slValueGrid hk)
  have hu_lip : ∀ i₁ i₂ : ℤ,
      |u (k + 1) i₁ - u (k + 1) i₂| ≤
        ((Lu : ℝ) + T * (Lv : ℝ)) * |gridX ρ i₁ - gridX ρ i₂| :=
    fun i₁ i₂ ↦ by
      rw [hu_eq]
      exact slValueGrid_gridLipschitz_horizon hT hLeg.1 hData hρ hh ϖ hk i₁ i₂
  have hopt : ∀ i : ℤ, |deriv l₀ (α k i) + ϖ k| ≤ (Lu : ℝ) + T * (Lv : ℝ) := fun i ↦
    abs_deriv_add_price_le_of_slMinimizerSet hLeg.1 hρ hh hu_lip
      (hsol.2.2.2.2.2.2.1 k hk i)
  have hQ_lu := abs_le.mp (hQ k hk)
  have hsum_αm : Summable (fun i : ℤ ↦ α k i * (m k i * ρ)) :=
    hbal.1.congr fun i ↦ by ring
  have hex_pos : ∃ i₀ : ℤ, 0 < m k i₀ * ρ := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ i : ℤ, m k i * ρ = 0 :=
      fun i ↦ le_antisymm (hnone i) (mul_nonneg (hm_nn i) hρ.le)
    simp only [h0, tsum_zero] at hm_mass
    exact zero_ne_one hm_mass
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hbal_eq : (∑' i : ℤ, α k i * (m k i * ρ)) = Q (gridT h k) := by
    have hcongr : (fun i : ℤ ↦ α k i * (m k i * ρ)) = fun i ↦ α k i * m k i * ρ := by
      ext i; ring
    rw [hcongr, hbal.2]
  have h_upper : ϖ k ≤ |deriv l₀ (-C_Q)| + ((Lu : ℝ) + T * (Lv : ℝ)) := by
    by_contra hgt; push Not at hgt
    have h_lt : -ϖ k + ((Lu : ℝ) + T * (Lv : ℝ)) < deriv l₀ (-C_Q) := by
      linarith [neg_abs_le (deriv l₀ (-C_Q))]
    have h_α_lt : ∀ i : ℤ, α k i < -C_Q := fun i ↦ by
      have hi := (abs_le.mp (hopt i)).2
      exact hLeg.1.strictMono_deriv.lt_iff_lt.mp (by linarith)
    have hlt_sum : (∑' i : ℤ, α k i * (m k i * ρ)) < ∑' i : ℤ, (-C_Q) * (m k i * ρ) :=
      hsum_αm.tsum_lt_tsum
        (fun i ↦ mul_le_mul_of_nonneg_right (h_α_lt i).le (mul_nonneg (hm_nn i) hρ.le))
        (mul_lt_mul_of_pos_right (h_α_lt i₀) hi₀) (hm_sum.mul_left (-C_Q))
    rw [tsum_mul_left, hm_mass, mul_one] at hlt_sum
    linarith [hQ_lu.1]
  have h_lower : -(|deriv l₀ C_Q| + ((Lu : ℝ) + T * (Lv : ℝ))) ≤ ϖ k := by
    by_contra hlt; push Not at hlt
    have h_gt : deriv l₀ C_Q < -ϖ k - ((Lu : ℝ) + T * (Lv : ℝ)) := by
      linarith [le_abs_self (deriv l₀ C_Q)]
    have h_α_gt : ∀ i : ℤ, C_Q < α k i := fun i ↦ by
      have hi := (abs_le.mp (hopt i)).1
      exact hLeg.1.strictMono_deriv.lt_iff_lt.mp (by linarith)
    have hgt_sum : (∑' i : ℤ, C_Q * (m k i * ρ)) < ∑' i : ℤ, α k i * (m k i * ρ) :=
      (hm_sum.mul_left C_Q).tsum_lt_tsum
        (fun i ↦ mul_le_mul_of_nonneg_right (h_α_gt i).le (mul_nonneg (hm_nn i) hρ.le))
        (mul_lt_mul_of_pos_right (h_α_gt i₀) hi₀) hsum_αm
    rw [tsum_mul_left, hm_mass, mul_one] at hgt_sum
    linarith [hQ_lu.2]
  have hm_r := le_max_right (|deriv l₀ (-C_Q)| + ((Lu : ℝ) + T * (Lv : ℝ)))
    (|deriv l₀ C_Q| + ((Lu : ℝ) + T * (Lv : ℝ)))
  have hm_l := le_max_left (|deriv l₀ (-C_Q)| + ((Lu : ℝ) + T * (Lv : ℝ)))
    (|deriv l₀ C_Q| + ((Lu : ℝ) + T * (Lv : ℝ)))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Section 4: Uniform Optimal Control Bound and Time-Lipschitz Continuity -/

/-- Uniform bound on every optimal control `α* ∈ slMinimizerSet l₀ V ρ h ϖk uNext i` under
`IsUniformlyConvexCost l₀ κ` and `L`-grid Lipschitz `uNext`:
$|\alpha^*| \le (2 (L + |l_0'(0)| + |\varpi_k|)) / \kappa$. -/
theorem abs_optimalControl_le_of_slMinimizerSet {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ}
    {uNext : ℤ → ℝ} {i : ℤ} {αStar : ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ)
    (hh : 0 < h)
    (hu : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|)
    (hmin : αStar ∈ slMinimizerSet l₀ V ρ h ϖk uNext i) :
    |αStar| ≤ (2 * (L + |deriv l₀ 0| + |ϖk|)) / κ := by
  have hκ : 0 < κ := hl₀.2.1
  have hL0 : 0 ≤ L := by
    have h10 := hu 1 0
    rw [abs_gridX_sub_of_nonneg hρ.le, sub_zero, Int.cast_one, abs_one, one_mul] at h10
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h10) hρ
  have h0_ge := hmin 0
  rw [slObjective_zero hρ, slObjective_apply, charFoot_apply] at h0_ge
  have hI_diff := abs_p1Interp_sub_le_of_gridLipschitz hρ hu (charFoot ρ h i αStar) (gridX ρ i)
  rw [p1Interp_gridX hρ, charFoot_apply, add_sub_cancel_left, abs_mul, abs_of_pos hh] at hI_diff
  have hI_lo := (abs_le.mp hI_diff).1
  have hq := hl₀.quadratic_lower_bound αStar
  have hd0 : -(|deriv l₀ 0| * |αStar|) ≤ deriv l₀ 0 * αStar := by
    simpa only [abs_mul] using neg_abs_le (deriv l₀ 0 * αStar)
  have hw0 : -(|ϖk| * |αStar|) ≤ ϖk * αStar := by
    simpa only [abs_mul] using neg_abs_le (ϖk * αStar)
  have hl_lb : l₀ 0 + (κ / 2) * |αStar| ^ 2 - (|deriv l₀ 0| + |ϖk|) * |αStar| ≤
      l₀ αStar + ϖk * αStar := by rw [← sq_abs] at hq; linarith
  have hmul_h : h * (l₀ 0 + (κ / 2) * |αStar| ^ 2 - (|deriv l₀ 0| + |ϖk|) * |αStar| +
      V (gridX ρ i)) ≤ h * (l₀ αStar + V (gridX ρ i) + ϖk * αStar) :=
    mul_le_mul_of_nonneg_left (by linarith) hh.le
  have hquad_le : h * ((κ / 2) * |αStar| ^ 2) ≤ h * ((L + |deriv l₀ 0| + |ϖk|) * |αStar|) := by
    linarith
  have hquad_cancel : (κ / 2) * |αStar| ^ 2 ≤ (L + |deriv l₀ 0| + |ϖk|) * |αStar| :=
    le_of_mul_le_mul_left hquad_le hh
  rcases eq_or_lt_of_le (abs_nonneg αStar) with h0 | hpos
  · rw [← h0]; positivity
  · have hlin : (κ / 2) * |αStar| ≤ L + |deriv l₀ 0| + |ϖk| := by nlinarith
    exact (le_div_iff₀' hκ).mpr (by linarith)

/-- Uniform bound on the canonical leftmost optimal control selector `slMinSelector` along
`slValueGrid`. -/
theorem abs_slMinSelector_le {l₀ V uBar : ℝ → ℝ} {κ T ρ h Cϖ : ℝ} {Lv Lu : NNReal} {N : ℕ}
    (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h)
    (ϖ : ℕ → ℝ) (hϖ : ∀ k < N, |ϖ k| ≤ Cϖ) {k : ℕ} (hk : k < N) (i : ℤ) :
    |slMinSelector l₀ V ρ h (ϖ k) (slValueGrid l₀ V uBar ρ h N ϖ (k + 1)) i| ≤
      (2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + Cϖ)) / κ := by
  have hu_lip := slValueGrid_gridLipschitz_horizon hT hl₀ hData hρ hh ϖ (Nat.succ_le_of_lt hk)
  have hleast := isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := ϖ k) hl₀ hρ hh hu_lip i
  have hbound := abs_optimalControl_le_of_slMinimizerSet hl₀ hρ hh hu_lip hleast.1
  have hCϖ : |ϖ k| ≤ Cϖ := hϖ k hk
  refine hbound.trans (div_le_div_of_nonneg_right ?_ hl₀.2.1.le)
  linarith

/-- One-step time-Lipschitz estimate along `slValueGrid`: for `k < N` and `|gridX ρ i| ≤ R`,
`|u k i - u (k + 1) i| ≤ C_t(R) * h`. -/
theorem abs_slValueGrid_step_sub_le {l₀ V uBar : ℝ → ℝ} {κ T ρ h Cϖ R : ℝ} {Lv Lu : NNReal}
    {N : ℕ} (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h)
    (ϖ : ℕ → ℝ) (hϖ : ∀ k < N, |ϖ k| ≤ Cϖ) {k : ℕ} (hk : k < N)
    {i : ℤ} (hiR : |gridX ρ i| ≤ R) :
    |slValueGrid l₀ V uBar ρ h N ϖ k i - slValueGrid l₀ V uBar ρ h N ϖ (k + 1) i| ≤
      (|l₀ 0| + |V 0| + (Lv : ℝ) * R +
        ((Lu : ℝ) + T * (Lv : ℝ) + |deriv l₀ 0| + Cϖ) *
          ((2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + Cϖ)) / κ) +
        (κ / 2) * ((2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + Cϖ)) / κ) ^ 2) * h := by
  have hκ : 0 < κ := hl₀.2.1
  have hCw0 : 0 ≤ Cϖ := (abs_nonneg (ϖ k)).trans (hϖ k hk)
  have hT0 : 0 ≤ T := by rw [← hT]; exact mul_nonneg (Nat.cast_nonneg N) hh.le
  set Lmax : ℝ := (Lu : ℝ) + T * (Lv : ℝ)
  have hL0 : 0 ≤ Lmax := by positivity
  set C_star : ℝ := (2 * (Lmax + |deriv l₀ 0| + Cϖ)) / κ
  have hC_star0 : 0 ≤ C_star := div_nonneg (by positivity) hκ.le
  have hV_abs : |V (gridX ρ i)| ≤ |V 0| + (Lv : ℝ) * R := by
    have hd := hData.1.dist_le_mul (gridX ρ i) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 := (abs_le.mp hd).2
    have h2 : (Lv : ℝ) * |gridX ρ i| ≤ (Lv : ℝ) * R :=
      mul_le_mul_of_nonneg_left hiR (NNReal.coe_nonneg Lv)
    have h3 := abs_sub_abs_le_abs_sub (V (gridX ρ i)) (V 0)
    linarith [abs_nonneg (V 0), le_abs_self (V 0)]
  have hu_lip := slValueGrid_gridLipschitz_horizon hT hl₀ hData hρ hh ϖ (Nat.succ_le_of_lt hk)
  have hbdd := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ k)
    hl₀ hρ hh hu_lip i).1
  have hub : slValueGrid l₀ V uBar ρ h N ϖ k i - slValueGrid l₀ V uBar ρ h N ϖ (k + 1) i ≤
      (|l₀ 0| + |V 0| + (Lv : ℝ) * R) * h := by
    rw [slValueGrid_step l₀ V uBar ρ h hk]
    have h0 := slStepOp_le_zero_control hρ hbdd
    have hsum : l₀ 0 + V (gridX ρ i) ≤ |l₀ 0| + |V 0| + (Lv : ℝ) * R := by
      linarith [le_abs_self (l₀ 0), le_abs_self (V (gridX ρ i)), hV_abs]
    linarith [mul_le_mul_of_nonneg_left hsum hh.le]
  set αStar : ℝ := slMinSelector l₀ V ρ h (ϖ k) (slValueGrid l₀ V uBar ρ h N ϖ (k + 1)) i
  have hleast := isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := ϖ k) hl₀ hρ hh hu_lip i
  have hα_abs : |αStar| ≤ C_star := abs_slMinSelector_le hT hl₀ hData hρ hh ϖ hϖ hk i
  have hstep_eq : slValueGrid l₀ V uBar ρ h N ϖ k i =
      slObjective l₀ V ρ h (ϖ k) (slValueGrid l₀ V uBar ρ h N ϖ (k + 1)) i αStar := by
    rw [slValueGrid_step l₀ V uBar ρ h hk]
    exact (mem_slMinimizerSet_iff_eq_slStepOp.mp hleast.1).2.symm
  have hI_diff := abs_p1Interp_sub_le_of_gridLipschitz hρ hu_lip (charFoot ρ h i αStar) (gridX ρ i)
  rw [p1Interp_gridX hρ, charFoot_apply, add_sub_cancel_left, abs_mul, abs_of_pos hh] at hI_diff
  have hq := hl₀.quadratic_lower_bound αStar
  have hd0 : -(|deriv l₀ 0| * |αStar|) ≤ deriv l₀ 0 * αStar := by
    simpa only [abs_mul] using neg_abs_le (deriv l₀ 0 * αStar)
  have hw0 : -(Cϖ * |αStar|) ≤ ϖ k * αStar := by
    have h1 : -(|ϖ k| * |αStar|) ≤ ϖ k * αStar := by
      simpa only [abs_mul] using neg_abs_le (ϖ k * αStar)
    nlinarith [hϖ k hk, abs_nonneg αStar]
  have hI_ub : slValueGrid l₀ V uBar ρ h N ϖ (k + 1) i -
      p1Interp ρ (slValueGrid l₀ V uBar ρ h N ϖ (k + 1)) (charFoot ρ h i αStar) ≤
      Lmax * C_star * h := by
    have h1 := (abs_le.mp hI_diff).1
    have h2 : Lmax * (h * |αStar|) ≤ Lmax * C_star * h := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_abs hh.le) hL0
      linarith
    change slValueGrid l₀ V uBar ρ h N ϖ (k + 1) i -
        p1Interp ρ (slValueGrid l₀ V uBar ρ h N ϖ (k + 1)) (gridX ρ i + h * αStar) ≤
        Lmax * C_star * h
    dsimp only [Lmax] at h2 ⊢
    linarith
  have hl_lb : l₀ αStar + V (gridX ρ i) + ϖ k * αStar ≥
      -(|l₀ 0| + |V 0| + (Lv : ℝ) * R + (|deriv l₀ 0| + Cϖ) * C_star) := by
    have hl0_ge : -|l₀ 0| ≤ l₀ 0 := neg_abs_le (l₀ 0)
    have hV_ge : -(|V 0| + (Lv : ℝ) * R) ≤ V (gridX ρ i) := by
      linarith [(abs_le.mp hV_abs).1]
    have hq_nn : 0 ≤ (κ / 2) * αStar ^ 2 := by positivity
    have hd_ge : -(|deriv l₀ 0| * C_star) ≤ deriv l₀ 0 * αStar := by
      nlinarith [abs_nonneg (deriv l₀ 0)]
    have hw_ge : -(Cϖ * C_star) ≤ ϖ k * αStar := by nlinarith
    linarith
  have hlb : slValueGrid l₀ V uBar ρ h N ϖ (k + 1) i - slValueGrid l₀ V uBar ρ h N ϖ k i ≤
      (|l₀ 0| + |V 0| + (Lv : ℝ) * R +
        (Lmax + |deriv l₀ 0| + Cϖ) * C_star + (κ / 2) * C_star ^ 2) * h := by
    rw [hstep_eq, slObjective_apply]
    have hmul_h := mul_le_mul_of_nonneg_left hl_lb hh.le
    have hkq : 0 ≤ (κ / 2) * C_star ^ 2 * h := by positivity
    linarith
  have hpos_extra : 0 ≤ (Lmax + |deriv l₀ 0| + Cϖ) * C_star + (κ / 2) * C_star ^ 2 := by
    positivity
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith
  · exact hub.trans (mul_le_mul_of_nonneg_right (by linarith) hh.le)

/-- Uniform time-Lipschitz continuity of `slValueGrid` over any compact spatial interval `[-R, R]`:
$|u_{i, k} - u_{i, l}| \le C_t(R) |t_k - t_l|$ for all `k, l ≤ N` and `|x_i| ≤ R`. -/
theorem abs_slValueGrid_sub_le {l₀ V uBar : ℝ → ℝ} {κ T ρ h Cϖ R : ℝ} {Lv Lu : NNReal}
    {N : ℕ} (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h)
    (ϖ : ℕ → ℝ) (hϖ : ∀ k < N, |ϖ k| ≤ Cϖ) {k l : ℕ}
    (hk : k ≤ N) (hl : l ≤ N) {i : ℤ} (hiR : |gridX ρ i| ≤ R) :
    |slValueGrid l₀ V uBar ρ h N ϖ k i - slValueGrid l₀ V uBar ρ h N ϖ l i| ≤
      (|l₀ 0| + |V 0| + (Lv : ℝ) * R +
        ((Lu : ℝ) + T * (Lv : ℝ) + |deriv l₀ 0| + Cϖ) *
          ((2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + Cϖ)) / κ) +
        (κ / 2) * ((2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + Cϖ)) / κ) ^ 2) *
        |gridT h k - gridT h l| := by
  set C_t : ℝ :=
    |l₀ 0| + |V 0| + (Lv : ℝ) * R +
      ((Lu : ℝ) + T * (Lv : ℝ) + |deriv l₀ 0| + Cϖ) *
        ((2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + Cϖ)) / κ) +
      (κ / 2) * ((2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + Cϖ)) / κ) ^ 2
  have hord : ∀ a b : ℕ, a ≤ b → b ≤ N →
      |slValueGrid l₀ V uBar ρ h N ϖ a i - slValueGrid l₀ V uBar ρ h N ϖ b i| ≤
        C_t * ((b : ℝ) - (a : ℝ)) * h := by
    intro a b hab hbN
    have hdiff : ∀ d : ℕ, a + d ≤ N →
        |slValueGrid l₀ V uBar ρ h N ϖ a i - slValueGrid l₀ V uBar ρ h N ϖ (a + d) i| ≤
          C_t * (d : ℝ) * h := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have had : a + d < N := by omega
        have htri := abs_sub_le (slValueGrid l₀ V uBar ρ h N ϖ a i)
          (slValueGrid l₀ V uBar ρ h N ϖ (a + d) i)
          (slValueGrid l₀ V uBar ρ h N ϖ (a + d + 1) i)
        have hstep := abs_slValueGrid_step_sub_le hT hl₀ hData hρ hh ϖ hϖ had hiR
        have hih := ih (Nat.le_of_succ_le hd)
        have hring : C_t * ((d + 1 : ℕ) : ℝ) * h = C_t * (d : ℝ) * h + C_t * h := by
          rw [Nat.cast_add, Nat.cast_one]; ring
        change |slValueGrid l₀ V uBar ρ h N ϖ a i -
          slValueGrid l₀ V uBar ρ h N ϖ (a + d + 1) i| ≤ C_t * ((d + 1 : ℕ) : ℝ) * h
        rw [hring]
        dsimp only [C_t] at hih ⊢
        linarith
    have hb_eq : a + (b - a) = b := Nat.add_sub_of_le hab
    have h1 := hdiff (b - a) (hb_eq.symm ▸ hbN)
    rw [hb_eq, Nat.cast_sub hab] at h1
    exact h1
  rcases le_total k l with hkl | hlk
  · have h1 := hord k l hkl hl
    have hk_le_l : (k : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hkl
    have habs_t : |gridT h k - gridT h l| = ((l : ℝ) - (k : ℝ)) * h := by
      rw [gridT_sub, abs_mul, abs_of_pos hh, abs_of_nonpos (by linarith), neg_sub]
    rw [habs_t, ← mul_assoc]
    exact h1
  · have h1 := hord l k hlk hk
    have hl_le_k : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlk
    have habs_t : |gridT h k - gridT h l| = ((k : ℝ) - (l : ℝ)) * h := by
      rw [gridT_sub, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm (slValueGrid l₀ V uBar ρ h N ϖ k i), habs_t, ← mul_assoc]
    exact h1

/-! ### Section 5: Compact Support Propagation and Exponential Moment Tightness -/

/-- One-step compact support propagation under `slTransportStep`: if `mk j = 0` whenever
`Rj < |gridX ρ j|`, `|αk j| ≤ C_star`, and `0 < ρ`, `0 ≤ h`, then `slTransportStep ρ h αk mk i = 0`
whenever `Rj + h * C_star + ρ ≤ |gridX ρ i|`. -/
theorem slTransportStep_eq_zero_of_abs_gt {ρ h Rj C_star : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h)
    {αk mk : ℤ → ℝ} (hα : ∀ j : ℤ, |αk j| ≤ C_star)
    (hmk : ∀ j : ℤ, Rj < |gridX ρ j| → mk j = 0)
    {i : ℤ} (hi : Rj + h * C_star + ρ ≤ |gridX ρ i|) :
    slTransportStep ρ h αk mk i = 0 := by
  rw [slTransportStep_apply]
  have hzero : (fun j : ℤ ↦ p1Basis ρ i (charFoot ρ h j (αk j)) * mk j) = fun _ ↦ 0 := by
    ext j
    by_cases hj : Rj < |gridX ρ j|
    · rw [hmk j hj, mul_zero]
    · push Not at hj
      have hfoot_abs : |charFoot ρ h j (αk j)| ≤ Rj + h * C_star := by
        rw [charFoot_apply]
        calc |gridX ρ j + h * αk j|
            ≤ |gridX ρ j| + |h * αk j| := abs_add_le _ _
          _ = |gridX ρ j| + h * |αk j| := by rw [abs_mul, abs_of_nonneg hh]
          _ ≤ Rj + h * C_star := add_le_add hj (mul_le_mul_of_nonneg_left (hα j) hh)
      have hdist : ρ ≤ |charFoot ρ h j (αk j) - gridX ρ i| := by
        have htri := abs_sub_abs_le_abs_sub (gridX ρ i) (charFoot ρ h j (αk j))
        rw [abs_sub_comm] at htri
        linarith
      rw [p1Basis_eq_zero_of_abs_ge hρ hdist, zero_mul]
  rw [hzero, tsum_zero]

/-- Compact support propagation for `slDensityGrid`: if `mBar` is supported in
`[-RBar, RBar]` and `∀ j, |α k j| ≤ C_star` for `k < N`, then
`slDensityGrid mBar ρ h α k i = 0` for all `k ≤ N` and
`RBar + k * (h * C_star + ρ) < |gridX ρ i|`. -/
theorem slDensityGrid_eq_zero_of_abs_gt {mBar : ℝ → ℝ} {ρ h RBar C_star : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hh : 0 ≤ h) (hmBar : ∀ x : ℝ, RBar < |x| → mBar x = 0)
    {α : ℕ → ℤ → ℝ} (hα : ∀ k < N, ∀ j : ℤ, |α k j| ≤ C_star) :
    ∀ k ≤ N, ∀ i : ℤ,
      RBar + (k : ℝ) * (h * C_star + ρ) < |gridX ρ i| →
        slDensityGrid mBar ρ h α k i = 0 := by
  intro k hk
  induction k with
  | zero =>
    intro i hi
    simp only [Nat.cast_zero, zero_mul, add_zero] at hi
    exact hmBar (gridX ρ i) hi
  | succ k ih =>
    intro i hi
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [slDensityGrid_succ]
    refine slTransportStep_eq_zero_of_abs_gt hρ hh (hα k hkN)
      (fun j hj ↦ ih hkN.le j hj) ?_
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
    rw [hcast] at hi
    linarith

/-- Uniform CFL compact support radius `R := RBar + T * (C_star + C₀)` for `slDensityGrid`
under `0 ≤ C_star` and `ρ / h ≤ C₀`. -/
theorem slDensityGrid_compact_support {mBar : ℝ → ℝ} {ρ h T RBar C_star C₀ : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hh : 0 < h) (hT : (N : ℝ) * h = T) (hC_star0 : 0 ≤ C_star)
    (hCFL : ρ / h ≤ C₀) (hmBar : ∀ x : ℝ, RBar < |x| → mBar x = 0)
    {α : ℕ → ℤ → ℝ} (hα : ∀ k < N, ∀ j : ℤ, |α k j| ≤ C_star)
    {k : ℕ} (hk : k ≤ N) {i : ℤ}
    (hi : RBar + T * (C_star + C₀) < |gridX ρ i|) :
    slDensityGrid mBar ρ h α k i = 0 := by
  refine slDensityGrid_eq_zero_of_abs_gt hρ hh.le hmBar hα k hk i ?_
  have hC₀0 : 0 ≤ C₀ := (div_pos hρ hh).le.trans hCFL
  have hstep : h * C_star + ρ ≤ h * (C_star + C₀) := by
    have h1 := (div_le_iff₀ hh).mp hCFL
    linarith
  have hmul : (k : ℝ) * (h * C_star + ρ) ≤ (k : ℝ) * (h * (C_star + C₀)) :=
    mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg k)
  have hN : (k : ℝ) * h ≤ T := by
    rw [← hT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le
  have hT_le : (k : ℝ) * (h * (C_star + C₀)) ≤ T * (C_star + C₀) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN (add_nonneg hC_star0 hC₀0)
  linarith

/-- One-step discrete exponential moment bound under `slTransportStep`: if `0 < ρ`, `0 ≤ h`,
`∀ j, 0 ≤ mk j`, `Summable (fun j ↦ Real.exp (lam * gridX ρ j) * mk j * ρ)`, and
`∀ j, |αk j| ≤ C_star`, then
$\sum_{i \in \mathbb{Z}} e^{\lambda x_i} (\mathrm{slTransportStep}\;\rho\;h\;\alpha_k\;m_k\;i)\rho
\le e^{|\lambda| h C^* + \lambda^2 \rho^2 / 2} \sum_{j \in \mathbb{Z}} e^{\lambda x_j} m_k(j)\rho$.
-/
theorem tsum_exp_mul_slTransportStep_le {ρ h C_star : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (lam : ℝ)
    {αk mk : ℤ → ℝ} (hα : ∀ j : ℤ, |αk j| ≤ C_star) (hmk_nn : ∀ j : ℤ, 0 ≤ mk j)
    (hmk_exp : Summable (fun j : ℤ ↦ Real.exp (lam * gridX ρ j) * mk j * ρ)) :
    Summable (fun i : ℤ ↦ Real.exp (lam * gridX ρ i) * slTransportStep ρ h αk mk i * ρ) ∧
      (∑' i : ℤ, Real.exp (lam * gridX ρ i) * slTransportStep ρ h αk mk i * ρ) ≤
        Real.exp (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2) *
          (∑' j : ℤ, Real.exp (lam * gridX ρ j) * mk j * ρ) := by
  let c : ℝ := Real.exp (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2)
  let G : ℤ → ℤ → ℝ := fun j i ↦
    Real.exp (lam * gridX ρ i) * p1Basis ρ i (charFoot ρ h j (αk j)) * mk j * ρ
  have hG_nn : ∀ p : ℤ × ℤ, 0 ≤ Function.uncurry G p := fun p ↦ by
    dsimp only [Function.uncurry, G]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (p1Basis_nonneg ρ p.2 _)) (hmk_nn p.1)) hρ.le
  have hcol : ∀ j : ℤ, Summable (G j) := fun j ↦ by
    let y := charFoot ρ h j (αk j)
    have heq : G j =
        fun i : ℤ ↦ (Real.exp (lam * gridX ρ i) * p1Basis ρ i y) * (mk j * ρ) := by
      ext i; dsimp only [G, y]; ring
    rw [heq]
    exact (summable_mul_p1Basis hρ (fun i ↦ Real.exp (lam * gridX ρ i)) y).mul_right (mk j * ρ)
  have hcol_tsum : ∀ j : ℤ, (∑' i : ℤ, G j i) ≤ c * (Real.exp (lam * gridX ρ j) * mk j * ρ) :=
    fun j ↦ by
      let y := charFoot ρ h j (αk j)
      have heq : G j =
          fun i : ℤ ↦ (Real.exp (lam * gridX ρ i) * p1Basis ρ i y) * (mk j * ρ) := by
        ext i; dsimp only [G, y]; ring
      rw [heq, tsum_mul_right]
      have hexp_le := tsum_exp_mul_p1Basis_le hρ lam y
      have hfoot_bd : lam * y + lam ^ 2 * ρ ^ 2 / 2 ≤
          (lam * gridX ρ j) + (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2) := by
        dsimp only [y]; rw [charFoot_apply, mul_add]
        have h1 : lam * (h * αk j) ≤ |lam * (h * αk j)| := le_abs_self _
        rw [abs_mul, abs_mul, abs_of_nonneg hh] at h1
        have h2 : |lam| * (h * |αk j|) ≤ |lam| * (h * C_star) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hα j) hh) (abs_nonneg lam)
        linarith
      have h_e : Real.exp (lam * y + lam ^ 2 * ρ ^ 2 / 2) ≤ c * Real.exp (lam * gridX ρ j) := by
        dsimp only [c]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hmr : 0 ≤ mk j * ρ := mul_nonneg (hmk_nn j) hρ.le
      calc (∑' i : ℤ, Real.exp (lam * gridX ρ i) * p1Basis ρ i y) * (mk j * ρ)
          ≤ Real.exp (lam * y + lam ^ 2 * ρ ^ 2 / 2) * (mk j * ρ) :=
            mul_le_mul_of_nonneg_right hexp_le hmr
        _ ≤ (c * Real.exp (lam * gridX ρ j)) * (mk j * ρ) :=
            mul_le_mul_of_nonneg_right h_e hmr
        _ = c * (Real.exp (lam * gridX ρ j) * mk j * ρ) := by ring
  have hcol_summ : Summable (fun j : ℤ ↦ ∑' i : ℤ, G j i) :=
    Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ hG_nn (j, i)) hcol_tsum
      (hmk_exp.mul_left c)
  have hG_summ : Summable (Function.uncurry G) :=
    (summable_prod_of_nonneg hG_nn).mpr ⟨hcol, hcol_summ⟩
  have hrow_summ : Summable (fun i : ℤ ↦ ∑' j : ℤ, G j i) :=
    hG_summ.prod_symm.prod
  have hswap : (∑' i : ℤ, ∑' j : ℤ, G j i) = ∑' j : ℤ, ∑' i : ℤ, G j i :=
    hG_summ.tsum_comm
  have heq_lhs : (fun i : ℤ ↦ Real.exp (lam * gridX ρ i) * slTransportStep ρ h αk mk i * ρ) =
      fun i : ℤ ↦ ∑' j : ℤ, G j i := by
    ext i
    rw [slTransportStep_apply, ← tsum_mul_left, ← tsum_mul_right]
    congr 1; ext j; dsimp only [G]; ring
  rw [heq_lhs]
  refine ⟨hrow_summ, ?_⟩
  rw [hswap]
  exact (hcol_summ.tsum_le_tsum hcol_tsum (hmk_exp.mul_left c)).trans_eq tsum_mul_left

/-- Multi-step discrete exponential moment bound along `slDensityGrid`:
if `∀ x, 0 ≤ mBar x`, `Summable (fun j ↦ Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ)`,
and `∀ k < N, ∀ j, |α k j| ≤ C_star`, then for every `k ≤ N`,
$\sum_{i \in \mathbb{Z}} e^{\lambda x_i} m_{i, k} \rho \le
e^{k (|\lambda| h C^* + \lambda^2 \rho^2 / 2)} \sum_{j \in \mathbb{Z}} e^{\lambda x_j}
\bar{m}_j \rho$. -/
theorem tsum_exp_mul_slDensityGrid_le {mBar : ℝ → ℝ} {ρ h C_star : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hh : 0 ≤ h) (lam : ℝ) (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_exp : Summable (fun j : ℤ ↦ Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ))
    {α : ℕ → ℤ → ℝ} (hα : ∀ k < N, ∀ j : ℤ, |α k j| ≤ C_star) :
    ∀ k ≤ N,
      (∀ i : ℤ, 0 ≤ slDensityGrid mBar ρ h α k i) ∧
        Summable (fun i : ℤ ↦ Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) ∧
        (∑' i : ℤ, Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) ≤
          Real.exp ((k : ℝ) * (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2)) *
            (∑' j : ℤ, Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun i ↦ hmBar_nn (gridX ρ i), ?_, ?_⟩
    · simpa only [slDensityGrid_zero] using hmBar_exp
    · simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, slDensityGrid_zero, le_rfl]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    rcases ih hkN.le with ⟨hnn, hsum, hle⟩
    have hstep := tsum_exp_mul_slTransportStep_le hρ hh lam (hα k hkN) hnn hsum
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · rw [slDensityGrid_succ]; exact slTransportStep_nonneg ρ h (α k) hnn i
    · simpa only [slDensityGrid_succ] using hstep.1
    · simp_rw [slDensityGrid_succ]
      calc (∑' i : ℤ, Real.exp (lam * gridX ρ i) * slTransportStep ρ h (α k)
            (slDensityGrid mBar ρ h α k) i * ρ)
          ≤ Real.exp (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2) *
              (∑' j : ℤ, Real.exp (lam * gridX ρ j) * slDensityGrid mBar ρ h α k j * ρ) :=
            hstep.2
        _ ≤ Real.exp (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2) *
              (Real.exp ((k : ℝ) * (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2)) *
                (∑' j : ℤ, Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ)) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (|lam| * h * C_star + lam ^ 2 * ρ ^ 2 / 2)) *
              (∑' j : ℤ, Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ) := by
            rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
            congr 2; ring

/-- Quantitative discrete Chernoff tail bound on `slDensityGrid` (no CFL condition required,
giving tightness whenever $\rho^2 / h$ is bounded and $(N : \mathbb{R}) \cdot h = T$): for any
`lam > 0` and `k ≤ N`, any finite tail sum over `{i | R ≤ |gridX ρ i|}` is bounded by
$e^{-\lambda R + k(\lambda h C^* + \lambda^2 \rho^2 / 2)}$ times the initial symmetric
exponential moment. -/
theorem slDensityGrid_tail_chernoff_le {mBar : ℝ → ℝ} {ρ h C_star R lam : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hh : 0 ≤ h) (hlam : 0 < lam) (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_pos : Summable (fun j : ℤ ↦ Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ))
    (hmBar_neg : Summable (fun j : ℤ ↦ Real.exp (-lam * gridX ρ j) * mBar (gridX ρ j) * ρ))
    {α : ℕ → ℤ → ℝ} (hα : ∀ k < N, ∀ j : ℤ, |α k j| ≤ C_star)
    {k : ℕ} (hk : k ≤ N) (S : Finset ℤ) (hS : ∀ i ∈ S, R ≤ |gridX ρ i|) :
    ∑ i ∈ S, slDensityGrid mBar ρ h α k i * ρ ≤
      Real.exp (-lam * R) *
        Real.exp ((k : ℝ) * (lam * h * C_star + lam ^ 2 * ρ ^ 2 / 2)) *
          ((∑' j : ℤ, Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ) +
            (∑' j : ℤ, Real.exp (-lam * gridX ρ j) * mBar (gridX ρ j) * ρ)) := by
  have hm_pos := tsum_exp_mul_slDensityGrid_le hρ hh lam hmBar_nn hmBar_pos hα k hk
  have hm_neg := tsum_exp_mul_slDensityGrid_le hρ hh (-lam) hmBar_nn hmBar_neg hα k hk
  have hterm : ∀ i ∈ S,
      slDensityGrid mBar ρ h α k i * ρ ≤
        Real.exp (-lam * R) *
          (Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ +
            Real.exp (-lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) := by
    intro i hi
    have hmi : 0 ≤ slDensityGrid mBar ρ h α k i * ρ := mul_nonneg (hm_pos.1 i) hρ.le
    have h1 :
        1 ≤ Real.exp (-lam * R) * (Real.exp (lam * gridX ρ i) + Real.exp (-lam * gridX ρ i)) := by
      have hR : R ≤ |gridX ρ i| := hS i hi
      rcases le_total 0 (gridX ρ i) with hx | hx
      · rw [abs_of_nonneg hx] at hR
        have he1 : 1 ≤ Real.exp (-lam * R + lam * gridX ρ i) :=
          Real.one_le_exp (by nlinarith)
        rw [Real.exp_add] at he1
        have he2 : 0 ≤ Real.exp (-lam * R) * Real.exp (-lam * gridX ρ i) := by positivity
        linarith
      · rw [abs_of_nonpos hx] at hR
        have he1 : 1 ≤ Real.exp (-lam * R + -lam * gridX ρ i) :=
          Real.one_le_exp (by nlinarith)
        rw [Real.exp_add] at he1
        have he2 : 0 ≤ Real.exp (-lam * R) * Real.exp (lam * gridX ρ i) := by positivity
        linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hmi
    linarith
  have hsum_fin : ∑ i ∈ S, slDensityGrid mBar ρ h α k i * ρ ≤
      Real.exp (-lam * R) *
        ((∑ i ∈ S, Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) +
          (∑ i ∈ S, Real.exp (-lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ)) := by
    calc ∑ i ∈ S, slDensityGrid mBar ρ h α k i * ρ
        ≤ ∑ i ∈ S, Real.exp (-lam * R) *
            (Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ +
              Real.exp (-lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-lam * R) *
            ((∑ i ∈ S, Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) +
              (∑ i ∈ S, Real.exp (-lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hle_pos : ∑ i ∈ S, Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ ≤
      ∑' i : ℤ, Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ :=
    hm_pos.2.1.sum_le_tsum S fun i _ ↦
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hm_pos.1 i)) hρ.le
  have hle_neg : ∑ i ∈ S, Real.exp (-lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ ≤
      ∑' i : ℤ, Real.exp (-lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ :=
    hm_neg.2.1.sum_le_tsum S fun i _ ↦
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hm_neg.1 i)) hρ.le
  have habs_lam : |-lam| = lam := by rw [abs_neg, abs_of_pos hlam]
  have hsq_lam : (-lam) ^ 2 = lam ^ 2 := neg_sq lam
  have h_mom_pos := hm_pos.2.2
  have h_mom_neg := hm_neg.2.2
  rw [abs_of_pos hlam] at h_mom_pos
  rw [habs_lam, hsq_lam] at h_mom_neg
  have hcomb : (∑ i ∈ S, Real.exp (lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) +
      (∑ i ∈ S, Real.exp (-lam * gridX ρ i) * slDensityGrid mBar ρ h α k i * ρ) ≤
      Real.exp ((k : ℝ) * (lam * h * C_star + lam ^ 2 * ρ ^ 2 / 2)) *
        ((∑' j : ℤ, Real.exp (lam * gridX ρ j) * mBar (gridX ρ j) * ρ) +
          (∑' j : ℤ, Real.exp (-lam * gridX ρ j) * mBar (gridX ρ j) * ρ)) := by
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg (-lam * R))
  linarith

/-! ### Section 6: Global Value Unboundedness Counterexample and Non-Degenerate Witness -/

/-- Counterexample showing that global uniform boundedness `|u_{i, k}| ≤ C` over all `i : ℤ` fails
when `V` and `uBar` are non-constant convex potentials: even with smooth uniformly convex
`l₀ = quadCost`, smooth non-constant `1`-Lipschitz convex `V = uBar = hypPotential` (`√(1 + x^2)`),
and `ϖ ≡ 0`, the discrete value `slValueGrid ... 0 i` grows linearly as `i → ∞` and is unbounded
on `ℤ`. -/
theorem slValueGrid_unbounded_linear_counterexample :
    let l₀ : ℝ → ℝ := quadCost
    let V : ℝ → ℝ := hypPotential
    let uBar : ℝ → ℝ := hypPotential
    let H : ℝ → ℝ → ℝ := legendreHamiltonian l₀ V
    let ϖ : ℕ → ℝ := fun _ ↦ 0
    IsLegendreMFGHamiltonian l₀ V H 1 ∧
      HasLipschitzConvexData V uBar 1 1 ∧
      ∀ C : ℝ, ∃ i : ℤ, C < |slValueGrid l₀ V uBar 1 1 1 ϖ 0 i| := by
  intro l₀ V uBar H ϖ
  have hV_bdd : BddBelow (Set.range V) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  have hLeg : IsLegendreMFGHamiltonian l₀ V H 1 :=
    ⟨isUniformlyConvexCost_quadCost, hV_bdd, fun _ _ ↦ rfl⟩
  have hLip : HasLipschitzConvexData V uBar 1 1 := by
    have hV_lip : LipschitzWith 1 V := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      dsimp only [V]; rw [hypPotential_apply, hypPotential_apply]
      have hsx : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
      have hsy : 1 ≤ Real.sqrt (1 + y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
      have hsum_pos : 0 < Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by linarith
      have hid : (Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)) *
          (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) = (x - y) * (x + y) := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity),
          Real.sq_sqrt (show (0 : ℝ) ≤ 1 + y ^ 2 by positivity)]
      have h1 : |Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2)| *
          (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) = |x - y| * |x + y| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul, hid, abs_mul]
      have h2 : |x + y| ≤ Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by
        have hx : |x| ≤ Real.sqrt (1 + x ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        have hy : |y| ≤ Real.sqrt (1 + y ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        exact (abs_add_le x y).trans (add_le_add hx hy)
      nlinarith [abs_nonneg (x - y)]
    have hV_conv : ConvexOn ℝ Set.univ V := by
      have h_pair : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          Real.sqrt (1 + (a * x + b * y) ^ 2) ≤
            a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2) := by
        intro x y a b ha hb hab
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hsqx : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
        have hsqy : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
        have hcs : 1 + x * y ≤ Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
          refine (Real.le_sqrt_of_sq_le ?_).trans_eq (Real.sqrt_mul (by positivity) (1 + y ^ 2))
          nlinarith [sq_nonneg (x - y)]
        have hid : (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 -
            (1 + (a * x + b * y) ^ 2) =
            2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) - (1 + x * y)) := by
          calc (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 -
                (1 + (a * x + b * y) ^ 2)
              = a ^ 2 * Real.sqrt (1 + x ^ 2) ^ 2 + b ^ 2 * Real.sqrt (1 + y ^ 2) ^ 2 +
                  2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) -
                  (1 + (a * x + b * y) ^ 2) := by ring
            _ = a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) +
                  2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) -
                  (1 ^ 2 + (a * x + b * y) ^ 2) := by rw [hsqx, hsqy, one_pow]
            _ = a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) +
                  2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) -
                  ((a + b) ^ 2 + (a * x + b * y) ^ 2) := by rw [hab]
            _ = 2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) - (1 + x * y)) := by
                ring
        have hnn : 0 ≤ 2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) - (1 + x * y)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
        linarith
      exact ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ h_pair x y a b ha hb hab⟩
    exact ⟨hV_lip, hV_conv, hV_lip, hV_conv⟩
  refine ⟨hLeg, hLip, fun C ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0 + 2)
  refine ⟨(k : ℤ), ?_⟩
  have hstep : (k : ℝ) - 1 ≤ slValueGrid l₀ V uBar 1 1 1 ϖ 0 (k : ℤ) := by
    have hterm_eq : slValueGrid l₀ V uBar 1 1 1 ϖ 1 = fun j ↦ uBar (gridX 1 j) :=
      funext (slValueGrid_terminal l₀ V uBar 1 1 1 ϖ)
    rw [slValueGrid_step l₀ V uBar 1 1 Nat.zero_lt_one ϖ (k : ℤ), Nat.zero_add, hterm_eq,
      slStepOp_apply]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩
    rw [slObjective_apply]
    have hV_lb : (k : ℝ) ≤ V (gridX 1 (k : ℤ)) := by
      dsimp only [V]; rw [hypPotential_apply, gridX_apply, mul_one, Int.cast_natCast]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hI_lb : (k : ℝ) + α ≤ p1Interp 1 (fun j ↦ uBar (gridX 1 j)) (charFoot 1 1 (k : ℤ) α) := by
      have hid : (k : ℝ) + α = p1Interp 1 (fun j ↦ gridX 1 j) (charFoot 1 1 (k : ℤ) α) := by
        rw [p1Interp_apply, tsum_gridX_mul_p1Basis zero_lt_one, charFoot_apply, gridX_apply,
          mul_one, one_mul, Int.cast_natCast]
      rw [hid, p1Interp_apply, p1Interp_apply]
      refine (summable_mul_p1Basis zero_lt_one _ _).tsum_le_tsum (fun j ↦ ?_)
        (summable_mul_p1Basis zero_lt_one _ _)
      refine mul_le_mul_of_nonneg_right ?_ (p1Basis_nonneg 1 j _)
      dsimp only [uBar]; rw [hypPotential_apply, gridX_apply, mul_one]
      rcases le_total 0 (j : ℝ) with hj | hj
      · exact Real.le_sqrt_of_sq_le (by linarith)
      · exact hj.trans (Real.sqrt_nonneg _)
    have hquad : -1 ≤ 1 * (l₀ α + 0 * α) + α := by
      dsimp only [l₀]; rw [quadCost_apply]; nlinarith [sq_nonneg (α + 1)]
    have hmul_1 : 1 * (l₀ α + V (gridX 1 (k : ℤ)) + ϖ 0 * α) =
        (l₀ α + 0 * α) + V (gridX 1 (k : ℤ)) := by simp [ϖ]
    linarith
  have hpos : 0 ≤ slValueGrid l₀ V uBar 1 1 1 ϖ 0 (k : ℤ) := by
    have h1 : (2 : ℝ) ≤ (k : ℝ) := by linarith [le_max_right C 0]
    linarith
  rw [abs_of_nonneg hpos]
  linarith [le_max_left C 0]

/-- Non-degenerate intended-domain witness satisfying all discrete estimate hypotheses
simultaneously (`N = 1`, `ρ = 1`, `h = 1`, `T = 1`, `l₀ = quadCost`, non-constant `V = uBar =
hypPotential`, unit-mass grid density `mBar`), verifying mass conservation, spatial Lipschitz
continuity, price boundedness, and compact support. -/
theorem exists_uniform_estimates_witness :
    ∃ (l₀ V uBar mBar Q : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ T ρ h C_Q C_R : ℝ)
      (Lv Lu : NNReal) (N : ℕ) (m u α : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ),
      V 0 ≠ V 1 ∧
      IsLegendreMFGHamiltonian l₀ V H κ ∧
      HasLipschitzConvexData V uBar Lv Lu ∧
      IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ ∧
      (∀ k ≤ N, (∀ i : ℤ, 0 ≤ m k i) ∧ (∑' i : ℤ, m k i * ρ) = 1) ∧
      (∀ k ≤ N, ∀ i j : ℤ,
        |u k i - u k j| ≤ ((Lu : ℝ) + T * (Lv : ℝ)) * |gridX ρ i - gridX ρ j|) ∧
      (∀ k < N, |ϖ k| ≤ C_Q + ((Lu : ℝ) + T * (Lv : ℝ))) ∧
      (∀ k ≤ N, ∀ i : ℤ, C_R < |gridX ρ i| → m k i = 0) := by
  let l₀ : ℝ → ℝ := quadCost
  let V : ℝ → ℝ := hypPotential
  let uBar : ℝ → ℝ := hypPotential
  let H : ℝ → ℝ → ℝ := legendreHamiltonian l₀ V
  let mBar : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  let ϖ : ℕ → ℝ := fun _ ↦ 0
  let u : ℕ → ℤ → ℝ := slValueGrid l₀ V uBar 1 1 1 ϖ
  let α : ℕ → ℤ → ℝ := fun k i ↦ slMinSelector l₀ V 1 1 (ϖ k) (u (k + 1)) i
  let m : ℕ → ℤ → ℝ := slDensityGrid mBar 1 1 α
  let Q : ℝ → ℝ := fun _ ↦ α 0 0
  have hLeg : IsLegendreMFGHamiltonian l₀ V H 1 :=
    slValueGrid_unbounded_linear_counterexample.1
  have hData : HasLipschitzConvexData V uBar 1 1 :=
    slValueGrid_unbounded_linear_counterexample.2.1
  have hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x := fun x ↦ by dsimp [mBar]; split_ifs <;> norm_num
  have hmBar_supp : ∀ x : ℝ, (1 : ℝ) < |x| → mBar x = 0 := fun x hx ↦ by
    dsimp [mBar]; split_ifs with h0
    · subst h0; simp at hx; linarith
    · rfl
  have hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX 1 i)) := by
    have heq : (fun i : ℤ ↦ mBar (gridX 1 i)) = fun i ↦ if i = 0 then (1 : ℝ) else 0 := by
      ext i; simp [mBar, gridX_apply]
    rw [heq]
    refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    have hne : i ≠ 0 := Finset.mem_singleton.not.mp hi
    simp [hne]
  have hmBar_mass : (∑' i : ℤ, mBar (gridX 1 i) * 1) = 1 := by
    have heq : (fun i : ℤ ↦ mBar (gridX 1 i) * 1) = fun i ↦ if i = 0 then (1 : ℝ) else 0 := by
      ext i; simp [mBar, gridX_apply]
    rw [heq, tsum_ite_eq]
  have hu_lip : ∀ k ≤ 1, ∀ i j : ℤ,
      |u k i - u k j| ≤ ((1 : ℝ) + 1 * 1) * |gridX 1 i - gridX 1 j| := fun k hk i j ↦
    slValueGrid_gridLipschitz_horizon (T := 1) (by norm_num) hLeg.1 hData zero_lt_one zero_lt_one
      ϖ hk i j
  have hα_bd : ∀ k < 1, ∀ j : ℤ, |α k j| ≤ (2 * (((1 : ℝ) + 1 * 1) + |deriv l₀ 0| + 0)) / 1 :=
    fun k hk j ↦ abs_slMinSelector_le (T := 1) (by norm_num) hLeg.1 hData zero_lt_one zero_lt_one
      ϖ (fun _ _ ↦ by simp [ϖ]) hk j
  have hC_star0 : 0 ≤ (2 * (((1 : ℝ) + 1 * 1) + |deriv l₀ 0| + 0)) / 1 := by positivity
  have hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q 1 1 1 1 m u α ϖ := by
    refine ⟨zero_lt_one, zero_lt_one, Nat.zero_lt_one, by norm_num, fun _ ↦ rfl,
      fun k hk i ↦ slValueGrid_step l₀ V uBar 1 1 hk ϖ i,
      fun k hk i ↦ ?_, fun _ ↦ rfl, fun k hk i ↦ ?_, fun k hk ↦ ?_⟩
    · exact (isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := ϖ k) hLeg.1 zero_lt_one
        zero_lt_one (slValueGrid_gridLipschitz_horizon (T := 1) (by norm_num) hLeg.1 hData
          zero_lt_one zero_lt_one ϖ (Nat.succ_le_of_lt hk)) i).1
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      refine ⟨summable_slTransportStep_of_summable_abs zero_le_one 1 (α 0) ?_ i,
        slDensityGrid_succ mBar 1 1 α 0 i⟩
      simpa only [m, slDensityGrid_zero, abs_of_nonneg (hmBar_nn _)] using hmBar_sum
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      rw [isPriceUpdateStep_self_iff hLeg]
      have hm0 : (fun i : ℤ ↦ α 0 i * m 0 i * 1) = fun i ↦ if i = 0 then α 0 0 else 0 := by
        ext i; by_cases hi0 : i = 0
        · subst hi0; simp [m, slDensityGrid_zero, mBar, gridX_apply]
        · simp [m, slDensityGrid_zero, mBar, gridX_apply, hi0]
      rw [hm0]
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_, ?_⟩
      · have hne : i ≠ 0 := Finset.mem_singleton.not.mp hi
        simp [hne]
      · rw [tsum_ite_eq]
  refine ⟨l₀, V, uBar, mBar, Q, H, 1, 1, 1, 1, |α 0 0|,
    1 + 1 * ((2 * (((1 : ℝ) + 1 * 1) + |deriv l₀ 0| + 0)) / 1 + 1), 1, 1, 1, m, u, α, ϖ,
    hypPotential_nonconstant, hLeg, hData, hsol, ?_, hu_lip, ?_, ?_⟩
  · intro k hk
    have hp :=
      slDensityGrid_nonneg_and_mass_one zero_lt_one 1 mBar α hmBar_nn hmBar_sum hmBar_mass k
    exact ⟨hp.1, hp.2.2⟩
  · intro k hk; dsimp only [ϖ]; rw [abs_zero]; positivity
  · intro k hk i hi
    exact slDensityGrid_compact_support zero_lt_one zero_lt_one (T := 1) (by norm_num)
      hC_star0 (by norm_num) hmBar_supp hα_bd hk hi

end Papers.arxiv_2403_02785

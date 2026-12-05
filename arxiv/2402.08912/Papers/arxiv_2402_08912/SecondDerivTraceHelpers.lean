module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.SuperclosenessFluxAvg

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-! # Section 5 Second-Derivative Jump Helpers and Interior Node Splitting

This module formalizes the pointwise interior second-derivative jump bounds on `[η'']_j` across
coarse (`0 < j < N / 2`), transition (`j = N / 2`), and fine (`N / 2 < j < N`) nodes (including
vanishing for `k = 1` and cancellation of continuous `E''` across coarse interior nodes for
`2 ≤ k`), together with interior node sum splitting and cardinality bounds, under standard Lean
axioms.

## Main declarations
- `Papers.arxiv_2402_08912.nodeJump_deriv_deriv_eta_eq_zero_of_k_one`: `[η'']_j = 0` when `k = 1`.
- `Papers.arxiv_2402_08912.coarse_deriv2_jump_bound`,
  `Papers.arxiv_2402_08912.mid_deriv2_jump_bound`,
  `Papers.arxiv_2402_08912.fine_deriv2_jump_bound`: pointwise interior `[η'']_j` bounds.
- `Papers.arxiv_2402_08912.sum_interior_split_coarse_mid_fine`,
  `Papers.arxiv_2402_08912.card_filter_interior_coarse_le`,
  `Papers.arxiv_2402_08912.card_filter_interior_fine_le`: interior sum splitting and counts.

## Source correspondence
Section 5 (`lines 933–976`).

## Formalization Notes
None. -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Second-Derivative Trace Helpers and Pointwise Interior Jump Bounds -/

section SecondDerivTraceHelpers

variable {ε α σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

private lemma deriv_deriv_add_eq {S E : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hE : ContDiff ℝ ∞ E)
    (x : ℝ) :
    deriv (deriv (S + E)) x = deriv (deriv S) x + deriv (deriv E) x := by
  have hS2 : ContDiff ℝ 2 S := hS.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hE2 : ContDiff ℝ 2 E := hE.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hd1 : deriv (S + E) = deriv S + deriv E := by
    ext y; exact deriv_add (hS2.differentiable (by simp) y) (hE2.differentiable (by simp) y)
  rw [hd1]
  exact deriv_add ((contDiff_succ_iff_deriv.mp hS2).2.2.differentiable one_ne_zero _)
    ((contDiff_succ_iff_deriv.mp hE2).2.2.differentiable one_ne_zero _)

private lemma deriv_deriv_eval_sub_eq (p : ℝ[X]) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    (fun x ↦ deriv (deriv (fun y ↦ p.eval y - g y)) x) =
      fun x ↦ p.derivative.derivative.eval x - deriv (deriv g) x := by
  have hg1 : Differentiable ℝ g := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).differentiable
    one_ne_zero
  have hg2 : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv.mp hg).2.2.of_le (by simp : (1 : WithTop ℕ∞) ≤ 1)).differentiable
      one_ne_zero
  have hd1 : deriv (fun z ↦ p.eval z - g z) = fun y ↦ p.derivative.eval y - deriv g y := by
    ext y; change deriv ((fun z ↦ p.eval z) - g) y = _
    rw [deriv_sub p.differentiableAt (hg1 y), p.deriv]
  ext x; rw [hd1]
  change deriv ((fun y ↦ p.derivative.eval y) - deriv g) x = _
  rw [deriv_sub p.derivative.differentiableAt (hg2 x), p.derivative.deriv]

private lemma rightLim_deriv_deriv_sub_poly_eq {c d : ℝ} (hcd : c < d) {η g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (p : ℝ[X])
    (heq : Set.EqOn η (fun x ↦ p.eval x - g x) (Set.Ioo c d)) :
    rightLim (deriv (deriv η)) c = p.derivative.derivative.eval c - deriv (deriv g) c := by
  have hg2c : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.continuous_deriv le_rfl
  rw [rightLim_deriv_deriv_congr_Ioo hcd heq,
    rightLim_congr_Ioo hcd (v := fun x ↦ p.derivative.derivative.eval x - deriv (deriv g) x)
      fun x _ ↦ congrFun (deriv_deriv_eval_sub_eq p hg) x]
  exact rightLim_eq_of_continuousOn_Icc hcd
    (p.derivative.derivative.continuous.sub hg2c).continuousOn

private lemma leftLim_deriv_deriv_sub_poly_eq {c d : ℝ} (hcd : c < d) {η g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (p : ℝ[X])
    (heq : Set.EqOn η (fun x ↦ p.eval x - g x) (Set.Ioo c d)) :
    leftLim (deriv (deriv η)) d = p.derivative.derivative.eval d - deriv (deriv g) d := by
  have hg2c : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.continuous_deriv le_rfl
  rw [leftLim_deriv_deriv_congr_Ioo hcd heq,
    leftLim_congr_Ioo hcd (v := fun x ↦ p.derivative.derivative.eval x - deriv (deriv g) x)
      fun x _ ↦ congrFun (deriv_deriv_eval_sub_eq p hg) x]
  exact leftLim_eq_of_continuousOn_Icc hcd
    (p.derivative.derivative.continuous.sub hg2c).continuousOn

/-- For piecewise linear approximations (`k = 1`), the second-derivative jump `[η'']_j`
vanishes at every interior node `0 < j < N` because `(π w)'' = 0` on every cell and `w''` is
continuous. -/
theorem nodeJump_deriv_deriv_eta_eq_zero_of_k_one (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (θ : ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E 2 C_reg)
    {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) 1 θ
      w).1 - w
    nodeJump P (deriv (deriv η)) j = 0 := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  have hcd := (decomp_add_contDiff hdecomp).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hderiv2_zero : ∀ i : Fin N,
      (cellCompositeInterpPoly P (N / 2) h1 h2 1 θ w i).derivative.derivative = 0 := fun i ↦ by
    have hdeg1 := natDegree_cellCompositeInterpPoly_le P (N / 2) h1 h2 1 θ w i
    have hdeg0 : (cellCompositeInterpPoly P (N / 2) h1 h2 1 θ w i).derivative.natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_derivative_le _).trans (by omega))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
  have heq_cell : ∀ i : Fin N, Set.EqOn η
      (fun x ↦ (cellCompositeInterpPoly P (N / 2) h1 h2 1 θ w i).eval x - (S + E) x)
      (P.cell i) := fun i x hx ↦ by
    have hweq := hdecomp.eq_add_on_Icc (P.closedCell_subset_Icc i (P.cell_subset_closedCell i hx))
    change (compositeInterp P (N / 2) h1 h2 1 θ w).1 x - w x = _
    rw [eqOn_compositeInterp_cell P (N / 2) h1 h2 1 θ w i hx, hweq]; rfl
  let jRc : Fin N := ⟨j.val, hjN⟩
  let jLc : Fin N := ⟨j.val - 1, by omega⟩
  have hsucc : P.node jLc.succ = P.node j :=
    congrArg P.node (Fin.ext (by simp [jLc]; omega))
  have hltL : P.node jLc.castSucc < P.node j := (P.node_castSucc_lt_succ jLc).trans_eq hsucc
  have heqL : Set.EqOn η
      (fun x ↦ (cellCompositeInterpPoly P (N / 2) h1 h2 1 θ w jLc).eval x - (S + E) x)
      (Set.Ioo (P.node jLc.castSucc) (P.node j)) := fun x hx ↦
    heq_cell jLc (by rw [Partition1D.mem_cell, hsucc]; exact hx)
  have hR := rightLim_deriv_deriv_sub_poly_eq (P.node_castSucc_lt_succ jRc) hcd _ (heq_cell jRc)
  have hL := leftLim_deriv_deriv_sub_poly_eq hltL hcd _ heqL
  rw [hderiv2_zero jRc, Polynomial.eval_zero, zero_sub] at hR
  rw [hderiv2_zero jLc, Polynomial.eval_zero, zero_sub] at hL
  rw [nodeJump_interior P _ hj0 hjN]
  change rightLim (deriv (deriv η)) (P.node jRc.castSucc) -
    leftLim (deriv (deriv η)) (P.node j) = 0
  rw [hR, hL, show jRc.castSucc = j from Fin.ext rfl, sub_self]

private lemma cellUpwindBiasedPoly_add_eq (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hθ : 0 < θ)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    cellUpwindBiasedPoly Pc k θ w j =
      cellUpwindBiasedPoly Pc k θ S j + cellUpwindBiasedPoly Pc k θ E j := by
  intro P Pc
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  have hsub : Set.Icc (0 : ℝ) (P.node ⟨N / 2, Nat.lt_succ_of_lt h2⟩) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc_right (P.node_le_right _)
  have hcont_w : ContinuousOn w (Set.Icc 0 1) :=
    (hdecomp.contDiff_smooth.continuous.add hdecomp.contDiff_layer.continuous).continuousOn.congr
      fun _ hx ↦ hdecomp.eq_add_on_Icc hx
  have hct_w := hasCellTraces_of_continuousOn_Icc Pc (hcont_w.mono hsub)
  have hct_S := hasCellTraces_of_continuousOn_Icc Pc hdecomp.contDiff_smooth.continuous.continuousOn
  have hct_E := hasCellTraces_of_continuousOn_Icc Pc hdecomp.contDiff_layer.continuous.continuousOn
  rw [cellUpwindBiasedPoly_congr Pc hθ hct_w (hct_S.add hct_E)
      (fun _ hy ↦ hdecomp.eq_add_on_Icc (hsub hy)) j,
    cellUpwindBiasedPoly_add Pc k θ hct_S hct_E j]

private lemma eqOn_eta_coarse_add_decomp (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hθ : 0 < θ)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let h1 := one_le_half_of_four_le hN
    let h2 := half_lt_of_four_le hN
    let Pc := P.coarseSubpartition (N / 2) h1 h2
    Set.EqOn ((compositeInterp P (N / 2) h1 h2 k θ w).1 - w)
      (fun x ↦ ((cellUpwindBiasedPoly Pc k θ S j + cellUpwindBiasedPoly Pc k θ E j).eval x) -
        (S + E) x)
      (P.cell ⟨j.val, j.isLt.trans h2⟩) := by
  intro P h1 h2 Pc x hx
  have hxc : x ∈ Pc.cell j := by rwa [P.coarseSubpartition_cell]
  have hweq := hdecomp.eq_add_on_Icc
    (P.closedCell_subset_Icc _ (P.cell_subset_closedCell _ hx))
  change (compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x = _
  rw [eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hxc,
    eqOn_upwindBiasedProj_cell Pc k θ w j hxc,
    cellUpwindBiasedPoly_add_eq hN hEven hε hα hσ hτ hθ hdecomp j, hweq]; rfl

/-- Coarse interior node jump bound on `[η'']_j` (`0 < j < N / 2`, canceling continuous `E''`
across `x_j`). -/
theorem coarse_deriv2_jump_bound (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjHalf : j.val < N / 2) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |nodeJump P (deriv (deriv η)) j| ≤
      2 * (shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ)) := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  have hθ0 : 0 < θ := by linarith
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hcd := (decomp_add_contDiff hdecomp).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  let jR : Fin (N / 2) := ⟨j.val, hjHalf⟩
  let jRc : Fin N := ⟨j.val, hjHalf.trans h2⟩
  let jL : Fin (N / 2) := ⟨j.val - 1, by omega⟩
  let jLc : Fin N := ⟨j.val - 1, by omega⟩
  have hsucc : P.node jLc.succ = P.node j :=
    congrArg P.node (Fin.ext (by simp [jLc]; omega))
  have hltL : P.node jLc.castSucc < P.node j := (P.node_castSucc_lt_succ jLc).trans_eq hsucc
  have heqR := eqOn_eta_coarse_add_decomp hN hEven hε hα hσ hτ hθ0 hdecomp jR
  have heqL : Set.EqOn η
      (fun x ↦ ((cellUpwindBiasedPoly Pc k θ S jL + cellUpwindBiasedPoly Pc k θ E jL).eval x) -
        (S + E) x)
      (Set.Ioo (P.node jLc.castSucc) (P.node j)) := fun x hx ↦
    eqOn_eta_coarse_add_decomp hN hEven hε hα hσ hτ hθ0 hdecomp jL
      (by rw [Partition1D.mem_cell]; change x ∈ Set.Ioo (P.node jLc.castSucc) (P.node jLc.succ)
          rwa [hsucc])
  have hR_lim := rightLim_deriv_deriv_sub_poly_eq (P.node_castSucc_lt_succ jRc) hcd _ heqR
  have hL_lim := leftLim_deriv_deriv_sub_poly_eq hltL hcd _ heqL
  have hjmp_eq : nodeJump P (deriv (deriv η)) j =
      ((cellUpwindBiasedPoly Pc k θ S jR).derivative.derivative.eval (P.node j) -
        deriv (deriv S) (P.node j)) -
      ((cellUpwindBiasedPoly Pc k θ S jL).derivative.derivative.eval (P.node j) -
        deriv (deriv S) (P.node j)) +
      ((cellUpwindBiasedPoly Pc k θ E jR).derivative.derivative.eval (P.node j) -
        (cellUpwindBiasedPoly Pc k θ E jL).derivative.derivative.eval (P.node j)) := by
    rw [nodeJump_interior P _ hj0 (hjHalf.trans h2)]
    change rightLim (deriv (deriv η)) (P.node jRc.castSucc) -
      leftLim (deriv (deriv η)) (P.node j) = _
    rw [hR_lim, hL_lim, show P.node jRc.castSucc = P.node j from congrArg P.node (Fin.ext rfl),
      deriv_deriv_add_eq hdecomp.contDiff_smooth hdecomp.contDiff_layer (P.node j)]
    simp only [Polynomial.derivative_add, Polynomial.eval_add]; ring
  have hS_R : |deriv (deriv S) (P.node j) -
        (cellUpwindBiasedPoly Pc k θ S jR).derivative.derivative.eval (P.node j)| ≤
      shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) :=
    abs_deriv_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le hN hEven hε hα hσ hτ hk hθ₁ hθ₂
      hdecomp jR (by
        have hl := Pc.left_mem_closedCell jR; rwa [Partition1D.coarseSubpartition_node] at hl)
  have hS_L : |deriv (deriv S) (P.node j) -
        (cellUpwindBiasedPoly Pc k θ S jL).derivative.derivative.eval (P.node j)| ≤
      shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) :=
    abs_deriv_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le hN hEven hε hα hσ hτ hk hθ₁ hθ₂
      hdecomp jL (by
        have hr := Pc.right_mem_closedCell jL
        rwa [show Pc.node jL.succ = P.node j by
          rw [Partition1D.coarseSubpartition_node]
          exact congrArg P.node (Fin.ext (by dsimp [jL]; omega))] at hr)
  have hE_R : |(cellUpwindBiasedPoly Pc k θ E jR).derivative.derivative.eval (P.node j)| ≤
      shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) :=
    abs_deriv_deriv_cellUpwindBiasedPoly_layer_shishkin_le (k := k) hN hEven hε hα hσ hτ hθ₁ hθ₂
      hdecomp jR (by
        have hl := Pc.left_mem_closedCell jR; rwa [Partition1D.coarseSubpartition_node] at hl)
  have hE_L : |(cellUpwindBiasedPoly Pc k θ E jL).derivative.derivative.eval (P.node j)| ≤
      shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) :=
    abs_deriv_deriv_cellUpwindBiasedPoly_layer_shishkin_le (k := k) hN hEven hε hα hσ hτ hθ₁ hθ₂
      hdecomp jL (by
        have hr := Pc.right_mem_closedCell jL
        rwa [show Pc.node jL.succ = P.node j by
          rw [Partition1D.coarseSubpartition_node]
          exact congrArg P.node (Fin.ext (by dsimp [jL]; omega))] at hr)
  rw [abs_sub_comm] at hS_R hS_L
  rw [hjmp_eq]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hS_R hS_L))
    ((abs_sub _ _).trans (add_le_add hE_R hE_L)))).trans_eq (by ring)

/-- Transition-node jump bound on `[η'']_{N/2}` for `2 ≤ k` (`lines 942–966`). -/
theorem mid_deriv2_jump_bound (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk2 : 2 ≤ k) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |nodeJump P (deriv (deriv η)) ⟨N / 2, by omega⟩| ≤
      shishkinTransDeriv2InfConst k α σ C_reg *
          (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) +
            (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ)) +
        shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) +
        C_reg * (ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ) := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  have hθ0 : 0 < θ := by linarith
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hcd := (decomp_add_contDiff hdecomp).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hdec' := decomp_add_isShishkinDecomposition hdecomp
  let jMid : Fin (N + 1) := ⟨N / 2, by omega⟩
  let jRc : Fin N := ⟨N / 2, h2⟩
  let jL : Fin (N / 2) := ⟨N / 2 - 1, by omega⟩
  let jLc : Fin N := ⟨N / 2 - 1, by omega⟩
  have hR : |rightLim (deriv (deriv η)) (P.node jMid)| ≤
      shishkinTransDeriv2InfConst k α σ C_reg *
        (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) +
          (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 * (N : ℝ) ^ (-σ)) := by
    have heq_on : Set.EqOn η
        (fun x ↦ (cellGaussLobattoPoly P k (S + E) jRc).eval x - (S + E) x)
        (Set.Ioo (P.node jRc.castSucc) (P.node jRc.succ)) := fun x hx ↦ by
      have hxCell :
          x ∈ P.cell ⟨N / 2 + (⟨0, by omega⟩ : Fin (N - N / 2)).val, by omega⟩ := by
        rw [show (⟨N / 2 + (⟨0, by omega⟩ : Fin (N - N / 2)).val, by omega⟩ : Fin N) = jRc from
          Fin.ext (Nat.add_zero _), Partition1D.cell_def]
        exact hx
      exact eqOn_eta_fine_cell (θ := θ) hN hEven hε hα hσ hτ hdecomp ⟨0, by omega⟩ hxCell
    change |rightLim (deriv (deriv η)) (P.node jRc.castSucc)| ≤ _
    rw [rightLim_deriv_deriv_sub_poly_eq (P.node_castSucc_lt_succ jRc) hcd _ heq_on, abs_sub_comm]
    exact abs_deriv_deriv_sub_cellGaussLobattoPoly_shishkin_trans_le hN hEven hε hα hσ hτ hk2
      hdec' (P.left_mem_closedCell jRc)
  have hL : |leftLim (deriv (deriv η)) (P.node jMid)| ≤
      shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) +
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) +
        C_reg * (ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ) := by
    have hsucc : P.node jLc.succ = P.node jMid :=
      congrArg P.node (Fin.ext (by simp [jLc, jMid]; omega))
    have hltL : P.node jLc.castSucc < P.node jMid := (P.node_castSucc_lt_succ jLc).trans_eq hsucc
    have heqL : Set.EqOn η
        (fun x ↦ ((cellUpwindBiasedPoly Pc k θ S jL + cellUpwindBiasedPoly Pc k θ E jL).eval x) -
          (S + E) x)
        (Set.Ioo (P.node jLc.castSucc) (P.node jMid)) := fun x hx ↦
      eqOn_eta_coarse_add_decomp hN hEven hε hα hσ hτ hθ0 hdecomp jL
        (by rw [Partition1D.mem_cell]; change x ∈ Set.Ioo (P.node jLc.castSucc) (P.node jLc.succ)
            rwa [hsucc])
    have hL_eq : leftLim (deriv (deriv η)) (P.node jMid) =
        ((cellUpwindBiasedPoly Pc k θ S jL).derivative.derivative.eval (P.node jMid) -
          deriv (deriv S) (P.node jMid)) +
        ((cellUpwindBiasedPoly Pc k θ E jL).derivative.derivative.eval (P.node jMid) -
          deriv (deriv E) (P.node jMid)) := by
      rw [leftLim_deriv_deriv_sub_poly_eq hltL hcd _ heqL,
        deriv_deriv_add_eq hdecomp.contDiff_smooth hdecomp.contDiff_layer (P.node jMid)]
      simp only [Polynomial.derivative_add, Polynomial.eval_add]; ring
    have hx_mem : P.node jMid ∈ Pc.closedCell jL := by
      have hr := Pc.right_mem_closedCell jL
      rwa [show Pc.node jL.succ = P.node jMid by
        rw [Partition1D.coarseSubpartition_node]
        exact congrArg P.node (Fin.ext (by dsimp [jL, jMid]; omega))] at hr
    have hS_L : |deriv (deriv S) (P.node jMid) -
          (cellUpwindBiasedPoly Pc k θ S jL).derivative.derivative.eval (P.node jMid)| ≤
        shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) :=
      abs_deriv_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le hN hEven hε hα hσ hτ
        (by omega : 1 ≤ k) hθ₁ hθ₂ hdecomp jL hx_mem
    have hE_L : |(cellUpwindBiasedPoly Pc k θ E jL).derivative.derivative.eval (P.node jMid)| ≤
        shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) :=
      abs_deriv_deriv_cellUpwindBiasedPoly_layer_shishkin_le (k := k) hN hEven hε hα hσ hτ
        hθ₁ hθ₂ hdecomp jL hx_mem
    have hC0 : 0 ≤ C_reg :=
      (abs_nonneg _).trans
        (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
    have hE_pt : |deriv (deriv E) (P.node jMid)| ≤ C_reg * (ε ^ 2)⁻¹ * (N : ℝ) ^ (-σ) := by
      have hE2 := hdecomp.abs_iteratedDeriv_layer_le (i := 2) (by omega) (P.node_mem_Icc jMid)
      have hexp := shishkinMesh_exp_le_of_le_half hN hEven hε hα hσ hτ (x := P.node jMid) le_rfl
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.rpow_neg hε.le, Real.rpow_natCast] at hE2
      exact hE2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    rw [abs_sub_comm] at hS_L
    rw [hL_eq]
    exact ((abs_add_le _ _).trans (add_le_add hS_L
      ((abs_sub _ _).trans (add_le_add hE_L hE_pt)))).trans_eq (by ring)
  rw [nodeJump_interior P _ (by dsimp [jMid]; omega) (by dsimp [jMid]; omega)]
  exact ((abs_sub _ _).trans (add_le_add hR hL)).trans_eq (by ring)

/-- Fine interior node jump bound on `[η'']_j` for `2 ≤ k` and `N / 2 < j < N`
(`lines 967–976`). -/
theorem fine_deriv2_jump_bound (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk2 : 2 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    {j : Fin (N + 1)} (hjHalf : N / 2 < j.val) (hjN : j.val < N) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |nodeJump P (deriv (deriv η)) j| ≤
      2 * (shishkinFineDeriv2InfConst k α σ C_reg * (ε ^ 2)⁻¹ *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1)) := by
  intro P η
  have hcd := (decomp_add_contDiff hdecomp).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hdec' := decomp_add_isShishkinDecomposition hdecomp
  let jRc : Fin N := ⟨j.val, hjN⟩
  let jLc : Fin N := ⟨j.val - 1, by omega⟩
  have hR : |rightLim (deriv (deriv η)) (P.node j)| ≤
      shishkinFineDeriv2InfConst k α σ C_reg * (ε ^ 2)⁻¹ *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) := by
    let jRf : Fin (N - N / 2) := ⟨j.val - N / 2, by omega⟩
    have hidx : (⟨N / 2 + jRf.val, by omega⟩ : Fin N) = jRc :=
      Fin.ext (by dsimp [jRf, jRc]; omega)
    have heq_on : Set.EqOn η
        (fun x ↦ (cellGaussLobattoPoly P k (S + E) jRc).eval x - (S + E) x)
        (Set.Ioo (P.node jRc.castSucc) (P.node jRc.succ)) := fun x hx ↦ by
      have hxCell : x ∈ P.cell ⟨N / 2 + jRf.val, by omega⟩ := by
        rw [hidx, Partition1D.cell_def]; exact hx
      have he := eqOn_eta_fine_cell (θ := θ) hN hEven hε hα hσ hτ hdecomp jRf hxCell
      change η x = (cellGaussLobattoPoly P k (S + E) ⟨N / 2 + jRf.val, by omega⟩).eval x -
        (S + E) x at he
      rwa [hidx] at he
    change |rightLim (deriv (deriv η)) (P.node jRc.castSucc)| ≤ _
    rw [rightLim_deriv_deriv_sub_poly_eq (P.node_castSucc_lt_succ jRc) hcd _ heq_on, abs_sub_comm]
    exact abs_deriv_deriv_sub_cellGaussLobattoPoly_shishkin_fine_le hN hEven hε hα hσ hτ hk2 hcd
      hdec' (j := jRc) (by dsimp [jRc]; omega) (P.left_mem_closedCell jRc)
  have hL : |leftLim (deriv (deriv η)) (P.node j)| ≤
      shishkinFineDeriv2InfConst k α σ C_reg * (ε ^ 2)⁻¹ *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) := by
    let jLf : Fin (N - N / 2) := ⟨j.val - 1 - N / 2, by omega⟩
    have hidx : (⟨N / 2 + jLf.val, by omega⟩ : Fin N) = jLc :=
      Fin.ext (by dsimp [jLf, jLc]; omega)
    have hsucc : P.node jLc.succ = P.node j :=
      congrArg P.node (Fin.ext (by simp [jLc]; omega))
    have hltL : P.node jLc.castSucc < P.node j := (P.node_castSucc_lt_succ jLc).trans_eq hsucc
    have heq_on : Set.EqOn η
        (fun x ↦ (cellGaussLobattoPoly P k (S + E) jLc).eval x - (S + E) x)
        (Set.Ioo (P.node jLc.castSucc) (P.node j)) := fun x hx ↦ by
      have hxCell : x ∈ P.cell ⟨N / 2 + jLf.val, by omega⟩ := by
        rw [hidx, Partition1D.cell_def, hsucc]; exact hx
      have he := eqOn_eta_fine_cell (θ := θ) hN hEven hε hα hσ hτ hdecomp jLf hxCell
      change η x = (cellGaussLobattoPoly P k (S + E) ⟨N / 2 + jLf.val, by omega⟩).eval x -
        (S + E) x at he
      rwa [hidx] at he
    rw [leftLim_deriv_deriv_sub_poly_eq hltL hcd _ heq_on, abs_sub_comm]
    exact abs_deriv_deriv_sub_cellGaussLobattoPoly_shishkin_fine_le hN hEven hε hα hσ hτ hk2 hcd
      hdec' (j := jLc) (by dsimp [jLc]; omega) (by rw [← hsucc]; exact P.right_mem_closedCell jLc)
  rw [nodeJump_interior P _ (by omega) hjN]
  exact ((abs_sub _ _).trans (add_le_add hR hL)).trans_eq (by ring)

end SecondDerivTraceHelpers

section InteriorNodeSplitting

/-- Split an interior node sum (`0 < j < N`) over `Fin (N + 1)` into coarse interior nodes
(`0 < j < N / 2`), the transition node `N / 2`, and fine interior nodes (`N / 2 < j < N`). -/
theorem sum_interior_split_coarse_mid_fine {N : ℕ} (hN : 4 ≤ N) (g : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), (if 0 < j.val ∧ j.val < N then g j else 0) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < j.val ∧ j.val < N / 2), g j) +
      g ⟨N / 2, by omega⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val ∧ j.val < N), g j := by
  let f1 : Fin (N + 1) → ℝ := fun j ↦ if 0 < j.val ∧ j.val < N then g j else 0
  rw [sum_split_coarse_mid_fine hN f1]
  have hmid : f1 ⟨N / 2, by omega⟩ = g ⟨N / 2, by omega⟩ := by
    dsimp [f1]; split_ifs with h
    · rfl
    · exfalso; exact h ⟨by omega, by omega⟩
  have hC : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < N / 2), f1 j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < j.val ∧ j.val < N / 2), g j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f1]; by_cases h0 : 0 < j.val <;> by_cases h1 : j.val < N / 2 <;>
      simp [h0, h1, show j.val < N / 2 → j.val < N from fun h ↦ by omega]
  have hF : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val), f1 j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val ∧ j.val < N), g j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f1]; by_cases h1 : N / 2 < j.val <;> by_cases h2 : j.val < N <;>
      simp [h1, h2, show N / 2 < j.val → 0 < j.val from fun h ↦ by omega]
  rw [hC, hmid, hF]

/-- Cardinality of coarse interior nodes (`0 < j < N / 2`) is at most `N`. -/
theorem card_filter_interior_coarse_le {N : ℕ} (hN : 4 ≤ N) :
    ((Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < j.val ∧ j.val < N / 2)).card : ℝ) ≤
      (N : ℝ) := by
  have hsub : Finset.univ.filter (fun j : Fin (N + 1) ↦ 0 < j.val ∧ j.val < N / 2) ⊆
      Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < N / 2) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_filter_lt_half_le hN)

/-- Cardinality of fine interior nodes (`N / 2 < j < N`) is at most `N`. -/
theorem card_filter_interior_fine_le {N : ℕ} :
    ((Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val ∧ j.val < N)).card : ℝ) ≤
      (N : ℝ) := by
  have hsub : Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val ∧ j.val < N) ⊆
      Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans card_filter_gt_half_le

end InteriorNodeSplitting

end Papers.arxiv_2402_08912

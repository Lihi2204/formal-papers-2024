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

public import Papers.arxiv_2402_08912.SuperclosenessTerms

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-! # Section 5 Estimates for Jump Penalty and Nodal First-Derivative Flux Terms in `ℳ_2`

This module formalizes the splitting of the DDG diffusive-flux term `ℳ_2` (`lines 860–865`),
the weighted Cauchy–Schwarz helper over interface jumps, the jump-penalty bound for general penalty
rate exponent `r` (`lines 884–894`), and the nodal first-derivative average bounds together with the
fine-mesh estimate in `|ε ∑ {η'}_j [ξ]_j|` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2402_08912.ddgFluxTerm_eq_three_sum`: splitting of `ℳ_2`.
- `Papers.arxiv_2402_08912.abs_eps_sum_mul_nodeJump_le`: general jump Cauchy–Schwarz helper.
- `Papers.arxiv_2402_08912.abs_M2_jump_le`: jump-penalty bound for arbitrary rate exponent `r`.
- `Papers.arxiv_2402_08912.coarse_deriv_inf_bound`, `fine_deriv_inf_bound`,
  `mid_deriv_avg_bound`, `abs_eps_sum_fine_nodeAvg_deriv_le`: nodal and fine-mesh `ℳ_{2,avg}`
  estimates.

## Source correspondence
Section 5 (`lines 860–932` and `lines 1277–1286`).

## Formalization Notes
None; the boundary nodes `j = 0` and `j = N` include the admissibility jump-penalty term
`(β_{0, j} / Δh_j) [η]_j` of `ddgDiffusiveFlux` (at `j = N`, `[η]_N = 0`). -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Diffusive-Flux Splitting, Weighted Jump Helper, and Trace Congruence Utilities -/

section FluxSplittingAndHelpers

/-- Splitting of the DDG diffusive-flux term `ℳ_2` into jump penalty, first-derivative average,
and interior second-derivative jump (`lines 860–865`). -/
theorem ddgFluxTerm_eq_three_sum {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (ε : ℝ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (η ξ : ℝ → ℝ) :
    ε * ∑ j : Fin (N + 1), ddgDiffusiveFlux P β0 β1 η j * nodeJump P ξ j =
      ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * nodeJump P η j * nodeJump P ξ j +
      ε * ∑ j : Fin (N + 1), nodeAvg P (deriv η) j * nodeJump P ξ j +
      ε * ∑ j : Fin (N + 1),
        (if 0 < j.val ∧ j.val < N then β1 * P.minStep j * nodeJump P (deriv (deriv η)) j
          else 0) * nodeJump P ξ j := by
  simp_rw [ddgDiffusiveFlux_def, add_mul, Finset.sum_add_distrib, mul_add]

/-- Finset Cauchy–Schwarz inequality `∑ a_i b_i ≤ √(∑ a_i^2) √(∑ b_i^2)`. -/
theorem cs_finset_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) :=
  (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)).trans_eq
    (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)

/-- Weighted Cauchy–Schwarz bound on `|ε ∑_{j ∈ s} w_j [ξ]_j|` against the DDG energy norm
whenever `∀ j, 0 ≤ β0 j`, `0 < β0 j` on `s`, `|w_j| ≤ B`, and `ε Δh_j / β0_j ≤ W` on `s`. -/
theorem abs_eps_sum_mul_nodeJump_le {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 ≤ γ) (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (s : Finset (Fin (N + 1))) (hβ_pos : ∀ j ∈ s, 0 < β0 j)
    (w : Fin (N + 1) → ℝ) {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hw_bd : ∀ j ∈ s, |w j| ≤ B)
    (hstep_bd : ∀ j ∈ s, ε * P.minStep j / β0 j ≤ W) (ξ : ℝ → ℝ) :
    |ε * ∑ j ∈ s, w j * nodeJump P ξ j| ≤
      Real.sqrt ((s.card : ℝ) * W) * B * ddgEnergyNorm P ε γ β0 ξ := by
  have h1 : ∀ j ∈ s, |ε * (w j * nodeJump P ξ j)| ≤
      (Real.sqrt (ε * P.minStep j / β0 j) * |w j|) *
        (Real.sqrt (ε * (β0 j / P.minStep j)) * |nodeJump P ξ j|) := fun j hj ↦ by
    have hβj := hβ_pos j hj; have hdj := P.minStep_pos j
    rw [abs_mul, abs_mul, abs_of_pos hε]
    have hprod : Real.sqrt (ε * P.minStep j / β0 j) * Real.sqrt (ε * (β0 j / P.minStep j)) = ε := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsq : (ε * P.minStep j / β0 j) * (ε * (β0 j / P.minStep j)) = ε ^ 2 := by
        field_simp [hβj.ne', hdj.ne']
      rw [hsq, Real.sqrt_sq hε.le]
    refine le_of_eq ?_
    calc
      ε * (|w j| * |nodeJump P ξ j|)
        = (Real.sqrt (ε * P.minStep j / β0 j) * Real.sqrt (ε * (β0 j / P.minStep j))) *
            |w j| * |nodeJump P ξ j| := by rw [hprod]; ring
      _ = _ := by ring
  have hcs := cs_finset_sum s
    (fun j ↦ Real.sqrt (ε * P.minStep j / β0 j) * |w j|)
    (fun j ↦ Real.sqrt (ε * (β0 j / P.minStep j)) * |nodeJump P ξ j|)
  have h2 : ∑ j ∈ s, (Real.sqrt (ε * P.minStep j / β0 j) * |w j|) ^ 2 ≤
      (s.card : ℝ) * W * B ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ W * B ^ 2) fun j hj ↦ ?_).trans ?_
    · have hβj := hβ_pos j hj; have hdj := P.minStep_pos j
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs, ← sq_abs (w j)]
      exact mul_le_mul (hstep_bd j hj) (pow_le_pow_left₀ (abs_nonneg _) (hw_bd j hj) 2)
        (sq_nonneg _) hW
    · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have h3 : ∑ j ∈ s, (Real.sqrt (ε * (β0 j / P.minStep j)) * |nodeJump P ξ j|) ^ 2 ≤
      ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * (nodeJump P ξ j) ^ 2 := by
    rw [Finset.mul_sum]
    have hEq : ∑ j ∈ s, (Real.sqrt (ε * (β0 j / P.minStep j)) * |nodeJump P ξ j|) ^ 2 =
        ∑ j ∈ s, ε * ((β0 j / P.minStep j) * (nodeJump P ξ j) ^ 2) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hβj := hβ_pos j hj; have hdj := P.minStep_pos j
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
    rw [hEq]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦
      mul_nonneg hε.le (mul_nonneg (div_nonneg (hβ0 j) (P.minStep_nonneg j)) (sq_nonneg _))
  have hsq1 : Real.sqrt (∑ j ∈ s, (Real.sqrt (ε * P.minStep j / β0 j) * |w j|) ^ 2) ≤
      Real.sqrt ((s.card : ℝ) * W) * B :=
    (Real.sqrt_le_sqrt h2).trans_eq <| by
      rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hW), Real.sqrt_sq hB]
  have hsq2 : Real.sqrt (∑ j ∈ s, (Real.sqrt (ε * (β0 j / P.minStep j)) * |nodeJump P ξ j|) ^ 2) ≤
      ddgEnergyNorm P ε γ β0 ξ :=
    (Real.sqrt_le_sqrt h3).trans (sqrt_eps_sum_jump_le_ddgEnergyNorm P hε.le hγ ξ)
  have hsum : |ε * ∑ j ∈ s, w j * nodeJump P ξ j| ≤
      ∑ j ∈ s, (Real.sqrt (ε * P.minStep j / β0 j) * |w j|) *
        (Real.sqrt (ε * (β0 j / P.minStep j)) * |nodeJump P ξ j|) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs (f := fun j ↦ ε * (w j * nodeJump P ξ j)) s).trans
      (Finset.sum_le_sum h1)
  exact hsum.trans (hcs.trans (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hB)))

/-- Split a sum over `Fin (N + 1)` into coarse nodes (`j < N / 2`), transition node `N / 2`,
and fine nodes (`N / 2 < j`). -/
theorem sum_split_coarse_mid_fine {N : ℕ} (hN : 4 ≤ N) (f : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), f j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < N / 2), f j) +
      f ⟨N / 2, by omega⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val), f j := by
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (N + 1) ↦ j.val < N / 2) f).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.val < N / 2))
    (fun j : Fin (N + 1) ↦ j.val = N / 2) f).symm
  have hs1 : (Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.val < N / 2)).filter
      (fun j ↦ j.val = N / 2) = {⟨N / 2, by omega⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  have hs2 : (Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.val < N / 2)).filter
      (fun j ↦ j.val ≠ N / 2) =
      Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h1, h2, hs1, hs2, Finset.sum_singleton]; ring

/-- At most `N` nodes satisfy `j < N / 2`. -/
theorem card_filter_lt_half_le {N : ℕ} (hN : 4 ≤ N) :
    ((Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < N / 2)).card : ℝ) ≤ (N : ℝ) := by
  have hsub : Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < N / 2) ⊆
      Finset.univ.erase (Fin.last N) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp; omega), Finset.mem_univ j⟩
  have hcard := (Finset.card_le_card hsub).trans_eq
    (Finset.card_erase_of_mem (Finset.mem_univ (Fin.last N)))
  simp only [Finset.card_fin, Nat.add_sub_cancel] at hcard
  exact_mod_cast hcard

/-- At most `N` nodes satisfy `N / 2 < j`. -/
theorem card_filter_gt_half_le {N : ℕ} :
    ((Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val)).card : ℝ) ≤ (N : ℝ) := by
  have hsub : Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val) ⊆
      Finset.univ.erase 0 := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ j⟩
  have hcard := (Finset.card_le_card hsub).trans_eq
    (Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (N + 1))))
  simp only [Finset.card_fin, Nat.add_sub_cancel] at hcard
  exact_mod_cast hcard

/-- Extending `w` from `[0, 1]` to `S + E` preserves `IsShishkinDecomposition`. -/
theorem decomp_add_isShishkinDecomposition {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ}
    {q : ℕ} {C_reg : ℝ} (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) :
    IsShishkinDecomposition ε α aFn bFn f (S + E) S E q C_reg :=
  isShishkinDecomposition_iff.mpr
    ⟨h.contDiff_smooth, h.contDiff_layer, fun _ _ ↦ rfl, fun _ hx ↦ h.convDiffOp_smooth hx,
      fun _ hx ↦ h.convDiffOp_layer hx, fun _ hi _ hx ↦ h.abs_iteratedDeriv_smooth_le hi hx,
      fun _ hi _ hx ↦ h.abs_iteratedDeriv_layer_le hi hx⟩

/-- Smoothness `ContDiff ℝ ∞ (S + E)` of the extended decomposition sum. -/
theorem decomp_add_contDiff {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ} {C_reg : ℝ}
    (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) : ContDiff ℝ ∞ (S + E) :=
  h.contDiff_smooth.add h.contDiff_layer

private lemma poly_upwind_eq_add {ε α σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ}
    {C_reg : ℝ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hθ : 0 < θ)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    cellUpwindBiasedPoly Pc k θ w j = cellUpwindBiasedPoly Pc k θ (S + E) j := by
  intro P Pc
  have hcont_w : ContinuousOn w (Set.Icc 0 1) :=
    (hdecomp.contDiff_smooth.continuous.add hdecomp.contDiff_layer.continuous).continuousOn.congr
      fun _ hx ↦ hdecomp.eq_add_on_Icc hx
  have hsub : Set.Icc (0 : ℝ) (P.node ⟨N / 2, Nat.lt_succ_of_lt (half_lt_of_four_le hN)⟩) ⊆
      Set.Icc 0 1 := Set.Icc_subset_Icc_right (P.node_le_right _)
  exact cellUpwindBiasedPoly_congr Pc hθ (hasCellTraces_of_continuousOn_Icc Pc (hcont_w.mono hsub))
    (hasCellTraces_of_continuousOn_Icc Pc
      (hdecomp.contDiff_smooth.continuous.add hdecomp.contDiff_layer.continuous).continuousOn)
    (fun y hy ↦ hdecomp.eq_add_on_Icc (hsub hy)) j

private lemma poly_gl_eq_add {ε α σ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ}
    {C_reg : ℝ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) (j : Fin N) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    cellGaussLobattoPoly P k w j = cellGaussLobattoPoly P k (S + E) j :=
  cellGaussLobattoPoly_congr _ k j fun _ hy ↦
    hdecomp.eq_add_on_Icc (Partition1D.closedCell_subset_Icc _ j hy)

/-- Coarse-cell open agreement of `π w - w` with `P^{(θ)}(S + E) - (S + E)`. -/
theorem eqOn_eta_coarse_cell {ε α σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ}
    {C_reg : ℝ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hθ : 0 < θ)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let h1 := one_le_half_of_four_le hN
    let h2 := half_lt_of_four_le hN
    let Pc := P.coarseSubpartition (N / 2) h1 h2
    Set.EqOn ((compositeInterp P (N / 2) h1 h2 k θ w).1 - w)
      (fun x ↦ (cellUpwindBiasedPoly Pc k θ (S + E) j).eval x - (S + E) x)
      (P.cell ⟨j.val, j.isLt.trans h2⟩) := by
  intro P h1 h2 Pc x hx
  have hxc : x ∈ Pc.cell j := by rwa [P.coarseSubpartition_cell]
  have hweq : w x = (S + E) x :=
    hdecomp.eq_add_on_Icc (P.closedCell_subset_Icc _ (P.cell_subset_closedCell _ hx))
  change (compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x = _
  rw [eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hxc,
    eqOn_upwindBiasedProj_cell Pc k θ w j hxc,
    poly_upwind_eq_add hN hEven hε hα hσ hτ hθ hdecomp j, hweq]

/-- Fine-cell open agreement of `π w - w` with `G_k(S + E) - (S + E)`. -/
theorem eqOn_eta_fine_cell {ε α σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ}
    {C_reg : ℝ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N - N / 2)) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let h1 := one_le_half_of_four_le hN
    let h2 := half_lt_of_four_le hN
    Set.EqOn ((compositeInterp P (N / 2) h1 h2 k θ w).1 - w)
      (fun x ↦ (cellGaussLobattoPoly P k (S + E) ⟨N / 2 + j.val, by omega⟩).eval x - (S + E) x)
      (P.cell ⟨N / 2 + j.val, by omega⟩) := by
  intro P h1 h2 x hx
  let jf : Fin N := ⟨N / 2 + j.val, by omega⟩
  have hweq : w x = (S + E) x :=
    hdecomp.eq_add_on_Icc (P.closedCell_subset_Icc jf (P.cell_subset_closedCell jf hx))
  change (compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x = _
  rw [eqOn_compositeInterp_fine_cell P (N / 2) h1 h2 k θ w j (by rwa [P.fineSubpartition_cell]),
    eqOn_gaussLobattoProj_cell P k w jf hx,
    poly_gl_eq_add hN hEven hε hα hσ hτ hdecomp jf, hweq]

private lemma deriv_eval_sub_eq (p : ℝ[X]) {wExt : ℝ → ℝ} (hw1 : ContDiff ℝ 1 wExt) :
    (fun x ↦ deriv (fun y ↦ p.eval y - wExt y) x) =
      fun x ↦ p.derivative.eval x - deriv wExt x := by
  ext x
  change deriv ((fun y ↦ p.eval y) - wExt) x = _
  rw [deriv_sub p.differentiableAt (hw1.differentiable one_ne_zero x), p.deriv]

private lemma rightLim_deriv_sub_poly_eq {c d : ℝ} (hcd : c < d) {η wExt : ℝ → ℝ}
    (hw1 : ContDiff ℝ 1 wExt) (p : ℝ[X])
    (heq : Set.EqOn η (fun x ↦ p.eval x - wExt x) (Set.Ioo c d)) :
    rightLim (deriv η) c = p.derivative.eval c - deriv wExt c := by
  rw [rightLim_deriv_congr_Ioo hcd heq,
    rightLim_congr_Ioo hcd (v := fun x ↦ p.derivative.eval x - deriv wExt x) fun x _ ↦
      congrFun (deriv_eval_sub_eq p hw1) x]
  exact rightLim_eq_of_continuousOn_Icc hcd
    (p.derivative.continuous.sub (hw1.continuous_deriv le_rfl)).continuousOn

private lemma leftLim_deriv_sub_poly_eq {c d : ℝ} (hcd : c < d) {η wExt : ℝ → ℝ}
    (hw1 : ContDiff ℝ 1 wExt) (p : ℝ[X])
    (heq : Set.EqOn η (fun x ↦ p.eval x - wExt x) (Set.Ioo c d)) :
    leftLim (deriv η) d = p.derivative.eval d - deriv wExt d := by
  rw [leftLim_deriv_congr_Ioo hcd heq,
    leftLim_congr_Ioo hcd (v := fun x ↦ p.derivative.eval x - deriv wExt x) fun x _ ↦
      congrFun (deriv_eval_sub_eq p hw1) x]
  exact leftLim_eq_of_continuousOn_Icc hcd
    (p.derivative.continuous.sub (hw1.continuous_deriv le_rfl)).continuousOn

private lemma eqOn_eta_coarse_Ioo {ε α σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ}
    {C_reg : ℝ} (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hθ : 0 < θ)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    {jVal : ℕ} (hjPos : 0 < jVal) (hjLt : jVal ≤ N / 2) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let h1 := one_le_half_of_four_le hN
    let h2 := half_lt_of_four_le hN
    let Pc := P.coarseSubpartition (N / 2) h1 h2
    let jL : Fin (N / 2) := ⟨jVal - 1, by omega⟩
    let jLc : Fin N := ⟨jVal - 1, by omega⟩
    let jNode : Fin (N + 1) := ⟨jVal, by omega⟩
    Set.EqOn ((compositeInterp P (N / 2) h1 h2 k θ w).1 - w)
      (fun x ↦ (cellUpwindBiasedPoly Pc k θ (S + E) jL).eval x - (S + E) x)
      (Set.Ioo (P.node jLc.castSucc) (P.node jNode)) := by
  intro P h1 h2 Pc jL jLc jNode x hx
  have hsucc : P.node jLc.succ = P.node jNode :=
    congrArg P.node (Fin.ext (by simp [jLc, jNode, Fin.succ]; omega))
  have hxCell : x ∈ P.cell ⟨jL.val, jL.isLt.trans h2⟩ := by
    rw [Partition1D.cell_def]; change x ∈ Set.Ioo (P.node jLc.castSucc) (P.node jLc.succ)
    rwa [hsucc]
  exact eqOn_eta_coarse_cell hN hEven hε hα hσ hτ hθ hdecomp jL hxCell

end FluxSplittingAndHelpers

/-! ### 2. Jump-Penalty Term Bound `ℳ_{2,\mathrm{jmp}}` -/

section JumpPenaltyTerm

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Explicit constant for the `ℳ_{2,\mathrm{jmp}}` bound (`lines 884–894`). -/
noncomputable def superM2JmpConst (k : ℕ) (θ C_reg c_hi : ℝ) : ℝ :=
  2 * Real.sqrt c_hi * shishkinCoarseUpwindInfConst k θ C_reg

/-- Unfolded definition of `superM2JmpConst`. -/
theorem superM2JmpConst_def (k : ℕ) (θ C_reg c_hi : ℝ) :
    superM2JmpConst k θ C_reg c_hi =
      2 * Real.sqrt c_hi * shishkinCoarseUpwindInfConst k θ C_reg := by rfl

/-- Unified bound on the DDG diffusive jump-penalty term (`lines 884–894`):
when `β_{0,j} ≤ c_hi ε^{-1} N^{-r}` for `j < N / 2`,
`|ε ∑_{j=0}^N (β_{0,j} / Δh_j) [η]_j [ξ]_j| ≤ 2 √c_hi C_inf N^{-(k + r / 2)} ‖ξ‖_E`. -/
theorem abs_M2_jump_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {c_hi r : ℝ} (hc_hi : 0 ≤ c_hi)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ) ^ (-r))
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (ξ : ℝ → ℝ) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * nodeJump P η j * nodeJump P ξ j| ≤
      superM2JmpConst k θ C_reg c_hi * (N : ℝ) ^ (-((k : ℝ) + r / 2)) *
        ddgEnergyNorm P ε γ β0 ξ := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hθ0 : 0 < θ := by linarith
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hcont_w : ContinuousOn w (Set.Icc 0 1) :=
    (hdecomp.contDiff_smooth.continuous.add hdecomp.contDiff_layer.continuous).continuousOn.congr
      fun _ hx ↦ hdecomp.eq_add_on_Icc hx
  have hcd := decomp_add_contDiff hdecomp
  have hdec' := decomp_add_isShishkinDecomposition hdecomp
  have hInf_nn : 0 ≤ shishkinCoarseUpwindInfConst k θ C_reg := by
    rw [shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hjmp_ge : ∀ j : Fin (N + 1), N / 2 ≤ j.val → nodeJump P η j = 0 := fun j hj ↦ by
    have hneg : η = -(w - (compositeInterp P (N / 2) h1 h2 k θ w).1) := by ext x; simp [η]
    rw [hneg, nodeJump_neg P ((hasCellTraces_of_continuousOn_Icc P hcont_w).sub
      (hasCellTraces_dgSpace P _)) j,
      nodeJump_sub_compositeInterp_of_ge P (N / 2) h1 h2 hk θ hcont_w hj, neg_zero]
  have hjmp_lt : ∀ j : Fin (N / 2), |nodeJump P η ⟨j.val, by omega⟩| ≤
      2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) := fun j ↦ by
    let jc : Fin N := ⟨j.val, j.isLt.trans h2⟩
    have hR : |rightLim η (P.node ⟨j.val, by omega⟩)| ≤
        shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
      change |rightLim η (P.node jc.castSucc)| ≤ _
      have hcR : ContinuousOn (fun x ↦ (cellUpwindBiasedPoly Pc k θ (S + E) j).eval x - (S + E) x)
          (Set.Icc (P.node jc.castSucc) (P.node jc.succ)) :=
        ((cellUpwindBiasedPoly Pc k θ (S + E) j).continuous.sub hcd.continuous).continuousOn
      rw [rightLim_congr_Ioo (P.node_castSucc_lt_succ jc)
          (eqOn_eta_coarse_cell hN hEven hε hα hσ hτ hθ0 hdecomp j),
        rightLim_eq_of_continuousOn_Icc (P.node_castSucc_lt_succ jc) hcR, abs_sub_comm]
      exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
        hdec' j (by
          have hl := Pc.left_mem_closedCell j
          rwa [show Pc.node j.castSucc = P.node jc.castSucc from rfl] at hl)
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have h0 : (⟨j.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hj0
      rw [h0, nodeJump_zero]; rw [h0, P.node_zero_eq] at hR
      linarith [mul_nonneg hInf_nn (Real.rpow_nonneg hp.le (-((k : ℝ) + 1)))]
    · have hL : |leftLim η (P.node ⟨j.val, by omega⟩)| ≤
          shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
        let jL : Fin (N / 2) := ⟨j.val - 1, by omega⟩
        let jLc : Fin N := ⟨j.val - 1, by omega⟩
        have hsucc : P.node jLc.succ = P.node ⟨j.val, by omega⟩ :=
          congrArg P.node (Fin.ext (by simp [jLc, Fin.succ]; omega))
        have hlt : P.node jLc.castSucc < P.node ⟨j.val, by omega⟩ :=
          (P.node_castSucc_lt_succ jLc).trans_eq hsucc
        have heq_on := eqOn_eta_coarse_Ioo hN hEven hε hα hσ hτ hθ0 hdecomp
          (Nat.pos_of_ne_zero hj0) (le_of_lt j.isLt)
        have hcL : ContinuousOn
            (fun x ↦ (cellUpwindBiasedPoly Pc k θ (S + E) jL).eval x - (S + E) x)
            (Set.Icc (P.node jLc.castSucc) (P.node ⟨j.val, by omega⟩)) :=
          ((cellUpwindBiasedPoly Pc k θ (S + E) jL).continuous.sub hcd.continuous).continuousOn
        rw [leftLim_congr_Ioo hlt heq_on, leftLim_eq_of_continuousOn_Icc hlt hcL, abs_sub_comm]
        exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
          hdec' jL (by
            have hr := Pc.right_mem_closedCell jL
            rwa [show Pc.node jL.succ = P.node ⟨j.val, by omega⟩ by
              rw [Partition1D.coarseSubpartition_node]
              exact congrArg P.node (Fin.ext (by dsimp [jL, Fin.succ]; omega))] at hr)
      rw [nodeJump_interior P _ (Nat.pos_of_ne_zero hj0) (by dsimp; omega)]
      exact (abs_sub _ _).trans (by linarith)
  have hsplit : ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * nodeJump P η j * nodeJump P ξ j =
      ∑ j : Fin (N / 2), (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P η ⟨j.val, by omega⟩) *
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P ξ ⟨j.val, by omega⟩) := by
    let f_emb : Fin (N / 2) ↪ Fin (N + 1) :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : ∑ j : Fin (N + 1), (β0 j / P.minStep j) * nodeJump P η j * nodeJump P ξ j =
        ∑ i ∈ Finset.univ.map f_emb, (β0 i / P.minStep i) * nodeJump P η i * nodeJump P ξ i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hge : N / 2 ≤ i.val := by
          by_contra hlt; push Not at hlt
          exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hjmp_ge i hge, mul_zero, zero_mul]).symm
    rw [hsub, Finset.sum_map Finset.univ f_emb
        (fun i ↦ (β0 i / P.minStep i) * nodeJump P η i * nodeJump P ξ i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnn := mul_nonneg hε.le
      (div_nonneg (hβ0 ⟨j.val, by omega⟩) (P.minStep_nonneg ⟨j.val, by omega⟩))
    calc
      ε * ((β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) *
            nodeJump P η ⟨j.val, by omega⟩ * nodeJump P ξ ⟨j.val, by omega⟩)
        = (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
            (nodeJump P η ⟨j.val, by omega⟩ * nodeJump P ξ ⟨j.val, by omega⟩) := by ring
      _ = (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
            Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩))) *
            (nodeJump P η ⟨j.val, by omega⟩ * nodeJump P ξ ⟨j.val, by omega⟩) := by
          rw [Real.mul_self_sqrt hnn]
      _ = _ := by ring
  rw [hsplit]
  have hcs_abs : |∑ j : Fin (N / 2),
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P η ⟨j.val, by omega⟩) *
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P ξ ⟨j.val, by omega⟩)| ≤
      Real.sqrt (∑ j : Fin (N / 2),
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P η ⟨j.val, by omega⟩) ^ 2) *
      Real.sqrt (∑ j : Fin (N / 2),
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P ξ ⟨j.val, by omega⟩) ^ 2) := by
    have htri := (Finset.abs_sum_le_sum_abs (f := fun j : Fin (N / 2) ↦
      (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
        nodeJump P η ⟨j.val, by omega⟩) *
      (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
        nodeJump P ξ ⟨j.val, by omega⟩)) Finset.univ).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
    have hcs' := cs_finset_sum Finset.univ
      (fun j : Fin (N / 2) ↦
        |Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P η ⟨j.val, by omega⟩|)
      (fun j : Fin (N / 2) ↦
        |Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P ξ ⟨j.val, by omega⟩|)
    simpa only [sq_abs] using htri.trans hcs'
  have hη_sq : Real.sqrt (∑ j : Fin (N / 2),
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P η ⟨j.val, by omega⟩) ^ 2) ≤
      2 * Real.sqrt c_hi * shishkinCoarseUpwindInfConst k θ C_reg *
        (N : ℝ) ^ (-((k : ℝ) + r / 2)) := by
    have hterm_le : ∀ j : Fin (N / 2),
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P η ⟨j.val, by omega⟩) ^ 2 ≤
        4 * c_hi * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 *
          (N : ℝ) ^ (-(2 * ((k : ℝ) + r / 2) + 1)) := fun j ↦ by
      have hnn := mul_nonneg hε.le
        (div_nonneg (hβ0 ⟨j.val, by omega⟩) (P.minStep_nonneg ⟨j.val, by omega⟩))
      have hsq_eq : (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
            nodeJump P η ⟨j.val, by omega⟩) ^ 2 =
          ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) *
            (nodeJump P η ⟨j.val, by omega⟩) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnn]
      have hmin_ge : 1 / (N : ℝ) ≤ P.minStep ⟨j.val, by omega⟩ := by
        rw [shishkinMesh_minStep_of_lt_half hN hEven hε hα hσ hτ j.isLt]
        exact div_le_div_of_nonneg_right (by linarith) hp.le
      have hmin_inv : (P.minStep ⟨j.val, by omega⟩)⁻¹ ≤ (N : ℝ) :=
        inv_le_of_inv_le₀ hp (by simpa [one_div] using hmin_ge)
      have hβ_bound : ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) ≤
          c_hi * (N : ℝ) ^ (1 - r) := by
        rw [div_eq_mul_inv]
        have hmul := mul_le_mul (hβ0_hi j) hmin_inv
          (inv_nonneg.mpr (P.minStep_nonneg ⟨j.val, by omega⟩)) (by positivity)
        have hbm : ε * (β0 ⟨j.val, by omega⟩ * (P.minStep ⟨j.val, by omega⟩)⁻¹) ≤
            ε * (c_hi * ε⁻¹ * (N : ℝ) ^ (-r) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul hε.le
        have hNr : (N : ℝ) ^ (-r) * (N : ℝ) = (N : ℝ) ^ (1 - r) := by
          nth_rw 2 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hp]; congr 1; ring
        refine hbm.trans_eq ?_
        rw [show ε * (c_hi * ε⁻¹ * (N : ℝ) ^ (-r) * (N : ℝ)) =
            (ε * ε⁻¹) * c_hi * ((N : ℝ) ^ (-r) * (N : ℝ)) by ring,
          mul_inv_cancel₀ hε.ne', one_mul, hNr]
      have hj_sq : (nodeJump P η ⟨j.val, by omega⟩) ^ 2 ≤
          4 * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 *
            (N : ℝ) ^ (-2 * ((k : ℝ) + 1)) := by
        rw [← sq_abs (nodeJump P η ⟨j.val, by omega⟩)]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hjmp_lt j) 2).trans_eq ?_
        have hNp : ((N : ℝ) ^ (-((k : ℝ) + 1))) ^ 2 = (N : ℝ) ^ (-2 * ((k : ℝ) + 1)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hp.le]; congr 1; ring
        rw [mul_pow, mul_pow, hNp]; ring
      have hpow_comb : (N : ℝ) ^ (1 - r) * (N : ℝ) ^ (-2 * ((k : ℝ) + 1)) =
          (N : ℝ) ^ (-(2 * ((k : ℝ) + r / 2) + 1)) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      have hmul_c : c_hi * (N : ℝ) ^ (1 - r) *
            (4 * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 * (N : ℝ) ^ (-2 * ((k : ℝ) + 1))) =
          4 * c_hi * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 *
            (N : ℝ) ^ (-(2 * ((k : ℝ) + r / 2) + 1)) := by
        calc
          c_hi * (N : ℝ) ^ (1 - r) *
              (4 * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 * (N : ℝ) ^ (-2 * ((k : ℝ) + 1)))
            = 4 * c_hi * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 *
                ((N : ℝ) ^ (1 - r) * (N : ℝ) ^ (-2 * ((k : ℝ) + 1))) := by ring
          _ = _ := by rw [hpow_comb]
      rw [hsq_eq]
      exact (mul_le_mul hβ_bound hj_sq (sq_nonneg _) (by positivity)).trans_eq hmul_c
    have hsum_bd : ∑ j : Fin (N / 2),
          (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
            nodeJump P η ⟨j.val, by omega⟩) ^ 2 ≤
        (N : ℝ) * (4 * c_hi * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 *
          (N : ℝ) ^ (-(2 * ((k : ℝ) + r / 2) + 1))) := by
      have hcard_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have hsum_le : ∑ j : Fin (N / 2),
          (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
            nodeJump P η ⟨j.val, by omega⟩) ^ 2 ≤
        (2 * Real.sqrt c_hi * shishkinCoarseUpwindInfConst k θ C_reg *
          (N : ℝ) ^ (-((k : ℝ) + r / 2))) ^ 2 := by
      have hN_id : (N : ℝ) * (N : ℝ) ^ (-(2 * ((k : ℝ) + r / 2) + 1)) =
          ((N : ℝ) ^ (-((k : ℝ) + r / 2))) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hp.le]
        nth_rw 1 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hp]; congr 1; ring
      refine hsum_bd.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc_hi]
      calc
        (N : ℝ) * (4 * c_hi * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 *
            (N : ℝ) ^ (-(2 * ((k : ℝ) + r / 2) + 1)))
          = 4 * c_hi * shishkinCoarseUpwindInfConst k θ C_reg ^ 2 *
              ((N : ℝ) * (N : ℝ) ^ (-(2 * ((k : ℝ) + r / 2) + 1))) := by ring
        _ = (2 ^ 2 * c_hi * shishkinCoarseUpwindInfConst k θ C_reg ^ 2) *
              ((N : ℝ) ^ (-((k : ℝ) + r / 2))) ^ 2 := by rw [hN_id]; ring
        _ = _ := by ring
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))
  have hξ_sq : Real.sqrt (∑ j : Fin (N / 2),
        (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
          nodeJump P ξ ⟨j.val, by omega⟩) ^ 2) ≤
      ddgEnergyNorm P ε γ β0 ξ := by
    let f_emb : Fin (N / 2) ↪ Fin (N + 1) :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hle_univ : ∑ j : Fin (N / 2),
          (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
            nodeJump P ξ ⟨j.val, by omega⟩) ^ 2 ≤
        ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * (nodeJump P ξ j) ^ 2 := by
      have hEq : ∑ j : Fin (N / 2),
            (Real.sqrt (ε * (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩)) *
              nodeJump P ξ ⟨j.val, by omega⟩) ^ 2 =
          ∑ i ∈ Finset.univ.map f_emb,
            ε * ((β0 i / P.minStep i) * (nodeJump P ξ i) ^ 2) := by
        rw [Finset.sum_map Finset.univ f_emb
          (fun i ↦ ε * ((β0 i / P.minStep i) * (nodeJump P ξ i) ^ 2))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnn := mul_nonneg hε.le
          (div_nonneg (hβ0 ⟨j.val, by omega⟩) (P.minStep_nonneg ⟨j.val, by omega⟩))
        have hf_j : f_emb j = ⟨j.val, by omega⟩ := rfl
        rw [mul_pow, Real.sq_sqrt hnn, hf_j]; ring
      rw [hEq, Finset.mul_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
        mul_nonneg hε.le (mul_nonneg (div_nonneg (hβ0 i) (P.minStep_nonneg i)) (sq_nonneg _))
    exact (Real.sqrt_le_sqrt hle_univ).trans (sqrt_eps_sum_jump_le_ddgEnergyNorm P hε.le hγ ξ)
  rw [superM2JmpConst_def]
  exact hcs_abs.trans (mul_le_mul hη_sq hξ_sq (Real.sqrt_nonneg _) (by positivity))

end JumpPenaltyTerm

/-! ### 3. Pointwise Derivative Average Bounds and Fine-Mesh Sum Estimate -/

section AvgDerivPointwiseAndFine

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Coarse-node pointwise average bound `|{η'}_j| ≤ C (2 N^{-k} + ε^{-1} N^{-σ})`
for `j < N / 2`. -/
theorem coarse_deriv_inf_bound (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    {j : Fin (N + 1)} (hj : j.val < N / 2) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |nodeAvg P (deriv η) j| ≤
      shishkinCoarseUpwindDerivConst k θ C_reg *
        (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hθ0 : 0 < θ := by linarith
  have hcd := decomp_add_contDiff hdecomp; have hdec' := decomp_add_isShishkinDecomposition hdecomp
  have hCD_nn : 0 ≤ shishkinCoarseUpwindDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindDerivConst_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def]
    have hC0 : 0 ≤ C_reg :=
      (abs_nonneg _).trans
        (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hpow_le : (N : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
  have hR_bd : ∀ i : Fin (N / 2),
      |rightLim (deriv η) (P.node ⟨i.val, by omega⟩)| ≤
        shishkinCoarseUpwindDerivConst k θ C_reg *
          (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) := fun i ↦ by
    let ic : Fin N := ⟨i.val, i.isLt.trans h2⟩
    change |rightLim (deriv η) (P.node ic.castSucc)| ≤ _
    rw [rightLim_deriv_sub_poly_eq (P.node_castSucc_lt_succ ic) (hcd.of_le (by simp)) _
        (eqOn_eta_coarse_cell hN hEven hε hα hσ hτ hθ0 hdecomp i), abs_sub_comm]
    have hle := abs_deriv_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hk
      hθ₁ hθ₂ (hcd.of_le (by simp)) hdec' i (by
        have hl := Pc.left_mem_closedCell i
        rwa [show Pc.node i.castSucc = P.node ic.castSucc from rfl] at hl)
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) hCD_nn)
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · have h0 : j = 0 := Fin.ext hj0
    rw [h0, nodeAvg_zero, ← P.node_zero_eq]
    exact hR_bd ⟨0, h1⟩
  · have hp0 : 0 < j.val := Nat.pos_of_ne_zero hj0
    rw [nodeAvg_interior P _ hp0 (by omega)]
    let jL : Fin (N / 2) := ⟨j.val - 1, by omega⟩
    let jLc : Fin N := ⟨j.val - 1, by omega⟩
    have hsucc : P.node jLc.succ = P.node j :=
      congrArg P.node (Fin.ext (by simp [jLc, Fin.succ]; omega))
    have hlt : P.node jLc.castSucc < P.node j := (P.node_castSucc_lt_succ jLc).trans_eq hsucc
    have heq_on := eqOn_eta_coarse_Ioo hN hEven hε hα hσ hτ hθ0 hdecomp hp0 (le_of_lt hj)
    have hL : |leftLim (deriv η) (P.node j)| ≤
        shishkinCoarseUpwindDerivConst k θ C_reg *
          (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) := by
      rw [leftLim_deriv_sub_poly_eq hlt (hcd.of_le (by simp)) _ heq_on, abs_sub_comm]
      have hle := abs_deriv_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hk
        hθ₁ hθ₂ (hcd.of_le (by simp)) hdec' jL (by
          have hr := Pc.right_mem_closedCell jL
          rwa [show Pc.node jL.succ = P.node j by
            rw [Partition1D.coarseSubpartition_node]
            exact congrArg P.node (Fin.ext (by dsimp [jL, Fin.succ]; omega))] at hr)
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) hCD_nn)
    have hR := hR_bd ⟨j.val, hj⟩
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith [abs_add_le (rightLim (deriv η) (P.node j)) (leftLim (deriv η) (P.node j))]

/-- Fine-node pointwise average bound `|{η'}_j| ≤ C ε^{-1} (N^{-1} ln N)^k`
for `N / 2 < j`. -/
theorem fine_deriv_inf_bound (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    {j : Fin (N + 1)} (hj : N / 2 < j.val) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |nodeAvg P (deriv η) j| ≤
      shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k := by
  intro P η
  have hcd := decomp_add_contDiff hdecomp; have hdec' := decomp_add_isShishkinDecomposition hdecomp
  have hw1 : ContDiff ℝ 1 (S + E) := hcd.of_le (by simp)
  have hL : |leftLim (deriv η) (P.node j)| ≤
      shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k := by
    let jL : Fin (N - N / 2) := ⟨j.val - 1 - N / 2, by omega⟩
    let jLc : Fin N := ⟨j.val - 1, by omega⟩
    have hsucc : P.node jLc.succ = P.node j :=
      congrArg P.node (Fin.ext (by simp [jLc, Fin.succ]; omega))
    have hlt : P.node jLc.castSucc < P.node j := (P.node_castSucc_lt_succ jLc).trans_eq hsucc
    have heq_on : Set.EqOn η
        (fun x ↦ (cellGaussLobattoPoly P k (S + E) jLc).eval x - (S + E) x)
        (Set.Ioo (P.node jLc.castSucc) (P.node j)) := fun x hx ↦ by
      have hidx : (⟨N / 2 + jL.val, by omega⟩ : Fin N) = jLc := Fin.ext (by dsimp [jL, jLc]; omega)
      have hxCell : x ∈ P.cell ⟨N / 2 + jL.val, by omega⟩ := by
        rw [hidx, Partition1D.cell_def, hsucc]; exact hx
      have he := eqOn_eta_fine_cell (θ := θ) hN hEven hε hα hσ hτ hdecomp jL hxCell
      change η x = (cellGaussLobattoPoly P k (S + E) ⟨N / 2 + jL.val, by omega⟩).eval x -
        (S + E) x at he
      rwa [hidx] at he
    rw [leftLim_deriv_sub_poly_eq hlt hw1 _ heq_on, abs_sub_comm]
    exact abs_deriv_sub_cellGaussLobattoPoly_shishkin_fine_le hN hEven hε hα hσ hτ hk hw1 hdec'
      (j := jLc) (by dsimp [jLc]; omega) (by rw [← hsucc]; exact P.right_mem_closedCell jLc)
  rcases eq_or_ne j.val N with hjN | hjN
  · have hlast : j = Fin.last N := Fin.ext hjN
    rw [hlast, nodeAvg_last, ← P.node_last_eq]
    simpa only [← hlast] using hL
  · have hR : |rightLim (deriv η) (P.node j)| ≤
        shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k := by
      let jR : Fin (N - N / 2) := ⟨j.val - N / 2, by omega⟩
      let jRc : Fin N := ⟨j.val, by omega⟩
      have hidx : (⟨N / 2 + jR.val, by omega⟩ : Fin N) = jRc := Fin.ext (by dsimp [jR, jRc]; omega)
      change |rightLim (deriv η) (P.node jRc.castSucc)| ≤ _
      have heq_on : Set.EqOn η
          (fun x ↦ (cellGaussLobattoPoly P k (S + E) jRc).eval x - (S + E) x)
          (Set.Ioo (P.node jRc.castSucc) (P.node jRc.succ)) := fun x hx ↦ by
        have hxCell : x ∈ P.cell ⟨N / 2 + jR.val, by omega⟩ := by
          rw [hidx, Partition1D.cell_def]; exact hx
        have he := eqOn_eta_fine_cell (θ := θ) hN hEven hε hα hσ hτ hdecomp jR hxCell
        change η x = (cellGaussLobattoPoly P k (S + E) ⟨N / 2 + jR.val, by omega⟩).eval x -
          (S + E) x at he
        rwa [hidx] at he
      rw [rightLim_deriv_sub_poly_eq (P.node_castSucc_lt_succ jRc) hw1 _ heq_on, abs_sub_comm]
      exact abs_deriv_sub_cellGaussLobattoPoly_shishkin_fine_le hN hEven hε hα hσ hτ hk hw1 hdec'
        (j := jRc) (by dsimp [jRc]; omega) (P.left_mem_closedCell jRc)
    rw [nodeAvg_interior P _ (by omega) (by omega), abs_div,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith [abs_add_le (rightLim (deriv η) (P.node j)) (leftLim (deriv η) (P.node j))]

/-- Transition-node first-derivative average bound `|{η'}_{N/2}|` (`lines 923–932`). -/
theorem mid_deriv_avg_bound (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |nodeAvg P (deriv η) ⟨N / 2, by omega⟩| ≤
      (1 / 2 : ℝ) * (shishkinCoarseUpwindDerivConst k θ C_reg *
          (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) +
        shishkinTransDerivInfConst k α σ C_reg *
          (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k +
            ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ))) := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hθ0 : 0 < θ := by linarith
  have hcd := decomp_add_contDiff hdecomp; have hdec' := decomp_add_isShishkinDecomposition hdecomp
  have hw1 : ContDiff ℝ 1 (S + E) := hcd.of_le (by simp)
  have hCD_nn : 0 ≤ shishkinCoarseUpwindDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindDerivConst_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def]
    have hC0 : 0 ≤ C_reg :=
      (abs_nonneg _).trans
        (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  let jMid : Fin (N + 1) := ⟨N / 2, by omega⟩
  let jRc : Fin N := ⟨N / 2, h2⟩
  let jL : Fin (N / 2) := ⟨N / 2 - 1, by omega⟩
  let jLc : Fin N := ⟨N / 2 - 1, by omega⟩
  have hR : |rightLim (deriv η) (P.node jMid)| ≤
      shishkinTransDerivInfConst k α σ C_reg *
        (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k +
          ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)) := by
    change |rightLim (deriv η) (P.node jRc.castSucc)| ≤ _
    have heq_on : Set.EqOn η
        (fun x ↦ (cellGaussLobattoPoly P k (S + E) jRc).eval x - (S + E) x)
        (Set.Ioo (P.node jRc.castSucc) (P.node jRc.succ)) := fun x hx ↦ by
      have hxCell : x ∈ P.cell ⟨N / 2 + 0, by omega⟩ := by
        rw [Partition1D.cell_def]; exact hx
      exact eqOn_eta_fine_cell (θ := θ) hN hEven hε hα hσ hτ hdecomp ⟨0, by omega⟩ hxCell
    rw [rightLim_deriv_sub_poly_eq (P.node_castSucc_lt_succ jRc) hw1 _ heq_on, abs_sub_comm]
    exact abs_deriv_sub_cellGaussLobattoPoly_shishkin_trans_le hN hEven hε hα hσ hτ hk hdec'
      (P.left_mem_closedCell jRc)
  have hL : |leftLim (deriv η) (P.node jMid)| ≤
      shishkinCoarseUpwindDerivConst k θ C_reg *
        (2 * (N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ)) := by
    have hsucc : P.node jLc.succ = P.node jMid :=
      congrArg P.node (Fin.ext (by simp [jLc, jMid, Fin.succ]; omega))
    have hlt : P.node jLc.castSucc < P.node jMid := (P.node_castSucc_lt_succ jLc).trans_eq hsucc
    have heq_on := eqOn_eta_coarse_Ioo hN hEven hε hα hσ hτ hθ0 hdecomp
      (show 0 < N / 2 by omega) le_rfl
    rw [leftLim_deriv_sub_poly_eq hlt hw1 _ heq_on, abs_sub_comm]
    have hle := abs_deriv_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hk
      hθ₁ hθ₂ hw1 hdec' jL (by
        have hr := Pc.right_mem_closedCell jL
        rwa [show Pc.node jL.succ = P.node jMid by
          rw [Partition1D.coarseSubpartition_node]
          exact congrArg P.node (Fin.ext (by dsimp [jL, jMid, Fin.succ]; omega))] at hr)
    have hpow_le : (N : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) hCD_nn)
  rw [nodeAvg_interior P _ (by dsimp [jMid]; omega) (by dsimp [jMid]; omega),
    abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith [abs_add_le (rightLim (deriv η) (P.node jMid)) (leftLim (deriv η) (P.node jMid))]

/-- Unified fine-mesh first-derivative average bound on `N / 2 < j` when
`β_{0,j} ≥ c_lo_f N^{s_exp}` for `s_exp ∈ {1, 2}`:
bounded by `√(2 σ / (α c_lo_f)) C_inf' (N⁻¹ ln N)^{k + s_exp / 2} ‖ξ‖_E`. -/
theorem abs_eps_sum_fine_nodeAvg_deriv_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k)
    {c_lo_f s_exp : ℝ} (hc_f : 0 < c_lo_f) (hs_exp : s_exp = 1 ∨ s_exp = 2)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_fine : ∀ j : Fin (N + 1), N / 2 < j.val → c_lo_f * (N : ℝ) ^ s_exp ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) (ξ : ℝ → ℝ) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    let sFine := Finset.univ.filter (fun j : Fin (N + 1) ↦ N / 2 < j.val)
    |ε * ∑ j ∈ sFine, nodeAvg P (deriv η) j * nodeJump P ξ j| ≤
      Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + s_exp / 2) *
        ddgEnergyNorm P ε γ β0 ξ := by
  intro P η sFine
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 1 < Real.log (N : ℝ) := one_lt_log_of_four_le hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hlog.le
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  have hFI_nn : 0 ≤ shishkinFineDerivInfConst k α σ C_reg := by
    rw [shishkinFineDerivInfConst_def]; have := (gaussLobattoErrInfConst1_pos hk).le; positivity
  let B := shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k
  let W := (2 * σ / (α * c_lo_f)) * ε ^ 2 * (N : ℝ) ^ (-(s_exp + 1)) * Real.log (N : ℝ)
  have hB : 0 ≤ B := by
    have := pow_nonneg (inv_mul_log_pos_of_four_le hN).le k; positivity
  have hW : 0 ≤ W := by positivity
  have hβ_pos : ∀ j ∈ sFine, 0 < β0 j := fun j hj ↦ by
    simp only [sFine, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact lt_of_lt_of_le (by positivity) (hβ0_fine j hj)
  have hstep : ∀ j ∈ sFine, ε * P.minStep j / β0 j ≤ W := fun j hj ↦ by
    simp only [sFine, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [shishkinMesh_minStep_of_gt_half hN hEven hε hα hσ hτ hj, shishkinTau_def]
    have hdiv := div_le_div_of_nonneg_left (a := ε * (2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ)))
      (by positivity) (by positivity) (hβ0_fine j hj)
    refine hdiv.trans_eq ?_
    have hNs : (N : ℝ) ^ (-(s_exp + 1)) = ((N : ℝ) * (N : ℝ) ^ s_exp)⁻¹ := by
      rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one,
        mul_comm ((N : ℝ) ^ s_exp) (N : ℝ)]
    dsimp [W]; rw [hNs]; ring
  have hw_bd : ∀ j ∈ sFine, |nodeAvg P (deriv η) j| ≤ B := fun j hj ↦ by
    simp only [sFine, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact fine_deriv_inf_bound hN hEven hε hα hσ hτ hk hdecomp hj
  have hcs := abs_eps_sum_mul_nodeJump_le P hε hγ β0 hβ0 sFine hβ_pos
    (fun j ↦ nodeAvg P (deriv η) j) (W := W) (B := B) hW hB hw_bd hstep ξ
  have hcard_bd : Real.sqrt ((sFine.card : ℝ) * W) * B ≤
      Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + s_exp / 2) := by
    have hsw : (sFine.card : ℝ) * W ≤
        (2 * σ / (α * c_lo_f)) * ε ^ 2 * (N : ℝ) ^ (-s_exp) * Real.log (N : ℝ) := by
      have hcard := mul_le_mul_of_nonneg_right (card_filter_gt_half_le (N := N)) hW
      refine hcard.trans_eq ?_
      have hNs : (N : ℝ) * (N : ℝ) ^ (-(s_exp + 1)) = (N : ℝ) ^ (-s_exp) := by
        nth_rw 1 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hp]; congr 1; ring
      dsimp [W]
      calc
        (N : ℝ) * ((2 * σ / (α * c_lo_f)) * ε ^ 2 * (N : ℝ) ^ (-(s_exp + 1)) * Real.log (N : ℝ))
          = (2 * σ / (α * c_lo_f)) * ε ^ 2 * ((N : ℝ) * (N : ℝ) ^ (-(s_exp + 1))) *
              Real.log (N : ℝ) := by ring
        _ = _ := by rw [hNs]
    have hsqrt_le : Real.sqrt ((sFine.card : ℝ) * W) ≤
        Real.sqrt (2 * σ / (α * c_lo_f)) * ε * (N : ℝ) ^ (-(s_exp / 2)) *
          Real.sqrt (Real.log (N : ℝ)) := by
      refine (Real.sqrt_le_sqrt hsw).trans_eq ?_
      have hNsq : (N : ℝ) ^ (-s_exp) = ((N : ℝ) ^ (-(s_exp / 2))) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hp.le]; congr 1; ring
      rw [hNsq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le, Real.sqrt_sq (Real.rpow_nonneg hp.le _)]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le hB
    have hlog_bd : Real.sqrt (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ (s_exp / 2) := by
      rw [Real.sqrt_eq_rpow]
      rcases hs_exp with rfl | rfl
      · exact le_rfl
      · exact Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num)
    have hpow_comb : (N : ℝ) ^ (-(s_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k ≤
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + s_exp / 2) := by
      have hLpos := inv_mul_log_pos_of_four_le hN
      have h1 : (N : ℝ) ^ (-(s_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) ≤
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (s_exp / 2) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hp.le) hlog_nn, Real.rpow_neg hp.le, Real.inv_rpow hp.le]
        exact mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      calc
        (N : ℝ) ^ (-(s_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k
          ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (s_exp / 2) *
              ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k : ℝ) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hLpos.le k)
        _ = ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + s_exp / 2) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
    have hprod_eq : Real.sqrt (2 * σ / (α * c_lo_f)) * ε * (N : ℝ) ^ (-(s_exp / 2)) *
          Real.sqrt (Real.log (N : ℝ)) * B =
        Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg *
          ((N : ℝ) ^ (-(s_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k) := by
      dsimp [B]
      calc
        Real.sqrt (2 * σ / (α * c_lo_f)) * ε * (N : ℝ) ^ (-(s_exp / 2)) *
            Real.sqrt (Real.log (N : ℝ)) *
            (shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k)
          = Real.sqrt (2 * σ / (α * c_lo_f)) * shishkinFineDerivInfConst k α σ C_reg *
              (ε * ε⁻¹) *
              ((N : ℝ) ^ (-(s_exp / 2)) * Real.sqrt (Real.log (N : ℝ)) *
                ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hε.ne', mul_one]
    rw [hprod_eq] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hpow_comb (by positivity))
  exact hcs.trans (mul_le_mul_of_nonneg_right hcard_bd (ddgEnergyNorm_nonneg P ε γ β0 ξ))

end AvgDerivPointwiseAndFine

end Papers.arxiv_2402_08912

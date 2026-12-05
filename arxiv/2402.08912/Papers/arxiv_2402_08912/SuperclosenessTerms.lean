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

public import Papers.arxiv_2402_08912.FluxAdmissibility
public import Papers.arxiv_2402_08912.InterpolationError

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Section 5 Supercloseness Decomposition and Bounds for `ℳ_1`, `ℳ_3`, `ℳ_4`, `ℳ_5`, `ℳ_6`

Six-term bilinear-form splitting `\eqref{eq:chi DG}` for `η = π w - w` and `ξ ∈ V_h^k`, together
with sharp unified estimates for the diffusive volume term `ℳ_1`, symmetry jump term `ℳ_3`,
convection volume term `ℳ_4`, vanishing upwind-flux term `ℳ_5 = 0`, and reaction term `ℳ_6`
in `arXiv:2402.08912v1` under standard Lean axioms.

## Main declarations
- Six-term splitting: `ddgBilin_eta_eq_M1_to_M6`.
- Energy-norm dominance helpers: `sqrt_eps_sum_deriv_le_ddgEnergyNorm`,
  `sqrt_sum_l2_le_ddgEnergyNorm`, `sqrt_eps_sum_jump_le_ddgEnergyNorm`.
- Term bounds: `abs_M1_le`, `abs_M3_le`, `abs_M4_le`, `M5_eq_zero`, `abs_M6_le`.

## Source correspondence
Section 5 (`\eqref{eq:chi DG}`–`\eqref{eq:mr I}`, `\eqref{eq:chi'(x_i)[eta(x_i)]}`,
`\eqref{eq:V VI }`, `\eqref{eq:VII VIII }`, lines 823–858 and 1008–1103).

## Formalization Notes
None. -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Energy-Norm Dominance Helpers and Six-Term Splitting `\eqref{eq:chi DG}` -/

section EnergyHelpers

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Diffusive `H^1` seminorm is bounded by the full DDG energy norm. -/
theorem sqrt_eps_sum_deriv_le_ddgEnergyNorm {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ}
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hβ0 : ∀ j, 0 ≤ β0 j) (v : ℝ → ℝ) :
    Real.sqrt (ε * ∑ j : Fin N, cellNormSq P j (deriv v)) ≤ ddgEnergyNorm P ε γ β0 v := by
  rw [ddgEnergyNorm_def, ddgEnergyNormSq_def]
  exact Real.sqrt_le_sqrt <| le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg le_rfl
      (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _)))
    (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (hβ0 j) (P.minStep_nonneg j)) (sq_nonneg _)))

/-- Global `L^2` norm is bounded by `(√γ)⁻¹` times the full DDG energy norm (`0 < γ`). -/
theorem sqrt_sum_l2_le_ddgEnergyNorm {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ}
    (hε : 0 ≤ ε) (hγ : 0 < γ) (hβ0 : ∀ j, 0 ≤ β0 j) (v : ℝ → ℝ) :
    Real.sqrt (∑ j : Fin N, cellNormSq P j v) ≤ (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 v := by
  have hγ_le : γ * ∑ j : Fin N, cellNormSq P j v ≤ ddgEnergyNormSq P ε γ β0 v := by
    rw [ddgEnergyNormSq_def]
    exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_left
        (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _)))
      (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (div_nonneg (hβ0 j) (P.minStep_nonneg j)) (sq_nonneg _)))
  have hrt := Real.sqrt_le_sqrt hγ_le
  rw [Real.sqrt_mul hγ.le, ← ddgEnergyNorm_def] at hrt
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hγ)).mpr hrt

/-- Weighted jump seminorm is bounded by the full DDG energy norm. -/
theorem sqrt_eps_sum_jump_le_ddgEnergyNorm {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ}
    (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (v : ℝ → ℝ) :
    Real.sqrt (ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * (nodeJump P v j) ^ 2) ≤
      ddgEnergyNorm P ε γ β0 v := by
  rw [ddgEnergyNorm_def, ddgEnergyNormSq_def]
  exact Real.sqrt_le_sqrt <| le_add_of_nonneg_left <| add_nonneg
    (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))
    (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))

/-- Six-term decomposition `\eqref{eq:chi DG}` of `ddgBilin P ε aFn bFn β0 β1 θ η ξ.1`. -/
theorem ddgBilin_eta_eq_M1_to_M6 {k : ℕ} (ε : ℝ) {aFn bFn : ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b)) (hb : ContinuousOn bFn (Set.Icc a b))
    (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ) {η : ℝ → ℝ}
    (hη : MemLp η 2 (volume.restrict (Set.Ioo a b))) (ξ : dgSpace P k) :
    ddgBilin P ε aFn bFn β0 β1 θ η ξ.1 =
      (∑ j : Fin N, ε * cellInner P j (deriv η) (deriv ξ.1)) +
      (ε * ∑ j : Fin (N + 1), ddgDiffusiveFlux P β0 β1 η j * nodeJump P ξ.1 j) +
      (ε * ∑ j : Fin (N + 1), nodeJump P η j * nodeAvg P (deriv ξ.1) j) +
      (-(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * η x) (deriv ξ.1))) +
      (-(∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ η j * nodeJump P ξ.1 j)) +
      (∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * η x) ξ.1) := by
  have hξ_lp : MemLp ξ.1 2 (volume.restrict (Set.Ioo a b)) := memLp_dgSpace P ξ
  rw [ddgBilin_def, add_assoc, ddgB2_add_ddgB3_eq_of_memLp P ha hb θ hη hξ_lp, ddgB1_def,
    Finset.sum_add_distrib, mul_add]
  ring

end EnergyHelpers

/-! ### 2. Private Utilities and Bounds for `ℳ_1`, `ℳ_3`, `ℳ_4`, `ℳ_5`, `ℳ_6` -/

private lemma cs_fin_sum {M : ℕ} (a b : Fin M → ℝ) :
    ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) :=
  (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ a b)).trans_eq
    (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)

private lemma memLp_cell_aux {c d : ℝ} {M : ℕ} (Q : Partition1D c d M) (j : Fin M) {u v : ℝ → ℝ}
    (hv : ContinuousOn v (Q.closedCell j)) (huv : Set.EqOn u v (Q.cell j)) :
    MemLp u 2 (volume.restrict (Q.cell j)) :=
  (hv.memLp_restrict_of_subset_isCompact (Q.isCompact_closedCell j) (Q.measurableSet_cell j)
    (Q.cell_subset_closedCell j) 2).ae_eq
    (ae_restrict_of_forall_mem (Q.measurableSet_cell j) fun _ hx ↦ (huv hx).symm)

private lemma eqOn_deriv_dgCellPoly {a b : ℝ} {N k : ℕ} (P : Partition1D a b N) (ξ : dgSpace P k)
    (j : Fin N) : Set.EqOn (deriv ξ.1) (fun x ↦ (dgCellPoly P ξ j).derivative.eval x) (P.cell j) :=
  (eqOn_deriv_of_eqOn_Ioo (eqOn_dgCellPoly_cell P ξ j)).trans fun _ _ ↦ (dgCellPoly P ξ j).deriv

private lemma memLp_deriv_dg {a b : ℝ} {N k : ℕ} (P : Partition1D a b N) (ξ : dgSpace P k)
    (j : Fin N) : MemLp (deriv ξ.1) 2 (volume.restrict (P.cell j)) :=
  memLp_cell_aux P j (dgCellPoly P ξ j).derivative.continuous.continuousOn
    (eqOn_deriv_dgCellPoly P ξ j)

private lemma memLp_dg_cell {a b : ℝ} {N k : ℕ} (P : Partition1D a b N) (ξ : dgSpace P k)
    (j : Fin N) : MemLp ξ.1 2 (volume.restrict (P.cell j)) :=
  memLp_cell_aux P j (dgCellPoly P ξ j).continuous.continuousOn (eqOn_dgCellPoly_cell P ξ j)

private lemma decomp_C_nonneg {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ} {C_reg : ℝ}
    (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) : 0 ≤ C_reg :=
  (abs_nonneg _).trans (h.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)

private lemma decomp_continuousOn_w {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ} {C_reg : ℝ}
    (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) : ContinuousOn w (Set.Icc 0 1) :=
  (h.contDiff_smooth.continuous.add h.contDiff_layer.continuous).continuousOn.congr
    fun _ hx ↦ h.eq_add_on_Icc hx

private lemma coarseUpwindInf_nonneg (k : ℕ) {θ C_reg : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC0 : 0 ≤ C_reg) : 0 ≤ shishkinCoarseUpwindInfConst k θ C_reg := by
  rw [shishkinCoarseUpwindInfConst_def]
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity

private lemma fineL2Const_nonneg {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hσ : 0 < σ)
    (hC0 : 0 ≤ C_reg) : 0 ≤ shishkinFineL2Const k α σ C_reg := by
  rw [shishkinFineL2Const_def]
  have := (gaussLobattoErrInfConst0_pos hk).le
  have := (gaussLobattoErrL2Const0_pos hk).le; positivity

section SuperTermBounds

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Explicit constant for the coarse-plus-fine `ℳ_1` bound (`\eqref{eq:mr I}`). -/
noncomputable def superM1Const (k : ℕ) (α σ θ C_reg C_ε : ℝ) : ℝ :=
  shishkinCoarseUpwindH1Const k α θ C_reg + shishkinFineDiffSuperConst k α σ C_reg C_ε

/-- Unfolded definition of `superM1Const`. -/
theorem superM1Const_def (k : ℕ) (α σ θ C_reg C_ε : ℝ) :
    superM1Const k α σ θ C_reg C_ε =
      shishkinCoarseUpwindH1Const k α θ C_reg + shishkinFineDiffSuperConst k α σ C_reg C_ε := by
  rfl

/-- Bound on `ℳ_1` (`\eqref{eq:mr I}`, lines 834–858):
`|∑_{j=1}^N ε (η', ξ')_{I_j}| ≤ C (√ε N^{-k} + N^{-σ} + √ε N^{1 - σ} + (N⁻¹ ln N)^{k + 1}) ‖ξ‖_E`.
-/
theorem abs_M1_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (β0 : Fin (N + 1) → ℝ)
    (hβ0 : ∀ j, 0 ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg)
    (ξ : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |∑ j : Fin N, ε * cellInner P j (deriv η) (deriv ξ.1)| ≤
      superM1Const k α σ θ C_reg C_ε *
        (Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
          Real.sqrt ε * (N : ℝ) ^ (1 - σ) + ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1)) *
        ddgEnergyNorm P ε γ β0 ξ.1 := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hdec1 : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg :=
    hdecomp.mono hε (Nat.le_succ (k + 1)) le_rfl
  have hC0 : 0 ≤ C_reg :=
    (abs_nonneg _).trans (hdecomp.abs_iteratedDeriv_smooth_le (Nat.zero_le _) ⟨le_rfl, zero_le_one⟩)
  rw [Partition1D.sum_cells_split (N / 2) h2]
  have hcoarse : |∑ j : Fin (N / 2), ε * cellInner P ⟨j.val, j.isLt.trans h2⟩ (deriv η)
        (deriv ξ.1)| ≤
      shishkinCoarseUpwindH1Const k α θ C_reg *
        (Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
          Real.sqrt ε * (N : ℝ) ^ (1 - σ)) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hdη_eq : ∀ j : Fin (N / 2),
        cellNormSq P ⟨j.val, j.isLt.trans h2⟩ (deriv η) =
          cellNormSq Pc j (deriv (w - (compositeInterp P (N / 2) h1 h2 k θ w).1)) := fun j ↦ by
      have hneg : deriv η = -deriv (w - (compositeInterp P (N / 2) h1 h2 k θ w).1) := by
        have : η = -(w - (compositeInterp P (N / 2) h1 h2 k θ w).1) := by ext x; simp [η]
        rw [this]; ext x; exact deriv.neg
      rw [hneg, cellNormSq_def, cellNormSq_def, P.coarseSubpartition_cell]
      simp only [Pi.neg_apply, neg_sq]
    have hmη : ∀ j : Fin (N / 2), MemLp (deriv η) 2
        (volume.restrict (P.cell ⟨j.val, j.isLt.trans h2⟩)) := fun j ↦
      memLp_cell_aux P ⟨j.val, j.isLt.trans h2⟩
        ((cellUpwindBiasedPoly Pc k θ w j).derivative.continuous.sub
          ((hdecomp.contDiff_smooth.continuous_deriv (by simp)).add
            (hdecomp.contDiff_layer.continuous_deriv (by simp)))).continuousOn
        fun x hx ↦ by
          have hxc : x ∈ Pc.cell j := by rwa [P.coarseSubpartition_cell]
          have hdw : deriv w x = deriv S x + deriv E x :=
            (eqOn_deriv_of_eqOn_Ioo (fun _ hy ↦ hdecomp.eq_add_on_Icc (Set.Ioo_subset_Icc_self hy))
              (P.cell_subset_Ioo _ hx)).trans
              (deriv_add (hdecomp.contDiff_smooth.differentiable (by simp) x)
                (hdecomp.contDiff_layer.differentiable (by simp) x))
          have hdiff_w : DifferentiableAt ℝ w x :=
            ((Filter.eventuallyEq_of_mem ((P.isOpen_cell _).mem_nhds hx) fun _ hy ↦
              hdecomp.eq_add_on_Icc (P.closedCell_subset_Icc _
                (P.cell_subset_closedCell _ hy))).differentiableAt_iff.mpr
              ((hdecomp.contDiff_smooth.differentiable (by simp) x).add
                (hdecomp.contDiff_layer.differentiable (by simp) x)))
          have hdiff_c : DifferentiableAt ℝ (compositeInterp P (N / 2) h1 h2 k θ w).1 x :=
            ((Filter.eventuallyEq_of_mem ((Pc.isOpen_cell j).mem_nhds hxc) fun _ hy ↦
              (eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hy).trans
                (eqOn_upwindBiasedProj_cell Pc k θ w j hy)).differentiableAt_iff.mpr
              (cellUpwindBiasedPoly Pc k θ w j).differentiableAt)
          have hdc : deriv (compositeInterp P (N / 2) h1 h2 k θ w).1 x =
              (cellUpwindBiasedPoly Pc k θ w j).derivative.eval x :=
            (eqOn_deriv_of_eqOn_Ioo (v := fun y ↦ (cellUpwindBiasedPoly Pc k θ w j).eval y)
              (fun _ hy ↦ (eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hy).trans
                (eqOn_upwindBiasedProj_cell Pc k θ w j hy)) hxc).trans
              ((cellUpwindBiasedPoly Pc k θ w j).hasDerivAt x).deriv
          change deriv ((compositeInterp P (N / 2) h1 h2 k θ w).1 - w) x = _
          rw [deriv_sub hdiff_c hdiff_w, hdc, hdw]; rfl
    have hcs := cs_fin_sum
      (fun j : Fin (N / 2) ↦ Real.sqrt ε * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv η))
      (fun j : Fin (N / 2) ↦ Real.sqrt ε * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1))
    simp_rw [mul_pow, Real.sq_sqrt hε.le, cellNorm_sq, ← Finset.mul_sum] at hcs
    have hterm : ∀ j : Fin (N / 2),
        |ε * cellInner P ⟨j.val, j.isLt.trans h2⟩ (deriv η) (deriv ξ.1)| ≤
          (Real.sqrt ε * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv η)) *
          (Real.sqrt ε * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1)) := fun j ↦ by
      rw [abs_mul, abs_of_pos hε]
      refine (mul_le_mul_of_nonneg_left (abs_cellInner_le_cellNorm_mul P _ (hmη j)
        (memLp_deriv_dg P ξ _)) hε.le).trans_eq ?_
      calc
        ε * (cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv η) *
              cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1))
          = (Real.sqrt ε * Real.sqrt ε) * (cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv η) *
              cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1)) := by rw [Real.mul_self_sqrt hε.le]
        _ = (Real.sqrt ε * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv η)) *
              (Real.sqrt ε * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1)) := by ring
    have hE_c : Real.sqrt (ε * ∑ j : Fin (N / 2),
          cellNormSq P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1)) ≤ ddgEnergyNorm P ε γ β0 ξ.1 :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by
        rw [Partition1D.sum_cells_split (N / 2) h2 (fun j ↦ cellNormSq P j (deriv ξ.1))]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))
        hε.le)).trans (sqrt_eps_sum_deriv_le_ddgEnergyNorm P hγ hε.le hβ0 ξ.1)
    have hη_c : Real.sqrt (ε * ∑ j : Fin (N / 2),
          cellNormSq P ⟨j.val, j.isLt.trans h2⟩ (deriv η)) ≤
        shishkinCoarseUpwindH1Const k α θ C_reg *
          (Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
            Real.sqrt ε * (N : ℝ) ^ (1 - σ)) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hdη_eq j, Real.sqrt_mul hε.le]
      have hmul := mul_le_mul_of_nonneg_left
        (coarse_h1_sub_compositeInterp_le hN hEven hε hα hσ hτ hk hθ₁ hθ₂ hdec1)
        (Real.sqrt_nonneg ε)
      refine hmul.trans_eq ?_
      have hr : Real.sqrt ε * ε ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε]; norm_num
      linear_combination shishkinCoarseUpwindH1Const k α θ C_reg * (N : ℝ) ^ (-σ) * hr
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hterm j).trans
        (hcs.trans (mul_le_mul hη_c hE_c (Real.sqrt_nonneg _) (by
          rw [shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
            shishkinCoarseUpwindLayerDerivConst_def]
          have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
          have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity))))
  have hfine : |∑ j : Fin (N - N / 2), ε * cellInner P ⟨N / 2 + j.val, by omega⟩ (deriv η)
        (deriv ξ.1)| ≤
      shishkinFineDiffSuperConst k α σ C_reg C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) *
        ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hcongr : ∑ j : Fin (N - N / 2), ε * cellInner P ⟨N / 2 + j.val, by omega⟩ (deriv η)
          (deriv ξ.1) =
        ∑ j : Fin (N - N / 2), ε * cellInner P ⟨N / 2 + j.val, by omega⟩
          (deriv ((gaussLobattoProj P k w).1 - w)) (deriv ξ.1) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (ε * ·) <|
        cellInner_congr_eqOn P ⟨N / 2 + j.val, by omega⟩
          (eqOn_deriv_of_eqOn_Ioo fun _ hx ↦ congrArg (· - w _) <|
            eqOn_compositeInterp_fine_cell P (N / 2) h1 h2 k θ w j
              (by rwa [P.fineSubpartition_cell])) (Set.eqOn_refl _ _)
    rw [hcongr]
    exact abs_sum_fine_eps_cellInner_deriv_le hN hEven hε hα hγ hσ hτ hk hCε hεN β0 hβ0 hdecomp ξ
  have h1_nn : 0 ≤ shishkinCoarseUpwindH1Const k α θ C_reg := by
    rw [shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def]
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have h2_nn : 0 ≤ shishkinFineDiffSuperConst k α σ C_reg C_ε := by
    rw [shishkinFineDiffSuperConst_def]
    have := (gaussLobattoErrL2Const1_pos hk).le
    have := (gaussLobattoSuperConst_pos hk).le; positivity
  have hE_nn := ddgEnergyNorm_nonneg P ε γ β0 ξ.1
  have hL_nn : 0 ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
    pow_nonneg (inv_mul_log_pos_of_four_le hN).le _
  have hA_nn : 0 ≤ Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
      Real.sqrt ε * (N : ℝ) ^ (1 - σ) := by positivity
  rw [superM1Const_def]
  have htri := (abs_add_le _ _).trans (add_le_add hcoarse hfine)
  nlinarith [mul_nonneg (mul_nonneg h1_nn hL_nn) hE_nn,
    mul_nonneg (mul_nonneg h2_nn hA_nn) hE_nn]

/-- Explicit constant for the symmetry jump term `ℳ_3` (`\eqref{eq:chi'(x_i)[eta(x_i)]}`). -/
noncomputable def superM3Const (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  4 * ((k : ℝ) + 1) * shishkinCoarseUpwindInfConst k θ C_reg

/-- Unfolded definition of `superM3Const`. -/
theorem superM3Const_def (k : ℕ) (θ C_reg : ℝ) :
    superM3Const k θ C_reg = 4 * ((k : ℝ) + 1) * shishkinCoarseUpwindInfConst k θ C_reg := by rfl

/-- Bound on `ℳ_3` (`\eqref{eq:chi'(x_i)[eta(x_i)]}`, lines 1008–1022):
`|ε ∑_{j=0}^N [η]_j {ξ'}_j| ≤ C √ε N^{-k} ‖ξ‖_E`. -/
theorem abs_M3_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (ξ : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |ε * ∑ j : Fin (N + 1), nodeJump P η j * nodeAvg P (deriv ξ.1) j| ≤
      superM3Const k θ C_reg * Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) *
        ddgEnergyNorm P ε γ β0 ξ.1 := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC0 := decomp_C_nonneg hdecomp
  have hcont_w := decomp_continuousOn_w hdecomp
  have hInf_nn := coarseUpwindInf_nonneg k hθ₁ hθ₂ hC0
  have hjmp_ge : ∀ j : Fin (N + 1), N / 2 ≤ j.val → nodeJump P η j = 0 := fun j hj ↦ by
    have hneg : η = -(w - (compositeInterp P (N / 2) h1 h2 k θ w).1) := by ext x; simp [η]
    rw [hneg, nodeJump_neg P ((hasCellTraces_of_continuousOn_Icc P hcont_w).sub
      (hasCellTraces_dgSpace P _)) j,
      nodeJump_sub_compositeInterp_of_ge P (N / 2) h1 h2 hk θ hcont_w hj, neg_zero]
  have hjmp_lt : ∀ j : Fin (N / 2), |nodeJump P η ⟨j.val, by omega⟩| ≤
      2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) := fun j ↦ by
    have hR : |rightLim η (P.node ⟨j.val, by omega⟩)| ≤
        shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
      let jc : Fin N := ⟨j.val, j.isLt.trans h2⟩
      change |rightLim η (P.node jc.castSucc)| ≤ _
      rw [rightLim_congr_Ioo (P.node_castSucc_lt_succ jc)
          (v := (fun x ↦ (cellUpwindBiasedPoly Pc k θ w j).eval x) - w) (fun x hx ↦ by
            have hxc : x ∈ Pc.cell j := by rwa [P.coarseSubpartition_cell]
            change (compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x = _
            rw [eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hxc,
              eqOn_upwindBiasedProj_cell Pc k θ w j hxc]; rfl),
        rightLim_eq_of_continuousOn_Icc (P.node_castSucc_lt_succ jc)
          ((cellUpwindBiasedPoly Pc k θ w j).continuous.continuousOn.sub
            (hcont_w.mono (P.closedCell_subset_Icc jc))), Pi.sub_apply, abs_sub_comm]
      exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
        hdecomp j (by
          have hl := Pc.left_mem_closedCell j
          rwa [show Pc.node j.castSucc = P.node jc.castSucc from rfl] at hl)
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · have h0 : (⟨j.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hj0
      rw [h0, nodeJump_zero]
      rw [h0, P.node_zero_eq] at hR
      have hnn : 0 ≤ shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
        positivity
      linarith
    · have hL : |leftLim η (P.node ⟨j.val, by omega⟩)| ≤
          shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
        let jL : Fin (N / 2) := ⟨j.val - 1, by omega⟩
        let jLc : Fin N := ⟨j.val - 1, by omega⟩
        have hsucc : P.node jLc.succ = P.node ⟨j.val, by omega⟩ :=
          congrArg P.node (Fin.ext (by simp [jLc, Fin.succ]; omega))
        have hlt : P.node jLc.castSucc < P.node ⟨j.val, by omega⟩ :=
          (P.node_castSucc_lt_succ jLc).trans_eq hsucc
        have hcc_eq : Set.Icc (P.node jLc.castSucc) (P.node ⟨j.val, by omega⟩) = P.closedCell jLc :=
          by rw [Partition1D.closedCell_def, hsucc]
        rw [leftLim_congr_Ioo hlt
            (v := (fun x ↦ (cellUpwindBiasedPoly Pc k θ w jL).eval x) - w) (fun x hx ↦ by
              have hxc : x ∈ Pc.cell jL := by
                rw [P.coarseSubpartition_cell, Partition1D.mem_cell, hsucc]; exact hx
              change (compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x = _
              rw [eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w jL hxc,
                eqOn_upwindBiasedProj_cell Pc k θ w jL hxc]; rfl),
          leftLim_eq_of_continuousOn_Icc hlt
            ((cellUpwindBiasedPoly Pc k θ w jL).continuous.continuousOn.sub
              (hcont_w.mono (hcc_eq ▸ P.closedCell_subset_Icc jLc))), Pi.sub_apply, abs_sub_comm]
        exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
          hdecomp jL (by
            have hr := Pc.right_mem_closedCell jL
            rwa [show Pc.node jL.succ = P.node ⟨j.val, by omega⟩ by
              rw [Partition1D.coarseSubpartition_node]
              exact congrArg P.node (Fin.ext (by dsimp [jL, Fin.succ]; omega))] at hr)
      rw [nodeJump_interior P _ (Nat.pos_of_ne_zero hj0) (by dsimp; omega)]
      exact (abs_sub _ _).trans (by linarith)
  have htr_d : ∀ j : Fin (N / 2),
      |rightLim (deriv ξ.1) (P.node ⟨j.val, by omega⟩)| ≤
        ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) ∧
      |leftLim (deriv ξ.1) (P.node ⟨j.val + 1, by omega⟩)| ≤
        ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) := by
    intro j
    let jc : Fin N := ⟨j.val, j.isLt.trans h2⟩
    have hinv : (P.cellLen jc)⁻¹ ≤ (N : ℝ) := inv_le_of_inv_le₀ hp
      (one_div (N : ℝ) ▸ one_div_le_shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ j.isLt)
    have hsq_bound : ∀ y : ℝ, y ^ 2 ≤ ((k : ℝ) + 1) ^ 2 / P.cellLen jc * cellNormSq P jc
        (deriv ξ.1) → |y| ≤ ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P jc (deriv ξ.1) := by
      intro y hy
      have h1' : y ^ 2 ≤ (((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P jc (deriv ξ.1)) ^ 2 := by
        rw [div_eq_mul_inv] at hy
        refine hy.trans ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, cellNorm_sq]
        have := cellNormSq_nonneg P jc (deriv ξ.1)
        gcongr
      exact abs_le_of_sq_le_sq h1'
        (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (cellNorm_nonneg P jc _))
    exact ⟨hsq_bound _ (rightLim_deriv_dgSpace_sq_le P ξ jc),
      hsq_bound _ (by simpa [jc, Fin.succ] using leftLim_deriv_dgSpace_sq_le P ξ jc)⟩
  have hsum_split : ∑ j : Fin (N + 1), nodeJump P η j * nodeAvg P (deriv ξ.1) j =
      ∑ j : Fin (N / 2), nodeJump P η ⟨j.val, by omega⟩ *
        nodeAvg P (deriv ξ.1) ⟨j.val, by omega⟩ := by
    let f_emb : Fin (N / 2) ↪ Fin (N + 1) :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : ∑ j : Fin (N / 2), nodeJump P η ⟨j.val, by omega⟩ *
          nodeAvg P (deriv ξ.1) ⟨j.val, by omega⟩ =
        ∑ i ∈ Finset.univ.map f_emb, nodeJump P η i * nodeAvg P (deriv ξ.1) i :=
      (Finset.sum_map Finset.univ f_emb
        (fun i ↦ nodeJump P η i * nodeAvg P (deriv ξ.1) i)).symm
    rw [hmap]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      have hge : N / 2 ≤ i.val := by
        by_contra hlt; push Not at hlt
        exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hjmp_ge i hge, zero_mul]).symm
  have havg_sum : ∑ j : Fin (N / 2), |nodeAvg P (deriv ξ.1) ⟨j.val, by omega⟩| ≤
      2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
        ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) := by
    have hterm : ∀ j : Fin (N / 2), |nodeAvg P (deriv ξ.1) ⟨j.val, by omega⟩| ≤
        ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) +
        (if h0 : 0 < j.val then ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
          cellNorm P ⟨j.val - 1, by omega⟩ (deriv ξ.1) else 0) := fun j ↦ by
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have h0 : (⟨j.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hj0
        rw [h0, nodeAvg_zero, dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
        have := (htr_d j).1
        rwa [h0, P.node_zero_eq] at this
      · have hp0 : 0 < j.val := Nat.pos_of_ne_zero hj0
        rw [nodeAvg_interior P _ hp0 (by dsimp; omega), dite_eq_left_of_eq_true (eq_true hp0)]
        have hR := (htr_d j).1
        have hL := (htr_d ⟨j.val - 1, by omega⟩).2
        have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨j.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at hL
        have hab := abs_add_le (rightLim (deriv ξ.1) (P.node ⟨j.val, by omega⟩))
          (leftLim (deriv ξ.1) (P.node ⟨j.val, by omega⟩))
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        have hnn1 : 0 ≤ ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (cellNorm_nonneg P _ _)
        have hnn2 : 0 ≤ ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            cellNorm P ⟨j.val - 1, by omega⟩ (deriv ξ.1) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (cellNorm_nonneg P _ _)
        linarith
    have hshift : ∑ j : Fin (N / 2),
        (if h0 : 0 < j.val then ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
          cellNorm P ⟨j.val - 1, by omega⟩ (deriv ξ.1) else 0) ≤
        ∑ j : Fin (N / 2), ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
          cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) := by
      let g : Fin (N / 2) → ℝ := fun j ↦
        ((k : ℝ) + 1) * Real.sqrt (N : ℝ) * cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1)
      have hfilt : ∑ j : Fin (N / 2), (if h0 : 0 < j.val then g ⟨j.val - 1, by omega⟩ else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (N / 2) ↦ 0 < j.val),
            g ⟨j.val - 1, by omega⟩ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> rfl
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (N / 2) ↦ 0 < j.val),
            g ⟨j.val - 1, by omega⟩ =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N / 2) ↦ i.val + 1 < N / 2), g i := by
        refine Finset.sum_nbij' (fun j ↦ ⟨j.val - 1, by omega⟩)
          (fun i ↦ ⟨(i.val + 1) % (N / 2), Nat.mod_lt _ (by omega)⟩)
          (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [Nat.mod_eq_of_lt hi]; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            ext; dsimp; rw [Nat.sub_add_cancel hj, Nat.mod_eq_of_lt j.isLt])
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            ext; dsimp; rw [Nat.mod_eq_of_lt hi]; omega)
          (fun j _ ↦ rfl)
      rw [hfilt, hbij]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
        mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (cellNorm_nonneg P _ _)
    calc
      ∑ j : Fin (N / 2), |nodeAvg P (deriv ξ.1) ⟨j.val, by omega⟩|
        ≤ ∑ j : Fin (N / 2), (((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) +
            (if h0 : 0 < j.val then ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
              cellNorm P ⟨j.val - 1, by omega⟩ (deriv ξ.1) else 0)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ 2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
            ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) := by
          rw [Finset.sum_add_distrib]
          have h2eq : 2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
              ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) =
            2 * ∑ j : Fin (N / 2), ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
              cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) := by
            rw [← Finset.mul_sum]; ring
          linarith [hshift, h2eq]
  have hcs_xi : ∑ j : Fin (N / 2), cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) ≤
      Real.sqrt (N : ℝ) * (Real.sqrt ε)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hcs := cs_fin_sum (fun _ : Fin (N / 2) ↦ (1 : ℝ))
      (fun j : Fin (N / 2) ↦ cellNorm P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, cellNorm_sq] at hcs
    have hcard : Real.sqrt ((N / 2 : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self N 2)
    have hE_c : Real.sqrt (∑ j : Fin (N / 2),
          cellNormSq P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1)) ≤
        (Real.sqrt ε)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 := by
      have hsub := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (show
        ∑ j : Fin (N / 2), cellNormSq P ⟨j.val, j.isLt.trans h2⟩ (deriv ξ.1) ≤
          ∑ j : Fin N, cellNormSq P j (deriv ξ.1) by
        rw [Partition1D.sum_cells_split (N / 2) h2 (fun j ↦ cellNormSq P j (deriv ξ.1))]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _)) hε.le)
      have hle := hsub.trans (sqrt_eps_sum_deriv_le_ddgEnergyNorm P hγ hε.le hβ0 ξ.1)
      rw [Real.sqrt_mul hε.le] at hle
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hε)).mpr hle
    exact hcs.trans ((mul_le_mul hcard hE_c (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)
  rw [hsum_split, abs_mul, abs_of_pos hε, superM3Const_def]
  have h1' : |∑ j : Fin (N / 2), nodeJump P η ⟨j.val, by omega⟩ *
        nodeAvg P (deriv ξ.1) ⟨j.val, by omega⟩| ≤
      2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) *
        ∑ j : Fin (N / 2), |nodeAvg P (deriv ξ.1) ⟨j.val, by omega⟩| := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hjmp_lt j) (abs_nonneg _)
  have h2' := h1'.trans (mul_le_mul_of_nonneg_left (havg_sum.trans (mul_le_mul_of_nonneg_left
    hcs_xi (by positivity))) (by positivity))
  refine (mul_le_mul_of_nonneg_left h2' hε.le).trans_eq ?_
  have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hp.le
  have hsqε : ε * (Real.sqrt ε)⁻¹ = Real.sqrt ε := by
    nth_rw 1 [← Real.mul_self_sqrt hε.le]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', mul_one]
  have hNpow : (N : ℝ) ^ (-((k : ℝ) + 1)) * (N : ℝ) = (N : ℝ) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_add_one hp.ne']; congr 1; ring
  calc
    ε * (2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) *
        (2 * ((k : ℝ) + 1) * Real.sqrt (N : ℝ) *
          (Real.sqrt (N : ℝ) * (Real.sqrt ε)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1)))
      = 4 * ((k : ℝ) + 1) * shishkinCoarseUpwindInfConst k θ C_reg *
          (ε * (Real.sqrt ε)⁻¹) * ((N : ℝ) ^ (-((k : ℝ) + 1)) *
            (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) * ddgEnergyNorm P ε γ β0 ξ.1 := by ring
    _ = 4 * ((k : ℝ) + 1) * shishkinCoarseUpwindInfConst k θ C_reg * Real.sqrt ε *
          (N : ℝ) ^ (-(k : ℝ)) * ddgEnergyNorm P ε γ β0 ξ.1 := by rw [hsqε, hsqN, hNpow]

/-- Explicit constant for the convection volume term `ℳ_4` (`\eqref{eq:V VI }`). -/
noncomputable def superM4Const (k : ℕ) (α γ σ θ C_reg M_a M_a' : ℝ) : ℝ :=
  M_a' * shishkinCoarseUpwindInfConst k θ C_reg * polyDerivInvConst k / Real.sqrt γ +
    shishkinFineConvConst k α σ C_reg M_a

/-- Unfolded definition of `superM4Const`. -/
theorem superM4Const_def (k : ℕ) (α γ σ θ C_reg M_a M_a' : ℝ) :
    superM4Const k α γ σ θ C_reg M_a M_a' =
      M_a' * shishkinCoarseUpwindInfConst k θ C_reg * polyDerivInvConst k / Real.sqrt γ +
        shishkinFineConvConst k α σ C_reg M_a := by rfl

/-- Bound on `ℳ_4` (`\eqref{eq:V VI }`, lines 1037–1096):
`|-∑_{j=1}^N (a η, ξ')_{I_j}| ≤ C (N⁻¹ ln N)^{k + 1} ‖ξ‖_E`. -/
theorem abs_M4_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {M_a M_a' : ℝ} (hMa : 0 ≤ M_a) (hMa' : 0 ≤ M_a')
    (ha_cd : ContDiff ℝ 1 aFn) (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a)
    (ha'_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv aFn x| ≤ M_a')
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (ξ : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |-(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * η x) (deriv ξ.1))| ≤
      superM4Const k α γ σ θ C_reg M_a M_a' *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hC0 := decomp_C_nonneg hdecomp
  have hcont_w := decomp_continuousOn_w hdecomp
  have hInf_nn := coarseUpwindInf_nonneg k hθ₁ hθ₂ hC0
  rw [abs_neg, Partition1D.sum_cells_split (N / 2) h2]
  have hcoarse : |∑ j : Fin (N / 2), cellInner P ⟨j.val, j.isLt.trans h2⟩
        (fun x ↦ aFn x * η x) (deriv ξ.1)| ≤
      (M_a' * shishkinCoarseUpwindInfConst k θ C_reg * polyDerivInvConst k / Real.sqrt γ) *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hcell_bd : ∀ j : Fin (N / 2),
        |cellInner P ⟨j.val, j.isLt.trans h2⟩ (fun x ↦ aFn x * η x) (deriv ξ.1)| ≤
          (M_a' * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) *
            polyDerivInvConst k * Real.sqrt (P.cellLen ⟨j.val, j.isLt.trans h2⟩)) *
          cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 := fun j ↦ by
      let jc : Fin N := ⟨j.val, j.isLt.trans h2⟩
      have hθ0 : 0 < θ := by linarith
      have hint_w : IntegrableOn w (P.cell jc) :=
        ((hcont_w.mono (P.closedCell_subset_Icc jc)).integrableOn_compact
          (P.isCompact_closedCell jc)).mono_set (P.cell_subset_closedCell jc)
      have horth : cellInner P jc (fun x ↦ aFn (P.cellMid jc) * η x) (deriv ξ.1) = 0 := by
        have hdeg : (dgCellPoly P ξ jc).derivative.natDegree < k := by
          rcases eq_or_ne (dgCellPoly P ξ jc).natDegree 0 with h0 | hne
          · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C,
              Polynomial.natDegree_zero]
            exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk
          · exact (Polynomial.natDegree_derivative_lt hne).trans_le (natDegree_dgCellPoly_le P ξ jc)
        rw [cellInner_congr_eqOn P jc (Set.eqOn_refl _ _) (eqOn_deriv_dgCellPoly P ξ jc),
          cellInner_def]
        simp_rw [mul_assoc]
        rw [integral_const_mul, ← cellInner_def,
          cellInner_compositeInterp_sub_eq_zero P (N / 2) h1 h2 θ j.isLt hint_w hdeg, mul_zero]
      have hsub_eq : cellInner P jc (fun x ↦ aFn x * η x) (deriv ξ.1) =
          cellInner P jc (fun x ↦ (aFn x - aFn (P.cellMid jc)) * η x) (deriv ξ.1) := by
        have hmη : MemLp η 2 (volume.restrict (P.cell jc)) :=
          memLp_cell_aux P jc ((cellUpwindBiasedPoly Pc k θ w j).continuous.continuousOn.sub
            (hcont_w.mono (P.closedCell_subset_Icc jc))) fun x hx ↦ by
              have hxc : x ∈ Pc.cell j := by rwa [P.coarseSubpartition_cell]
              change (compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x = _
              rw [eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hxc,
                eqOn_upwindBiasedProj_cell Pc k θ w j hxc]; rfl
        have h1' : IntegrableOn (fun x ↦ aFn x * η x * deriv ξ.1 x) (P.cell jc) :=
          ((hmη.of_le_mul (c := M_a) (ha_cd.continuous.aestronglyMeasurable.mul
            hmη.aestronglyMeasurable) (ae_restrict_of_forall_mem (P.measurableSet_cell jc)
              fun x hx ↦ by
                simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right
                  (ha_bd x (P.closedCell_subset_Icc jc (P.cell_subset_closedCell jc hx)))
                  (abs_nonneg _))).integrable_mul (memLp_deriv_dg P ξ jc))
        have h2' : IntegrableOn (fun x ↦ aFn (P.cellMid jc) * η x * deriv ξ.1 x) (P.cell jc) :=
          ((hmη.const_mul (aFn (P.cellMid jc))).integrable_mul (memLp_deriv_dg P ξ jc))
        have hdiff := cellInner_sub_left P jc h1' h2'
        rw [horth, sub_zero] at hdiff
        rw [← hdiff]
        exact cellInner_congr_eqOn P jc (fun x _ ↦ by simp only [Pi.sub_apply]; ring)
          (Set.eqOn_refl _ _)
      have hlip : ∀ x ∈ P.cell jc, |aFn x - aFn (P.cellMid jc)| ≤ M_a' * P.cellLen jc := by
        intro x hx
        have hxm : P.cellMid jc ∈ P.closedCell jc := P.cellMid_mem_closedCell jc
        have hxc : x ∈ P.closedCell jc := P.cell_subset_closedCell jc hx
        have hmv : ∃ c ∈ Set.Icc (min x (P.cellMid jc)) (max x (P.cellMid jc)),
            |aFn x - aFn (P.cellMid jc)| = |deriv aFn c| * |x - P.cellMid jc| := by
          rcases le_total x (P.cellMid jc) with hle | hle
          · rcases eq_or_lt_of_le hle with rfl | hlt
            · exact ⟨P.cellMid jc, ⟨by simp, by simp⟩, by simp⟩
            · obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope aFn hlt
                (ha_cd.continuous.continuousOn)
                (fun y _ ↦ (ha_cd.differentiable one_ne_zero y).differentiableWithinAt)
              refine ⟨c, ⟨by simp [hle, hc.1.le], by simp [hle, hc.2.le]⟩, ?_⟩
              have hne : P.cellMid jc - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
              have heq : aFn (P.cellMid jc) - aFn x = deriv aFn c * (P.cellMid jc - x) :=
                (eq_div_iff hne).mp hceq |>.symm
              rw [abs_sub_comm, heq, abs_mul, abs_sub_comm]
          · rcases eq_or_lt_of_le hle with rfl | hlt
            · exact ⟨P.cellMid jc, ⟨by simp, by simp⟩, by simp⟩
            · obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope aFn hlt
                (ha_cd.continuous.continuousOn)
                (fun y _ ↦ (ha_cd.differentiable one_ne_zero y).differentiableWithinAt)
              refine ⟨c, ⟨by simp [hle, hc.1.le], by simp [hle, hc.2.le]⟩, ?_⟩
              have hne : x - P.cellMid jc ≠ 0 := sub_ne_zero.mpr hlt.ne'
              have heq : aFn x - aFn (P.cellMid jc) = deriv aFn c * (x - P.cellMid jc) :=
                (eq_div_iff hne).mp hceq |>.symm
              rw [heq, abs_mul]
        obtain ⟨c, hc, hceq⟩ := hmv
        have hcI : c ∈ Set.Icc (0 : ℝ) 1 := P.closedCell_subset_Icc jc
          ⟨(le_min hxc.1 hxm.1).trans hc.1, hc.2.trans (max_le hxc.2 hxm.2)⟩
        have hdist : |x - P.cellMid jc| ≤ P.cellLen jc := by
          rw [abs_le, Partition1D.cellLen_def]
          constructor <;> linarith [hxc.1, hxc.2, hxm.1, hxm.2]
        rw [hceq]; exact mul_le_mul (ha'_bd c hcI) hdist (abs_nonneg _) hMa'
      have hm_prod : MemLp (fun x ↦ (aFn x - aFn (P.cellMid jc)) * η x) 2
          (volume.restrict (P.cell jc)) :=
        memLp_cell_aux P jc
          ((ha_cd.continuous.sub (continuous_const (y := aFn (P.cellMid jc)))).continuousOn.mul
            ((cellUpwindBiasedPoly Pc k θ w j).continuous.continuousOn.sub
              (hcont_w.mono (P.closedCell_subset_Icc jc)))) fun x hx ↦ by
            have hxc : x ∈ Pc.cell j := by rwa [P.coarseSubpartition_cell]
            change (aFn x - aFn (P.cellMid jc)) *
                ((compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x) = _
            rw [eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hxc,
              eqOn_upwindBiasedProj_cell Pc k θ w j hxc]; rfl
      have hprod_cn : cellNorm P jc (fun x ↦ (aFn x - aFn (P.cellMid jc)) * η x) ≤
          Real.sqrt (P.cellLen jc) *
            (M_a' * P.cellLen jc * (shishkinCoarseUpwindInfConst k θ C_reg *
              (N : ℝ) ^ (-((k : ℝ) + 1)))) := by
        have hM_nn : 0 ≤ M_a' * P.cellLen jc *
            (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) :=
          mul_nonneg (mul_nonneg hMa' (P.cellLen_pos jc).le)
            (mul_nonneg hInf_nn (Real.rpow_nonneg (Nat.cast_nonneg N) _))
        rw [cellNorm_def]
        refine (Real.sqrt_le_sqrt (cellNormSq_le_cellLen_mul_sq P jc
          (M := M_a' * P.cellLen jc * (shishkinCoarseUpwindInfConst k θ C_reg *
            (N : ℝ) ^ (-((k : ℝ) + 1))))
          ((memLp_two_iff_integrable_sq hm_prod.aestronglyMeasurable).mp hm_prod)
          fun x hx ↦ ?_)).trans_eq (by
            rw [Real.sqrt_mul (P.cellLen_pos jc).le, Real.sqrt_sq hM_nn])
        have hxc : x ∈ Pc.cell j := by rwa [P.coarseSubpartition_cell]
        have hη_x : |η x| ≤
            shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
          have : η x = (cellUpwindBiasedPoly Pc k θ w j).eval x - w x := by
            change (compositeInterp P (N / 2) h1 h2 k θ w).1 x - w x = _
            rw [eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hxc,
              eqOn_upwindBiasedProj_cell Pc k θ w j hxc]
          rw [this, abs_sub_comm]
          exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
            hdecomp j (Pc.cell_subset_closedCell j hxc)
        rw [abs_mul]
        exact mul_le_mul (hlip x hx) hη_x (abs_nonneg _) (mul_nonneg hMa' (P.cellLen_pos jc).le)
      rw [hsub_eq]
      have hcs := abs_cellInner_le_cellNorm_mul P jc hm_prod (memLp_deriv_dg P ξ jc)
      have hinv := cellNorm_deriv_dgSpace_le P ξ jc
      refine (hcs.trans (mul_le_mul hprod_cn hinv (cellNorm_nonneg P jc _)
        (mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg hMa' (P.cellLen_pos jc).le)
            (mul_nonneg hInf_nn (Real.rpow_nonneg (Nat.cast_nonneg N) _)))))).trans_eq ?_
      have hhh : P.cellLen jc * (P.cellLen jc)⁻¹ = 1 := mul_inv_cancel₀ (P.cellLen_pos jc).ne'
      have := polyDerivInvConst_pos k
      calc
        Real.sqrt (P.cellLen jc) *
            (M_a' * P.cellLen jc * (shishkinCoarseUpwindInfConst k θ C_reg *
              (N : ℝ) ^ (-((k : ℝ) + 1)))) *
            (polyDerivInvConst k * (P.cellLen jc)⁻¹ * cellNorm P jc ξ.1)
          = M_a' * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) *
              polyDerivInvConst k * Real.sqrt (P.cellLen jc) *
              (P.cellLen jc * (P.cellLen jc)⁻¹) * cellNorm P jc ξ.1 := by ring
        _ = M_a' * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) *
              polyDerivInvConst k * Real.sqrt (P.cellLen jc) * cellNorm P jc ξ.1 := by
            rw [hhh, mul_one]
    have hcs := cs_fin_sum
      (fun j : Fin (N / 2) ↦ Real.sqrt (P.cellLen ⟨j.val, j.isLt.trans h2⟩))
      (fun j : Fin (N / 2) ↦ cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1)
    simp_rw [Real.sq_sqrt (P.cellLen_pos _).le, cellNorm_sq] at hcs
    have hlen_sum : Real.sqrt (∑ j : Fin (N / 2), P.cellLen ⟨j.val, j.isLt.trans h2⟩) ≤ 1 := by
      have hsum : ∑ j : Fin (N / 2), P.cellLen ⟨j.val, j.isLt.trans h2⟩ =
          P.node ⟨N / 2, Nat.lt_succ_of_lt h2⟩ := by
        have := Pc.sum_cellLen
        simp only [sub_zero] at this
        simpa [Pc, Partition1D.coarseSubpartition_cellLen] using this
      rw [hsum]
      exact (Real.sqrt_le_sqrt (P.node_le_right _)).trans_eq Real.sqrt_one
    have hξ_l2 : Real.sqrt (∑ j : Fin (N / 2), cellNormSq P ⟨j.val, j.isLt.trans h2⟩ ξ.1) ≤
        (Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1 :=
      (Real.sqrt_le_sqrt (by
        rw [Partition1D.sum_cells_split (N / 2) h2 (fun j ↦ cellNormSq P j ξ.1)]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))).trans
        (sqrt_sum_l2_le_ddgEnergyNorm P hε.le hγ hβ0 ξ.1)
    have hpow_dom : (N : ℝ) ^ (-((k : ℝ) + 1)) ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      have := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1) (by positivity)
      rwa [show ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1) =
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) by norm_cast] at this
    have hcoeff_nn : 0 ≤ M_a' * shishkinCoarseUpwindInfConst k θ C_reg *
        (N : ℝ) ^ (-((k : ℝ) + 1)) * polyDerivInvConst k := by
      have := (polyDerivInvConst_pos k).le; positivity
    have h1' : |∑ j : Fin (N / 2), cellInner P ⟨j.val, j.isLt.trans h2⟩
          (fun x ↦ aFn x * η x) (deriv ξ.1)| ≤
        M_a' * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) *
          polyDerivInvConst k * ((Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1) := by
      calc
        |∑ j : Fin (N / 2), cellInner P ⟨j.val, j.isLt.trans h2⟩
            (fun x ↦ aFn x * η x) (deriv ξ.1)|
          ≤ ∑ j : Fin (N / 2), |cellInner P ⟨j.val, j.isLt.trans h2⟩
              (fun x ↦ aFn x * η x) (deriv ξ.1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (N / 2), (M_a' * shishkinCoarseUpwindInfConst k θ C_reg *
              (N : ℝ) ^ (-((k : ℝ) + 1)) * polyDerivInvConst k *
              (Real.sqrt (P.cellLen ⟨j.val, j.isLt.trans h2⟩) *
                cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1)) :=
            Finset.sum_le_sum fun j _ ↦ (hcell_bd j).trans_eq (by ring)
        _ = M_a' * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) *
              polyDerivInvConst k * ∑ j : Fin (N / 2),
              Real.sqrt (P.cellLen ⟨j.val, j.isLt.trans h2⟩) *
                cellNorm P ⟨j.val, j.isLt.trans h2⟩ ξ.1 := (Finset.mul_sum _ _ _).symm
        _ ≤ M_a' * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) *
              polyDerivInvConst k * ((Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1) :=
            mul_le_mul_of_nonneg_left (hcs.trans ((mul_le_mul hlen_sum hξ_l2 (Real.sqrt_nonneg _)
              zero_le_one).trans_eq (one_mul _))) hcoeff_nn
    have := (polyDerivInvConst_pos k).le
    have := ddgEnergyNorm_nonneg P ε γ β0 ξ.1
    refine h1'.trans ?_
    rw [div_eq_mul_inv]
    calc
      M_a' * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) *
          polyDerivInvConst k * ((Real.sqrt γ)⁻¹ * ddgEnergyNorm P ε γ β0 ξ.1)
        = (M_a' * shishkinCoarseUpwindInfConst k θ C_reg * polyDerivInvConst k *
            (Real.sqrt γ)⁻¹) * (N : ℝ) ^ (-((k : ℝ) + 1)) * ddgEnergyNorm P ε γ β0 ξ.1 := by ring
      _ ≤ (M_a' * shishkinCoarseUpwindInfConst k θ C_reg * polyDerivInvConst k *
            (Real.sqrt γ)⁻¹) * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) *
            ddgEnergyNorm P ε γ β0 ξ.1 := by gcongr
  have hfine : |∑ j : Fin (N - N / 2), cellInner P ⟨N / 2 + j.val, by omega⟩
        (fun x ↦ aFn x * η x) (deriv ξ.1)| ≤
      shishkinFineConvConst k α σ C_reg M_a * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) *
        ddgEnergyNorm P ε γ β0 ξ.1 := by
    have hcongr : ∑ j : Fin (N - N / 2), cellInner P ⟨N / 2 + j.val, by omega⟩
          (fun x ↦ aFn x * η x) (deriv ξ.1) =
        ∑ j : Fin (N - N / 2), cellInner P ⟨N / 2 + j.val, by omega⟩
          (fun x ↦ aFn x * ((gaussLobattoProj P k w).1 x - w x)) (deriv ξ.1) :=
      Finset.sum_congr rfl fun j _ ↦ cellInner_congr_eqOn P ⟨N / 2 + j.val, by omega⟩
        (fun x hx ↦ congrArg (aFn x * ·) (congrArg (· - w x) <|
          eqOn_compositeInterp_fine_cell P (N / 2) h1 h2 k θ w j
            (by rwa [P.fineSubpartition_cell]))) (Set.eqOn_refl _ _)
    rw [hcongr]
    exact abs_sum_fine_cellInner_convection_le hN hEven hε hα hγ.le hσ hτ hk hMa ha_bd
      ha_cd.continuous.aestronglyMeasurable β0 hβ0 hdecomp ξ
  rw [superM4Const_def]
  exact ((abs_add_le _ _).trans (add_le_add hcoarse hfine)).trans_eq (by ring)

/-- Vanishing of the convective numerical-flux term `ℳ_5 = 0` (`lines 1037–1072`). -/
theorem M5_eq_zero (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hθ : 0 < θ)
    (hw : ContinuousOn w (Set.Icc 0 1)) (ξ : ℝ → ℝ) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    (-(∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ η j * nodeJump P ξ j)) = 0 := by
  intro P η
  rw [Finset.sum_eq_zero (fun j _ ↦ by
    rw [upwindFlux_compositeInterp_sub_eq_zero P (N / 2) (one_le_half_of_four_le hN)
      (half_lt_of_four_le hN) hk hθ hw j]; ring), neg_zero]

/-- Explicit constant for the reaction term `ℳ_6` (`\eqref{eq:VII VIII }`). -/
noncomputable def superM6Const (k : ℕ) (α γ σ θ C_reg M_ba : ℝ) : ℝ :=
  (M_ba / Real.sqrt γ) *
    (shishkinCoarseUpwindInfConst k θ C_reg +
      shishkinFineL2Const k α σ C_reg * Real.sqrt (α / (2 * σ)))

/-- Unfolded definition of `superM6Const`. -/
theorem superM6Const_def (k : ℕ) (α γ σ θ C_reg M_ba : ℝ) :
    superM6Const k α γ σ θ C_reg M_ba =
      (M_ba / Real.sqrt γ) *
        (shishkinCoarseUpwindInfConst k θ C_reg +
          shishkinFineL2Const k α σ C_reg * Real.sqrt (α / (2 * σ))) := by rfl

/-- Bound on `ℳ_6` (`\eqref{eq:VII VIII }`, lines 1099–1102):
`|∑_{j=1}^N ((b - a') η, ξ)_{I_j}| ≤ C (N⁻¹ ln N)^{k + 1} ‖ξ‖_E`. -/
theorem abs_M6_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 < γ)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {M_ba : ℝ} (hMba : 0 ≤ M_ba)
    (hba_meas : AEStronglyMeasurable (fun x ↦ bFn x - deriv aFn x) (volume.restrict (Set.Ioo 0 1)))
    (hba_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |bFn x - deriv aFn x| ≤ M_ba)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (ξ : dgSpace (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let η := (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
      w).1 - w
    |∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * η x) ξ.1| ≤
      superM6Const k α γ σ θ C_reg M_ba * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) *
        ddgEnergyNorm P ε γ β0 ξ.1 := by
  intro P η
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  let Pc := P.coarseSubpartition (N / 2) h1 h2
  have hC0 := decomp_C_nonneg hdecomp
  have hcont_w := decomp_continuousOn_w hdecomp
  have hε_le : ε ≤ α / (2 * σ) := by
    have hlog := (one_lt_log_of_four_le hN).le
    have ht := ((le_mul_of_one_le_right (div_nonneg (mul_nonneg hσ.le hε.le) hα.le)
      hlog).trans_eq (shishkinTau_def ε α σ N).symm).trans hτ
    rw [div_le_iff₀ hα] at ht; rw [le_div_iff₀ (mul_pos two_pos hσ)]; linarith
  have hmη : ∀ j : Fin N, MemLp η 2 (volume.restrict (P.cell j)) := fun j ↦
    memLp_cell_aux P j
      ((cellCompositeInterpPoly P (N / 2) h1 h2 k θ w j).continuous.continuousOn.sub
        (hcont_w.mono (P.closedCell_subset_Icc j))) fun _ hx ↦ by
        change (compositeInterp P (N / 2) h1 h2 k θ w).1 _ - w _ = _
        rw [eqOn_compositeInterp_cell P (N / 2) h1 h2 k θ w j hx]; rfl
  have hcell : ∀ j : Fin N, |cellInner P j (fun x ↦ (bFn x - deriv aFn x) * η x) ξ.1| ≤
      M_ba * cellNorm P j η * cellNorm P j ξ.1 := fun j ↦ by
    have hmb : MemLp (fun x ↦ (bFn x - deriv aFn x) * η x) 2 (volume.restrict (P.cell j)) :=
      (hmη j).of_le_mul (c := M_ba)
        ((hba_meas.mono_measure (Measure.restrict_mono (P.cell_subset_Ioo j) le_rfl)).mul
          (hmη j).aestronglyMeasurable)
        (ae_restrict_of_forall_mem (P.measurableSet_cell j) fun x hx ↦ by
          simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right
            (hba_bd x (P.closedCell_subset_Icc j (P.cell_subset_closedCell j hx))) (abs_nonneg _))
    have hsq : cellNormSq P j (fun x ↦ (bFn x - deriv aFn x) * η x) ≤
        (M_ba * cellNorm P j η) ^ 2 := by
      rw [cellNormSq_def, mul_pow, cellNorm_sq, cellNormSq_def, ← integral_const_mul]
      refine setIntegral_mono_on ((memLp_two_iff_integrable_sq hmb.aestronglyMeasurable).mp hmb)
        (((memLp_two_iff_integrable_sq (hmη j).aestronglyMeasurable).mp (hmη j)).const_mul _)
        (P.measurableSet_cell j) fun x hx ↦ ?_
      rw [mul_pow, ← sq_abs (bFn x - deriv aFn x)]
      gcongr; exact hba_bd x (P.closedCell_subset_Icc j (P.cell_subset_closedCell j hx))
    exact (abs_cellInner_le_cellNorm_mul P j hmb (memLp_dg_cell P ξ j)).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (mul_nonneg hMba (cellNorm_nonneg P j η)))) (cellNorm_nonneg P j ξ.1))
  have hcs := cs_fin_sum (fun j : Fin N ↦ cellNorm P j η) (fun j : Fin N ↦ cellNorm P j ξ.1)
  simp_rw [cellNorm_sq] at hcs
  have hη_l2 : Real.sqrt (∑ j : Fin N, cellNormSq P j η) ≤
      (shishkinCoarseUpwindInfConst k θ C_reg +
        shishkinFineL2Const k α σ C_reg * Real.sqrt (α / (2 * σ))) *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
    rw [Partition1D.sum_cells_split (N / 2) h2]
    have hc_eq : ∑ j : Fin (N / 2), cellNormSq P ⟨j.val, j.isLt.trans h2⟩ η =
        ∑ j : Fin (N / 2), cellNormSq Pc j (w - (upwindBiasedProj Pc k θ w).1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [cellNormSq_def, cellNormSq_def, P.coarseSubpartition_cell]
        refine setIntegral_congr_fun (Pc.measurableSet_cell j) fun x hx ↦ ?_
        simp only [η, Pi.sub_apply, eqOn_compositeInterp_coarse_cell P (N / 2) h1 h2 k θ w j hx]
        ring
    have hf_eq : ∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩ η =
        ∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩
          (w - (compositeInterp P (N / 2) h1 h2 k θ w).1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [cellNormSq_def, cellNormSq_def]
        exact setIntegral_congr_fun (P.measurableSet_cell _) fun x _ ↦ sub_sq_comm _ _
    have hc_bd : Real.sqrt (∑ j : Fin (N / 2), cellNormSq P ⟨j.val, j.isLt.trans h2⟩ η) ≤
        shishkinCoarseUpwindInfConst k θ C_reg * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      rw [hc_eq]
      have hpow_dom : (N : ℝ) ^ (-((k : ℝ) + 1)) ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
        have := rpow_neg_le_inv_mul_log_rpow hN (s := (k : ℝ) + 1) (by positivity)
        rwa [show ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1) =
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) by norm_cast] at this
      exact (coarse_l2_sub_upwindBiasedProj_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂ hdecomp).trans
        (mul_le_mul_of_nonneg_left hpow_dom (coarseUpwindInf_nonneg k hθ₁ hθ₂ hC0))
    have hf_bd : Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩ η) ≤
        shishkinFineL2Const k α σ C_reg * Real.sqrt (α / (2 * σ)) *
          ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
      rw [hf_eq]
      have hsub := fine_l2_sub_compositeInterp_add_le (θ := θ) hN hEven hε hα hσ hτ hk hdecomp
      have h2' : Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩
            (w - (compositeInterp P (N / 2) h1 h2 k θ w).1)) ≤
          shishkinFineL2Const k α σ C_reg * Real.sqrt ε *
            ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) :=
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hsub
      have hFL_nn := fineL2Const_nonneg hk hα hσ hC0
      have := Real.sqrt_le_sqrt hε_le
      have := pow_nonneg (inv_mul_log_pos_of_four_le hN).le (k + 1)
      exact h2'.trans (by gcongr)
    exact ((Real.sqrt_add_le_add_sqrt _ _).trans (add_le_add hc_bd hf_bd)).trans_eq (by ring)
  have h1' : |∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * η x) ξ.1| ≤
      M_ba * (Real.sqrt (∑ j : Fin N, cellNormSq P j η) *
        Real.sqrt (∑ j : Fin N, cellNormSq P j ξ.1)) := by
    calc
      |∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * η x) ξ.1|
        ≤ ∑ j : Fin N, |cellInner P j (fun x ↦ (bFn x - deriv aFn x) * η x) ξ.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, M_ba * (cellNorm P j η * cellNorm P j ξ.1) :=
          Finset.sum_le_sum fun j _ ↦ (hcell j).trans_eq (mul_assoc _ _ _)
      _ = M_ba * ∑ j : Fin N, cellNorm P j η * cellNorm P j ξ.1 := (Finset.mul_sum _ _ _).symm
      _ ≤ M_ba * (Real.sqrt (∑ j : Fin N, cellNormSq P j η) *
            Real.sqrt (∑ j : Fin N, cellNormSq P j ξ.1)) :=
          mul_le_mul_of_nonneg_left hcs hMba
  rw [superM6Const_def]
  have hInf_nn := coarseUpwindInf_nonneg k hθ₁ hθ₂ hC0
  have hFL_nn := fineL2Const_nonneg hk hα hσ hC0
  have := pow_nonneg (inv_mul_log_pos_of_four_le hN).le (k + 1)
  exact (h1'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hη_l2 (sqrt_sum_l2_le_ddgEnergyNorm P hε.le hγ hβ0 ξ.1) (Real.sqrt_nonneg _)
      (by positivity)) hMba)).trans_eq (by rw [div_eq_mul_inv]; ring)

end SuperTermBounds

end Papers.arxiv_2402_08912

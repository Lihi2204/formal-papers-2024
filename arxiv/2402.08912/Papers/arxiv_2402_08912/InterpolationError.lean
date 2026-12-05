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

public import Papers.arxiv_2402_08912.Projections
public import Papers.arxiv_2402_08912.ShishkinGaussLobatto

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Shishkin-Mesh Composite Interpolation Error Estimates (Lemma 6 and Theorem 2)

Coarse-submesh upwind-biased projection bounds, Lemma 6 (`\label{lem:interpolation-error}`,
`\eqref{eq:interpolation-error-11}`–`\eqref{eq:DG-energy-norm-11}`), Theorem 2,
and the `‖G_k w - π w‖_E` energy-norm bounds for Theorems 3–4 of `arXiv:2402.08912v1` under
standard Lean axioms.

## Main declarations
- Coarse uniformity & congruence: `coarseSubpartition_shishkinMesh_cellLen_eq_maxStep`,
  `coarseSubpartition_shishkinMesh_maxStep_le`, `upwindBiasedProj_congr`,
  `cellUpwindBiasedPoly_congr`.
- Coarse pointwise `L^∞`, `W^{1,∞}`, `W^{2,∞}` bounds:
  `abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le`, `abs_sub_cellCompositeInterpPoly_coarse_le`,
  `abs_sub_cellCompositeInterpPoly_fine_le`,
  `abs_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le`,
  `abs_deriv_cellUpwindBiasedPoly_layer_shishkin_le`,
  `abs_deriv_sub_cellUpwindBiasedPoly_shishkin_coarse_le`,
  `abs_deriv_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le`,
  `abs_deriv_deriv_cellUpwindBiasedPoly_layer_shishkin_le`.
- Lemma 6: `coarse_l2_sub_upwindBiasedProj_le`,
  `coarse_l2_sub_compositeInterp_add_le`, `fine_l2_sub_compositeInterp_add_le`,
  `coarse_h1_sub_compositeInterp_le`, `ddgCoarseEnergyNorm_sub_upwindBiasedProj_le`,
  `ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm3`,
  `ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_penaltyScheduleThm3`,
  `ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm4`.
- Theorem 2 & `G_k - π` bridge: `ddgEnergyNorm_sub_compositeInterp_le`,
  `ddgEnergyNorm_sub_compositeInterp_le_penaltyScheduleThm3`,
  `ddgEnergyNorm_gaussLobattoProj_sub_compositeInterp_le_thm3`,
  `ddgEnergyNorm_gaussLobattoProj_sub_compositeInterp_le_thm4`.

## Source correspondence
Section 4.2 (`\label{lem:interpolation-error}`, lines 647–751) and Section 5
(`lines 1125–1139`, `1272–1288`).

## Formalization Notes
None (uses the coarse-submesh composite interpolation `compositeInterp` documented in
`Projections.lean` and `README.md#formalization-notes`). -/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff

/-! ### 1. Coarse-Submesh Uniformity and Upwind-Biased Congruence -/

section Congruence

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Congruence of `upwindBiasedProj` when two `HasCellTraces` functions agree on `[a, b]`
(`0 < θ`). -/
theorem upwindBiasedProj_congr {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {u v : ℝ → ℝ}
    (hu : HasCellTraces P u) (hv : HasCellTraces P v) (heq : Set.EqOn u v (Set.Icc a b)) :
    upwindBiasedProj P k θ u = upwindBiasedProj P k θ v := by
  have hcell : ∀ j : Fin N, Set.EqOn u v (P.cell j) := fun j ↦
    heq.mono ((P.cell_subset_closedCell j).trans (P.closedCell_subset_Icc j))
  have hcell_last : Set.EqOn u v (P.cell ⟨N - 1, Nat.sub_lt P.pos_N one_pos⟩) := hcell _
  have hlast_eq : P.node (⟨N - 1, Nat.sub_lt P.pos_N one_pos⟩ : Fin N).succ = b :=
    (congrArg P.node (Fin.ext (by simp [Fin.succ]; have := P.hN; omega))).trans P.node_last_eq
  have hlast_lt : P.node ⟨N - 1, by have := P.hN; omega⟩ < b :=
    (P.node_castSucc_lt_succ ⟨N - 1, Nat.sub_lt P.pos_N one_pos⟩).trans_eq hlast_eq
  have hleft_last : leftLim u b = leftLim v b := by
    have hsub : Set.Ioo (P.node ⟨N - 1, by have := P.hN; omega⟩) b ⊆
        P.cell ⟨N - 1, Nat.sub_lt P.pos_N one_pos⟩ := fun x hx ↦ by
      rw [Partition1D.mem_cell]; exact ⟨hx.1, hx.2.trans_eq hlast_eq.symm⟩
    exact leftLim_congr_Ioo hlast_lt (hcell_last.mono hsub)
  have his := (isUpwindBiasedProj_def P k θ v _).mp
    (isUpwindBiasedProj_upwindBiasedProj P (k := k) hθ (fun j ↦ hv.integrableOn_cell j))
  refine (eq_upwindBiasedProj_of_isUpwindBiasedProj P (k := k) hθ
    (fun j ↦ hu.integrableOn_cell j) ((isUpwindBiasedProj_def P k θ u _).mpr ⟨?_, ?_, ?_⟩)).symm
  · intro j q hq
    exact (his.1 j q hq).trans
      (cellInner_congr_eqOn P j (hcell j).symm (Set.eqOn_refl _ _))
  · intro j hj0 hjN
    refine (his.2.1 j hj0 hjN).trans ?_
    rw [upwindTrace_def, upwindTrace_def]
    have hR : rightLim v (P.node j) = rightLim u (P.node j) := by
      let jR : Fin N := ⟨j.val, hjN⟩
      exact rightLim_congr_Ioo (P.node_castSucc_lt_succ jR)
        ((hcell jR).symm.mono fun _ hx ↦ hx)
    have hL : leftLim v (P.node j) = leftLim u (P.node j) := by
      let jL : Fin N := ⟨j.val - 1, by omega⟩
      have hsucc : P.node jL.succ = P.node j := congrArg P.node (Fin.ext (by dsimp [jL]; omega))
      exact leftLim_congr_Ioo (hsucc ▸ P.node_castSucc_lt_succ jL)
        ((hcell jL).symm.mono fun x hx ↦ by rw [Partition1D.mem_cell, hsucc]; exact hx)
    rw [hR, hL]
  · exact his.2.2.trans (by rw [P.node_last_eq]; exact hleft_last.symm)

/-- Congruence of `cellUpwindBiasedPoly` when two `HasCellTraces` functions agree on `[a, b]`
(`0 < θ`). -/
theorem cellUpwindBiasedPoly_congr {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {u v : ℝ → ℝ}
    (hu : HasCellTraces P u) (hv : HasCellTraces P v) (heq : Set.EqOn u v (Set.Icc a b))
    (j : Fin N) : cellUpwindBiasedPoly P k θ u j = cellUpwindBiasedPoly P k θ v j := by
  have h1 := congrArg (fun z : dgSpace P k ↦ dgCellPoly P z j)
    (upwindBiasedProj_congr P (k := k) hθ hu hv heq)
  simpa [dgCellPoly_upwindBiasedProj] using h1

end Congruence

section CoarseUniformity

variable {ε α σ : ℝ} {N : ℕ}

/-- Every cell of the coarse Shishkin subpartition has length equal to its `maxStep`. -/
theorem coarseSubpartition_shishkinMesh_cellLen_eq_maxStep (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (j : Fin (N / 2)) :
    let Pc := (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    Pc.cellLen j = Pc.maxStep := by
  intro Pc
  refine le_antisymm (Pc.cellLen_le_maxStep j) (Pc.maxStep_le_iff.mpr fun i ↦ ?_)
  rw [Partition1D.coarseSubpartition_cellLen, Partition1D.coarseSubpartition_cellLen,
    shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ i.isLt,
    shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ j.isLt]

/-- The coarse Shishkin subpartition satisfies `Pc.maxStep ≤ 2 * (N : ℝ)⁻¹`. -/
theorem coarseSubpartition_shishkinMesh_maxStep_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)).maxStep ≤ 2 * (N : ℝ)⁻¹ := by
  let Pc := (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
    (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
  refine Pc.maxStep_le_iff.mpr fun i ↦ ?_
  rw [Partition1D.coarseSubpartition_cellLen, ← div_eq_mul_inv]
  exact shishkinMesh_cellLen_coarse_le_two_div hN hEven hε hα hσ hτ i.isLt

end CoarseUniformity

/-! ### 2. Private Helpers and Explicit Coarse-Mesh Constants -/

private structure CShCfg (ε α σ : ℝ) (N : ℕ) where
  hN : 4 ≤ N
  hEven : Even N
  hε : 0 < ε
  hα : 0 < α
  hσ : 0 < σ
  hτ : shishkinTau ε α σ N ≤ 1 / 2

section PrivHelpers

variable {ε α σ : ℝ} {N : ℕ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ} {C_reg : ℝ}

private noncomputable abbrev CShCfg.P (M : CShCfg ε α σ N) : Partition1D 0 1 N :=
  shishkinMesh ε α σ N M.hN M.hEven M.hε M.hα M.hσ M.hτ

private abbrev CShCfg.h1 (M : CShCfg ε α σ N) : 1 ≤ N / 2 := one_le_half_of_four_le M.hN
private abbrev CShCfg.h2 (M : CShCfg ε α σ N) : N / 2 < N := half_lt_of_four_le M.hN

private noncomputable abbrev CShCfg.Pc (M : CShCfg ε α σ N) :=
  M.P.coarseSubpartition (N / 2) M.h1 M.h2

private abbrev CShCfg.cI (M : CShCfg ε α σ N) (j : Fin (N / 2)) : Fin N :=
  ⟨j.val, j.isLt.trans M.h2⟩

private lemma CShCfg.hp (M : CShCfg ε α σ N) : (0 : ℝ) < N := by
  have := M.hN; exact_mod_cast (by omega : 0 < N)

private lemma CShCfg.hN1 (M : CShCfg ε α σ N) : (1 : ℝ) ≤ N := by
  have := M.hN; exact_mod_cast (by omega : 1 ≤ N)

private lemma CShCfg.pc_Icc_sub (M : CShCfg ε α σ N) :
    Set.Icc (0 : ℝ) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) ⊆ Set.Icc 0 1 := fun _ hx ↦
  ⟨hx.1, hx.2.trans (M.P.node_le_right _)⟩

private lemma CShCfg.clen_inv_le (M : CShCfg ε α σ N) (j : Fin (N / 2)) :
    (M.Pc.cellLen j)⁻¹ ≤ (N : ℝ) := by
  rw [Partition1D.coarseSubpartition_cellLen]
  exact inv_le_of_inv_le₀ M.hp
    (one_div (N : ℝ) ▸ one_div_le_shishkinMesh_cellLen_coarse M.hN M.hEven M.hε M.hα M.hσ M.hτ
      j.isLt)

private lemma CShCfg.clen_le (M : CShCfg ε α σ N) (j : Fin (N / 2)) :
    M.Pc.cellLen j ≤ 2 * (N : ℝ)⁻¹ :=
  (M.Pc.cellLen_le_maxStep j).trans
    (coarseSubpartition_shishkinMesh_maxStep_le M.hN M.hEven M.hε M.hα M.hσ M.hτ)

private lemma nn_Creg (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) : 0 ≤ C_reg :=
  (abs_nonneg _).trans (h.abs_iteratedDeriv_smooth_le (Nat.zero_le q) ⟨le_rfl, zero_le_one⟩)

private lemma contOn_w (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) :
    ContinuousOn w (Set.Icc 0 1) :=
  (h.contDiff_smooth.continuous.add h.contDiff_layer.continuous).continuousOn.congr fun _ hx ↦
    h.eq_add_on_Icc hx

private lemma deriv_eq_add_Ioo (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) :
    Set.EqOn (deriv w) (deriv S + deriv E) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦
  (eqOn_deriv_of_eqOn_Ioo (fun _ hy ↦ h.eq_add_on_Icc (Set.Ioo_subset_Icc_self hy)) hx).trans
    (deriv_add (h.contDiff_smooth.differentiable (by simp) x)
      (h.contDiff_layer.differentiable (by simp) x))

private lemma deriv_eq_add_Icc (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg)
    (hw1 : ContDiff ℝ 1 w) : Set.EqOn (deriv w) (deriv S + deriv E) (Set.Icc (0 : ℝ) 1) :=
  fun x hx ↦
    ((hw1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)).symm.trans <|
    ((((h.contDiff_smooth.differentiable (by simp) x).hasDerivAt.add
      (h.contDiff_layer.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt.congr
      (fun _ hy ↦ h.eq_add_on_Icc hy) (h.eq_add_on_Icc hx)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx))

private lemma layer_coarse_bd (M : CShCfg ε α σ N)
    (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) {m : ℕ} (hm : m ≤ q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩)) :
    |iteratedDeriv m E x| ≤ C_reg * ε ^ (-(m : ℝ)) * (N : ℝ) ^ (-σ) :=
  (h.abs_iteratedDeriv_layer_le hm (M.pc_Icc_sub hx)).trans <|
    mul_le_mul_of_nonneg_left
      (shishkinMesh_exp_le_of_le_half M.hN M.hEven M.hε M.hα M.hσ M.hτ hx.2)
      (mul_nonneg (nn_Creg h) (Real.rpow_nonneg M.hε.le _))

private lemma poly_upwind_add (M : CShCfg ε α σ N) {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) (j : Fin (N / 2)) :
    cellUpwindBiasedPoly M.Pc k θ w j =
      cellUpwindBiasedPoly M.Pc k θ S j + cellUpwindBiasedPoly M.Pc k θ E j := by
  have hct_w := hasCellTraces_of_continuousOn_Icc M.Pc ((contOn_w h).mono M.pc_Icc_sub)
  have hct_S := hasCellTraces_of_continuousOn_Icc M.Pc h.contDiff_smooth.continuous.continuousOn
  have hct_E := hasCellTraces_of_continuousOn_Icc M.Pc h.contDiff_layer.continuous.continuousOn
  rw [cellUpwindBiasedPoly_congr M.Pc hθ hct_w (hct_S.add hct_E)
      (fun _ hy ↦ h.eq_add_on_Icc (M.pc_Icc_sub hy)) j,
    cellUpwindBiasedPoly_add M.Pc k θ hct_S hct_E j]

private lemma proj_upwind_add (M : CShCfg ε α σ N) {k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) :
    (upwindBiasedProj M.Pc k θ w).1 =
      (upwindBiasedProj M.Pc k θ S).1 + (upwindBiasedProj M.Pc k θ E).1 := by
  have hct_w := hasCellTraces_of_continuousOn_Icc M.Pc ((contOn_w h).mono M.pc_Icc_sub)
  have hct_S := hasCellTraces_of_continuousOn_Icc M.Pc h.contDiff_smooth.continuous.continuousOn
  have hct_E := hasCellTraces_of_continuousOn_Icc M.Pc h.contDiff_layer.continuous.continuousOn
  rw [upwindBiasedProj_congr M.Pc hθ hct_w (hct_S.add hct_E)
      (fun _ hy ↦ h.eq_add_on_Icc (M.pc_Icc_sub hy)),
    upwindBiasedProj_add M.Pc k θ hct_S hct_E, Submodule.coe_add]

private lemma memLp_cell {c d : ℝ} {M : ℕ} (Q : Partition1D c d M) (j : Fin M) {u v : ℝ → ℝ}
    (hv : ContinuousOn v (Q.closedCell j)) (huv : Set.EqOn u v (Q.cell j)) :
    MemLp u 2 (volume.restrict (Q.cell j)) :=
  (hv.memLp_restrict_of_subset_isCompact (Q.isCompact_closedCell j) (Q.measurableSet_cell j)
    (Q.cell_subset_closedCell j) 2).ae_eq
    (ae_restrict_of_forall_mem (Q.measurableSet_cell j) fun _ hx ↦ (huv hx).symm)

private lemma sqrt_sum_le_of_cell_inf {c d : ℝ} {M : ℕ} (Q : Partition1D c d M) (hd : d - c ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) {u : ℝ → ℝ}
    (hu : ∀ j, cellNormSq Q j u ≤ Q.cellLen j * B ^ 2) :
    Real.sqrt (∑ j : Fin M, cellNormSq Q j u) ≤ B := by
  refine Real.sqrt_le_iff.mpr ⟨hB, ?_⟩
  have hs : ∑ j : Fin M, cellNormSq Q j u ≤ (d - c) * B ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ hu j).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right Q.sum_cellLen.le
        (sq_nonneg B)))
  exact hs.trans (mul_le_of_le_one_left (sq_nonneg B) hd)

private lemma sqrt_sum_add_le_aux {M : ℕ} {a b c : Fin M → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (∑ i, c i ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ pow_le_pow_left₀ (hc i) (h i) 2
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hs
  have hcs : ∑ i : Fin M, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) :=
    (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ a b)).trans_eq
      (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
  nlinarith [hcs, Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (a i)),
    Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (b i))]

end PrivHelpers

section Constants

/-- Explicit constant for coarse-mesh `L^∞` upwind-biased error
(`\eqref{eq:interpolation-error-14}`). -/
noncomputable def shishkinCoarseUpwindInfConst (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  (upwindBiasedErrInfConst0 k θ * 2 ^ (k + 1) + 1 + upwindBiasedStabConst k θ) * C_reg

/-- Unfolded definition of `shishkinCoarseUpwindInfConst`. -/
theorem shishkinCoarseUpwindInfConst_def (k : ℕ) (θ C_reg : ℝ) :
    shishkinCoarseUpwindInfConst k θ C_reg =
      (upwindBiasedErrInfConst0 k θ * 2 ^ (k + 1) + 1 + upwindBiasedStabConst k θ) * C_reg := by
  rfl

/-- Strict positivity of `shishkinCoarseUpwindInfConst`. -/
theorem shishkinCoarseUpwindInfConst_pos {k : ℕ} {θ C_reg : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hC : 0 < C_reg) : 0 < shishkinCoarseUpwindInfConst k θ C_reg :=
  have := upwindBiasedErrInfConst0_pos k hθ₁ hθ₂
  have := upwindBiasedStabConst_pos k hθ₁ hθ₂
  shishkinCoarseUpwindInfConst_def .. ▸ by positivity

/-- Explicit constant for coarse-mesh smooth first-derivative error `(S - P_c^{(θ)} S)'`. -/
noncomputable def shishkinCoarseUpwindSmoothDerivConst (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  upwindBiasedErrInfConst1 k θ * 2 ^ k * C_reg

/-- Unfolded definition of `shishkinCoarseUpwindSmoothDerivConst`. -/
theorem shishkinCoarseUpwindSmoothDerivConst_def (k : ℕ) (θ C_reg : ℝ) :
    shishkinCoarseUpwindSmoothDerivConst k θ C_reg =
      upwindBiasedErrInfConst1 k θ * 2 ^ k * C_reg := by rfl

/-- Explicit constant for coarse-mesh layer projection derivative `(P_c^{(θ)} E)'`. -/
noncomputable def shishkinCoarseUpwindLayerDerivConst (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  2 * (k : ℝ) ^ 2 * upwindBiasedStabConst k θ * C_reg

/-- Unfolded definition of `shishkinCoarseUpwindLayerDerivConst`. -/
theorem shishkinCoarseUpwindLayerDerivConst_def (k : ℕ) (θ C_reg : ℝ) :
    shishkinCoarseUpwindLayerDerivConst k θ C_reg =
      2 * (k : ℝ) ^ 2 * upwindBiasedStabConst k θ * C_reg := by rfl

/-- Explicit constant for coarse-mesh pointwise first-derivative error `(w - P_c^{(θ)} w)'`. -/
noncomputable def shishkinCoarseUpwindDerivConst (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  shishkinCoarseUpwindSmoothDerivConst k θ C_reg + C_reg +
    shishkinCoarseUpwindLayerDerivConst k θ C_reg

/-- Unfolded definition of `shishkinCoarseUpwindDerivConst`. -/
theorem shishkinCoarseUpwindDerivConst_def (k : ℕ) (θ C_reg : ℝ) :
    shishkinCoarseUpwindDerivConst k θ C_reg =
      shishkinCoarseUpwindSmoothDerivConst k θ C_reg + C_reg +
        shishkinCoarseUpwindLayerDerivConst k θ C_reg := by rfl

/-- Explicit constant for coarse-mesh smooth second-derivative error `(S - P_c^{(θ)} S)''`. -/
noncomputable def shishkinCoarseUpwindSmoothDeriv2Const (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  upwindBiasedErrInfConst2 k θ * 2 ^ (k - 1) * C_reg

/-- Unfolded definition of `shishkinCoarseUpwindSmoothDeriv2Const`. -/
theorem shishkinCoarseUpwindSmoothDeriv2Const_def (k : ℕ) (θ C_reg : ℝ) :
    shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg =
      upwindBiasedErrInfConst2 k θ * 2 ^ (k - 1) * C_reg := by rfl

/-- Explicit constant for coarse-mesh layer projection second derivative `(P_c^{(θ)} E)''`. -/
noncomputable def shishkinCoarseUpwindLayerDeriv2Const (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  4 * (k : ℝ) ^ 4 * upwindBiasedStabConst k θ * C_reg

/-- Unfolded definition of `shishkinCoarseUpwindLayerDeriv2Const`. -/
theorem shishkinCoarseUpwindLayerDeriv2Const_def (k : ℕ) (θ C_reg : ℝ) :
    shishkinCoarseUpwindLayerDeriv2Const k θ C_reg =
      4 * (k : ℝ) ^ 4 * upwindBiasedStabConst k θ * C_reg := by rfl

/-- Explicit constant for `\eqref{eq:interpolation-error-11}`. -/
noncomputable def shishkinCoarseUpwindL2AddConst (k : ℕ) (θ C_reg : ℝ) : ℝ :=
  upwindBiasedErrInfConst0 k θ * 2 ^ (k + 1) * C_reg + shishkinCoarseUpwindInfConst k θ C_reg

/-- Unfolded definition of `shishkinCoarseUpwindL2AddConst`. -/
theorem shishkinCoarseUpwindL2AddConst_def (k : ℕ) (θ C_reg : ℝ) :
    shishkinCoarseUpwindL2AddConst k θ C_reg =
      upwindBiasedErrInfConst0 k θ * 2 ^ (k + 1) * C_reg +
        shishkinCoarseUpwindInfConst k θ C_reg := by rfl

/-- Explicit constant for `\eqref{eq:interpolation-error-13}` (`H^1` coarse-submesh bound). -/
noncomputable def shishkinCoarseUpwindH1Const (k : ℕ) (α θ C_reg : ℝ) : ℝ :=
  shishkinCoarseUpwindSmoothDerivConst k θ C_reg + C_reg / Real.sqrt (2 * α) +
    shishkinCoarseUpwindLayerDerivConst k θ C_reg

/-- Unfolded definition of `shishkinCoarseUpwindH1Const`. -/
theorem shishkinCoarseUpwindH1Const_def (k : ℕ) (α θ C_reg : ℝ) :
    shishkinCoarseUpwindH1Const k α θ C_reg =
      shishkinCoarseUpwindSmoothDerivConst k θ C_reg + C_reg / Real.sqrt (2 * α) +
        shishkinCoarseUpwindLayerDerivConst k θ C_reg := by rfl

/-- Explicit constant for the general coarse-submesh energy bound `\eqref{eq:DG-energy-norm-11}`. -/
noncomputable def shishkinCoarseUpwindEnergyConst (k : ℕ) (α γ θ C_reg c_hi : ℝ) : ℝ :=
  shishkinCoarseUpwindH1Const k α θ C_reg +
    (Real.sqrt γ + 2 * Real.sqrt c_hi) * shishkinCoarseUpwindInfConst k θ C_reg

/-- Unfolded definition of `shishkinCoarseUpwindEnergyConst`. -/
theorem shishkinCoarseUpwindEnergyConst_def (k : ℕ) (α γ θ C_reg c_hi : ℝ) :
    shishkinCoarseUpwindEnergyConst k α γ θ C_reg c_hi =
      shishkinCoarseUpwindH1Const k α θ C_reg +
        (Real.sqrt γ + 2 * Real.sqrt c_hi) * shishkinCoarseUpwindInfConst k θ C_reg := by rfl

/-- Explicit constant for the Theorem 3/4 specializations of `\eqref{eq:DG-energy-norm-11}`. -/
noncomputable def shishkinCoarseUpwindEnergyRegimeConst (k : ℕ) (α γ θ C_reg C_ε c_hi : ℝ) : ℝ :=
  shishkinCoarseUpwindEnergyConst k α γ θ C_reg c_hi * (2 * Real.sqrt C_ε + 3)

/-- Unfolded definition of `shishkinCoarseUpwindEnergyRegimeConst`. -/
theorem shishkinCoarseUpwindEnergyRegimeConst_def (k : ℕ) (α γ θ C_reg C_ε c_hi : ℝ) :
    shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi =
      shishkinCoarseUpwindEnergyConst k α γ θ C_reg c_hi * (2 * Real.sqrt C_ε + 3) := by rfl

/-- Explicit constant for Theorem 2: global composite interpolation error. -/
noncomputable def shishkinCompositeEnergyConst (k : ℕ) (α γ σ θ C_reg C_ε c_hi : ℝ) : ℝ :=
  shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi +
    shishkinFineEnergyConst k α γ σ C_reg

/-- Unfolded definition of `shishkinCompositeEnergyConst`. -/
theorem shishkinCompositeEnergyConst_def (k : ℕ) (α γ σ θ C_reg C_ε c_hi : ℝ) :
    shishkinCompositeEnergyConst k α γ σ θ C_reg C_ε c_hi =
      shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi +
        shishkinFineEnergyConst k α γ σ C_reg := by rfl

/-- Explicit constant for the `‖G_k w - π w‖_E` bridge in Theorems 3 and 4. -/
noncomputable def shishkinGLSubCompositeConst (k : ℕ) (α γ θ C_reg C_ε c_hi : ℝ) : ℝ :=
  shishkinCoarseEnergyRegimeConst k α γ C_reg C_ε +
    shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi

/-- Unfolded definition of `shishkinGLSubCompositeConst`. -/
theorem shishkinGLSubCompositeConst_def (k : ℕ) (α γ θ C_reg C_ε c_hi : ℝ) :
    shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi =
      shishkinCoarseEnergyRegimeConst k α γ C_reg C_ε +
        shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi := by rfl

end Constants

/-! ### 3. Coarse-Mesh Pointwise `L^∞`, `W^{1,∞}`, and `W^{2,∞}` Bounds -/

section CoarsePointwise

variable {ε α σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Coarse-mesh pointwise `L^∞` error bound for `cellUpwindBiasedPoly` on `Pc` (`k + 1 ≤ σ`). -/
theorem abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) {x : ℝ}
    (hx : x ∈ ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)).closedCell j) :
    |w x - (cellUpwindBiasedPoly
      ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
        (one_le_half_of_four_le hN) (half_lt_of_four_le hN)) k θ w j).eval x| ≤
      shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp
  have hθ0 : 0 < θ := by linarith
  have hc0 := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have hst := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have hxI : x ∈ Set.Icc (0 : ℝ) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) :=
    M.Pc.closedCell_subset_Icc j hx
  have hr : (N : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-((k : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le M.hN1 (by linarith)
  have hmax : M.Pc.maxStep ^ (k + 1) ≤ 2 ^ (k + 1) * (N : ℝ) ^ (-((k : ℝ) + 1)) :=
    (pow_le_pow_left₀ M.Pc.maxStep_nonneg
      (coarseSubpartition_shishkinMesh_maxStep_le hN hEven hε hα hσ hτ) _).trans_eq <| by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) (k + 1),
        ← Real.rpow_neg (Nat.cast_nonneg N)]; norm_cast
  have hS : |S x - (cellUpwindBiasedPoly M.Pc k θ S j).eval x| ≤
      upwindBiasedErrInfConst0 k θ * (2 ^ (k + 1) * (N : ℝ) ^ (-((k : ℝ) + 1))) * C_reg :=
    (abs_sub_cellUpwindBiasedPoly_le M.Pc k hθ₁ hθ₂ (hdecomp.contDiff_smooth.of_le (by simp))
      (fun _ hy ↦ hdecomp.abs_iteratedDeriv_smooth_le le_rfl (M.pc_Icc_sub hy)) j hx).trans
      (by gcongr)
  have hE0 : ∀ y ∈ Set.Icc (0 : ℝ) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩),
      |E y| ≤ C_reg * (N : ℝ) ^ (-σ) := fun y hy ↦ by
    simpa [iteratedDeriv_zero] using layer_coarse_bd M hdecomp (Nat.zero_le _) hy
  have hPE : |(cellUpwindBiasedPoly M.Pc k θ E j).eval x| ≤
      upwindBiasedStabConst k θ * (C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) :=
    (abs_eval_cellUpwindBiasedPoly_le M.Pc hθ₁ hθ₂
      hdecomp.contDiff_layer.continuous.continuousOn hE0 j hx).trans (by gcongr)
  have hE : |E x| ≤ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := (hE0 x hxI).trans (by gcongr)
  rw [hdecomp.eq_add_on_Icc (M.pc_Icc_sub hxI), poly_upwind_add M hθ0 hdecomp j,
    Polynomial.eval_add, show S x + E x - ((cellUpwindBiasedPoly M.Pc k θ S j).eval x +
      (cellUpwindBiasedPoly M.Pc k θ E j).eval x) =
      (S x - (cellUpwindBiasedPoly M.Pc k θ S j).eval x) +
      (E x - (cellUpwindBiasedPoly M.Pc k θ E j).eval x) by ring,
    shishkinCoarseUpwindInfConst_def]
  exact ((abs_add_le _ _).trans (add_le_add hS ((abs_sub _ _).trans (add_le_add hE hPE)))).trans_eq
    (by ring)

/-- Lemma 6 (`\eqref{eq:interpolation-error-14}`, line 653): coarse-cell `L^∞` composite
interpolation error (`j.val < N / 2`). -/
theorem abs_sub_cellCompositeInterpPoly_coarse_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    {j : Fin N} (hj : j.val < N / 2) {x : ℝ}
    (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell j) :
    |w x - (cellCompositeInterpPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w j).eval x| ≤
      shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  rw [cellCompositeInterpPoly_of_lt _ _ _ _ _ _ _ hj]
  exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂ hdecomp
    ⟨j.val, hj⟩ (by rwa [Partition1D.coarseSubpartition_closedCell])

/-- Lemma 6 (`\eqref{eq:interpolation-error-15}`, line 654): fine-cell `L^∞` composite
interpolation error (`N / 2 ≤ j.val`). -/
theorem abs_sub_cellCompositeInterpPoly_fine_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    {j : Fin N} (hj : N / 2 ≤ j.val) {x : ℝ}
    (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell j) :
    |w x - (cellCompositeInterpPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w j).eval x| ≤
      shishkinFineInfConst k α σ C_reg * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  rw [cellCompositeInterpPoly_of_ge _ _ _ _ _ _ _ hj]
  exact abs_sub_cellGaussLobattoPoly_shishkin_fine_le hN hEven hε hα hσ hτ hk hdecomp hj hx

/-- Coarse-mesh smooth first-derivative error bound `|(S - P_c^{(θ)} S)'(x)| ≤ C N^{-k}`. -/
theorem abs_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) {x : ℝ}
    (hx : x ∈ ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)).closedCell j) :
    |deriv S x - (cellUpwindBiasedPoly
      ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
        (one_le_half_of_four_le hN) (half_lt_of_four_le hN)) k θ S j).derivative.eval x| ≤
      shishkinCoarseUpwindSmoothDerivConst k θ C_reg * (N : ℝ) ^ (-(k : ℝ)) := by
  let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp; have hc1 := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
  have hpow : M.Pc.cellLen j ^ k ≤ 2 ^ k * (N : ℝ) ^ (-(k : ℝ)) :=
    (pow_le_pow_left₀ (M.Pc.cellLen_pos j).le (M.clen_le j) k).trans_eq <| by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_neg (Nat.cast_nonneg N)]
  rw [shishkinCoarseUpwindSmoothDerivConst_def]
  exact ((abs_deriv_sub_cellUpwindBiasedPoly_le_of_uniform M.Pc hk hθ₁ hθ₂
    (hdecomp.contDiff_smooth.of_le (by simp))
    (fun _ hy ↦ hdecomp.abs_iteratedDeriv_smooth_le le_rfl (M.pc_Icc_sub hy)) j
    (coarseSubpartition_shishkinMesh_cellLen_eq_maxStep hN hEven hε hα hσ hτ j) hx).trans
    (show _ ≤ upwindBiasedErrInfConst1 k θ * (2 ^ k * (N : ℝ) ^ (-(k : ℝ))) * C_reg by
      gcongr)).trans_eq (by ring)

/-- Coarse-mesh layer projection first-derivative bound `|(P_c^{(θ)} E)'(x)| ≤ C N^{1 - σ}`. -/
theorem abs_deriv_cellUpwindBiasedPoly_layer_shishkin_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {q : ℕ} (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg)
    (j : Fin (N / 2)) {x : ℝ}
    (hx : x ∈ ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)).closedCell j) :
    |(cellUpwindBiasedPoly
      ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
        (one_le_half_of_four_le hN) (half_lt_of_four_le hN)) k θ E j).derivative.eval x| ≤
      shishkinCoarseUpwindLayerDerivConst k θ C_reg * (N : ℝ) ^ (1 - σ) := by
  let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp; have hst := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have hE0 : ∀ y ∈ Set.Icc (0 : ℝ) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩),
      |E y| ≤ C_reg * (N : ℝ) ^ (-σ) := fun y hy ↦ by
    simpa [iteratedDeriv_zero] using layer_coarse_bd M hdecomp (Nat.zero_le _) hy
  have hmkv := abs_eval_derivative_le_cell M.Pc j (natDegree_cellUpwindBiasedPoly_le M.Pc k θ E j)
    (fun _ hy ↦ abs_eval_cellUpwindBiasedPoly_le M.Pc hθ₁ hθ₂
      hdecomp.contDiff_layer.continuous.continuousOn hE0 j hy) hx
  have hinv := M.clen_inv_le j
  rw [div_eq_mul_inv] at hmkv
  rw [shishkinCoarseUpwindLayerDerivConst_def]
  exact (hmkv.trans (show 2 * (k : ℝ) ^ 2 * (M.Pc.cellLen j)⁻¹ *
      (upwindBiasedStabConst k θ * (C_reg * (N : ℝ) ^ (-σ))) ≤
      2 * (k : ℝ) ^ 2 * (N : ℝ) * (upwindBiasedStabConst k θ * (C_reg * (N : ℝ) ^ (-σ))) by
        gcongr)).trans_eq <| by
    rw [Real.rpow_sub M.hp, Real.rpow_one, Real.rpow_neg M.hp.le, div_eq_mul_inv]; ring

/-- Coarse-mesh pointwise first-derivative error bound for `w - P_c^{(θ)} w` on `Pc.closedCell j`
(given `ContDiff ℝ 1 w`). -/
theorem abs_deriv_sub_cellUpwindBiasedPoly_shishkin_coarse_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hw1 : ContDiff ℝ 1 w)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) {x : ℝ}
    (hx : x ∈ ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)).closedCell j) :
    |deriv w x - (cellUpwindBiasedPoly
      ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
        (one_le_half_of_four_le hN) (half_lt_of_four_le hN)) k θ w j).derivative.eval x| ≤
      shishkinCoarseUpwindDerivConst k θ C_reg *
        ((N : ℝ) ^ (-(k : ℝ)) + ε⁻¹ * (N : ℝ) ^ (-σ) + (N : ℝ) ^ (1 - σ)) := by
  let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp; have hθ0 : 0 < θ := by linarith
  have hxI := M.Pc.closedCell_subset_Icc j hx
  have hS := abs_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le hN hEven hε hα hσ hτ hk hθ₁ hθ₂
    hdecomp j hx
  have hPE := abs_deriv_cellUpwindBiasedPoly_layer_shishkin_le (k := k) hN hEven hε hα hσ hτ hθ₁
    hθ₂ hdecomp j hx
  have hE : |deriv E x| ≤ C_reg * ε⁻¹ * (N : ℝ) ^ (-σ) := by
    simpa [iteratedDeriv_one, Real.rpow_neg_one] using
      layer_coarse_bd M hdecomp (m := 1) (by omega) hxI
  have h1 : 0 ≤ shishkinCoarseUpwindSmoothDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindSmoothDerivConst_def]
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le; positivity
  have h2 : 0 ≤ shishkinCoarseUpwindLayerDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindLayerDerivConst_def]
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  rw [deriv_eq_add_Icc hdecomp hw1 (M.pc_Icc_sub hxI), Pi.add_apply,
    poly_upwind_add M hθ0 hdecomp j, Polynomial.derivative_add, Polynomial.eval_add,
    show deriv S x + deriv E x - ((cellUpwindBiasedPoly M.Pc k θ S j).derivative.eval x +
      (cellUpwindBiasedPoly M.Pc k θ E j).derivative.eval x) =
      (deriv S x - (cellUpwindBiasedPoly M.Pc k θ S j).derivative.eval x) +
      (deriv E x - (cellUpwindBiasedPoly M.Pc k θ E j).derivative.eval x) by ring,
    shishkinCoarseUpwindDerivConst_def]
  have htri := (abs_add_le _ _).trans (add_le_add hS ((abs_sub _ _).trans (add_le_add hE hPE)))
  have hA : 0 ≤ (N : ℝ) ^ (-(k : ℝ)) := by positivity
  have hB : 0 ≤ ε⁻¹ * (N : ℝ) ^ (-σ) := by positivity
  have hC : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  nlinarith [mul_nonneg h1 hB, mul_nonneg h1 hC, mul_nonneg hC0 hA, mul_nonneg hC0 hC,
    mul_nonneg h2 hA, mul_nonneg h2 hB]

/-- Coarse-mesh smooth second-derivative error bound `|(S - P_c^{(θ)} S)''(x)| ≤ C N^{1 - k}`. -/
theorem abs_deriv_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg)
    (j : Fin (N / 2)) {x : ℝ}
    (hx : x ∈ ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)).closedCell j) :
    |deriv (deriv S) x - (cellUpwindBiasedPoly
      ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
        (one_le_half_of_four_le hN) (half_lt_of_four_le hN)) k θ S j).derivative.derivative.eval
        x| ≤ shishkinCoarseUpwindSmoothDeriv2Const k θ C_reg * (N : ℝ) ^ (1 - (k : ℝ)) := by
  let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp; have hc2 := (upwindBiasedErrInfConst2_pos k hθ₁ hθ₂).le
  have hpow : M.Pc.cellLen j ^ (k - 1) ≤ 2 ^ (k - 1) * (N : ℝ) ^ (1 - (k : ℝ)) :=
    (pow_le_pow_left₀ (M.Pc.cellLen_pos j).le (M.clen_le j) (k - 1)).trans_eq <| by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) (k - 1),
        ← Real.rpow_neg (Nat.cast_nonneg N), Nat.cast_sub hk, Nat.cast_one]
      congr 2; ring
  rw [shishkinCoarseUpwindSmoothDeriv2Const_def]
  exact ((abs_deriv_deriv_sub_cellUpwindBiasedPoly_le_of_uniform M.Pc hk hθ₁ hθ₂
    (hdecomp.contDiff_smooth.of_le (by simp))
    (fun _ hy ↦ hdecomp.abs_iteratedDeriv_smooth_le le_rfl (M.pc_Icc_sub hy)) j
    (coarseSubpartition_shishkinMesh_cellLen_eq_maxStep hN hEven hε hα hσ hτ j) hx).trans
    (show _ ≤ upwindBiasedErrInfConst2 k θ * (2 ^ (k - 1) * (N : ℝ) ^ (1 - (k : ℝ))) * C_reg by
      gcongr)).trans_eq (by ring)

/-- Coarse-mesh layer projection second-derivative bound `|(P_c^{(θ)} E)''(x)| ≤ C N^{2 - σ}`. -/
theorem abs_deriv_deriv_cellUpwindBiasedPoly_layer_shishkin_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {q : ℕ} (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg)
    (j : Fin (N / 2)) {x : ℝ}
    (hx : x ∈ ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)).closedCell j) :
    |(cellUpwindBiasedPoly
      ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
        (one_le_half_of_four_le hN) (half_lt_of_four_le hN)) k θ E j).derivative.derivative.eval
        x| ≤ shishkinCoarseUpwindLayerDeriv2Const k θ C_reg * (N : ℝ) ^ (2 - σ) := by
  let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp; have hst := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le
  have hdeg : (cellUpwindBiasedPoly M.Pc k θ E j).derivative.natDegree ≤ k :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans (natDegree_cellUpwindBiasedPoly_le M.Pc k θ E j))
  have hmkv := abs_eval_derivative_le_cell M.Pc j hdeg
    (fun _ hy ↦ abs_deriv_cellUpwindBiasedPoly_layer_shishkin_le hN hEven hε hα hσ hτ hθ₁ hθ₂
      hdecomp j hy) hx
  have hinv := M.clen_inv_le j
  have hnn : 0 ≤ shishkinCoarseUpwindLayerDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindLayerDerivConst_def]; positivity
  rw [div_eq_mul_inv] at hmkv
  rw [shishkinCoarseUpwindLayerDeriv2Const_def]
  exact (hmkv.trans (show 2 * (k : ℝ) ^ 2 * (M.Pc.cellLen j)⁻¹ *
      (shishkinCoarseUpwindLayerDerivConst k θ C_reg * (N : ℝ) ^ (1 - σ)) ≤
      2 * (k : ℝ) ^ 2 * (N : ℝ) *
      (shishkinCoarseUpwindLayerDerivConst k θ C_reg * (N : ℝ) ^ (1 - σ)) by
        gcongr)).trans_eq <| by
    rw [shishkinCoarseUpwindLayerDerivConst_def, show (2 : ℝ) - σ = 1 + (1 - σ) by ring,
      Real.rpow_add M.hp, Real.rpow_one]; ring

end CoarsePointwise

/-! ### 4. Lemma 6: `L^2`, `H^1`, and Coarse Energy Bounds -/

section Lemma6

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Coarse-submesh `L^2` bound `‖w - P_c^{(θ)} w‖_{[0, 1 - τ_t]} ≤ C N^{-(k+1)}`. -/
theorem coarse_l2_sub_upwindBiasedProj_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let Pc := (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).coarseSubpartition (N / 2)
      (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    Real.sqrt (∑ j : Fin (N / 2), cellNormSq Pc j (w - (upwindBiasedProj Pc k θ w).1)) ≤
      shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  intro Pc; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp
  have hB : 0 ≤ shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
    rw [shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  refine sqrt_sum_le_of_cell_inf M.Pc (by rw [sub_zero]; exact M.P.node_le_right _) hB fun j ↦ ?_
  have hm := memLp_cell M.Pc j (u := w - (upwindBiasedProj M.Pc k θ w).1)
    (((contOn_w hdecomp).mono (M.pc_Icc_sub.trans' (M.Pc.closedCell_subset_Icc j))).sub
      (cellUpwindBiasedPoly M.Pc k θ w j).continuous.continuousOn)
    fun _ hx ↦ by simp only [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ w j hx]
  exact cellNormSq_le_cellLen_mul_sq M.Pc j
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm) fun x hx ↦ by
      rw [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ w j hx]
      exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
        hdecomp j (M.Pc.cell_subset_closedCell j hx)

/-- Lemma 6 (`\eqref{eq:interpolation-error-11}`, line 650): coarse `L^2` error for
`S - P_c^{(θ)} S` on `[0, x_{N/2 - 1}]` plus `w - π w` on `[0, 1 - τ_t]`. -/
theorem coarse_l2_sub_compositeInterp_add_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    Real.sqrt (∑ j : Fin (N / 2 - 1), cellNormSq Pc ⟨j.val, by omega⟩
        (S - (upwindBiasedProj Pc k θ S).1)) +
      Real.sqrt (∑ j : Fin (N / 2), cellNormSq Pc j
        (w - (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
          w).1)) ≤
      shishkinCoarseUpwindL2AddConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  intro P Pc; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp; have hc0 := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have hmax : M.Pc.maxStep ^ (k + 1) ≤ 2 ^ (k + 1) * (N : ℝ) ^ (-((k : ℝ) + 1)) :=
    (pow_le_pow_left₀ M.Pc.maxStep_nonneg
      (coarseSubpartition_shishkinMesh_maxStep_le hN hEven hε hα hσ hτ) _).trans_eq <| by
      rw [mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) (k + 1),
        ← Real.rpow_neg (Nat.cast_nonneg N)]; norm_cast
  have hS_full : Real.sqrt (∑ j : Fin (N / 2), cellNormSq M.Pc j
      (S - (upwindBiasedProj M.Pc k θ S).1)) ≤
      upwindBiasedErrInfConst0 k θ * 2 ^ (k + 1) * C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
    refine sqrt_sum_le_of_cell_inf M.Pc (by rw [sub_zero]; exact M.P.node_le_right _)
      (by positivity) fun j ↦ ?_
    have hm := memLp_cell M.Pc j (u := S - (upwindBiasedProj M.Pc k θ S).1)
      (hdecomp.contDiff_smooth.continuous.continuousOn.sub
        (cellUpwindBiasedPoly M.Pc k θ S j).continuous.continuousOn)
      fun _ hx ↦ by simp only [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ S j hx]
    exact cellNormSq_le_cellLen_mul_sq M.Pc j
      ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm) fun x hx ↦ by
        rw [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ S j hx]
        exact ((abs_sub_cellUpwindBiasedPoly_le M.Pc k hθ₁ hθ₂
          (hdecomp.contDiff_smooth.of_le (by simp))
          (fun _ hy ↦ hdecomp.abs_iteratedDeriv_smooth_le le_rfl (M.pc_Icc_sub hy)) j
          (M.Pc.cell_subset_closedCell j hx)).trans
          (show _ ≤ upwindBiasedErrInfConst0 k θ *
            (2 ^ (k + 1) * (N : ℝ) ^ (-((k : ℝ) + 1))) * C_reg by gcongr)).trans_eq (by ring)
  have hS_sub : ∑ j : Fin (N / 2 - 1), cellNormSq M.Pc ⟨j.val, by omega⟩
        (S - (upwindBiasedProj M.Pc k θ S).1) ≤
      ∑ j : Fin (N / 2), cellNormSq M.Pc j (S - (upwindBiasedProj M.Pc k θ S).1) := by
    let f_emb : Fin (N / 2 - 1) ↪ Fin (N / 2) := ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : ∑ j : Fin (N / 2 - 1), cellNormSq M.Pc ⟨j.val, by omega⟩
        (S - (upwindBiasedProj M.Pc k θ S).1) =
        ∑ j ∈ Finset.univ.map f_emb, cellNormSq M.Pc j (S - (upwindBiasedProj M.Pc k θ S).1) :=
      (Finset.sum_map Finset.univ f_emb
        (fun j ↦ cellNormSq M.Pc j (S - (upwindBiasedProj M.Pc k θ S).1))).symm
    exact hmap.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ ↦ cellNormSq_nonneg M.Pc j _))
  have hcomp : ∑ j : Fin (N / 2), cellNormSq M.Pc j
        (w - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1) =
      ∑ j : Fin (N / 2), cellNormSq M.Pc j (w - (upwindBiasedProj M.Pc k θ w).1) :=
    Finset.sum_congr rfl fun j _ ↦ cellNormSq_congr_eqOn M.Pc j fun _ hx ↦
      congrArg (w _ - ·) (eqOn_compositeInterp_coarse_cell M.P (N / 2) M.h1 M.h2 k θ w j hx)
  rw [hcomp, shishkinCoarseUpwindL2AddConst_def]
  exact (add_le_add ((Real.sqrt_le_sqrt hS_sub).trans hS_full)
    (coarse_l2_sub_upwindBiasedProj_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂ hdecomp)).trans_eq
    (by ring)

/-- Lemma 6 (`\eqref{eq:interpolation-error-12}`, line 651): fine-mesh `L^2` error for
`E - G_k E` plus `w - π w` on `[1 - τ_t, 1]`. -/
theorem fine_l2_sub_compositeInterp_add_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩
        (E - (gaussLobattoProj P k E).1)) +
      Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩
        (w - (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
          w).1)) ≤
      shishkinFineL2Const k α σ C_reg * Real.sqrt ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  intro P
  have hfine : ∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩
        (w - (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
          w).1) =
      ∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩
        (w - (gaussLobattoProj P k w).1) :=
    Finset.sum_congr rfl fun j _ ↦ cellNormSq_congr_eqOn P ⟨N / 2 + j.val, by omega⟩ fun _ hx ↦
      congrArg (w _ - ·) (eqOn_compositeInterp_fine_cell P (N / 2) (one_le_half_of_four_le hN)
        (half_lt_of_four_le hN) k θ w j (by rwa [Partition1D.fineSubpartition_cell]))
  rw [hfine]
  exact fine_cells_l2_sub_gaussLobattoProj_add_le hN hEven hε hα hσ hτ hk hdecomp

/-- Lemma 6 (`\eqref{eq:interpolation-error-13}`, line 652): coarse-submesh `H^1` seminorm bound
for `(w - π w)'` on `[0, 1 - τ_t]`. -/
theorem coarse_h1_sub_compositeInterp_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    Real.sqrt (∑ j : Fin (N / 2), cellNormSq Pc j (deriv (w - (compositeInterp P (N / 2)
        (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ w).1))) ≤
      shishkinCoarseUpwindH1Const k α θ C_reg *
        ((N : ℝ) ^ (-(k : ℝ)) + ε ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-σ) + (N : ℝ) ^ (1 - σ)) := by
  intro P Pc; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp; have hθ0 : 0 < θ := by linarith
  have hcomp : ∀ j : Fin (N / 2), cellNormSq M.Pc j
      (deriv (w - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1)) =
      cellNormSq M.Pc j (deriv (w - (upwindBiasedProj M.Pc k θ w).1)) := fun j ↦
    cellNormSq_congr_eqOn M.Pc j (eqOn_deriv_of_eqOn_Ioo fun _ hx ↦
      congrArg (w _ - ·) (eqOn_compositeInterp_coarse_cell M.P (N / 2) M.h1 M.h2 k θ w j hx))
  rw [Finset.sum_congr rfl fun j _ ↦ hcomp j]
  have hd_eq : ∀ j : Fin (N / 2), Set.EqOn (deriv (w - (upwindBiasedProj M.Pc k θ w).1))
      (deriv (S - (upwindBiasedProj M.Pc k θ S).1) +
        (deriv E - deriv (upwindBiasedProj M.Pc k θ E).1)) (M.Pc.cell j) := fun j x hx ↦ by
    have hsub_eq : Set.EqOn (w - (upwindBiasedProj M.Pc k θ w).1)
        ((S - (upwindBiasedProj M.Pc k θ S).1) + (E - (upwindBiasedProj M.Pc k θ E).1))
        (M.Pc.cell j) := fun y hy ↦ by
      have hyI := M.Pc.closedCell_subset_Icc j (M.Pc.cell_subset_closedCell j hy)
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [hdecomp.eq_add_on_Icc (M.pc_Icc_sub hyI), proj_upwind_add M hθ0 hdecomp, Pi.add_apply]
      ring
    have hdiff_up : ∀ u : ℝ → ℝ, DifferentiableAt ℝ (upwindBiasedProj M.Pc k θ u).1 x := fun u ↦
      ((Filter.eventuallyEq_of_mem ((M.Pc.isOpen_cell j).mem_nhds hx) fun _ hy ↦
        eqOn_upwindBiasedProj_cell M.Pc k θ u j hy).differentiableAt_iff.mpr
        (cellUpwindBiasedPoly M.Pc k θ u j).differentiableAt)
    have h1 := eqOn_deriv_of_eqOn_Ioo hsub_eq hx
    rw [deriv_add ((hdecomp.contDiff_smooth.differentiable (by simp) x).sub (hdiff_up S))
      ((hdecomp.contDiff_layer.differentiable (by simp) x).sub (hdiff_up E)),
      deriv_sub (hdecomp.contDiff_layer.differentiable (by simp) x) (hdiff_up E)] at h1
    exact h1
  have hmS : ∀ j, MemLp (deriv (S - (upwindBiasedProj M.Pc k θ S).1)) 2
      (volume.restrict (M.Pc.cell j)) := fun j ↦
    memLp_cell M.Pc j ((hdecomp.contDiff_smooth.continuous_deriv (by simp)).sub
      (cellUpwindBiasedPoly M.Pc k θ S j).derivative.continuous).continuousOn fun x hx ↦
      (eqOn_deriv_of_eqOn_Ioo (v := fun y ↦ S y - (cellUpwindBiasedPoly M.Pc k θ S j).eval y)
        (fun _ hy ↦ by rw [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ S j hy]) hx).trans
        ((hdecomp.contDiff_smooth.differentiable (by simp) x).hasDerivAt.sub
          ((cellUpwindBiasedPoly M.Pc k θ S j).hasDerivAt x)).deriv
  have hmE : ∀ j, MemLp (deriv E) 2 (volume.restrict (M.Pc.cell j)) := fun j ↦
    memLp_cell M.Pc j (hdecomp.contDiff_layer.continuous_deriv (by simp)).continuousOn fun _ _ ↦ rfl
  have hmPE : ∀ j, MemLp (deriv (upwindBiasedProj M.Pc k θ E).1) 2
      (volume.restrict (M.Pc.cell j)) := fun j ↦
    memLp_cell M.Pc j (cellUpwindBiasedPoly M.Pc k θ E j).derivative.continuous.continuousOn
      fun x hx ↦ (eqOn_deriv_of_eqOn_Ioo
        (v := fun y ↦ (cellUpwindBiasedPoly M.Pc k θ E j).eval y)
        (fun _ hy ↦ eqOn_upwindBiasedProj_cell M.Pc k θ E j hy) hx).trans
        ((cellUpwindBiasedPoly M.Pc k θ E j).hasDerivAt x).deriv
  have htri : ∀ j : Fin (N / 2), cellNorm M.Pc j (deriv (w - (upwindBiasedProj M.Pc k θ w).1)) ≤
      cellNorm M.Pc j (deriv (S - (upwindBiasedProj M.Pc k θ S).1)) +
        cellNorm M.Pc j (deriv E) + cellNorm M.Pc j (deriv (upwindBiasedProj M.Pc k θ E).1) :=
    fun j ↦ by
      have h1 := (cellNorm_congr_eqOn M.Pc j (hd_eq j)).le.trans
        (cellNorm_add_le M.Pc j (hmS j) ((hmE j).sub (hmPE j)))
      linarith [cellNorm_sub_le M.Pc j (hmE j) (hmPE j)]
  have hsplit : Real.sqrt (∑ j : Fin (N / 2),
        cellNormSq M.Pc j (deriv (w - (upwindBiasedProj M.Pc k θ w).1))) ≤
      Real.sqrt (∑ j : Fin (N / 2), cellNormSq M.Pc j
        (deriv (S - (upwindBiasedProj M.Pc k θ S).1))) +
      Real.sqrt (∑ j : Fin (N / 2), cellNormSq M.Pc j (deriv E)) +
      Real.sqrt (∑ j : Fin (N / 2), cellNormSq M.Pc j
        (deriv (upwindBiasedProj M.Pc k θ E).1)) := by
    have h0 := (sqrt_sum_add_le_aux (fun j ↦ cellNorm_nonneg M.Pc j _) htri).trans
      (add_le_add (sqrt_sum_add_le_aux (fun _ ↦ add_nonneg (cellNorm_nonneg M.Pc _ _)
        (cellNorm_nonneg M.Pc _ _)) fun _ ↦ le_rfl) le_rfl)
    simpa only [cellNorm_sq] using h0
  have hS_nn : 0 ≤ shishkinCoarseUpwindSmoothDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindSmoothDerivConst_def]
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le; positivity
  have hPE_nn : 0 ≤ shishkinCoarseUpwindLayerDerivConst k θ C_reg := by
    rw [shishkinCoarseUpwindLayerDerivConst_def]
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hS_bd : Real.sqrt (∑ j : Fin (N / 2), cellNormSq M.Pc j
        (deriv (S - (upwindBiasedProj M.Pc k θ S).1))) ≤
      shishkinCoarseUpwindSmoothDerivConst k θ C_reg * (N : ℝ) ^ (-(k : ℝ)) :=
    sqrt_sum_le_of_cell_inf M.Pc (by rw [sub_zero]; exact M.P.node_le_right _) (by positivity)
      fun j ↦ cellNormSq_le_cellLen_mul_sq M.Pc j
        ((memLp_two_iff_integrable_sq (hmS j).aestronglyMeasurable).mp (hmS j)) fun x hx ↦ by
          have hd : deriv (S - (upwindBiasedProj M.Pc k θ S).1) x =
              deriv S x - (cellUpwindBiasedPoly M.Pc k θ S j).derivative.eval x :=
            (eqOn_deriv_of_eqOn_Ioo (v := fun y ↦ S y - (cellUpwindBiasedPoly M.Pc k θ S j).eval y)
              (fun _ hy ↦ by rw [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ S j hy])
              hx).trans ((hdecomp.contDiff_smooth.differentiable (by simp) x).hasDerivAt.sub
                ((cellUpwindBiasedPoly M.Pc k θ S j).hasDerivAt x)).deriv
          rw [hd]
          exact abs_deriv_sub_cellUpwindBiasedPoly_smooth_shishkin_le hN hEven hε hα hσ hτ hk hθ₁
            hθ₂ hdecomp j (M.Pc.cell_subset_closedCell j hx)
  have hE_bd : Real.sqrt (∑ j : Fin (N / 2), cellNormSq M.Pc j (deriv E)) ≤
      (C_reg / Real.sqrt (2 * α)) * (ε ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-σ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 := sum_coarse_cellNormSq_iteratedDeriv_layer_le hN hEven hε hα hσ hτ (m := 1)
      (by omega) hdecomp
    simp only [iteratedDeriv_one, show (1 : ℝ) - 2 * (1 : ℕ) = -1 by norm_num] at h1
    refine h1.trans_eq ?_
    have he2 : (ε ^ (-(1 / 2 : ℝ))) ^ 2 = ε ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast (ε ^ _), ← Real.rpow_mul hε.le]; norm_num
    have hN2 : ((N : ℝ) ^ (-σ)) ^ 2 = (N : ℝ) ^ (-2 * σ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul M.hp.le]; congr 1; push_cast; ring
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, he2, hN2]; ring
  have hPE_bd : Real.sqrt (∑ j : Fin (N / 2), cellNormSq M.Pc j
        (deriv (upwindBiasedProj M.Pc k θ E).1)) ≤
      shishkinCoarseUpwindLayerDerivConst k θ C_reg * (N : ℝ) ^ (1 - σ) :=
    sqrt_sum_le_of_cell_inf M.Pc (by rw [sub_zero]; exact M.P.node_le_right _) (by positivity)
      fun j ↦ cellNormSq_le_cellLen_mul_sq M.Pc j
        ((memLp_two_iff_integrable_sq (hmPE j).aestronglyMeasurable).mp (hmPE j)) fun x hx ↦ by
          have hd : deriv (upwindBiasedProj M.Pc k θ E).1 x =
              (cellUpwindBiasedPoly M.Pc k θ E j).derivative.eval x :=
            (eqOn_deriv_of_eqOn_Ioo (v := fun y ↦ (cellUpwindBiasedPoly M.Pc k θ E j).eval y)
              (fun _ hy ↦ eqOn_upwindBiasedProj_cell M.Pc k θ E j hy) hx).trans
              ((cellUpwindBiasedPoly M.Pc k θ E j).hasDerivAt x).deriv
          rw [hd]
          exact abs_deriv_cellUpwindBiasedPoly_layer_shishkin_le hN hEven hε hα hσ hτ hθ₁ hθ₂
            hdecomp j (M.Pc.cell_subset_closedCell j hx)
  rw [shishkinCoarseUpwindH1Const_def]
  have hA : 0 ≤ (N : ℝ) ^ (-(k : ℝ)) := by positivity
  have hB : 0 ≤ ε ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-σ) := by positivity
  have hC : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  have hcE : 0 ≤ C_reg / Real.sqrt (2 * α) := by positivity
  nlinarith [hsplit, hS_bd, hE_bd, hPE_bd, mul_nonneg hS_nn hB, mul_nonneg hS_nn hC,
    mul_nonneg hcE hA, mul_nonneg hcE hC, mul_nonneg hPE_nn hA, mul_nonneg hPE_nn hB]

/-- General coarse-submesh DDG energy-norm bound (`\eqref{eq:DG-energy-norm-11}`) for any
nonnegative penalty schedule bounded by `c_hi * ε⁻¹ * N ^ (-r)` on `j < N / 2`. -/
theorem ddgCoarseEnergyNorm_sub_upwindBiasedProj_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {c_hi r : ℝ} (hc_hi : 0 ≤ c_hi) (β0 : Fin (N + 1) → ℝ)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ) ^ (-r))
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    ddgCoarseEnergyNorm P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) ε γ β0
      (w - (upwindBiasedProj Pc k θ w).1) ≤
      shishkinCoarseUpwindEnergyConst k α γ θ C_reg c_hi *
        (Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
          Real.sqrt ε * (N : ℝ) ^ (1 - σ) + (N : ℝ) ^ (-((k : ℝ) + 1)) +
          (N : ℝ) ^ (-((k : ℝ) + r / 2))) := by
  intro P Pc; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have hC0 := nn_Creg hdecomp
  have hcomp_h1 : ∑ j : Fin (N / 2), cellNormSq M.Pc j
        (deriv (w - (upwindBiasedProj M.Pc k θ w).1)) =
      ∑ j : Fin (N / 2), cellNormSq M.Pc j (deriv (w - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ
        w).1)) :=
    Finset.sum_congr rfl fun j _ ↦ cellNormSq_congr_eqOn M.Pc j (eqOn_deriv_of_eqOn_Ioo fun _ hx ↦
      congrArg (w _ - ·) (eqOn_compositeInterp_coarse_cell M.P (N / 2) M.h1 M.h2 k θ w j hx).symm)
  have hP1 : Real.sqrt (ε * ∑ j : Fin (N / 2),
        cellNormSq M.Pc j (deriv (w - (upwindBiasedProj M.Pc k θ w).1))) ≤
      shishkinCoarseUpwindH1Const k α θ C_reg *
        (Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
          Real.sqrt ε * (N : ℝ) ^ (1 - σ)) := by
    rw [hcomp_h1, Real.sqrt_mul hε.le]
    have hmul := mul_le_mul_of_nonneg_left
      (coarse_h1_sub_compositeInterp_le hN hEven hε hα hσ hτ hk hθ₁ hθ₂ hdecomp)
      (Real.sqrt_nonneg ε)
    refine hmul.trans_eq ?_
    have hr : Real.sqrt ε * ε ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε]; norm_num
    linear_combination shishkinCoarseUpwindH1Const k α θ C_reg * (N : ℝ) ^ (-σ) * hr
  have hP2 : Real.sqrt (γ * ∑ j : Fin (N / 2),
        cellNormSq M.Pc j (w - (upwindBiasedProj M.Pc k θ w).1)) ≤
      Real.sqrt γ * shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
    rw [Real.sqrt_mul hγ]
    exact (mul_le_mul_of_nonneg_left
      (coarse_l2_sub_upwindBiasedProj_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂ hdecomp)
      (Real.sqrt_nonneg γ)).trans_eq (by ring)
  have hInf_nn : 0 ≤ shishkinCoarseUpwindInfConst k θ C_reg := by
    rw [shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hP3 : Real.sqrt (ε * ∑ j : Fin (N / 2 + 1),
        (β0 ⟨j.val, by omega⟩ / M.P.minStep ⟨j.val, by omega⟩) *
          (nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1) j) ^ 2) ≤
      2 * Real.sqrt c_hi * shishkinCoarseUpwindInfConst k θ C_reg *
        (N : ℝ) ^ (-((k : ℝ) + r / 2)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hlast_jmp : nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1)
        (Fin.last (N / 2)) = 0 := by
      let jL : Fin (N / 2) := ⟨N / 2 - 1, Nat.sub_lt M.Pc.pos_N one_pos⟩
      have hsucc : M.Pc.node jL.succ = M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩ :=
        (congrArg M.Pc.node (Fin.ext (by simp [jL, Fin.succ]; have := M.h1; omega))).trans
          M.Pc.node_last_eq
      have hlt : M.Pc.node jL.castSucc < M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩ :=
        (M.Pc.node_castSucc_lt_succ jL).trans_eq hsucc
      have hcc_eq : Set.Icc (M.Pc.node jL.castSucc) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) =
          M.Pc.closedCell jL := by rw [Partition1D.closedCell_def, hsucc]
      have hsub_eq : Set.EqOn (w - (upwindBiasedProj M.Pc k θ w).1)
          (w - fun x ↦ (cellUpwindBiasedPoly M.Pc k θ w jL).eval x)
          (Set.Ioo (M.Pc.node jL.castSucc) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩)) := fun x hx ↦
        by simp only [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ w jL
          (by rw [Partition1D.mem_cell, hsucc]; exact hx)]
      have hcont_w : ContinuousOn w
          (Set.Icc (M.Pc.node jL.castSucc) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩)) :=
        (contOn_w hdecomp).mono (hcc_eq ▸ (M.Pc.closedCell_subset_Icc jL).trans M.pc_Icc_sub)
      have hcont : ContinuousOn (w - fun x ↦ (cellUpwindBiasedPoly M.Pc k θ w jL).eval x)
          (Set.Icc (M.Pc.node jL.castSucc) (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩)) :=
        hcont_w.sub (cellUpwindBiasedPoly M.Pc k θ w jL).continuous.continuousOn
      have hleft_w : leftLim w (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) =
          w (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) :=
        leftLim_eq_of_continuousOn_Icc hlt hcont_w
      have hleft_u : leftLim (upwindBiasedProj M.Pc k θ w).1
          (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) =
          (cellUpwindBiasedPoly M.Pc k θ w jL).eval (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) := by
        rw [leftLim_congr_Ioo hlt (fun x hx ↦ eqOn_upwindBiasedProj_cell M.Pc k θ w jL
          (by rw [Partition1D.mem_cell, hsucc]; exact hx))]
        exact leftLim_eq_of_continuousOn_Icc hlt
          (cellUpwindBiasedPoly M.Pc k θ w jL).continuous.continuousOn
      have hlast_eq : M.Pc.node (Fin.last (N / 2)) = M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩ :=
        M.Pc.node_last_eq
      have hlu : leftLim (upwindBiasedProj M.Pc k θ w).1 (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩)
          = leftLim w (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) :=
        (congrArg (leftLim (upwindBiasedProj M.Pc k θ w).1) hlast_eq.symm).trans
          ((leftLim_upwindBiasedProj_last M.Pc k θ w).trans (congrArg (leftLim w) hlast_eq))
      rw [nodeJump_last, leftLim_congr_Ioo hlt hsub_eq,
        leftLim_eq_of_continuousOn_Icc hlt hcont, Pi.sub_apply, ← hleft_w, ← hleft_u, hlu,
        sub_self, neg_zero]
    rw [Fin.sum_univ_castSucc, hlast_jmp, zero_pow two_ne_zero, mul_zero, add_zero]
    have hjmp_bd : ∀ j : Fin (N / 2),
        |nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1) j.castSucc| ≤
          2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) := fun j ↦ by
      have hR_bd : |rightLim (w - (upwindBiasedProj M.Pc k θ w).1) (M.Pc.node j.castSucc)| ≤
          shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
        rw [rightLim_congr_Ioo (M.Pc.node_castSucc_lt_succ j)
            (v := w - fun x ↦ (cellUpwindBiasedPoly M.Pc k θ w j).eval x) (fun x hx ↦ by
              simp only [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ w j hx]),
          rightLim_eq_of_continuousOn_Icc (M.Pc.node_castSucc_lt_succ j)
            (((contOn_w hdecomp).mono (M.pc_Icc_sub.trans' (M.Pc.closedCell_subset_Icc j))).sub
              (cellUpwindBiasedPoly M.Pc k θ w j).continuous.continuousOn)]
        exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
          hdecomp j (M.Pc.left_mem_closedCell j)
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have h0eq : j.castSucc = 0 := Fin.ext hj0
        rw [h0eq, nodeJump_zero]
        rw [h0eq, M.Pc.node_zero_eq] at hR_bd
        have hnn : 0 ≤ shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
          positivity
        linarith
      · have hL_bd : |leftLim (w - (upwindBiasedProj M.Pc k θ w).1) (M.Pc.node j.castSucc)| ≤
            shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
          let jL : Fin (N / 2) := ⟨j.val - 1, by omega⟩
          have hsucc : M.Pc.node jL.succ = M.Pc.node j.castSucc :=
            congrArg M.Pc.node (Fin.ext (by dsimp [jL]; omega))
          have hlt : M.Pc.node jL.castSucc < M.Pc.node j.castSucc :=
            hsucc ▸ M.Pc.node_castSucc_lt_succ jL
          have hcc_eq : Set.Icc (M.Pc.node jL.castSucc) (M.Pc.node j.castSucc) =
              M.Pc.closedCell jL := by rw [Partition1D.closedCell_def, hsucc]
          rw [leftLim_congr_Ioo hlt
              (v := w - fun x ↦ (cellUpwindBiasedPoly M.Pc k θ w jL).eval x) (fun x hx ↦ by
                simp only [Pi.sub_apply, eqOn_upwindBiasedProj_cell M.Pc k θ w jL
                  (by rw [Partition1D.mem_cell, hsucc]; exact hx)]),
            leftLim_eq_of_continuousOn_Icc hlt
              (((contOn_w hdecomp).mono (hcc_eq ▸ (M.Pc.closedCell_subset_Icc jL).trans
                M.pc_Icc_sub)).sub
                (cellUpwindBiasedPoly M.Pc k θ w jL).continuous.continuousOn)]
          exact abs_sub_cellUpwindBiasedPoly_shishkin_coarse_le hN hEven hε hα hσ hτ hσk hθ₁ hθ₂
            hdecomp jL (hsucc ▸ M.Pc.right_mem_closedCell jL)
        rw [nodeJump_interior M.Pc _ (Nat.pos_of_ne_zero hj0) j.isLt]
        exact (abs_sub _ _).trans (by linarith)
    have hsum_le : ∑ j : Fin (N / 2),
          (β0 ⟨j.val, by omega⟩ / M.P.minStep ⟨j.val, by omega⟩) *
            (nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1) j.castSucc) ^ 2 ≤
        (N : ℝ) * ((c_hi * ε⁻¹ * (N : ℝ) ^ (-r) * (N : ℝ)) *
          (2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)))) ^ 2) := by
      have hterm : ∀ j : Fin (N / 2),
          (β0 ⟨j.val, by omega⟩ / M.P.minStep ⟨j.val, by omega⟩) *
            (nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1) j.castSucc) ^ 2 ≤
          (c_hi * ε⁻¹ * (N : ℝ) ^ (-r) * (N : ℝ)) *
            (2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)))) ^ 2 := by
        intro j
        have hstep_inv : (M.P.minStep ⟨j.val, by omega⟩)⁻¹ ≤ (N : ℝ) := by
          rw [shishkinMesh_minStep_of_lt_half hN hEven hε hα hσ hτ j.isLt,
            ← shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ (j := M.cI j) j.isLt]
          exact inv_le_of_inv_le₀ M.hp
            (one_div (N : ℝ) ▸ one_div_le_shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ
              (j := M.cI j) j.isLt)
        have hdiv : β0 ⟨j.val, by omega⟩ / M.P.minStep ⟨j.val, by omega⟩ ≤
            c_hi * ε⁻¹ * (N : ℝ) ^ (-r) * (N : ℝ) := by
          rw [div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_right (hβ0_hi j)
            (inv_nonneg.mpr (M.P.minStep_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hstep_inv (by positivity))
        have hsq : (nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1) j.castSucc) ^ 2 ≤
            (2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)))) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hjmp_bd j) 2
        exact mul_le_mul hdiv hsq (sq_nonneg _) (by positivity)
      have hcard : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine (mul_le_mul_of_nonneg_left hsum_le hε.le).trans_eq ?_
    have hrpow : (N : ℝ) * ((N : ℝ) ^ (-r) * (N : ℝ) * ((N : ℝ) ^ (-((k : ℝ) + 1))) ^ 2) =
        ((N : ℝ) ^ (-((k : ℝ) + r / 2))) ^ 2 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul M.hp.le,
        ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul M.hp.le,
        show (N : ℝ) * ((N : ℝ) ^ (-r) * (N : ℝ) * (N : ℝ) ^ (-((k : ℝ) + 1) * (2 : ℕ))) =
          (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-r) *
            (N : ℝ) ^ (-((k : ℝ) + 1) * (2 : ℕ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add M.hp, ← Real.rpow_add M.hp, ← Real.rpow_add M.hp]
      congr 1; push_cast; ring
    have hε_cancel : ε * (c_hi * ε⁻¹) = c_hi := by field_simp [hε.ne']
    have hsq_c : (Real.sqrt c_hi) ^ 2 = c_hi := Real.sq_sqrt hc_hi
    calc
      ε * ((N : ℝ) * ((c_hi * ε⁻¹ * (N : ℝ) ^ (-r) * (N : ℝ)) *
          (2 * (shishkinCoarseUpwindInfConst k θ C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)))) ^ 2))
        = 4 * (ε * (c_hi * ε⁻¹)) * (shishkinCoarseUpwindInfConst k θ C_reg) ^ 2 *
            ((N : ℝ) * ((N : ℝ) ^ (-r) * (N : ℝ) * ((N : ℝ) ^ (-((k : ℝ) + 1))) ^ 2)) := by ring
      _ = (2 * Real.sqrt c_hi * shishkinCoarseUpwindInfConst k θ C_reg *
            (N : ℝ) ^ (-((k : ℝ) + r / 2))) ^ 2 := by
        rw [hε_cancel, hrpow, mul_pow, mul_pow, mul_pow, hsq_c]; ring
  have hH1_nn : 0 ≤ shishkinCoarseUpwindH1Const k α θ C_reg := by
    rw [shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def]
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  rw [ddgCoarseEnergyNorm_def, ddgCoarseEnergyNormSq_def, shishkinCoarseUpwindEnergyConst_def]
  have hrt : Real.sqrt (ε * ∑ j, cellNormSq M.Pc j (deriv (w - (upwindBiasedProj M.Pc k θ w).1)) +
        γ * ∑ j, cellNormSq M.Pc j (w - (upwindBiasedProj M.Pc k θ w).1) +
        ε * ∑ j : Fin (N / 2 + 1), (β0 ⟨j.val, by omega⟩ / M.P.minStep ⟨j.val, by omega⟩) *
          (nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1) j) ^ 2) ≤
      Real.sqrt (ε * ∑ j, cellNormSq M.Pc j (deriv (w - (upwindBiasedProj M.Pc k θ w).1))) +
        Real.sqrt (γ * ∑ j, cellNormSq M.Pc j (w - (upwindBiasedProj M.Pc k θ w).1)) +
        Real.sqrt (ε * ∑ j : Fin (N / 2 + 1), (β0 ⟨j.val, by omega⟩ / M.P.minStep ⟨j.val, by omega⟩)
          * (nodeJump M.Pc (w - (upwindBiasedProj M.Pc k θ w).1) j) ^ 2) :=
    (Real.sqrt_add_le_add_sqrt _ _).trans (add_le_add (Real.sqrt_add_le_add_sqrt _ _) le_rfl)
  set A := Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-σ) +
    Real.sqrt ε * (N : ℝ) ^ (1 - σ)
  set B := (N : ℝ) ^ (-((k : ℝ) + 1))
  set D := (N : ℝ) ^ (-((k : ℝ) + r / 2))
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hD : 0 ≤ D := by positivity
  have h_inf1 : 0 ≤ Real.sqrt γ * shishkinCoarseUpwindInfConst k θ C_reg := by positivity
  have h_inf2 : 0 ≤ 2 * Real.sqrt c_hi * shishkinCoarseUpwindInfConst k θ C_reg := by positivity
  nlinarith [hrt, hP1, hP2, hP3, mul_nonneg hH1_nn hB, mul_nonneg hH1_nn hD,
    mul_nonneg h_inf1 hA, mul_nonneg h_inf1 hD, mul_nonneg h_inf2 hA, mul_nonneg h_inf2 hB]

private lemma coarse_upwind_regime_core (M : CShCfg ε α σ N) (hγ : 0 ≤ γ) (hk : 1 ≤ k)
    (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi r s : ℝ} (hc_hi : 0 ≤ c_hi) (hs1 : s ≤ (k : ℝ) + 1) (hsr : s ≤ (k : ℝ) + r / 2)
    (h_eps : Real.sqrt ε ≤ Real.sqrt C_ε * (N : ℝ) ^ (-(s - (k : ℝ))))
    (β0 : Fin (N + 1) → ℝ)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ) ^ (-r))
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    ddgCoarseEnergyNorm M.P (N / 2) M.h1 M.h2 ε γ β0 (w - (upwindBiasedProj M.Pc k θ w).1) ≤
      shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi * (N : ℝ) ^ (-s) := by
  have ht1 : Real.sqrt ε * (N : ℝ) ^ (-(k : ℝ)) ≤ Real.sqrt C_ε * (N : ℝ) ^ (-s) :=
    (mul_le_mul_of_nonneg_right h_eps (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add M.hp, show -(s - (k : ℝ)) + -(k : ℝ) = -s by ring])
  have ht2 : (N : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le M.hN1 (by linarith)
  have ht3 : Real.sqrt ε * (N : ℝ) ^ (1 - σ) ≤ Real.sqrt C_ε * (N : ℝ) ^ (-s) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le M.hN1 (by linarith :
      1 - σ ≤ -(k : ℝ))) (Real.sqrt_nonneg ε)).trans ht1
  have ht4 : (N : ℝ) ^ (-((k : ℝ) + 1)) ≤ (N : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le M.hN1 (by linarith)
  have ht5 : (N : ℝ) ^ (-((k : ℝ) + r / 2)) ≤ (N : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le M.hN1 (by linarith)
  have hC0 := nn_Creg hdecomp
  have hE_nn : 0 ≤ shishkinCoarseUpwindEnergyConst k α γ θ C_reg c_hi := by
    rw [shishkinCoarseUpwindEnergyConst_def, shishkinCoarseUpwindH1Const_def,
      shishkinCoarseUpwindSmoothDerivConst_def, shishkinCoarseUpwindLayerDerivConst_def,
      shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  exact (ddgCoarseEnergyNorm_sub_upwindBiasedProj_le M.hN M.hEven M.hε M.hα hγ M.hσ M.hτ hk hσk
    hθ₁ hθ₂ hc_hi β0 hβ0_hi hdecomp).trans
    ((mul_le_mul_of_nonneg_left (by linarith : _ ≤ (2 * Real.sqrt C_ε + 3) * (N : ℝ) ^ (-s))
      hE_nn).trans_eq <| by rw [shishkinCoarseUpwindEnergyRegimeConst_def]; ring)

/-- Lemma 6 (`\eqref{eq:DG-energy-norm-11}`, line 656): order-`(k + 1/2)` coarse energy bound
under `ε N ≤ C_ε`, `k + 1 ≤ σ`, and `β0 j ≤ c_hi ε⁻¹ N⁻¹` for `j < N / 2`. -/
theorem ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm3 (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (hc_hi : 0 ≤ c_hi)
    (β0 : Fin (N + 1) → ℝ)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    ddgCoarseEnergyNorm P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) ε γ β0
      (w - (upwindBiasedProj Pc k θ w).1) ≤
      shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  intro P Pc; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have h_eps : Real.sqrt ε ≤ Real.sqrt C_ε * (N : ℝ) ^ (-(((k : ℝ) + 1 / 2) - (k : ℝ))) := by
    simpa [Real.sqrt_mul hCε, Real.sqrt_eq_rpow (N : ℝ)⁻¹, Real.inv_rpow M.hp.le,
      ← Real.rpow_neg M.hp.le, show -(((k : ℝ) + 1 / 2) - (k : ℝ)) = -(1 / 2 : ℝ) by ring] using
      Real.sqrt_le_sqrt (((le_div_iff₀ M.hp).mpr hεN).trans_eq (div_eq_mul_inv _ _))
  have hC0 := nn_Creg hdecomp
  have hE_nn : 0 ≤ shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi := by
    rw [shishkinCoarseUpwindEnergyRegimeConst_def, shishkinCoarseUpwindEnergyConst_def,
      shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def, shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  exact (coarse_upwind_regime_core M hγ hk hσk hθ₁ hθ₂ hc_hi (r := 1) (s := (k : ℝ) + 1 / 2)
    (by linarith) (by linarith) h_eps β0 (fun j ↦ by simpa [Real.rpow_neg_one] using hβ0_hi j)
    hdecomp).trans
    (mul_le_mul_of_nonneg_left (rpow_neg_le_inv_mul_log_rpow hN (by positivity)) hE_nn)

/-- Lemma 6 (`\eqref{eq:DG-energy-norm-11}`) specialized directly to `penaltyScheduleThm3`. -/
theorem ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_penaltyScheduleThm3 (hN : 4 ≤ N)
    (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ)
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {C_ε κ₀ : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε)
    (hκ₀ : 0 ≤ κ₀) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    ddgCoarseEnergyNorm P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) ε γ
      (penaltyScheduleThm3 ε κ₀ N) (w - (upwindBiasedProj Pc k θ w).1) ≤
      shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε κ₀ *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
  ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm3 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε
    hεN hκ₀ (penaltyScheduleThm3 ε κ₀ N)
    (fun j ↦ by simp [penaltyScheduleThm3_def, j.isLt]) hdecomp

/-- Order-`(k + 1)` coarse energy bound for Theorem 4 under `ε N^2 ≤ C_ε`, `k + 1 ≤ σ`, and
`β0 j ≤ c_hi ε⁻¹ N⁻²` for `j < N / 2`. -/
theorem ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm4 (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε) (hc_hi : 0 ≤ c_hi)
    (β0 : Fin (N + 1) → ℝ)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pc := P.coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)
    ddgCoarseEnergyNorm P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) ε γ β0
      (w - (upwindBiasedProj Pc k θ w).1) ≤
      shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi *
        (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  intro P Pc; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  have h_eps : Real.sqrt ε ≤ Real.sqrt C_ε * (N : ℝ) ^ (-(((k : ℝ) + 1) - (k : ℝ))) :=
    (Real.sqrt_le_sqrt (((le_div_iff₀ (sq_pos_of_pos M.hp)).mpr hεN2).trans_eq (by
      rw [div_eq_mul_inv, ← inv_pow]))).trans_eq (by
      rw [Real.sqrt_mul hCε, Real.sqrt_sq (inv_nonneg.mpr M.hp.le),
        show -(((k : ℝ) + 1) - (k : ℝ)) = (-1 : ℝ) by ring, Real.rpow_neg_one])
  exact coarse_upwind_regime_core M hγ hk hσk hθ₁ hθ₂ hc_hi (r := 2) (s := (k : ℝ) + 1) le_rfl
    (by linarith) h_eps β0 (fun j ↦ by
      refine (hβ0_hi j).trans_eq ?_
      rw [Real.rpow_neg M.hp.le, Real.rpow_two]) hdecomp

end Lemma6

/-! ### 5. Theorem 2 and `G_k w - π w` Energy-Norm Bridges -/

section Theorem2AndBridge

variable {ε α γ σ θ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}

/-- Theorem 2 (`\label{BBB}`, lines 740–751): global DDG energy-norm interpolation error
`‖w - π w‖_E ≤ C (N⁻¹ ln N)^k`. -/
theorem ddgEnergyNorm_sub_compositeInterp_le (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (hc_hi : 0 ≤ c_hi)
    (β0 : Fin (N + 1) → ℝ)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    ddgEnergyNorm P ε γ β0 (w - (compositeInterp P (N / 2) (one_le_half_of_four_le hN)
        (half_lt_of_four_le hN) k θ w).1) ≤
      shishkinCompositeEnergyConst k α γ σ θ C_reg C_ε c_hi *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k := by
  intro P
  have h1 := one_le_half_of_four_le hN; have h2 := half_lt_of_four_le hN
  have hL_pos := inv_mul_log_pos_of_four_le hN
  have hL_le := inv_mul_log_le_one_of_four_le hN
  have hpow : ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) ≤
      ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((N : ℝ)⁻¹ * Real.log (N : ℝ)) k]
    exact Real.rpow_le_rpow_of_exponent_ge hL_pos hL_le (by linarith)
  have hC0 := nn_Creg hdecomp
  have hc_nn : 0 ≤ shishkinCoarseUpwindEnergyRegimeConst k α γ θ C_reg C_ε c_hi := by
    rw [shishkinCoarseUpwindEnergyRegimeConst_def, shishkinCoarseUpwindEnergyConst_def,
      shishkinCoarseUpwindH1Const_def, shishkinCoarseUpwindSmoothDerivConst_def,
      shishkinCoarseUpwindLayerDerivConst_def, shishkinCoarseUpwindInfConst_def]
    have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
    have := (upwindBiasedErrInfConst1_pos k hθ₁ hθ₂).le
    have := (upwindBiasedStabConst_pos k hθ₁ hθ₂).le; positivity
  have hc_bd := (ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm3 hN hEven hε hα hγ hσ hτ hk hσk
    hθ₁ hθ₂ hCε hεN hc_hi β0 hβ0_hi hdecomp).trans (mul_le_mul_of_nonneg_left hpow hc_nn)
  have hf_bd := ddgFineEnergyNorm_sub_gaussLobattoProj_le hN hEven hε hα hσ hτ hk hγ β0 hdecomp
  rw [ddgEnergyNorm_def, ddgEnergyNormSq_sub_compositeInterp P (N / 2) h1 h2 ε γ β0 k θ
    (contOn_w hdecomp), shishkinCompositeEnergyConst_def]
  have hrt := Real.sqrt_add_le_add_sqrt
    (ddgCoarseEnergyNormSq P (N / 2) h1 h2 ε γ β0
      (w - (upwindBiasedProj (P.coarseSubpartition (N / 2) h1 h2) k θ w).1))
    (ddgFineEnergyNormSq P (N / 2) h2 ε γ β0 (w - (gaussLobattoProj P k w).1))
  rw [← ddgCoarseEnergyNorm_def, ← ddgFineEnergyNorm_def] at hrt
  linarith

/-- Theorem 2 specialized directly to `penaltyScheduleThm3`. -/
theorem ddgEnergyNorm_sub_compositeInterp_le_penaltyScheduleThm3 (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε κ₀ : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (hκ₀ : 0 ≤ κ₀)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    ddgEnergyNorm P ε γ (penaltyScheduleThm3 ε κ₀ N)
      (w - (compositeInterp P (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN) k θ
        w).1) ≤
      shishkinCompositeEnergyConst k α γ σ θ C_reg C_ε κ₀ *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k :=
  ddgEnergyNorm_sub_compositeInterp_le hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂ hCε hεN hκ₀
    (penaltyScheduleThm3 ε κ₀ N)
    (fun j ↦ by simp [penaltyScheduleThm3_def, j.isLt]) hdecomp

private lemma ddgEnergyNorm_gl_sub_composite_le_sum (M : CShCfg ε α σ N) (hγ : 0 ≤ γ)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    ddgEnergyNorm M.P ε γ β0
      ((gaussLobattoProj M.P k w).1 - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1) ≤
    ddgCoarseEnergyNorm M.P (N / 2) M.h1 M.h2 ε γ β0 ((gaussLobattoProj M.P k w).1 - w) +
      ddgCoarseEnergyNorm M.P (N / 2) M.h1 M.h2 ε γ β0 (w - (upwindBiasedProj M.Pc k θ w).1) := by
  have hv0 : Set.EqOn ((gaussLobattoProj M.P k w).1 -
      (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1) 0
      (Set.Ioo (M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩) 1) := fun x hx ↦ by
    have hmem : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(M.P.left_le_node _).trans hx.1.le, hx.2.le⟩
    obtain ⟨j, hj, _⟩ := M.P.existsUnique_mem_halfOpenCell hmem
    have hj_ge : N / 2 ≤ j.val := by
      by_contra hlt; push Not at hlt
      have hle : M.P.node j.succ ≤ M.P.node ⟨N / 2, Nat.lt_succ_of_lt M.h2⟩ :=
        M.P.monotone_node (by simp [Fin.le_def]; omega)
      have hx_le := (M.P.halfOpenCell_subset_closedCell j hj).2
      linarith [hx.1]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, gaussLobattoProj_coe_def,
      compositeInterp_coe_def]
    rw [piecewisePoly_of_mem_halfOpenCell M.P _ hj, piecewisePoly_of_mem_halfOpenCell M.P _ hj,
      cellCompositeInterpPoly_of_ge M.P (N / 2) M.h1 M.h2 k θ w hj_ge]
  rw [ddgEnergyNorm_def, ddgEnergyNormSq_eq_coarse_of_eqOn_zero M.P (N / 2) M.h1 M.h2 ε γ β0 hv0,
    ← ddgCoarseEnergyNorm_def]
  have hsplit : ((gaussLobattoProj M.P k w).1 - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1) =
      ((gaussLobattoProj M.P k w).1 - w) + (w - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1) :=
    by ext x; simp
  have hdiff_w : ∀ j : Fin N, ∀ x ∈ M.P.cell j, DifferentiableAt ℝ w x := fun j x hx ↦
    ((Filter.eventuallyEq_of_mem ((M.P.isOpen_cell j).mem_nhds hx) fun _ hy ↦
      hdecomp.eq_add_on_Icc (M.P.closedCell_subset_Icc j
        (M.P.cell_subset_closedCell j hy))).differentiableAt_iff.mpr
      ((hdecomp.contDiff_smooth.differentiable (by simp) x).add
        (hdecomp.contDiff_layer.differentiable (by simp) x)))
  have hdiff_dg : ∀ (v : dgSpace M.P k) (j : Fin N), ∀ x ∈ M.P.cell j,
      DifferentiableAt ℝ v.1 x := fun v j x hx ↦
    ((Filter.eventuallyEq_of_mem ((M.P.isOpen_cell j).mem_nhds hx) fun _ hy ↦ by
      rw [← piecewisePoly_dgCellPoly M.P v]; exact eqOn_piecewisePoly_cell M.P _ j hy
      ).differentiableAt_iff.mpr (dgCellPoly M.P v j).differentiableAt)
  have hmLp_w : MemLp w 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_Ioo_iff_forall_cell M.P).mpr fun j ↦
      memLp_cell M.P j ((contOn_w hdecomp).mono (M.P.closedCell_subset_Icc j)) (Set.eqOn_refl _ _)
  have hmLp_dw : MemLp (deriv w) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_Ioo_iff_forall_cell M.P).mpr fun j ↦
      memLp_cell M.P j ((hdecomp.contDiff_smooth.continuous_deriv (by simp)).add
        (hdecomp.contDiff_layer.continuous_deriv (by simp))).continuousOn
        fun x hx ↦ deriv_eq_add_Ioo hdecomp (M.P.cell_subset_Ioo j hx)
  have hmLp_dg : ∀ v : dgSpace M.P k, MemLp v.1 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun v ↦
    (memLp_Ioo_iff_forall_cell M.P).mpr fun j ↦
      memLp_cell M.P j (dgCellPoly M.P v j).continuous.continuousOn fun _ hx ↦ by
        rw [← piecewisePoly_dgCellPoly M.P v]; exact eqOn_piecewisePoly_cell M.P _ j hx
  have hmLp_ddg : ∀ v : dgSpace M.P k, MemLp (deriv v.1) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    fun v ↦ (memLp_Ioo_iff_forall_cell M.P).mpr fun j ↦
      memLp_cell M.P j (dgCellPoly M.P v j).derivative.continuous.continuousOn fun _ hx ↦ by
        rw [← piecewisePoly_dgCellPoly M.P v]; exact eqOn_deriv_piecewisePoly_cell M.P _ j hx
  have htr_w := hasCellTraces_of_continuousOn_Icc M.P (contOn_w hdecomp)
  have hderiv_sub1 : MemLp (deriv ((gaussLobattoProj M.P k w).1 - w)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_Ioo_iff_forall_cell M.P).mpr fun j ↦
      (((memLp_Ioo_iff_forall_cell M.P).mp (hmLp_ddg _) j).sub
        ((memLp_Ioo_iff_forall_cell M.P).mp hmLp_dw j)).ae_eq
        (ae_restrict_of_forall_mem (M.P.measurableSet_cell j) fun x hx ↦
          (deriv_sub (hdiff_dg _ j x hx) (hdiff_w j x hx)).symm)
  have hderiv_sub2 : MemLp (deriv (w - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_Ioo_iff_forall_cell M.P).mpr fun j ↦
      (((memLp_Ioo_iff_forall_cell M.P).mp hmLp_dw j).sub
        ((memLp_Ioo_iff_forall_cell M.P).mp (hmLp_ddg _) j)).ae_eq
        (ae_restrict_of_forall_mem (M.P.measurableSet_cell j) fun x hx ↦
          (deriv_sub (hdiff_w j x hx) (hdiff_dg _ j x hx)).symm)
  have htri := ddgCoarseEnergyNorm_add_le M.P (N / 2) M.h1 M.h2 M.hε.le hγ hβ0
    (u := (gaussLobattoProj M.P k w).1 - w)
    (v := w - (compositeInterp M.P (N / 2) M.h1 M.h2 k θ w).1)
    ((hasCellTraces_dgSpace M.P _).sub htr_w) (htr_w.sub (hasCellTraces_dgSpace M.P _))
    (fun j x hx ↦ ((hdiff_dg _ j x hx).sub (hdiff_w j x hx)).differentiableWithinAt)
    (fun j x hx ↦ ((hdiff_w j x hx).sub (hdiff_dg _ j x hx)).differentiableWithinAt)
    ((hmLp_dg _).sub hmLp_w) (hmLp_w.sub (hmLp_dg _)) hderiv_sub1 hderiv_sub2
  rw [← hsplit] at htri
  exact htri.trans_eq (congrArg _ (by
    rw [ddgCoarseEnergyNorm_def, ddgCoarseEnergyNorm_def,
      ddgCoarseEnergyNormSq_sub_compositeInterp]))

/-- Order-`(k + 1/2)` bridge bound `‖G_k w - π w‖_E ≤ C (N⁻¹ ln N)^{k + 1/2}` (lines 1129–1138). -/
theorem ddgEnergyNorm_gaussLobattoProj_sub_compositeInterp_le_thm3 (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (hc_hi : 0 ≤ c_hi)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * (N : ℝ)⁻¹)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    ddgEnergyNorm P ε γ β0
      ((gaussLobattoProj P k w).1 - (compositeInterp P (N / 2) (one_le_half_of_four_le hN)
        (half_lt_of_four_le hN) k θ w).1) ≤
      shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi *
        ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
  intro P; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  rw [shishkinGLSubCompositeConst_def]
  exact ((ddgEnergyNorm_gl_sub_composite_le_sum M hγ β0 hβ0 hdecomp).trans
    (add_le_add
      (ddgCoarseEnergyNorm_gaussLobattoProj_sub_le_thm3 hN hEven hε hα hγ hσ hτ hk hσk hCε hεN β0
        hdecomp)
      (ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm3 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂
        hCε hεN hc_hi β0 hβ0_hi hdecomp))).trans_eq (by ring)

/-- Order-`(k + 1)` bridge bound `‖G_k w - π w‖_E ≤ C N^{-(k + 1)}` (lines 1287–1288). -/
theorem ddgEnergyNorm_gaussLobattoProj_sub_compositeInterp_le_thm4 (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    (hk : 1 ≤ k) (hσk : (k + 1 : ℝ) ≤ σ) (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {C_ε c_hi : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε) (hc_hi : 0 ≤ c_hi)
    (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (hβ0_hi : ∀ j : Fin (N / 2), β0 ⟨j.val, by omega⟩ ≤ c_hi * ε⁻¹ * ((N : ℝ) ^ 2)⁻¹)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    ddgEnergyNorm P ε γ β0
      ((gaussLobattoProj P k w).1 - (compositeInterp P (N / 2) (one_le_half_of_four_le hN)
        (half_lt_of_four_le hN) k θ w).1) ≤
      shishkinGLSubCompositeConst k α γ θ C_reg C_ε c_hi * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  intro P; let M : CShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  rw [shishkinGLSubCompositeConst_def]
  exact ((ddgEnergyNorm_gl_sub_composite_le_sum M hγ β0 hβ0 hdecomp).trans
    (add_le_add
      (ddgCoarseEnergyNorm_gaussLobattoProj_sub_le_thm4 hN hEven hε hα hγ hσ hτ hk hσk hCε hεN2 β0
        hdecomp)
      (ddgCoarseEnergyNorm_sub_upwindBiasedProj_le_thm4 hN hEven hε hα hγ hσ hτ hk hσk hθ₁ hθ₂
        hCε hεN2 hc_hi β0 hβ0_hi hdecomp))).trans_eq (by ring)

end Theorem2AndBridge

end Papers.arxiv_2402_08912

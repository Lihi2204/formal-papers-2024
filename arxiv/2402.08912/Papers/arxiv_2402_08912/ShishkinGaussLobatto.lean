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

public import Papers.arxiv_2402_08912.DDGScheme
public import Papers.arxiv_2402_08912.GaussLobatto
public import Papers.arxiv_2402_08912.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # Shishkin-Mesh Gauss–Lobatto Interpolation and Boundary-Layer Error Estimates
Shishkin-mesh Gauss–Lobatto bounds, coarse/fine DDG energy-norm estimates, and Section 5
supercloseness blocks for `arXiv:2402.08912v1` under standard Lean axioms.

## Main declarations
- Index/log/jump helpers: `one_le_half_of_four_le`, `half_lt_of_four_le`,
  `one_lt_log_of_four_le`, `log_le_self_of_four_le`, `inv_mul_log_pos_of_four_le`,
  `inv_mul_log_le_one_of_four_le`, `rpow_neg_le_inv_mul_log_rpow`, `cellGaussLobattoPoly_congr`,
  `gaussLobattoProj_congr`, `nodeJump_*_gaussLobattoProj*`.
- Layer & interpolation bounds: `integral_exp_neg_two_mul_le`, `sum_*_cellNormSq_*_layer_le`,
  `abs_sub_cellGaussLobattoPoly_shishkin_{fine,coarse}_le`, `{fineSubpartition,fine_cells}_l2_*`,
  `eps_mul_sum_fine_*`, `ddgFineEnergyNorm_sub_*`, `ddgCoarseEnergyNorm_gaussLobattoProj_sub_le*`,
  `abs_sum_fine_*`, `abs_deriv*_shishkin_*`.

## Source correspondence
Section 4.2 (`\label{lem:interpolation-error}`, `lines 647–751`) and Section 5 (`lines 842–1139`).

## Formalization Notes
None. -/
public section
namespace Papers.arxiv_2402_08912
open MeasureTheory Set Filter Polynomial Quadrature
open scoped Topology ContDiff
/-! ### 1. Mesh Index, Logarithm, Congruence, and Subpartition Jump Helpers -/
/-- For `4 ≤ N`, `1 ≤ N / 2`. -/
theorem one_le_half_of_four_le {N : ℕ} (hN : 4 ≤ N) : 1 ≤ N / 2 := by omega
/-- For `4 ≤ N`, `N / 2 < N`. -/
theorem half_lt_of_four_le {N : ℕ} (hN : 4 ≤ N) : N / 2 < N := by omega
/-- Strict lower bound `1 < Real.log (N : ℝ)` for `4 ≤ N`. -/
theorem one_lt_log_of_four_le {N : ℕ} (hN : 4 ≤ N) : 1 < Real.log (N : ℝ) := by
  simpa using Real.log_lt_log (Real.exp_pos 1)
    ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4).trans_le (by exact_mod_cast hN))
/-- Upper bound `Real.log (N : ℝ) ≤ (N : ℝ)` for `4 ≤ N`. -/
theorem log_le_self_of_four_le {N : ℕ} (hN : 4 ≤ N) : Real.log (N : ℝ) ≤ (N : ℝ) :=
  (Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < N))).trans (by linarith)
/-- Strict positivity `0 < (N : ℝ)⁻¹ * Real.log (N : ℝ)` for `4 ≤ N`. -/
theorem inv_mul_log_pos_of_four_le {N : ℕ} (hN : 4 ≤ N) : 0 < (N : ℝ)⁻¹ * Real.log (N : ℝ) :=
  mul_pos (inv_pos.mpr (by exact_mod_cast (by omega : 0 < N)))
    (zero_lt_one.trans (one_lt_log_of_four_le hN))
/-- Contraction bound `(N : ℝ)⁻¹ * Real.log (N : ℝ) ≤ 1` for `4 ≤ N`. -/
theorem inv_mul_log_le_one_of_four_le {N : ℕ} (hN : 4 ≤ N) : (N : ℝ)⁻¹ * Real.log (N : ℝ) ≤ 1 :=
  (inv_mul_le_iff₀ (by exact_mod_cast (by omega : 0 < N))).mpr
    ((mul_one (N : ℝ)).symm ▸ log_le_self_of_four_le hN)
/-- Domination `(N : ℝ) ^ (-s) ≤ ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ s` for `4 ≤ N`, `0 ≤ s`. -/
theorem rpow_neg_le_inv_mul_log_rpow {N : ℕ} (hN : 4 ≤ N) {s : ℝ} (hs : 0 ≤ s) : (N : ℝ) ^ (-s) ≤
    ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ s := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl := (one_lt_log_of_four_le hN).le
  rw [Real.mul_rpow (inv_nonneg.mpr hp.le) (zero_le_one.trans hl), Real.inv_rpow hp.le,
    ← Real.rpow_neg hp.le]
  exact le_mul_of_one_le_right (Real.rpow_nonneg hp.le _) (Real.one_le_rpow hl hs)
/-- Congruence of `cellGaussLobattoPoly` when two functions agree on `P.closedCell j`. -/
theorem cellGaussLobattoPoly_congr {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (k : ℕ) {u v : ℝ → ℝ}
    (j : Fin N) (h : Set.EqOn u v (P.closedCell j)) : cellGaussLobattoPoly P k u j =
    cellGaussLobattoPoly P k v j := by
  simp only [cellGaussLobattoPoly_def, Quadrature.gaussLobattoInterp_def]; congr 2; ext s
  exact h (cellAffineFromRef_mem_closedCell P j (Quadrature.gaussLobattoNodes_mem_Icc k s))
/-- Congruence of `gaussLobattoProj` when two functions agree on `[a, b]`. -/
theorem gaussLobattoProj_congr {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (k : ℕ) {u v : ℝ → ℝ}
    (h : Set.EqOn u v (Set.Icc a b)) : gaussLobattoProj P k u = gaussLobattoProj P k v :=
  Subtype.ext <| (gaussLobattoProj_coe_def P k u).symm ▸ (gaussLobattoProj_coe_def P k v).symm ▸
    congrArg (piecewisePoly P) (funext fun j ↦
      cellGaussLobattoPoly_congr P k j (h.mono (P.closedCell_subset_Icc j)))
private noncomputable abbrev glP {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (k : ℕ) (u : ℝ → ℝ) :=
  (gaussLobattoProj P k u).1
private lemma nj_sub_gl {a b c d : ℝ} {N K k off : ℕ} (P : Partition1D a b N) (Q : Partition1D c d
    K) (hk : 1 ≤ k) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) (h0 : off < N) (hK : 1 ≤ off +
    K) (hKN : off + K ≤ N) (hn : ∀ i : Fin (K + 1), Q.node i = P.node ⟨off + i.val, by omega⟩) (j
    : Fin (K + 1)) : nodeJump Q (w - glP P k w) j = 0 := by
  rcases eq_or_ne j.val 0 with h | h
  · rw [(Fin.ext h : j = 0), nodeJump_zero, ← Q.node_zero_eq, hn 0]
    exact rightLim_sub_gaussLobattoProj_eq_zero P k hw h0
  rcases eq_or_ne j.val K with h' | h'
  · rw [(Fin.ext h' : j = Fin.last K), nodeJump_last, ← Q.node_last_eq, hn (Fin.last K)]
    exact neg_eq_zero.mpr (leftLim_sub_gaussLobattoProj_eq_zero P hk hw hK)
  have := j.isLt; rw [nodeJump_interior _ _ (Nat.pos_of_ne_zero h) (by omega), hn j,
    rightLim_sub_gaussLobattoProj_eq_zero P k hw (by dsimp; omega),
    leftLim_sub_gaussLobattoProj_eq_zero P hk hw (by dsimp; omega), sub_self]
/-- All coarse-subpartition jumps of `w - (gaussLobattoProj P k w).1` vanish (`1 ≤ k`). -/
theorem nodeJump_coarseSubpartition_sub_gaussLobattoProj {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ} (hw : ContinuousOn w
    (Set.Icc a b)) (j : Fin (M + 1)) : nodeJump (P.coarseSubpartition M hM₁ hMN) (w -
    (gaussLobattoProj P k w).1) j = 0 :=
  nj_sub_gl P _ hk hw P.pos_N (by omega) (by omega) (fun _ ↦ by simp) j
/-- All coarse-subpartition jumps of `(gaussLobattoProj P k w).1 - w` vanish (`1 ≤ k`). -/
theorem nodeJump_coarseSubpartition_gaussLobattoProj_sub {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ} (hw : ContinuousOn w
    (Set.Icc a b)) (j : Fin (M + 1)) : nodeJump (P.coarseSubpartition M hM₁ hMN)
    ((gaussLobattoProj P k w).1 - w) j = 0 := by
  rw [show glP P k w - w = -(w - glP P k w) by ext; simp, nodeJump_neg _ fun i ↦
    ((hasCellTraces_of_continuousOn_Icc P hw).sub (hasCellTraces_dgSpace P _)) ⟨i.val, i.isLt.trans
      hMN⟩, nodeJump_coarseSubpartition_sub_gaussLobattoProj P M hM₁ hMN hk hw j, neg_zero]
/-- All fine-subpartition jumps of `w - (gaussLobattoProj P k w).1` vanish (`1 ≤ k`). -/
theorem nodeJump_fineSubpartition_sub_gaussLobattoProj {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (M : ℕ) (hMN : M < N) {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) (j
    : Fin (N - M + 1)) : nodeJump (P.fineSubpartition M hMN) (w - (gaussLobattoProj P k w).1) j =
    0 := nj_sub_gl P _ hk hw hMN (by omega) (by omega) (fun i ↦ P.fineSubpartition_node M hMN i) j
private lemma cs_fin {M : ℕ} (a b : Fin M → ℝ) : ∑ i, a i * b i ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^
    2) := (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ a b)).trans_eq (Real.sqrt_mul
  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
private lemma sqrt_sum_add_le {M : ℕ} {a b c : Fin M → ℝ} (hc : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≤ a i
    + b i) : √(∑ i, c i ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ pow_le_pow_left₀ (hc i) (h i) 2
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hs
  nlinarith [cs_fin a b, Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    sq_nonneg (a i)), Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (b i))]
section MeshPriv
variable {c d : ℝ} {M : ℕ} (Q : Partition1D c d M)
private lemma diff_gl {k : ℕ} (u : ℝ → ℝ) {j : Fin M} {x : ℝ} (hx : x ∈ Q.cell j) :
    DifferentiableAt ℝ (glP Q k u) x := ((Filter.eventuallyEq_of_mem ((Q.isOpen_cell j).mem_nhds
  hx) fun _ hy ↦ eqOn_gaussLobattoProj_cell Q k u j hy).differentiableAt_iff.mpr
  (cellGaussLobattoPoly Q k u j).differentiableAt)
private lemma mLp_cell (j : Fin M) {u v : ℝ → ℝ} (hv : ContinuousOn v (Q.closedCell j)) (huv :
    Set.EqOn u v (Q.cell j)) : MemLp u 2 (volume.restrict (Q.cell j)) :=
  (hv.memLp_restrict_of_subset_isCompact (Q.isCompact_closedCell j) (Q.measurableSet_cell j)
    (Q.cell_subset_closedCell j) 2).ae_eq (ae_restrict_of_forall_mem (Q.measurableSet_cell j)
      fun _ hx ↦ (huv hx).symm)
private lemma mLp_sub (k : ℕ) {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc c d)) (j : Fin M) :
    MemLp (u - glP Q k u) 2 (volume.restrict (Q.cell j)) := mLp_cell Q j ((hu.mono
  (Q.closedCell_subset_Icc j)).sub (cellGaussLobattoPoly Q k u j).continuous.continuousOn)
  fun _ hx ↦ by simp [eqOn_gaussLobattoProj_cell Q k u j hx]
private lemma mLp_dsub (k : ℕ) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin M) : MemLp (deriv (u -
    glP Q k u)) 2 (volume.restrict (Q.cell j)) := mLp_cell Q j ((hu.continuous_deriv
  (by simp)).sub (cellGaussLobattoPoly Q k u j).derivative.continuous).continuousOn fun x hx ↦
  (eqOn_deriv_of_eqOn_Ioo (v := fun y ↦ u y - (cellGaussLobattoPoly Q k u j).eval y) (fun _ hy ↦ by
    simp [eqOn_gaussLobattoProj_cell Q k u j hy]) hx).trans ((hu.differentiable (by simp)
    x).hasDerivAt.sub ((cellGaussLobattoPoly Q k u j).hasDerivAt x)).deriv
private lemma mLp_ddg {k : ℕ} (v : dgSpace Q k) (j : Fin M) : MemLp (deriv v.1) 2
    (volume.restrict (Q.cell j)) := mLp_cell Q j
  (dgCellPoly Q v j).derivative.continuous.continuousOn fun _ hx ↦ by
    rw [← piecewisePoly_dgCellPoly Q v]; exact eqOn_deriv_piecewisePoly_cell Q _ j hx
private lemma cnsq_le_len_sq (j : Fin M) {u v : ℝ → ℝ} (hv : ContinuousOn v (Q.closedCell j))
    (huv : Set.EqOn u v (Q.cell j)) {B : ℝ} (hb : ∀ x ∈ Q.cell j, |v x| ≤ B) : cellNormSq Q j u ≤
    Q.cellLen j * B ^ 2 := let g := mLp_cell Q j hv huv; cellNormSq_le_cellLen_mul_sq Q j
  ((memLp_two_iff_integrable_sq g.aestronglyMeasurable).mp g) fun x hx ↦ huv hx ▸ hb x hx
private lemma cnsq_sub_le (k : ℕ) {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc c d)) (j : Fin M) (B :
    ℝ) (hb : ∀ x ∈ Q.cell j, |u x - (cellGaussLobattoPoly Q k u j).eval x| ≤ B) : cellNormSq Q j
    (u - glP Q k u) ≤ Q.cellLen j * B ^ 2 := cnsq_le_len_sq Q j ((hu.mono (Q.closedCell_subset_Icc
  j)).sub (cellGaussLobattoPoly Q k u j).continuous.continuousOn) (fun _ hx ↦ by
  simp [eqOn_gaussLobattoProj_cell Q k u j hx]) hb
private lemma sq_cn_len {m : ℕ} (j : Fin M) {u w : ℝ → ℝ} {K : ℝ} (h : cellNorm Q j u ≤ K *
    Q.cellLen j ^ m * cellNorm Q j w) : cellNormSq Q j u ≤ K ^ 2 * Q.cellLen j ^ (2 * m) *
    cellNormSq Q j w := by
  simpa [cellNorm_sq, mul_pow, ← pow_mul, Nat.mul_comm m 2] using
    pow_le_pow_left₀ (cellNorm_nonneg Q j u) h 2
private lemma psum_le {B : ℝ} (hB : 0 ≤ B) {f : Fin M → ℝ} (hf : ∀ j, f j ≤ Q.cellLen j * B) :
    ∑ j, f j ≤ (d - c) * B := (Finset.sum_le_sum fun j _ ↦ hf j).trans ((Finset.sum_mul _ _
  _).symm.trans_le (mul_le_mul_of_nonneg_right Q.sum_cellLen.le hB))
end MeshPriv
private lemma cnsq_fineSub_eq {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (M : ℕ) (hMN : M < N)
    (k : ℕ) (u : ℝ → ℝ) (j : Fin (N - M)) : cellNormSq (P.fineSubpartition M hMN) j (u - glP P k u)
    = cellNormSq (P.fineSubpartition M hMN) j (u - glP (P.fineSubpartition M hMN) k u) :=
  cellNormSq_congr_eqOn _ j fun _ hx ↦ by simp [eqOn_gaussLobattoProj_cell P k u _
    (P.fineSubpartition_cell M hMN j ▸ hx), eqOn_gaussLobattoProj_cell _ k u j hx,
    cellGaussLobattoPoly_fineSubpartition]
/-! ### 2. Exponential Integral, Decomposition Helpers, and Boundary-Layer Norm Bounds -/
/-- `∫ x in u..v, exp(-2 α (1 - x) / ε) ≤ (ε / (2 α)) * exp(-2 α (1 - v) / ε)`. -/
theorem integral_exp_neg_two_mul_le {ε α u v : ℝ} (hε : 0 < ε) (hα : 0 < α) : (∫ x in u..v,
    Real.exp (-2 * α * (1 - x) / ε)) ≤ (ε / (2 * α)) * Real.exp (-2 * α * (1 - v) / ε) := by
  have hd : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun x ↦ (ε / (2 * α)) * Real.exp (-2 * α * (1 - x) /
      ε)) (Real.exp (-2 * α * (1 - x) / ε)) x := fun x _ ↦ (((((hasDerivAt_const x 1).sub
    (hasDerivAt_id x)).const_mul (-2 * α)).div_const ε).exp.const_mul (ε / (2 * α))).congr_deriv
    (by dsimp; field_simp [hε.ne', hα.ne']; ring)
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)).intervalIntegrable
    u v), mul_pos (div_pos hε (mul_pos two_pos hα)) (Real.exp_pos (-2 * α * (1 - u) / ε))]
section DecompPriv
private lemma deriv_eq_add_Icc {u g1 g2 : ℝ → ℝ} (heq : Set.EqOn u (g1 + g2) (Set.Icc 0 1))
    (hu : Differentiable ℝ u) (hf : Differentiable ℝ g1) (hg : Differentiable ℝ g2) :
    Set.EqOn (deriv u) (deriv g1 + deriv g2) (Set.Icc (0 : ℝ) 1) := fun x hx ↦
  ((hu x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)).symm.trans <|
  (((hf x).hasDerivAt.add (hg x).hasDerivAt).hasDerivWithinAt.congr (fun _ hy ↦ heq hy)
    (heq hx)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
private lemma d_gl_sub {a b : ℝ} {N k : ℕ} (P : Partition1D a b N) (w : ℝ → ℝ) :
    deriv (glP P k w - w) = -deriv (w - glP P k w) :=
  (show glP P k w - w = -(w - glP P k w) by ext; simp) ▸ funext fun _ ↦ deriv.neg
variable {ε α : ℝ} {aFn bFn f w S E : ℝ → ℝ} {q : ℕ} {C_reg : ℝ}
  (h : IsShishkinDecomposition ε α aFn bFn f w S E q C_reg)
include h
private lemma nn_C : 0 ≤ C_reg :=
  (abs_nonneg _).trans (h.abs_iteratedDeriv_smooth_le (Nat.zero_le q) ⟨le_rfl, zero_le_one⟩)
private lemma cont_w : ContinuousOn w (Set.Icc 0 1) := (h.contDiff_smooth.continuous.add
  h.contDiff_layer.continuous).continuousOn.congr fun _ hx ↦ h.eq_add_on_Icc hx
private lemma sm_cd {m : ℕ} : ContDiff ℝ m S := h.contDiff_smooth.of_le (by simp)
private lemma ly_cd {m : ℕ} : ContDiff ℝ m E := h.contDiff_layer.of_le (by simp)
private lemma d_eq_Ioo : Set.EqOn (deriv w) (deriv S + deriv E) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦
  (eqOn_deriv_of_eqOn_Ioo (fun _ hy ↦ h.eq_add_on_Icc (Set.Ioo_subset_Icc_self hy)) hx).trans
    (deriv_add (h.contDiff_smooth.differentiable (by simp) x)
      (h.contDiff_layer.differentiable (by simp) x))
private lemma dd_eq_Ioo : Set.EqOn (deriv (deriv w)) (deriv (deriv S) + deriv (deriv E))
    (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ (eqOn_deriv_of_eqOn_Ioo (d_eq_Ioo h) hx).trans (deriv_add
  ((contDiff_infty_iff_deriv.mp h.contDiff_smooth).2.differentiable (by simp) x)
  ((contDiff_infty_iff_deriv.mp h.contDiff_layer).2.differentiable (by simp) x))
private lemma d_eq_Icc (hw1 : ContDiff ℝ 1 w) : Set.EqOn (deriv w) (deriv S + deriv E)
    (Set.Icc 0 1) := deriv_eq_add_Icc (fun _ hy ↦ h.eq_add_on_Icc hy)
  (hw1.differentiable one_ne_zero) (h.contDiff_smooth.differentiable (by simp))
  (h.contDiff_layer.differentiable (by simp))
private lemma eqOn_sub_proj {c d : ℝ} {M : ℕ} (Q : Partition1D c d M) (k : ℕ) (hc : 0 ≤ c)
    (hd : d ≤ 1) (j : Fin M) : Set.EqOn (w - glP Q k w) ((S - glP Q k S) + (E - glP Q k E))
    (Q.cell j) := fun _ hx ↦ by
  have hxI := Q.closedCell_subset_Icc j (Q.cell_subset_closedCell j hx)
  simp only [Pi.sub_apply, Pi.add_apply, glP]
  rw [h.eq_add_on_Icc ⟨hc.trans hxI.1, hxI.2.trans hd⟩, gaussLobattoProj_congr Q k (v := S + E)
    fun _ hy ↦ h.eq_add_on_Icc ⟨hc.trans hy.1, hy.2.trans hd⟩, gaussLobattoProj_add,
    Submodule.coe_add, Pi.add_apply]; ring
private lemma sum_layer_le {m M : ℕ} {c d : ℝ} (Q : Partition1D c d M) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hε : 0 < ε) (hα : 0 < α) (hm : m ≤ q) : ∑ j : Fin M, cellNormSq Q j (iteratedDeriv m E) ≤
    (C_reg ^ 2 / (2 * α)) * ε ^ (1 - 2 * (m : ℝ)) * Real.exp (-2 * α * (1 - d) / ε) := by
  have := nn_C h; have hsqc : Continuous fun x ↦ (iteratedDeriv m E x) ^ 2 :=
    ((ly_cd h).continuous_iteratedDeriv m le_rfl).pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) Q.le_endpoints
    (hsqc.intervalIntegrable c d) ((by fun_prop : Continuous fun x ↦ C_reg ^ 2 * ε ^ (-2 *
      (m : ℝ)) * Real.exp (-2 * α * (1 - x) / ε)).intervalIntegrable c d) fun x hx ↦
    (sq_abs (iteratedDeriv m E x) ▸ pow_le_pow_left₀ (abs_nonneg _) (h.abs_iteratedDeriv_layer_le
      hm ⟨hc.trans hx.1, hx.2.trans hd⟩) 2).trans_eq (by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ _), ← Real.rpow_mul hε.le, sq (Real.exp _),
      ← Real.exp_add, show -(m : ℝ) * (2 : ℕ) = -2 * m by push_cast; ring,
      show -α * (1 - x) / ε + -α * (1 - x) / ε = -2 * α * (1 - x) / ε by ring])
  simp only [cellNormSq_def]
  rw [← integral_Ioo_eq_sum_cell Q ((hsqc.continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Set.Ioo_subset_Icc_self), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Q.le_endpoints]
  have hr : ε ^ (-2 * (m : ℝ)) * ε = ε ^ (1 - 2 * (m : ℝ)) := by
    rw [← Real.rpow_add_one hε.ne', show -2 * (m : ℝ) + 1 = 1 - 2 * m by ring]
  exact (hmono.trans ((intervalIntegral.integral_const_mul _ _).le.trans (mul_le_mul_of_nonneg_left
    (integral_exp_neg_two_mul_le hε hα) (by positivity)))).trans_eq <| by
    linear_combination (C_reg ^ 2 / (2 * α)) * Real.exp (-2 * α * (1 - d) / ε) * hr
section DecompP
variable {N : ℕ} (P : Partition1D 0 1 N) (k : ℕ)
private lemma sm_bd (j : Fin N) : ∀ y ∈ P.closedCell j, |iteratedDeriv q S y| ≤ C_reg :=
  fun _ hy ↦ h.abs_iteratedDeriv_smooth_le le_rfl (P.closedCell_subset_Icc j hy)
private lemma ly_bd (hε : 0 < ε) (hα : 0 < α) (j : Fin N) : ∀ y ∈ P.closedCell j,
    |iteratedDeriv q E y| ≤ C_reg * (ε ^ q)⁻¹ := fun _ hy ↦ by
  have := nn_C h; have hx := P.closedCell_subset_Icc j hy
  refine (h.abs_iteratedDeriv_layer_le le_rfl hx).trans ?_
  rw [Real.rpow_neg hε.le, Real.rpow_natCast]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.2, hα.le]) hε.le))
private lemma poly_add (j : Fin N) : cellGaussLobattoPoly P k w j = cellGaussLobattoPoly P k S j
    + cellGaussLobattoPoly P k E j := by
  rw [cellGaussLobattoPoly_congr P k j (v := S + E) fun _ hy ↦ h.eq_add_on_Icc
    (P.closedCell_subset_Icc j hy), cellGaussLobattoPoly_add]
private lemma sub_gl_decomp (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) : w x -
    (cellGaussLobattoPoly P k w j).eval x = (S x - (cellGaussLobattoPoly P k S j).eval x) +
    (E x - (cellGaussLobattoPoly P k E j).eval x) := by
  rw [h.eq_add_on_Icc (P.closedCell_subset_Icc j hx), poly_add h P k j, Polynomial.eval_add]; ring
private lemma dsub_eval (j : Fin N) {x : ℝ} (hdw : deriv w x = deriv S x + deriv E x) : deriv w x -
    (cellGaussLobattoPoly P k w j).derivative.eval x = (deriv S x - (cellGaussLobattoPoly P k S
    j).derivative.eval x) + (deriv E x - (cellGaussLobattoPoly P k E j).derivative.eval x) := by
  rw [hdw, poly_add h P k j, Polynomial.derivative_add, Polynomial.eval_add]; ring
private lemma ddsub_eval (j : Fin N) {x : ℝ} (hddw : deriv (deriv w) x = deriv (deriv S) x + deriv
    (deriv E) x) : deriv (deriv w) x - (cellGaussLobattoPoly P k w j).derivative.derivative.eval x
    = (deriv (deriv S) x - (cellGaussLobattoPoly P k S j).derivative.derivative.eval x) + (deriv
    (deriv E) x - (cellGaussLobattoPoly P k E j).derivative.derivative.eval x) := by
  rw [hddw, poly_add h P k j, Polynomial.derivative_add, Polynomial.derivative_add,
    Polynomial.eval_add]; ring
private lemma eqOn_dsub (i : Fin N) : Set.EqOn (deriv (w - glP P k w)) (deriv (S - glP P k S) +
    deriv (E - glP P k E)) (P.cell i) := fun x hx ↦ (eqOn_deriv_of_eqOn_Ioo
  (eqOn_sub_proj h P k le_rfl le_rfl i) hx).trans (deriv_add ((h.contDiff_smooth.differentiable
    (by simp) x).sub (diff_gl P S hx)) ((h.contDiff_layer.differentiable (by simp) x).sub
    (diff_gl P E hx)))
private lemma cn_dsub_decomp (j : Fin N) : cellNorm P j (deriv (w - glP P k w)) ≤ cellNorm P j
    (deriv (S - glP P k S)) + cellNorm P j (deriv (E - glP P k E)) :=
  (cellNorm_congr_eqOn P j (eqOn_dsub h P k j)).le.trans (cellNorm_add_le P j
    (mLp_dsub P k h.contDiff_smooth j) (mLp_dsub P k h.contDiff_layer j))
end DecompP
end DecompPriv
/-- Coarse-submesh squared `L^2` bound for `E^{(m)}` (`m ≤ q`) on `[0, 1 - τ_t]`. -/
theorem sum_coarse_cellNormSq_iteratedDeriv_layer_le {ε α σ : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven :
    Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {aFn bFn f w
    S E : ℝ → ℝ} {q m : ℕ} {C_reg : ℝ} (hm : m ≤ q) (hdecomp : IsShishkinDecomposition ε α aFn bFn f
    w S E q C_reg) : (∑ j : Fin (N / 2), cellNormSq ((shishkinMesh ε α σ N hN hEven hε hα hσ
    hτ).coarseSubpartition (N / 2) (one_le_half_of_four_le hN) (half_lt_of_four_le hN)) j
    (iteratedDeriv m E)) ≤ (C_reg ^ 2 / (2 * α)) * ε ^ (1 - 2 * (m : ℝ)) * (N : ℝ) ^ (-2 * σ) := by
  let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine (sum_layer_le hdecomp _ le_rfl (P.node_le_right _) hε hα hm).trans_eq ?_
  rw [show -2 * α * (1 - P.node ⟨N / 2, _⟩) / ε = (-α * (1 - P.node ⟨N / 2, _⟩) / ε) +
      (-α * (1 - P.node ⟨N / 2, _⟩) / ε) by ring, Real.exp_add,
    shishkinMesh_exp_transition hN hEven hε hα hσ hτ, ← Real.rpow_add hp, show -σ + -σ = -2 * σ by
      ring]
/-- Coarse-mesh squared `H^1` seminorm bound for `E'` (`1 ≤ q`). -/
theorem sum_coarse_cellNormSq_deriv_layer_le {ε α σ : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {aFn bFn f w S E :
    ℝ → ℝ} {q : ℕ} {C_reg : ℝ} (hq : 1 ≤ q) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E
    q C_reg) : (∑ j : Fin (N / 2), cellNormSq (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) ⟨j.val,
    Nat.lt_trans j.isLt (half_lt_of_four_le hN)⟩ (deriv E)) ≤ (C_reg ^ 2 / (2 * α)) * ε⁻¹ *
    (N : ℝ) ^ (-2 * σ) := by
  have h1 := sum_coarse_cellNormSq_iteratedDeriv_layer_le hN hEven hε hα hσ hτ hq hdecomp
  simp only [cellNormSq_def, Partition1D.coarseSubpartition_cell, iteratedDeriv_one,
    show (1 : ℝ) - 2 * (1 : ℕ) = -1 by norm_num, Real.rpow_neg_one] at h1
  simpa only [cellNormSq_def] using h1
/-- Fine-submesh squared `L^2` bound for `E^{(m)}` (`m ≤ q`) on `[1 - τ_t, 1]`. -/
theorem sum_fine_cellNormSq_iteratedDeriv_layer_le {ε α σ : ℝ} {N : ℕ} (hN : 4 ≤ N) (hEven :
    Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {aFn bFn f w
    S E : ℝ → ℝ} {q m : ℕ} {C_reg : ℝ} (hm : m ≤ q) (hdecomp : IsShishkinDecomposition ε α aFn bFn f
    w S E q C_reg) : (∑ j : Fin (N - N / 2), cellNormSq ((shishkinMesh ε α σ N hN hEven hε hα hσ
    hτ).fineSubpartition (N / 2) (half_lt_of_four_le hN)) j (iteratedDeriv m E)) ≤ (C_reg ^ 2 /
    (2 * α)) * ε ^ (1 - 2 * (m : ℝ)) := by
  simpa using sum_layer_le hdecomp _ ((shishkinMesh ε α σ N hN hEven hε hα hσ hτ).left_le_node _)
    le_rfl hε hα hm
/-- Fine-cells squared `L^2` bound for `E^{(m)}` (`m ≤ q`) indexed directly on `shishkinMesh`. -/
theorem sum_fine_cells_cellNormSq_iteratedDeriv_layer_le {ε α σ : ℝ} {N : ℕ} (hN : 4 ≤ N)
    (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2)
    {aFn bFn f w S E : ℝ → ℝ} {q m : ℕ} {C_reg : ℝ} (hm : m ≤ q) (hdecomp :
    IsShishkinDecomposition ε α aFn bFn f w S E q C_reg) : (∑ j : Fin (N - N / 2), cellNormSq
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) ⟨N / 2 + j.val, by omega⟩ (iteratedDeriv m E)) ≤
    (C_reg ^ 2 / (2 * α)) * ε ^ (1 - 2 * (m : ℝ)) :=
  sum_fine_cellNormSq_iteratedDeriv_layer_le hN hEven hε hα hσ hτ hm hdecomp
/-! ### 3. Fine-Mesh Gauss–Lobatto `L^∞`, `L^2`, `H^1`, and DDG Energy-Norm Bounds -/
/-- Constant for `\eqref{eq:interpolation-error-15}` (`L^∞` fine-mesh error). -/
noncomputable def shishkinFineInfConst (k : ℕ) (α σ C_reg : ℝ) : ℝ :=
  gaussLobattoErrInfConst0 k * (1 + (2 * σ / α) ^ (k + 1)) * C_reg
/-- Unfolded definition of `shishkinFineInfConst`. -/
theorem shishkinFineInfConst_def (k : ℕ) (α σ C_reg : ℝ) : shishkinFineInfConst k α σ C_reg =
    gaussLobattoErrInfConst0 k * (1 + (2 * σ / α) ^ (k + 1)) * C_reg := by rfl
/-- Strict positivity of `shishkinFineInfConst`. -/
theorem shishkinFineInfConst_pos {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hσ : 0 < σ)
    (hC : 0 < C_reg) : 0 < shishkinFineInfConst k α σ C_reg :=
  have := gaussLobattoErrInfConst0_pos hk; shishkinFineInfConst_def .. ▸ by positivity
/-- Constant for `\eqref{eq:interpolation-error-12}` (`L^2` fine-mesh error). -/
noncomputable def shishkinFineL2Const (k : ℕ) (α σ C_reg : ℝ) : ℝ := gaussLobattoErrInfConst0 k *
  √(σ / α) * C_reg + 2 * (gaussLobattoErrL2Const0 k * (2 * σ / α) ^ (k + 1) * (C_reg / √(2 * α)))
/-- Unfolded definition of `shishkinFineL2Const`. -/
theorem shishkinFineL2Const_def (k : ℕ) (α σ C_reg : ℝ) : shishkinFineL2Const k α σ C_reg =
    gaussLobattoErrInfConst0 k * Real.sqrt (σ / α) * C_reg + 2 * (gaussLobattoErrL2Const0 k *
    (2 * σ / α) ^ (k + 1) * (C_reg / Real.sqrt (2 * α))) := by rfl
/-- Strict positivity of `shishkinFineL2Const`. -/
theorem shishkinFineL2Const_pos {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hσ : 0 < σ)
    (hC : 0 < C_reg) : 0 < shishkinFineL2Const k α σ C_reg :=
  have := gaussLobattoErrInfConst0_pos hk; have := gaussLobattoErrL2Const0_pos hk
  shishkinFineL2Const_def .. ▸ by positivity
/-- Constant for the `ε`-weighted fine-mesh `H^1` seminorm square bound. -/
noncomputable def shishkinFineH1SqConst (k : ℕ) (α σ C_reg : ℝ) : ℝ :=
  2 * (gaussLobattoErrL2Const1 k) ^ 2 * C_reg ^ 2 * (α / (4 * σ) + (2 * σ / α) ^ (2 * k) / (2 * α))
/-- Unfolded definition of `shishkinFineH1SqConst`. -/
theorem shishkinFineH1SqConst_def (k : ℕ) (α σ C_reg : ℝ) : shishkinFineH1SqConst k α σ C_reg =
    2 * (gaussLobattoErrL2Const1 k) ^ 2 * C_reg ^ 2 *
    (α / (4 * σ) + (2 * σ / α) ^ (2 * k) / (2 * α)) := by rfl
/-- Strict positivity of `shishkinFineH1SqConst`. -/
theorem shishkinFineH1SqConst_pos {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hσ : 0 < σ)
    (hC : 0 < C_reg) : 0 < shishkinFineH1SqConst k α σ C_reg :=
  have := gaussLobattoErrL2Const1_pos hk; shishkinFineH1SqConst_def .. ▸ by positivity
/-- Constant for the fine-submesh DDG energy-norm bound (Theorem 2 `\label{BBB}`). -/
noncomputable def shishkinFineEnergyConst (k : ℕ) (α γ σ C_reg : ℝ) : ℝ :=
  √(shishkinFineH1SqConst k α σ C_reg + γ * (α / (2 * σ)) * (shishkinFineL2Const k α σ C_reg) ^ 2)
/-- Unfolded definition of `shishkinFineEnergyConst`. -/
theorem shishkinFineEnergyConst_def (k : ℕ) (α γ σ C_reg : ℝ) : shishkinFineEnergyConst k α γ σ
    C_reg = Real.sqrt (shishkinFineH1SqConst k α σ C_reg + γ * (α / (2 * σ)) *
    (shishkinFineL2Const k α σ C_reg) ^ 2) := by rfl
/-- Strict positivity of `shishkinFineEnergyConst`. -/
theorem shishkinFineEnergyConst_pos {k : ℕ} {α γ σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hγ : 0 ≤ γ) (hσ : 0 < σ) (hC : 0 < C_reg) : 0 < shishkinFineEnergyConst k α γ σ C_reg :=
  have := shishkinFineH1SqConst_pos hk hα hσ hC
  shishkinFineEnergyConst_def .. ▸ Real.sqrt_pos.mpr (by positivity)
private abbrev ShDec := IsShishkinDecomposition
private structure ShCfg (ε α σ : ℝ) (N : ℕ) where
  hN : 4 ≤ N
  hEven : Even N
  hε : 0 < ε
  hα : 0 < α
  hσ : 0 < σ
  hτ : shishkinTau ε α σ N ≤ 1 / 2
section ShishkinHelpers
variable {ε α σ : ℝ} {N : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}
private lemma cnsq_dS_le {k q : ℕ} (P : Partition1D 0 1 N) {B : ℝ} (hk : 1 ≤ k) (hq : k + 1 ≤ q)
    (hd : ShDec ε α aFn bFn f w S E q C_reg) {j : Fin N} (hj : P.cellLen j ≤ B) : cellNormSq P j
    (deriv (S - glP P k S)) ≤ P.cellLen j * ((gaussLobattoErrL2Const1 k) ^ 2 * B ^ (2 * k) *
    C_reg ^ 2) := by
  have := (gaussLobattoErrL2Const1_pos hk).le; have := P.cellLen_nonneg j; have := nn_C hd
  have hI := cnsq_le_len_sq P j ((sm_cd hd (m := k + 1)).continuous_iteratedDeriv (k + 1)
    le_rfl).continuousOn (fun _ _ ↦ rfl) fun _ hx ↦ hd.abs_iteratedDeriv_smooth_le hq
    (P.closedCell_subset_Icc j (P.cell_subset_closedCell j hx))
  have h1 := (sq_cn_len P j (cellNorm_deriv_sub_gaussLobattoProj_le P hk j (sm_cd hd))).trans
    (mul_le_mul_of_nonneg_left hI (by positivity))
  rw [mul_left_comm _ (P.cellLen j)] at h1; exact h1.trans (by gcongr)
section Cfg
private noncomputable abbrev ShCfg.P (M : ShCfg ε α σ N) : Partition1D 0 1 N :=
  shishkinMesh ε α σ N M.hN M.hEven M.hε M.hα M.hσ M.hτ
private abbrev ShCfg.h1 (M : ShCfg ε α σ N) := one_le_half_of_four_le M.hN
private abbrev ShCfg.h2 (M : ShCfg ε α σ N) := half_lt_of_four_le M.hN
private noncomputable abbrev ShCfg.Pf (M : ShCfg ε α σ N) := M.P.fineSubpartition (N / 2) M.h2
private noncomputable abbrev ShCfg.Pc (M : ShCfg ε α σ N) :=
  M.P.coarseSubpartition (N / 2) M.h1 M.h2
private abbrev ShCfg.fI (_ : ShCfg ε α σ N) (j : Fin (N - N / 2)) : Fin N :=
  ⟨N / 2 + j.val, by omega⟩
private abbrev ShCfg.cI (M : ShCfg ε α σ N) (j : Fin (N / 2)) : Fin N := ⟨j.val, j.isLt.trans M.h2⟩
private abbrev ShCfg.j0 (M : ShCfg ε α σ N) : Fin N := ⟨N / 2, M.h2⟩
private noncomputable abbrev ShCfg.L (_ : ShCfg ε α σ N) : ℝ := (N : ℝ)⁻¹ * Real.log N
private lemma ShCfg.hp (M : ShCfg ε α σ N) : (0 : ℝ) < N := by
  have := M.hN; exact_mod_cast (by omega : 0 < N)
private lemma ShCfg.eps_le (M : ShCfg ε α σ N) : ε ≤ α / (2 * σ) := by
  have h1 := ((le_mul_of_one_le_right (div_nonneg (mul_nonneg M.hσ.le M.hε.le) M.hα.le)
    (one_lt_log_of_four_le M.hN).le).trans_eq (shishkinTau_def ε α σ N).symm).trans M.hτ
  rw [div_le_iff₀ M.hα] at h1; rw [le_div_iff₀ (mul_pos two_pos M.hσ)]; linarith
private lemma flen_inv (M : ShCfg ε α σ N) {j : Fin N} (hj : N / 2 ≤ j.val) :
    M.P.cellLen j ≤ (N : ℝ)⁻¹ := by
  rw [shishkinMesh_cellLen_fine M.hN M.hEven M.hε M.hα M.hσ M.hτ hj, div_le_iff₀ M.hp,
    inv_mul_cancel₀ M.hp.ne']; linarith [M.hτ]
private lemma flen_eq (M : ShCfg ε α σ N) {j : Fin N} (hj : N / 2 ≤ j.val) :
    M.P.cellLen j = (2 * σ / α) * ε * M.L := by
  rw [shishkinMesh_cellLen_fine_eq_log M.hN M.hEven M.hε M.hα M.hσ M.hτ hj]; ring
private lemma flen_le_L (M : ShCfg ε α σ N) {j : Fin N} (hj : N / 2 ≤ j.val) :
    M.P.cellLen j ≤ M.L :=
  (flen_inv M hj).trans (le_mul_of_one_le_right (inv_nonneg.mpr (Nat.cast_nonneg N))
    (one_lt_log_of_four_le M.hN).le)
private lemma fsum_le (M : ShCfg ε α σ N) (B : ℝ) (hB : 0 ≤ B) (f : Fin (N - N / 2) → ℝ)
    (hf : ∀ j, f j ≤ M.P.cellLen (M.fI j) * B) : ∑ j, f j ≤ (σ * ε / α * Real.log (N : ℝ)) * B :=
  (psum_le M.Pf hB fun j ↦ (hf j).trans_eq (by rw [Partition1D.fineSubpartition_cellLen])).trans_eq
    (by
      rw [shishkinMesh_node_half M.hN M.hEven M.hε M.hα M.hσ M.hτ, sub_sub_cancel, shishkinTau_def])
private lemma sum_f_E (M : ShCfg ε α σ N) {q0 q m : ℕ} {c : ℝ} (hq : q ≤ q0)
    (hd : ShDec ε α aFn bFn f w S E q0 C_reg) (g : Fin (N - N / 2) → ℝ)
    (hg : ∀ j, g j ≤ c ^ 2 * (M.P.cellLen (M.fI j)) ^ (2 * m) *
      cellNormSq M.P (M.fI j) (iteratedDeriv q E)) : ∑ j, g j ≤ c ^ 2 * (2 * σ / α) ^ (2 * m) *
      M.L ^ (2 * m) * (C_reg ^ 2 / (2 * α)) * ε ^ (2 * (m : ℝ) + 1 - 2 * (q : ℝ)) := by
  have := M.hε; have := M.hα; have := M.hσ; have := nn_C hd
  have := (inv_mul_log_pos_of_four_le M.hN).le
  have h1 : ∑ j, g j ≤ c ^ 2 * (2 * σ / α) ^ (2 * m) * M.L ^ (2 * m) * ε ^ (2 * m) * ∑ j,
      cellNormSq M.P (M.fI j) (iteratedDeriv q E) := (Finset.sum_le_sum fun j _ ↦ (hg j).trans_eq <|
    by rw [flen_eq M (by simp), mul_pow, mul_pow]; ring).trans_eq (Finset.mul_sum _ _ _).symm
  have hr : ε ^ (2 * m) * ε ^ (1 - 2 * (q : ℝ)) = ε ^ (2 * (m : ℝ) + 1 - 2 * (q : ℝ)) := by
    rw [← Real.rpow_natCast ε (2 * m), ← Real.rpow_add M.hε]; congr 1; push_cast; ring
  refine (h1.trans (mul_le_mul_of_nonneg_left (sum_fine_cells_cellNormSq_iteratedDeriv_layer_le
    M.hN M.hEven M.hε M.hα M.hσ M.hτ hq hd) (by positivity))).trans_eq ?_
  linear_combination c ^ 2 * (2 * σ / α) ^ (2 * m) * M.L ^ (2 * m) * (C_reg ^ 2 / (2 * α)) * hr
private lemma sum_f_eps_E (M : ShCfg ε α σ N) {q0 m : ℕ} {c : ℝ} (hq : m + 1 ≤ q0)
    (hd : ShDec ε α aFn bFn f w S E q0 C_reg) (g : Fin (N - N / 2) → ℝ)
    (hg : ∀ j, g j ≤ c ^ 2 * (M.P.cellLen (M.fI j)) ^ (2 * m) *
      cellNormSq M.P (M.fI j) (iteratedDeriv (m + 1) E)) : ε * ∑ j, g j ≤ c ^ 2 * (2 * σ / α) ^
      (2 * m) * M.L ^ (2 * m) * (C_reg ^ 2 / (2 * α)) := (mul_le_mul_of_nonneg_left
  (sum_f_E M hq hd g hg) M.hε.le).trans_eq (by
  rw [mul_left_comm, mul_comm ε, ← Real.rpow_add_one M.hε.ne',
    show 2 * (m : ℝ) + 1 - 2 * ((m + 1 : ℕ) : ℝ) + 1 = 0 by push_cast; ring, Real.rpow_zero,
    mul_one])
private lemma finf_comb (M : ShCfg ε α σ N) {k m r : ℕ} {C_reg c eS eE : ℝ} {j : Fin N}
    (hj : N / 2 ≤ j.val) (hC0 : 0 ≤ C_reg) (hc : 0 ≤ c) (hmr : m + r = k + 1)
    (hS : |eS| ≤ c * M.P.cellLen j ^ m * C_reg)
    (hE : |eE| ≤ c * M.P.cellLen j ^ m * (C_reg * (ε ^ (k + 1))⁻¹)) : |eS + eE| ≤ c * ((α /
    (2 * σ)) ^ r + (2 * σ / α) ^ m) * C_reg * (ε ^ r)⁻¹ * M.L ^ m := by
  have hε := M.hε; have hα := M.hα; have hσ := M.hσ
  have heps : (2 * σ / α * ε) ^ m ≤ (α / (2 * σ) * ε⁻¹) ^ r := (pow_le_one₀ (by positivity)
    ((mul_le_mul_of_nonneg_left M.eps_le (by positivity)).trans_eq (by field_simp))).trans
    (one_le_pow₀ ((le_mul_inv_iff₀ hε).mpr (by simpa using M.eps_le)))
  have h1 : M.P.cellLen j ^ m ≤ (α / (2 * σ)) ^ r * (ε ^ r)⁻¹ * M.L ^ m := by
    rw [flen_eq M hj, mul_pow]
    exact (mul_le_mul_of_nonneg_right heps (by positivity)).trans_eq (by rw [mul_pow, inv_pow])
  have hbE : |eE| ≤ c * (2 * σ / α) ^ m * C_reg * (ε ^ r)⁻¹ * M.L ^ m := hE.trans_eq (by
    rw [flen_eq M hj, mul_pow, mul_pow, ← hmr, pow_add]; field_simp)
  exact ((abs_add_le _ _).trans (add_le_add (hS.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 hc) hC0)) hbE)).trans_eq (by ring)
end Cfg
end ShishkinHelpers
section FineBounds
variable {ε α γ σ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}
variable (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
  (hτ : shishkinTau ε α σ N ≤ 1 / 2)
/-- Fine-mesh pointwise `L^∞` Gauss–Lobatto error bound (`\eqref{eq:interpolation-error-15}`). -/
theorem abs_sub_cellGaussLobattoPoly_shishkin_fine_le (hk : 1 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {j : Fin N}
    (hj : N / 2 ≤ j.val) {x : ℝ}
    (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell j) : |w x -
    (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w j).eval x| ≤
    shishkinFineInfConst k α σ C_reg * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  rw [sub_gl_decomp hdecomp M.P k j hx, shishkinFineInfConst_def]
  simpa using finf_comb M (k := k) (m := k + 1) (r := 0) hj (nn_C hdecomp)
    (gaussLobattoErrInfConst0_pos hk).le rfl
    (abs_sub_cellGaussLobattoPoly_le M.P hk j (sm_cd hdecomp) (sm_bd hdecomp M.P j) hx)
    (abs_sub_cellGaussLobattoPoly_le M.P hk j (ly_cd hdecomp) (ly_bd hdecomp M.P hε hα j) hx)
/-- Fine-submesh `L^2` Gauss–Lobatto error bound (`\eqref{eq:interpolation-error-12}`, line 651). -/
theorem fineSubpartition_l2_sub_gaussLobattoProj_add_le (hk : 1 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let Pf := (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).fineSubpartition (N / 2)
      (half_lt_of_four_le hN)
    Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq Pf j (E - (gaussLobattoProj Pf k E).1)) +
      Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq Pf j (w - (gaussLobattoProj Pf k w).1)) ≤
      shishkinFineL2Const k α σ C_reg * Real.sqrt ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  intro Pf; let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; have := nn_C hdecomp
  have := (gaussLobattoErrInfConst0_pos hk).le; have := (gaussLobattoErrL2Const0_pos hk).le
  have := (inv_mul_log_pos_of_four_le hN).le
  have hE : √(∑ j, cellNormSq Pf j (E - glP Pf k E)) ≤ gaussLobattoErrL2Const0 k * (2 * σ / α) ^
      (k + 1) * (C_reg / √(2 * α)) * √ε * M.L ^ (k + 1) := Real.sqrt_le_iff.mpr ⟨by positivity,
    (sum_f_E M le_rfl hdecomp _ fun j ↦ M.P.fineSubpartition_cellLen _ _ j ▸ sq_cn_len Pf j
      (cellNorm_sub_gaussLobattoProj_le Pf hk j (ly_cd hdecomp))).trans_eq (by
      simp only [show 2 * ((k + 1 : ℕ) : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ) = 1 by ring, Real.rpow_one,
        div_eq_mul_inv (C_reg ^ 2), mul_pow, div_pow, Real.sq_sqrt hε.le,
        Real.sq_sqrt (mul_pos two_pos hα).le, ← pow_mul, Nat.mul_comm (k + 1) 2]; ring)⟩
  have hS : √(∑ j, cellNormSq Pf j (S - glP Pf k S)) ≤ gaussLobattoErrInfConst0 k * √(σ / α) *
      C_reg * √ε * M.L ^ (k + 1) := Real.sqrt_le_iff.mpr ⟨by positivity, by
    set B := gaussLobattoErrInfConst0 k * (N : ℝ)⁻¹ ^ (k + 1) * C_reg
    have hs := (fsum_le M (B ^ 2) (sq_nonneg _) _ fun j ↦ (cnsq_sub_le Pf k
      hdecomp.contDiff_smooth.continuous.continuousOn j B fun _ hx ↦
      (abs_sub_cellGaussLobattoPoly_le Pf hk j (sm_cd hdecomp) (fun _ hy ↦
        sm_bd hdecomp M.P (M.fI j) _ (M.P.fineSubpartition_closedCell _ _ _ ▸ hy))
        (Pf.cell_subset_closedCell j hx)).trans (by
        have := Pf.cellLen_nonneg j; dsimp [B]; gcongr
        exact (M.P.fineSubpartition_cellLen _ _ j).symm ▸ flen_inv M (by simp))).trans_eq
      (by rw [M.P.fineSubpartition_cellLen])).trans_eq (show _ = (σ * ε / α * B ^ 2) * Real.log N
        by ring)
    refine (hs.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (n := 2 * (k + 1))
      (one_lt_log_of_four_le hN).le (by omega)) (by positivity))).trans_eq ?_
    simp only [B, ShCfg.L, mul_pow, ← pow_mul, Nat.mul_comm (k + 1) 2,
      Real.sq_sqrt (div_nonneg hσ.le hα.le), Real.sq_sqrt hε.le]; ring⟩
  have hm := sqrt_sum_add_le (fun j ↦ cellNorm_nonneg Pf j _) fun j ↦ (cellNorm_congr_eqOn Pf j
    (eqOn_sub_proj hdecomp Pf k (M.P.left_le_node _) le_rfl j)).le.trans (cellNorm_add_le Pf j
    (mLp_sub Pf k hdecomp.contDiff_smooth.continuous.continuousOn j)
    (mLp_sub Pf k hdecomp.contDiff_layer.continuous.continuousOn j))
  simp only [cellNorm_sq] at hm
  exact (add_le_add hE (hm.trans (add_le_add hS hE))).trans_eq <| by
    rw [shishkinFineL2Const_def]; ring
/-- Equivalent `shishkinMesh` fine-cell form of `\eqref{eq:interpolation-error-12}`. -/
theorem fine_cells_l2_sub_gaussLobattoProj_add_le (hk : 1 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩ (E -
    (gaussLobattoProj P k E).1)) + Real.sqrt (∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val,
    by omega⟩ (w - (gaussLobattoProj P k w).1)) ≤ shishkinFineL2Const k α σ C_reg * Real.sqrt ε *
    ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) := by
  intro P
  have hs := fineSubpartition_l2_sub_gaussLobattoProj_add_le hN hEven hε hα hσ hτ hk hdecomp
  have hc u j : cellNormSq P ⟨N / 2 + j.val, by omega⟩ (u - glP P k u) = cellNormSq
      (P.fineSubpartition (N / 2) (half_lt_of_four_le hN)) j
      (u - glP (P.fineSubpartition (N / 2) (half_lt_of_four_le hN)) k u) := by
    rw [← cnsq_fineSub_eq P _ _ k u j, cellNormSq_def, cellNormSq_def, P.fineSubpartition_cell]
  dsimp only at hs
  rwa [Finset.sum_congr rfl fun j _ ↦ hc E j, Finset.sum_congr rfl fun j _ ↦ hc w j]
/-- Fine-submesh `ε`-weighted `H^1` seminorm square bound for `w - G_k w`. -/
theorem eps_mul_sum_fine_cellNormSq_deriv_sub_gaussLobattoProj_le (hk : 1 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) :
    let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
    let Pf := P.fineSubpartition (N / 2) (half_lt_of_four_le hN)
    ε * (∑ j : Fin (N - N / 2), cellNormSq Pf j (deriv (w - (gaussLobattoProj P k w).1))) ≤
    shishkinFineH1SqConst k α σ C_reg * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (2 * k) := by
  intro P Pf; let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩
  let c1 := gaussLobattoErrL2Const1 k; have := nn_C hdecomp; have := M.eps_le
  have := (gaussLobattoErrL2Const1_pos hk).le; have := (inv_mul_log_pos_of_four_le hN).le
  have := (shishkinTau_pos hN hε hα hσ).le
  have hS : ε * ∑ j, cellNormSq P (M.fI j) (deriv (S - glP P k S)) ≤ c1 ^ 2 * C_reg ^ 2 *
      (α / (4 * σ)) * M.L ^ (2 * k) := by
    have hlen := fsum_le M (c1 ^ 2 * M.L ^ (2 * k) * C_reg ^ 2) (by positivity) _ fun j ↦
      cnsq_dS_le P hk le_rfl hdecomp (flen_le_L M (j := M.fI j) (by simp))
    rw [← shishkinTau_def ε α σ N] at hlen
    exact ((mul_le_mul_of_nonneg_left hlen hε.le).trans (show _ ≤ (α / (2 * σ)) * ((1 / 2) *
      (c1 ^ 2 * M.L ^ (2 * k) * C_reg ^ 2)) by gcongr)).trans_eq (by ring)
  have hE := sum_f_eps_E M (c := c1) (m := k) le_rfl hdecomp _ fun j ↦
    sq_cn_len P (M.fI j) (cellNorm_deriv_sub_gaussLobattoProj_le P hk (M.fI j) (ly_cd hdecomp))
  have hs : ∑ j, cellNormSq Pf j (deriv (w - glP P k w)) ≤ 2 * (∑ j, cellNormSq P (M.fI j)
      (deriv (S - glP P k S))) + 2 * (∑ j, cellNormSq P (M.fI j) (deriv (E - glP P k E))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum
      fun j _ ↦ ?_; rw [cellNormSq_def, P.fineSubpartition_cell, ← cellNormSq_def, ← cellNorm_sq,
      ← cellNorm_sq, ← cellNorm_sq]
    nlinarith [pow_le_pow_left₀ (cellNorm_nonneg P _ _) (cn_dsub_decomp hdecomp P k (M.fI j)) 2,
      sq_nonneg (cellNorm P (M.fI j) (deriv (S - glP P k S)) - cellNorm P (M.fI j) (deriv (E -
        glP P k E)))]
  exact ((mul_le_mul_of_nonneg_left hs hε.le).trans_eq (by ring)).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hS zero_le_two) (mul_le_mul_of_nonneg_left hE zero_le_two)).trans_eq
    (by rw [shishkinFineH1SqConst_def]; ring))
/-- Fine-submesh DDG energy-norm bound (fine half of Theorem 2 `\label{BBB}`). -/
theorem ddgFineEnergyNorm_sub_gaussLobattoProj_le (hk : 1 ≤ k) (hγ : 0 ≤ γ) (β0 : Fin (N + 1) → ℝ)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) : ddgFineEnergyNorm
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) (N / 2) (half_lt_of_four_le hN) ε γ β0 (w -
    (gaussLobattoProj (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w).1) ≤ shishkinFineEnergyConst
    k α γ σ C_reg * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; let P := M.P
  have hL := (inv_mul_log_pos_of_four_le hN).le; have := nn_C hdecomp
  have := (gaussLobattoErrL2Const1_pos hk).le; have := M.eps_le
  have hjmp : (∑ j : Fin (N - N / 2 + 1), (β0 ⟨N / 2 + j.val, by omega⟩ / P.minStep ⟨N / 2 +
      j.val, by omega⟩) * (nodeJump M.Pf (w - glP P k w) j) ^ 2) = 0 := Finset.sum_eq_zero
    fun j _ ↦ by
      rw [nodeJump_fineSubpartition_sub_gaussLobattoProj P _ _ hk (cont_w hdecomp) j]; ring
  have hl2 : γ * ∑ j, cellNormSq M.Pf j (w - glP P k w) ≤ γ * (α / (2 * σ)) *
      (shishkinFineL2Const k α σ C_reg) ^ 2 * M.L ^ (2 * k) := by
    have hsub := fineSubpartition_l2_sub_gaussLobattoProj_add_le hN hEven hε hα hσ hτ hk hdecomp
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hsub) 2
    rw [Finset.sum_congr rfl fun j _ ↦ cnsq_fineSub_eq P _ _ k w j]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg M.Pf _ _), mul_pow, mul_pow,
      Real.sq_sqrt hε.le, ← pow_mul, Nat.mul_comm (k + 1) 2] at h2
    have := pow_le_pow_of_le_one hL (inv_mul_log_le_one_of_four_le hN)
      (Nat.mul_le_mul_left 2 (Nat.le_succ k))
    exact ((mul_le_mul_of_nonneg_left h2 hγ).trans (show _ ≤ γ * ((shishkinFineL2Const k α σ
      C_reg) ^ 2 * (α / (2 * σ)) * M.L ^ (2 * k)) by gcongr)).trans_eq (by ring)
  have hrad : 0 ≤ shishkinFineH1SqConst k α σ C_reg + γ * (α / (2 * σ)) *
      (shishkinFineL2Const k α σ C_reg) ^ 2 := by rw [shishkinFineH1SqConst_def]; positivity
  rw [ddgFineEnergyNorm_def, ddgFineEnergyNormSq_def, hjmp, mul_zero, add_zero,
    shishkinFineEnergyConst_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, (add_le_add
    (eps_mul_sum_fine_cellNormSq_deriv_sub_gaussLobattoProj_le hN hEven hε hα hσ hτ hk hdecomp)
    hl2).trans_eq (by rw [← add_mul]; simp only [mul_pow, ← pow_mul, Nat.mul_comm k 2,
      Real.sq_sqrt hrad])⟩
end FineBounds
/-! ### 4. Coarse-Mesh `L^∞` and DDG Energy-Norm Bounds (`\eqref{eq:DG-energy-norm-1}`) -/
section CoarseBounds
/-- Explicit constant for coarse-mesh `L^∞` Gauss–Lobatto approximation error (`j < N / 2`). -/
noncomputable def shishkinCoarseInfConst (k : ℕ) (C_reg : ℝ) : ℝ :=
  (gaussLobattoErrInfConst0 k * 2 ^ (k + 1) + 1 + gaussLobattoStabConst k) * C_reg
/-- Unfolded definition of `shishkinCoarseInfConst`. -/
theorem shishkinCoarseInfConst_def (k : ℕ) (C_reg : ℝ) : shishkinCoarseInfConst k C_reg =
    (gaussLobattoErrInfConst0 k * 2 ^ (k + 1) + 1 + gaussLobattoStabConst k) * C_reg := by rfl
/-- Strict positivity of `shishkinCoarseInfConst`. -/
theorem shishkinCoarseInfConst_pos {k : ℕ} {C_reg : ℝ} (hk : 1 ≤ k) (hC : 0 < C_reg) : 0 <
    shishkinCoarseInfConst k C_reg := have := gaussLobattoErrInfConst0_pos hk
  have := gaussLobattoStabConst_pos hk; shishkinCoarseInfConst_def .. ▸ by positivity
/-- Explicit constant for `\eqref{eq:DG-energy-norm-1}` (coarse Gauss–Lobatto energy norm). -/
noncomputable def shishkinCoarseEnergyConst (k : ℕ) (α γ C_reg : ℝ) : ℝ :=
  gaussLobattoErrL2Const1 k * 2 ^ k * C_reg + polyDerivInvConst k * gaussLobattoStabConst k *
    C_reg + C_reg / √(2 * α) + √γ * shishkinCoarseInfConst k C_reg
/-- Unfolded definition of `shishkinCoarseEnergyConst`. -/
theorem shishkinCoarseEnergyConst_def (k : ℕ) (α γ C_reg : ℝ) : shishkinCoarseEnergyConst k α γ
    C_reg = gaussLobattoErrL2Const1 k * 2 ^ k * C_reg + polyDerivInvConst k * gaussLobattoStabConst
    k * C_reg + C_reg / Real.sqrt (2 * α) + Real.sqrt γ * shishkinCoarseInfConst k C_reg := by rfl
/-- Strict positivity of `shishkinCoarseEnergyConst`. -/
theorem shishkinCoarseEnergyConst_pos {k : ℕ} {α γ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hC : 0 < C_reg) : 0 < shishkinCoarseEnergyConst k α γ C_reg := shishkinCoarseEnergyConst_def
  .. ▸ by have := gaussLobattoErrL2Const1_pos hk; have := shishkinCoarseInfConst_pos hk hC
          have := polyDerivInvConst_pos k; have := gaussLobattoStabConst_pos hk; positivity
/-- Explicit constant for the Theorem 3/4 specializations of `\eqref{eq:DG-energy-norm-1}`. -/
noncomputable def shishkinCoarseEnergyRegimeConst (k : ℕ) (α γ C_reg C_ε : ℝ) : ℝ :=
  shishkinCoarseEnergyConst k α γ C_reg * (2 * √C_ε + 1)
/-- Unfolded definition of `shishkinCoarseEnergyRegimeConst`. -/
theorem shishkinCoarseEnergyRegimeConst_def (k : ℕ) (α γ C_reg C_ε : ℝ) :
    shishkinCoarseEnergyRegimeConst k α γ C_reg C_ε = shishkinCoarseEnergyConst k α γ C_reg *
    (2 * Real.sqrt C_ε + 1) := by rfl
/-- Strict positivity of `shishkinCoarseEnergyRegimeConst`. -/
theorem shishkinCoarseEnergyRegimeConst_pos {k : ℕ} {α γ C_reg C_ε : ℝ} (hk : 1 ≤ k)
    (hα : 0 < α) (hC : 0 < C_reg) : 0 < shishkinCoarseEnergyRegimeConst k α γ C_reg C_ε :=
  have := shishkinCoarseEnergyConst_pos (γ := γ) hk hα hC
  shishkinCoarseEnergyRegimeConst_def .. ▸ by positivity
variable {ε α γ σ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}
section CoarsePriv
private lemma c_inf_nn (hk : 1 ≤ k) (hC : 0 ≤ C_reg) : 0 ≤ shishkinCoarseInfConst k C_reg :=
  have := (gaussLobattoErrInfConst0_pos hk).le; have := (gaussLobattoStabConst_pos hk).le
  shishkinCoarseInfConst_def .. ▸ by positivity
private lemma c_en_nn (hk : 1 ≤ k) (hα : 0 < α) (hC : 0 ≤ C_reg) :
    0 ≤ shishkinCoarseEnergyConst k α γ C_reg := shishkinCoarseEnergyConst_def .. ▸ by
  have := (gaussLobattoErrL2Const1_pos hk).le; have := (polyDerivInvConst_pos k).le
  have := (gaussLobattoStabConst_pos hk).le; have := c_inf_nn hk hC; positivity
private lemma sqrt_mul_csum_le (M : ShCfg ε α σ N) (c R : ℝ) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (f : Fin (N / 2) → ℝ) (hf : ∀ j, f j ≤ M.P.cellLen (M.cI j) * R ^ 2) : √(c * ∑ j, f j) ≤
    √c * R := Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_left ((psum_le M.Pc
  (sq_nonneg R) fun j ↦ (hf j).trans_eq (by rw [M.P.coarseSubpartition_cellLen])).trans
  (mul_le_of_le_one_left (sq_nonneg R) (by rw [sub_zero]; exact M.P.node_le_right _)))
  hc).trans_eq (by rw [mul_pow, Real.sq_sqrt hc])⟩
private lemma layer_c_le (M : ShCfg ε α σ N) {q : ℕ} (hd : ShDec ε α aFn bFn f w S E q C_reg)
    {j : Fin N} (hj : j.val < N / 2) {y : ℝ} (hy : y ∈ M.P.closedCell j) : |E y| ≤ C_reg * (N : ℝ)
    ^ (-σ) := ((hd.abs_iteratedDeriv_layer_le (Nat.zero_le q) (M.P.closedCell_subset_Icc j
  hy)).trans_eq (by simp)).trans (mul_le_mul_of_nonneg_left (shishkinMesh_exp_le_of_le_half M.hN
  M.hEven M.hε M.hα M.hσ M.hτ (hy.2.trans (M.P.monotone_node (by simp [Fin.le_def]; omega))))
  (nn_C hd))
private lemma c_en_comb {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : a * x + b * z + c * y ≤ (a + b + c) * (x + y + z) := by
  nlinarith [mul_nonneg ha hy, mul_nonneg ha hz, mul_nonneg hb hx, mul_nonneg hb hy,
    mul_nonneg hc hx, mul_nonneg hc hz]
end CoarsePriv
/-- Coarse-mesh pointwise `L^∞` Gauss–Lobatto error bound (`j.val < N / 2`, `k + 1 ≤ σ`). -/
theorem abs_sub_cellGaussLobattoPoly_shishkin_coarse_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε)
    (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ)
    ≤ σ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {j : Fin N} (hj :
    j.val < N / 2) {x : ℝ} (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell j) :
    |w x - (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w j).eval x| ≤
    shishkinCoarseInfConst k C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; have hC0 := nn_C hdecomp
  have := (gaussLobattoErrInfConst0_pos hk).le; have := (gaussLobattoStabConst_pos hk).le
  have hr := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)
    (by linarith : -σ ≤ -((k : ℝ) + 1))
  have hp : M.P.cellLen j ^ (k + 1) ≤ 2 ^ (k + 1) * (N : ℝ) ^ (-((k : ℝ) + 1)) := (pow_le_pow_left₀
    (M.P.cellLen_nonneg j) (shishkinMesh_cellLen_coarse_le_two_div hN hEven hε hα hσ hτ hj)
    _).trans_eq (by rw [div_eq_mul_inv, mul_pow, inv_pow, ← Real.rpow_natCast (N : ℝ) (k + 1),
      ← Real.rpow_neg (Nat.cast_nonneg N)]; norm_cast)
  rw [sub_gl_decomp hdecomp M.P k j hx, shishkinCoarseInfConst_def]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub_cellGaussLobattoPoly_le M.P hk j
    (sm_cd hdecomp) (sm_bd hdecomp M.P j) hx).trans (show _ ≤ gaussLobattoErrInfConst0 k * (2 ^
    (k + 1) * (N : ℝ) ^ (-((k : ℝ) + 1))) * C_reg by gcongr)) ((abs_sub _ _).trans (add_le_add
    ((layer_c_le M hdecomp hj hx).trans (mul_le_mul_of_nonneg_left hr hC0))
    ((abs_eval_cellGaussLobattoPoly_le M.P hk j (fun _ hy ↦ layer_c_le M hdecomp hj hy) hx).trans
      (show _ ≤ gaussLobattoStabConst k * (C_reg * (N : ℝ) ^ (-((k : ℝ) + 1))) by gcongr)))))
    ).trans_eq (by ring)
/-- Coarse-submesh DDG energy-norm bound (`\eqref{eq:DG-energy-norm-1}`, line 655). -/
theorem ddgCoarseEnergyNorm_gaussLobattoProj_sub_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk :
    (k + 1 : ℝ) ≤ σ) (β0 : Fin (N + 1) → ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E
    (k + 1) C_reg) : ddgCoarseEnergyNorm (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) (N / 2)
    (one_le_half_of_four_le hN) (half_lt_of_four_le hN) ε γ β0 ((gaussLobattoProj (shishkinMesh ε
    α σ N hN hEven hε hα hσ hτ) k w).1 - w) ≤ shishkinCoarseEnergyConst k α γ C_reg * (Real.sqrt ε
    * (N : ℝ) ^ (-(k : ℝ)) + (N : ℝ) ^ (-((k : ℝ) + 1)) + Real.sqrt ε * (N : ℝ) ^ (1 - σ)) := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; let P := M.P; have hC0 := nn_C hdecomp
  have := (gaussLobattoErrL2Const1_pos hk).le; have := (polyDerivInvConst_pos k).le
  have := (gaussLobattoStabConst_pos hk).le; have := c_inf_nn hk hC0
  let a := gaussLobattoErrL2Const1 k * 2 ^ k * C_reg; let c := C_reg / √(2 * α)
  let b := polyDerivInvConst k * gaussLobattoStabConst k * C_reg
  let d := √γ * shishkinCoarseInfConst k C_reg
  have hS := sqrt_mul_csum_le M ε (a * (N : ℝ) ^ (-(k : ℝ))) hε.le (by positivity) _ fun j ↦
    (cnsq_dS_le P hk le_rfl hdecomp ((shishkinMesh_cellLen_coarse_le_two_div hN hEven hε hα hσ hτ
      j.isLt).trans_eq (div_eq_mul_inv _ _))).trans_eq (by
      simp only [a, mul_pow, ← pow_mul, Nat.mul_comm k 2, Real.rpow_neg M.hp.le,
        Real.rpow_natCast, ← inv_pow]; ring)
  have hGE := sqrt_mul_csum_le M ε (b * (N : ℝ) ^ (1 - σ)) hε.le (by positivity) _ fun j ↦ by
    have hi : (P.cellLen (M.cI j))⁻¹ ≤ N := inv_le_of_inv_le₀ M.hp
      (one_div (N : ℝ) ▸ one_div_le_shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ j.isLt)
    have := P.cellLen_nonneg (M.cI j)
    have h0 := pow_le_pow_left₀ (cellNorm_nonneg P _ _) (cellNorm_deriv_dgSpace_le P
      (gaussLobattoProj P k E) (M.cI j)) 2
    simp only [cellNorm_sq, mul_pow] at h0
    have h1 := h0.trans (mul_le_mul_of_nonneg_left (cnsq_le_len_sq P (M.cI j)
      (cellGaussLobattoPoly P k E _).continuous.continuousOn (fun _ hx ↦
        eqOn_gaussLobattoProj_cell P k E _ hx) fun _ hx ↦ abs_eval_cellGaussLobattoPoly_le P hk
        (M.cI j) (fun _ hy ↦ layer_c_le M hdecomp j.isLt hy) (P.cell_subset_closedCell _ hx))
      (by positivity))
    exact (h1.trans (show _ ≤ polyDerivInvConst k ^ 2 * (N : ℝ) ^ 2 * (P.cellLen (M.cI j) *
      (gaussLobattoStabConst k * (C_reg * (N : ℝ) ^ (-σ))) ^ 2) by gcongr)).trans_eq (by
      rw [Real.rpow_sub M.hp, Real.rpow_one, Real.rpow_neg M.hp.le, div_eq_mul_inv, mul_pow]
      dsimp [b]; ring)
  have hE : √(ε * ∑ j, cellNormSq P (M.cI j) (deriv E)) ≤ c * (N : ℝ) ^ (-((k : ℝ) + 1)) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)
        (by linarith : -2 * σ ≤ -2 * ((k : ℝ) + 1))
      refine ((mul_le_mul_of_nonneg_left (sum_coarse_cellNormSq_deriv_layer_le hN hEven hε hα hσ hτ
        (by omega) hdecomp) hε.le).trans (show _ ≤ ε * ((C_reg ^ 2 / (2 * α)) * ε⁻¹ * (N : ℝ) ^
        (-2 * ((k : ℝ) + 1))) by gcongr)).trans_eq ?_
      dsimp [c]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast
        ((N : ℝ) ^ _), ← Real.rpow_mul M.hp.le, show -((k : ℝ) + 1) * (2 : ℕ) = -2 * ((k : ℝ) + 1)
          by push_cast; ring]; field_simp [hε.ne']⟩
  have hH1 : √(ε * ∑ j, cellNormSq M.Pc j (deriv (glP P k w - w))) ≤ a * √ε * (N : ℝ) ^ (-(k : ℝ))
      + b * √ε * (N : ℝ) ^ (1 - σ) + c * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
    have htri j : cellNorm P (M.cI j) (deriv (w - glP P k w)) ≤ cellNorm P (M.cI j) (deriv (S -
        glP P k S)) + cellNorm P (M.cI j) (deriv (glP P k E)) + cellNorm P (M.cI j) (deriv E) := by
      linarith [cn_dsub_decomp hdecomp P k (M.cI j), (cellNorm_congr_eqOn P (M.cI j) (v := deriv E -
        deriv (glP P k E)) fun x hx ↦ deriv_sub ((ly_cd hdecomp (m := 1)).differentiable
        one_ne_zero x) (diff_gl P E hx)).le.trans (cellNorm_sub_le P _ (mLp_cell P _ ((ly_cd hdecomp
        (m := 1)).continuous_deriv le_rfl).continuousOn fun _ _ ↦ rfl) (mLp_ddg P (gaussLobattoProj
        P k E) _))]
    have hm := mul_le_mul_of_nonneg_left ((sqrt_sum_add_le (M := N / 2) (fun j ↦ cellNorm_nonneg P
      _ _) htri).trans (add_le_add (sqrt_sum_add_le (M := N / 2) (fun _ ↦ add_nonneg
        (cellNorm_nonneg P _ _) (cellNorm_nonneg P _ _)) fun _ ↦ le_rfl) le_rfl))
      (Real.sqrt_nonneg ε)
    simp_rw [show ∀ j, cellNormSq M.Pc j (deriv (glP P k w - w)) = cellNormSq P (M.cI j)
      (deriv (w - glP P k w)) from fun j ↦ by rw [cellNormSq_def, cellNormSq_def,
        P.coarseSubpartition_cell, d_gl_sub P w]; simp only [Pi.neg_apply, neg_sq]]
    simp only [cellNorm_sq, mul_add, ← Real.sqrt_mul hε.le] at hm; linarith
  have hL2 := sqrt_mul_csum_le M γ (shishkinCoarseInfConst k C_reg * (N : ℝ) ^ (-((k : ℝ) + 1)))
    hγ (by positivity) (fun j ↦ cellNormSq M.Pc j (glP P k w - w)) fun j ↦ (cnsq_sub_le P k
      (cont_w hdecomp) (M.cI j) _ fun x hx ↦ abs_sub_cellGaussLobattoPoly_shishkin_coarse_le hN
      hEven hε hα hσ hτ hk hσk hdecomp j.isLt (P.cell_subset_closedCell _ hx)).trans_eq' (by
      rw [cellNormSq_def, cellNormSq_def, P.coarseSubpartition_cell]
      exact setIntegral_congr_fun (P.measurableSet_cell _) fun _ _ ↦ sub_sq_comm _ _)
  have hjmp : (∑ j : Fin (N / 2 + 1), (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) *
      (nodeJump M.Pc (glP P k w - w) j) ^ 2) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [nodeJump_coarseSubpartition_gaussLobattoProj_sub P _ M.h1 M.h2 hk (cont_w hdecomp) j]; ring
  rw [ddgCoarseEnergyNorm_def, ddgCoarseEnergyNormSq_def, hjmp, mul_zero, add_zero,
    shishkinCoarseEnergyConst_def]
  exact (Real.sqrt_add_le_add_sqrt _ _).trans ((add_le_add hH1 hL2).trans <| by
    linarith only [c_en_comb (a := a) (b := b) (c := c + d) (by positivity) (by positivity)
      (by positivity) (by positivity : 0 ≤ √ε * (N : ℝ) ^ (-(k : ℝ)))
      (by positivity : 0 ≤ (N : ℝ) ^ (-((k : ℝ) + 1)))
      (by positivity : 0 ≤ √ε * (N : ℝ) ^ (1 - σ))])
private lemma coarse_regime_core (M : ShCfg ε α σ N) (hγ : 0 ≤ γ) (hk : 1 ≤ k) (hσk : (k + 1 : ℝ)
    ≤ σ) {C_ε s : ℝ} (hs1 : s ≤ (k : ℝ) + 1) (h_eps : √ε ≤ √C_ε * (N : ℝ) ^ (-(s - (k : ℝ))))
    (β0 : Fin (N + 1) → ℝ) (hdecomp : ShDec ε α aFn bFn f w S E (k + 1) C_reg) :
    ddgCoarseEnergyNorm M.P (N / 2) M.h1 M.h2 ε γ β0 (glP M.P k w - w) ≤
    shishkinCoarseEnergyRegimeConst k α γ C_reg C_ε * (N : ℝ) ^ (-s) := by
  have hN1 : (1 : ℝ) ≤ N := by have := M.hN; exact_mod_cast (by omega : 1 ≤ N)
  have ht1 : √ε * (N : ℝ) ^ (-(k : ℝ)) ≤ √C_ε * (N : ℝ) ^ (-s) := (mul_le_mul_of_nonneg_right
    h_eps (by positivity)).trans_eq (by rw [mul_assoc, ← Real.rpow_add M.hp, show -(s - (k : ℝ)) +
      -(k : ℝ) = -s by ring])
  have ht2 := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -((k : ℝ) + 1) ≤ -s)
  have ht3 := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith :
    1 - σ ≤ -(k : ℝ))) (Real.sqrt_nonneg ε)).trans ht1
  exact (ddgCoarseEnergyNorm_gaussLobattoProj_sub_le M.hN M.hEven M.hε M.hα hγ M.hσ M.hτ hk hσk
    β0 hdecomp).trans ((mul_le_mul_of_nonneg_left (by linarith : _ ≤ (2 * √C_ε + 1) * (N : ℝ) ^
      (-s)) (c_en_nn hk M.hα (nn_C hdecomp))).trans_eq <| by
        rw [shishkinCoarseEnergyRegimeConst_def]; ring)
/-- Theorem 3 corollary of `\eqref{eq:DG-energy-norm-1}` under `ε N ≤ C_ε` and `k + 1 ≤ σ`. -/
theorem ddgCoarseEnergyNorm_gaussLobattoProj_sub_le_thm3 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk :
    (k + 1 : ℝ) ≤ σ) {C_ε : ℝ} (hCε : 0 ≤ C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (β0 : Fin (N + 1) → ℝ)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) : ddgCoarseEnergyNorm
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) (N / 2) (one_le_half_of_four_le hN)
    (half_lt_of_four_le hN) ε γ β0 ((gaussLobattoProj (shishkinMesh ε α σ N hN hEven hε hα hσ hτ)
    k w).1 - w) ≤ shishkinCoarseEnergyRegimeConst k α γ C_reg C_ε * ((N : ℝ)⁻¹ * Real.log (N : ℝ))
    ^ ((k : ℝ) + 1 / 2) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h_eps : √ε ≤ √C_ε * (N : ℝ) ^ (-(((k : ℝ) + 1 / 2) - (k : ℝ))) := by
    simpa [Real.sqrt_mul hCε, Real.sqrt_eq_rpow (N : ℝ)⁻¹, Real.inv_rpow hp.le, ← Real.rpow_neg
      hp.le, show -(((k : ℝ) + 1 / 2) - (k : ℝ)) = -(1 / 2 : ℝ) by ring] using
      Real.sqrt_le_sqrt (((le_div_iff₀ hp).mpr hεN).trans_eq (div_eq_mul_inv _ _))
  have := c_en_nn (γ := γ) hk hα (nn_C hdecomp)
  exact (coarse_regime_core ⟨hN, hEven, hε, hα, hσ, hτ⟩ hγ hk hσk (by linarith) h_eps β0
    hdecomp).trans (mul_le_mul_of_nonneg_left (rpow_neg_le_inv_mul_log_rpow hN (by positivity))
      (by rw [shishkinCoarseEnergyRegimeConst_def]; positivity))
/-- Theorem 4 corollary of `\eqref{eq:DG-energy-norm-1}` under `ε N^2 ≤ C_ε` and `k + 1 ≤ σ`. -/
theorem ddgCoarseEnergyNorm_gaussLobattoProj_sub_le_thm4 (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε)
    (hα : 0 < α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) (hσk :
    (k + 1 : ℝ) ≤ σ) {C_ε : ℝ} (hCε : 0 ≤ C_ε) (hεN2 : ε * (N : ℝ) ^ 2 ≤ C_ε) (β0 : Fin (N + 1) →
    ℝ) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) : ddgCoarseEnergyNorm
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) (N / 2) (one_le_half_of_four_le hN)
    (half_lt_of_four_le hN) ε γ β0 ((gaussLobattoProj (shishkinMesh ε α σ N hN hEven hε hα hσ hτ)
    k w).1 - w) ≤ shishkinCoarseEnergyRegimeConst k α γ C_reg C_ε * (N : ℝ) ^ (-((k : ℝ) + 1)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h_eps : √ε ≤ √C_ε * (N : ℝ) ^ (-(((k : ℝ) + 1) - (k : ℝ))) :=
    (Real.sqrt_le_sqrt (((le_div_iff₀ (sq_pos_of_pos hp)).mpr hεN2).trans_eq (by
      rw [div_eq_mul_inv, ← inv_pow]))).trans_eq (by
      rw [Real.sqrt_mul hCε, Real.sqrt_sq (inv_nonneg.mpr hp.le),
        show -(((k : ℝ) + 1) - (k : ℝ)) = (-1 : ℝ) by ring, Real.rpow_neg_one])
  exact coarse_regime_core ⟨hN, hEven, hε, hα, hσ, hτ⟩ hγ hk hσk le_rfl h_eps β0 hdecomp
end CoarseBounds
/-! ### 5. Section 5 Fine-Mesh Supercloseness Building Blocks and Derivative Bounds -/
section Section5FineBlocks
/-- Diffusive superconvergence constant (`\eqref{eq:chi eta-2}`, `\eqref{eq:chi E-LE}`). -/
noncomputable def shishkinFineDiffSuperConst (k : ℕ) (α σ C_reg C_ε : ℝ) : ℝ :=
  gaussLobattoErrL2Const1 k * (2 * σ / α) ^ k * C_ε ^ (k + 1) * √(σ / α) * C_reg +
    gaussLobattoSuperConst k * (2 * σ / α) ^ (k + 1) * (C_reg / √(2 * α))
/-- Unfolded definition of `shishkinFineDiffSuperConst`. -/
theorem shishkinFineDiffSuperConst_def (k : ℕ) (α σ C_reg C_ε : ℝ) : shishkinFineDiffSuperConst k
    α σ C_reg C_ε = gaussLobattoErrL2Const1 k * (2 * σ / α) ^ k * C_ε ^ (k + 1) * Real.sqrt
    (σ / α) * C_reg + gaussLobattoSuperConst k * (2 * σ / α) ^ (k + 1) * (C_reg / Real.sqrt
    (2 * α)) := by rfl
/-- Strict positivity of `shishkinFineDiffSuperConst`. -/
theorem shishkinFineDiffSuperConst_pos {k : ℕ} {α σ C_reg C_ε : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hC : 0 < C_reg) (hCε : 0 ≤ C_ε) : 0 < shishkinFineDiffSuperConst k α σ C_reg
    C_ε := have := gaussLobattoSuperConst_pos hk; have := (gaussLobattoErrL2Const1_pos hk).le
  shishkinFineDiffSuperConst_def .. ▸ by positivity
/-- Constant for the fine-mesh convective error bound (lines 1071–1080). -/
noncomputable def shishkinFineConvConst (k : ℕ) (α σ C_reg M_a : ℝ) : ℝ :=
  M_a * shishkinFineL2Const k α σ C_reg
/-- Unfolded definition of `shishkinFineConvConst`. -/
theorem shishkinFineConvConst_def (k : ℕ) (α σ C_reg M_a : ℝ) : shishkinFineConvConst k α σ C_reg
    M_a = M_a * shishkinFineL2Const k α σ C_reg := by rfl
/-- Strict positivity of `shishkinFineConvConst`. -/
theorem shishkinFineConvConst_pos {k : ℕ} {α σ C_reg M_a : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hC : 0 < C_reg) (hMa : 0 < M_a) : 0 < shishkinFineConvConst k α σ C_reg M_a :=
  shishkinFineConvConst_def .. ▸ mul_pos hMa (shishkinFineL2Const_pos hk hα hσ hC)
/-- Constant for pointwise fine-cell first-derivative error `(w - G_k w)'`. -/
noncomputable def shishkinFineDerivInfConst (k : ℕ) (α σ C_reg : ℝ) : ℝ :=
  gaussLobattoErrInfConst1 k * (α / (2 * σ) + (2 * σ / α) ^ k) * C_reg
/-- Unfolded definition of `shishkinFineDerivInfConst`. -/
theorem shishkinFineDerivInfConst_def (k : ℕ) (α σ C_reg : ℝ) : shishkinFineDerivInfConst k α σ
    C_reg = gaussLobattoErrInfConst1 k * (α / (2 * σ) + (2 * σ / α) ^ k) * C_reg := by rfl
/-- Strict positivity of `shishkinFineDerivInfConst`. -/
theorem shishkinFineDerivInfConst_pos {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hC : 0 < C_reg) : 0 < shishkinFineDerivInfConst k α σ C_reg :=
  have := gaussLobattoErrInfConst1_pos hk; shishkinFineDerivInfConst_def .. ▸ by positivity
/-- Constant for pointwise fine-cell second-derivative error `(w - G_k w)''`. -/
noncomputable def shishkinFineDeriv2InfConst (k : ℕ) (α σ C_reg : ℝ) : ℝ :=
  gaussLobattoErrInfConst2 k * ((α / (2 * σ)) ^ 2 + (2 * σ / α) ^ (k - 1)) * C_reg
/-- Unfolded definition of `shishkinFineDeriv2InfConst`. -/
theorem shishkinFineDeriv2InfConst_def (k : ℕ) (α σ C_reg : ℝ) : shishkinFineDeriv2InfConst k α σ
    C_reg = gaussLobattoErrInfConst2 k * ((α / (2 * σ)) ^ 2 + (2 * σ / α) ^ (k - 1)) * C_reg := by
  rfl
/-- Strict positivity of `shishkinFineDeriv2InfConst`. -/
theorem shishkinFineDeriv2InfConst_pos {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hC : 0 < C_reg) : 0 < shishkinFineDeriv2InfConst k α σ C_reg :=
  have := gaussLobattoErrInfConst2_pos hk; shishkinFineDeriv2InfConst_def .. ▸ by positivity
/-- Constant for transition-cell `I_{N/2+1}` sharp first-derivative error. -/
noncomputable def shishkinTransDerivInfConst (k : ℕ) (α σ C_reg : ℝ) : ℝ :=
  (gaussLobattoErrInfConst1 k + (1 + (k : ℝ) ^ 2 * (α / σ) * gaussLobattoStabConst k) *
    Real.exp (2 * σ)) * C_reg
/-- Unfolded definition of `shishkinTransDerivInfConst`. -/
theorem shishkinTransDerivInfConst_def (k : ℕ) (α σ C_reg : ℝ) : shishkinTransDerivInfConst k α σ
    C_reg = (gaussLobattoErrInfConst1 k + (1 + (k : ℝ) ^ 2 * (α / σ) * gaussLobattoStabConst k) *
    Real.exp (2 * σ)) * C_reg := by rfl
/-- Strict positivity of `shishkinTransDerivInfConst`. -/
theorem shishkinTransDerivInfConst_pos {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hC : 0 < C_reg) : 0 < shishkinTransDerivInfConst k α σ C_reg :=
  have := gaussLobattoErrInfConst1_pos hk; have := gaussLobattoStabConst_pos hk
  shishkinTransDerivInfConst_def .. ▸ by positivity
/-- Constant for transition-cell `I_{N/2+1}` sharp second-derivative error. -/
noncomputable def shishkinTransDeriv2InfConst (k : ℕ) (α σ C_reg : ℝ) : ℝ :=
  (gaussLobattoErrInfConst2 k + (1 + (k : ℝ) ^ 4 * (α / σ) ^ 2 * gaussLobattoStabConst k) *
    Real.exp (2 * σ)) * C_reg
/-- Unfolded definition of `shishkinTransDeriv2InfConst`. -/
theorem shishkinTransDeriv2InfConst_def (k : ℕ) (α σ C_reg : ℝ) : shishkinTransDeriv2InfConst k α σ
    C_reg = (gaussLobattoErrInfConst2 k + (1 + (k : ℝ) ^ 4 * (α / σ) ^ 2 * gaussLobattoStabConst
    k) * Real.exp (2 * σ)) * C_reg := by rfl
/-- Strict positivity of `shishkinTransDeriv2InfConst`. -/
theorem shishkinTransDeriv2InfConst_pos {k : ℕ} {α σ C_reg : ℝ} (hk : 1 ≤ k) (hα : 0 < α)
    (hσ : 0 < σ) (hC : 0 < C_reg) : 0 < shishkinTransDeriv2InfConst k α σ C_reg :=
  have := gaussLobattoErrInfConst2_pos hk; have := gaussLobattoStabConst_pos hk
  shishkinTransDeriv2InfConst_def .. ▸ by positivity
private lemma eps_ci_le {ε : ℝ} {N : ℕ} (P : Partition1D 0 1 N) (hε : 0 < ε) (j : Fin N)
    {u v : ℝ → ℝ} {A : ℝ} (h : |cellInner P j u v| ≤ A * cellNorm P j v) : |ε * cellInner P j u
    v| ≤ (√ε * A) * (√ε * cellNorm P j v) := by
  have := Real.mul_self_sqrt hε.le; rw [abs_mul, abs_of_pos hε]
  exact (mul_le_mul_of_nonneg_left h hε.le).trans_eq
    (by linear_combination -A * cellNorm P j v * this)
private lemma fsum_ddg {a b : ℝ} {N k : ℕ} (P : Partition1D a b N) (hMN : N / 2 < N)
    {ε γ B : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j) (hB : 0 ≤
    B) (ξ : dgSpace P k) (T coeff : Fin (N - N / 2) → ℝ) (hcell : ∀ j, |T j| ≤ coeff j * (√ε *
    cellNorm P ⟨N / 2 + j.val, by omega⟩ (deriv ξ.1))) (hsq : ∑ j, (coeff j) ^ 2 ≤ B ^ 2) : |∑ j,
    T j| ≤ B * ddgEnergyNorm P ε γ β0 ξ.1 := by
  have hE : √(ε * ∑ j : Fin (N - N / 2), cellNormSq P ⟨N / 2 + j.val, by omega⟩ (deriv ξ.1)) ≤
      ddgEnergyNorm P ε γ β0 ξ.1 := by
    rw [ddgEnergyNorm_def, ddgEnergyNormSq_def, Partition1D.sum_cells_split (N := N) (N / 2) hMN
      (fun j ↦ cellNormSq P j (deriv ξ.1)), mul_add]
    exact Real.sqrt_le_sqrt <| le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_left
      (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))) (mul_nonneg hγ
      (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _))) (mul_nonneg hε (Finset.sum_nonneg
      fun j _ ↦ mul_nonneg (div_nonneg (hβ0 j) (P.minStep_nonneg j)) (sq_nonneg _)))
  have hcs := cs_fin coeff fun j ↦ √ε * cellNorm P ⟨N / 2 + j.val, by omega⟩ (deriv ξ.1)
  simp_rw [mul_pow, Real.sq_sqrt hε, cellNorm_sq, ← Finset.mul_sum] at hcs
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hcell j).trans
    (hcs.trans (mul_le_mul ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hB)) hE
      (Real.sqrt_nonneg _) hB)))
variable {ε α γ σ : ℝ} {N k : ℕ} {aFn bFn f w S E : ℝ → ℝ} {C_reg : ℝ}
/-- Fine-mesh diffusive superconvergence bound (`\eqref{eq:chi eta-2}` + `\eqref{eq:chi E-LE}`). -/
theorem abs_sum_fine_eps_cellInner_deriv_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) {C_ε : ℝ} (hCε : 0 ≤
    C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j) (hdecomp :
    IsShishkinDecomposition ε α aFn bFn f w S E (k + 2) C_reg) (ξ : dgSpace (shishkinMesh ε α σ N hN
    hEven hε hα hσ hτ) k) : |∑ j : Fin (N - N / 2), ε * cellInner (shishkinMesh ε α σ N hN hEven hε
    hα hσ hτ) ⟨N / 2 + j.val, by omega⟩ (deriv ((gaussLobattoProj (shishkinMesh ε α σ N hN hEven hε
    hα hσ hτ) k w).1 - w)) (deriv ξ.1)| ≤ shishkinFineDiffSuperConst k α σ C_reg C_ε * ((N : ℝ)⁻¹
    * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) ε γ
    β0 ξ.1 := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; let P := M.P
  let c1 := gaussLobattoErrL2Const1 k; let cs := gaussLobattoSuperConst k; have := nn_C hdecomp
  have := (gaussLobattoErrL2Const1_pos hk).le; have := (gaussLobattoSuperConst_pos hk).le
  have := (inv_mul_log_pos_of_four_le hN).le
  have hS := fsum_ddg P M.h2 hε.le hγ hβ0 (B := c1 * (2 * σ / α) ^ k * C_ε ^ (k + 1) * √(σ / α) *
    C_reg * M.L ^ (k + 1)) (by positivity) ξ (fun j ↦ ε * cellInner P (M.fI j) (deriv (S - glP P
    k S)) (deriv ξ.1)) (fun j ↦ √ε * cellNorm P (M.fI j) (deriv (S - glP P k S))) (fun j ↦
      eps_ci_le P hε (M.fI j) (abs_cellInner_le_cellNorm_mul P _ (mLp_dsub P k
        hdecomp.contDiff_smooth _) (mLp_ddg P ξ _))) (by
      have hs1 := fsum_le M ((c1 * ((2 * σ / α) * ε * M.L) ^ k * C_reg) ^ 2 * ε) (by positivity)
        (fun j ↦ (√ε * cellNorm P (M.fI j) (deriv (S - glP P k S))) ^ 2) fun j ↦ by
          rw [mul_pow, Real.sq_sqrt hε.le, cellNorm_sq]
          exact (mul_le_mul_of_nonneg_left (cnsq_dS_le P hk (by omega) hdecomp (flen_eq M (j :=
            M.fI j) (Nat.le_add_right _ _)).le) hε.le).trans_eq (by ring)
      have := pow_le_one₀ (inv_nonneg.mpr M.hp.le) (inv_le_one_of_one_le₀ (by exact_mod_cast (by
        omega : 1 ≤ N))) (n := 2 * k)
      have := pow_le_pow_right₀ (one_lt_log_of_four_le hN).le (by omega : 2 * k + 1 ≤ 2 * k + 2)
      have := ((le_div_iff₀ M.hp).mpr hεN).trans_eq (div_eq_mul_inv _ _)
      set A := (c1 * (2 * σ / α) ^ k * C_reg) ^ 2 * (σ / α)
      refine (hs1.trans_eq ?_).trans ((show A * ((N : ℝ)⁻¹ ^ (2 * k) * Real.log N ^ (2 * k + 1) *
        ε ^ (2 * k + 2)) ≤ A * (1 * Real.log N ^ (2 * k + 2) * (C_ε * (N : ℝ)⁻¹) ^ (2 * k + 2))
        by gcongr).trans_eq ?_) <;> simp only [A, ShCfg.L, mul_pow, Real.sq_sqrt
        (div_nonneg hσ.le hα.le), ← pow_mul, Nat.mul_comm k 2, pow_add, pow_one] <;> ring)
  let cE j := cs * P.cellLen (M.fI j) ^ (k + 1) * cellNorm P (M.fI j) (iteratedDeriv (k + 2) E)
  have hE := fsum_ddg P M.h2 hε.le hγ hβ0 (B := cs * (2 * σ / α) ^ (k + 1) * (C_reg / √(2 * α)) *
    M.L ^ (k + 1)) (by positivity) ξ (fun j ↦ ε * cellInner P (M.fI j) (deriv (E - glP P k E))
    (deriv ξ.1)) (fun j ↦ √ε * cE j) (fun j ↦ eps_ci_le P hε (M.fI j)
      (abs_cellInner_deriv_sub_gaussLobattoProj_le P hk (M.fI j) (ly_cd hdecomp) ξ)) (by
      simp_rw [mul_pow (√ε), Real.sq_sqrt hε.le, ← Finset.mul_sum]
      refine (sum_f_eps_E M (c := cs) (m := k + 1) le_rfl hdecomp (fun j ↦ (cE j) ^ 2) fun j ↦
        le_of_eq (by simp only [cE, mul_pow, cellNorm_sq, ← pow_mul, Nat.mul_comm (k + 1) 2]; ring)
        ).trans_eq ?_
      simp only [ShCfg.L, mul_pow, div_pow, Real.sq_sqrt (mul_pos two_pos hα).le]; ring)
  have ht j : ε * cellInner P (M.fI j) (deriv (glP P k w - w)) (deriv ξ.1) = -(ε * cellInner P
      (M.fI j) (deriv (S - glP P k S)) (deriv ξ.1) + ε * cellInner P (M.fI j) (deriv (E - glP P k
      E)) (deriv ξ.1)) := by
    have hξ := mLp_ddg P ξ (M.fI j)
    rw [d_gl_sub P w, cellInner_neg_left, cellInner_congr_eqOn P (M.fI j) (eqOn_dsub hdecomp P k _)
      (Set.eqOn_refl _ _), cellInner_add_left P _ ((mLp_dsub P k hdecomp.contDiff_smooth
      _).integrable_mul hξ) ((mLp_dsub P k hdecomp.contDiff_layer _).integrable_mul hξ)]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ ht j, Finset.sum_neg_distrib, abs_neg, Finset.sum_add_distrib,
    shishkinFineDiffSuperConst_def]
  exact ((abs_add_le _ _).trans (add_le_add hS hE)).trans_eq (by ring)
/-- Fine-mesh convective integral bound (lines 1071–1080) for `|aFn x| ≤ M_a` on `[0, 1]`. -/
theorem abs_sum_fine_cellInner_convection_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 <
    α) (hγ : 0 ≤ γ) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) (hk : 1 ≤ k) {M_a : ℝ} (hMa :
    0 ≤ M_a) (ha_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |aFn x| ≤ M_a) (ha_meas : AEStronglyMeasurable aFn
    (volume.restrict (Set.Ioo (0 : ℝ) 1))) (β0 : Fin (N + 1) → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j) (hdecomp :
    IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) (ξ : dgSpace (shishkinMesh ε α σ N hN
    hEven hε hα hσ hτ) k) : |∑ j : Fin (N - N / 2), cellInner (shishkinMesh ε α σ N hN hEven hε hα
    hσ hτ) ⟨N / 2 + j.val, by omega⟩ (fun x ↦ aFn x * ((gaussLobattoProj (shishkinMesh ε α σ N hN
    hEven hε hα hσ hτ) k w).1 x - w x)) (deriv ξ.1)| ≤ shishkinFineConvConst k α σ C_reg M_a * ((N :
    ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k + 1) * ddgEnergyNorm (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) ε
    γ β0 ξ.1 := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; let P := M.P; have := nn_C hdecomp
  have := (gaussLobattoErrInfConst0_pos hk).le; have := (gaussLobattoErrL2Const0_pos hk).le
  have := (inv_mul_log_pos_of_four_le hN).le; have hrt : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have : 0 ≤ shishkinFineL2Const k α σ C_reg := by rw [shishkinFineL2Const_def]; positivity
  rw [shishkinFineConvConst_def]; refine fsum_ddg P M.h2 hε.le hγ hβ0 (by positivity) ξ _
    (fun j ↦ (M_a / √ε) * cellNorm P (M.fI j) (w - glP P k w)) (fun j ↦ ?_) ?_
  · have hme := mLp_sub P k (cont_w hdecomp) (M.fI j)
    have hma : MemLp (fun x ↦ aFn x * (glP P k w x - w x)) 2 (volume.restrict (P.cell (M.fI j))) :=
      hme.of_le_mul (c := M_a) ((ha_meas.mono_measure (Measure.restrict_mono (P.cell_subset_Ioo _)
        le_rfl)).mul (hme.neg.aestronglyMeasurable.congr (Eventually.of_forall fun _ ↦ by simp)))
        (ae_restrict_of_forall_mem (P.measurableSet_cell _) fun x hx ↦ by
          simpa [Real.norm_eq_abs, abs_mul, abs_sub_comm] using mul_le_mul_of_nonneg_right
            (ha_bd x (P.closedCell_subset_Icc _ (P.cell_subset_closedCell _ hx))) (abs_nonneg _))
    have hsq : cellNormSq P (M.fI j) (fun x ↦ aFn x * (glP P k w x - w x)) ≤ (M_a * cellNorm P
        (M.fI j) (w - glP P k w)) ^ 2 := by
      rw [cellNormSq_def, mul_pow, cellNorm_sq, cellNormSq_def, ← integral_const_mul]
      refine setIntegral_mono_on ((memLp_two_iff_integrable_sq hma.aestronglyMeasurable).mp hma)
        (((memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mp hme).const_mul (M_a ^ 2))
        (P.measurableSet_cell _) fun x hx ↦ ?_
      rw [mul_pow, Pi.sub_apply, sub_sq_comm, ← sq_abs (aFn x)]
      gcongr; exact ha_bd x (P.closedCell_subset_Icc _ (P.cell_subset_closedCell _ hx))
    exact ((abs_cellInner_le_cellNorm_mul P (M.fI j) hma (mLp_ddg P ξ _)).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hMa
        (cellNorm_nonneg P _ _)))) (cellNorm_nonneg P _ _))).trans_eq (by
          dsimp [ShCfg.fI]; field_simp [hrt])
  · have hsub : √(∑ j, cellNormSq P (M.fI j) (w - glP P k w)) ≤
        shishkinFineL2Const k α σ C_reg * √ε * M.L ^ (k + 1) := by
      linarith [fine_cells_l2_sub_gaussLobattoProj_add_le hN hEven hε hα hσ hτ hk hdecomp,
        Real.sqrt_nonneg (∑ j, cellNormSq P (M.fI j) (E - (gaussLobattoProj P k E).1))]
    simp_rw [mul_pow, cellNorm_sq, ← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left
      ((Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg P _ _)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsub 2)) (sq_nonneg _)).trans_eq
      (by simp only [div_pow, Real.sq_sqrt hε.le, mul_pow]; field_simp [hε.ne', hrt])
section S5Deriv
variable (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
  (hτ : shishkinTau ε α σ N ≤ 1 / 2)
private lemma d_fine_on (M : ShCfg ε α σ N) (hk : 1 ≤ k) (hd : IsShishkinDecomposition ε α aFn
    bFn f w S E (k + 1) C_reg) {j : Fin N} (hj : N / 2 ≤ j.val) {x : ℝ} (hx : x ∈ M.P.closedCell j)
    (hdw : deriv w x = deriv S x + deriv E x) : |deriv w x - (cellGaussLobattoPoly M.P k w
    j).derivative.eval x| ≤ shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * M.L ^ k := by
  rw [dsub_eval hd M.P k j hdw, shishkinFineDerivInfConst_def]
  simpa using finf_comb M hj (nn_C hd) (gaussLobattoErrInfConst1_pos hk).le rfl
    (abs_deriv_sub_cellGaussLobattoPoly_le M.P hk j (sm_cd hd) (sm_bd hd M.P j) hx)
    (abs_deriv_sub_cellGaussLobattoPoly_le M.P hk j (ly_cd hd) (ly_bd hd M.P M.hε M.hα j) hx)
/-- Pointwise fine-cell first-derivative bound on `P.cell j` (`N / 2 ≤ j.val`). -/
theorem abs_deriv_sub_cellGaussLobattoPoly_shishkin_fine_cell_le (hk : 1 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {j : Fin N} (hj : N / 2 ≤
    j.val) {x : ℝ} (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cell j) : |deriv w x -
    (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w j).derivative.eval x| ≤
    shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k :=
  d_fine_on ⟨hN, hEven, hε, hα, hσ, hτ⟩ hk hdecomp hj (Partition1D.cell_subset_closedCell _ _ hx)
    (d_eq_Ioo hdecomp (Partition1D.cell_subset_Ioo _ _ hx))
/-- Closed-cell fine first-derivative bound on `P.closedCell j` (`N / 2 ≤ j.val`). -/
theorem abs_deriv_sub_cellGaussLobattoPoly_shishkin_fine_le (hk : 1 ≤ k) (hw1 : ContDiff ℝ 1 w)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {j : Fin N} (hj : N / 2 ≤
    j.val) {x : ℝ} (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell j) : |deriv w x
    - (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w j).derivative.eval x|
    ≤ shishkinFineDerivInfConst k α σ C_reg * ε⁻¹ * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k :=
  d_fine_on ⟨hN, hEven, hε, hα, hσ, hτ⟩ hk hdecomp hj hx
    (d_eq_Icc hdecomp hw1 (Partition1D.closedCell_subset_Icc _ _ hx))
private lemma d2_fine_on (M : ShCfg ε α σ N) (hk : 2 ≤ k) (hd : IsShishkinDecomposition ε α aFn
    bFn f w S E (k + 1) C_reg) {j : Fin N} (hj : N / 2 ≤ j.val) {x : ℝ} (hx : x ∈ M.P.closedCell j)
    (hddw : deriv (deriv w) x = deriv (deriv S) x + deriv (deriv E) x) : |deriv (deriv w) x -
    (cellGaussLobattoPoly M.P k w j).derivative.derivative.eval x| ≤ shishkinFineDeriv2InfConst k α
    σ C_reg * (ε ^ 2)⁻¹ * M.L ^ (k - 1) := by
  rw [ddsub_eval hd M.P k j hddw, shishkinFineDeriv2InfConst_def]
  exact finf_comb M (m := k - 1) (r := 2) hj (nn_C hd) (gaussLobattoErrInfConst2_pos
    (by omega : 1 ≤ k)).le (by omega) (abs_deriv_deriv_sub_cellGaussLobattoPoly_le M.P hk j
    (sm_cd hd) (sm_bd hd M.P j) hx) (abs_deriv_deriv_sub_cellGaussLobattoPoly_le M.P hk j
    (ly_cd hd) (ly_bd hd M.P M.hε M.hα j) hx)
/-- Pointwise fine-cell second-derivative bound on `P.cell j` (`N / 2 ≤ j.val`, `2 ≤ k`). -/
theorem abs_deriv_deriv_sub_cellGaussLobattoPoly_shishkin_fine_cell_le (hk : 2 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {j : Fin N} (hj : N / 2 ≤
    j.val) {x : ℝ} (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cell j) : |deriv (deriv w)
    x - (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w
    j).derivative.derivative.eval x| ≤ shishkinFineDeriv2InfConst k α σ C_reg * (ε ^ 2)⁻¹ * ((N :
    ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) := d2_fine_on ⟨hN, hEven, hε, hα, hσ, hτ⟩ hk hdecomp hj
  (Partition1D.cell_subset_closedCell _ _ hx)
  (dd_eq_Ioo hdecomp (Partition1D.cell_subset_Ioo _ _ hx))
/-- Closed-cell fine second-derivative bound on `P.closedCell j` (`N / 2 ≤ j.val`, `2 ≤ k`). -/
theorem abs_deriv_deriv_sub_cellGaussLobattoPoly_shishkin_fine_le (hk : 2 ≤ k) (hw2 : ContDiff ℝ 2
    w) (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {j : Fin N} (hj : N / 2
    ≤ j.val) {x : ℝ} (hx : x ∈ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell j) : |deriv
    (deriv w) x - (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w
    j).derivative.derivative.eval x| ≤ shishkinFineDeriv2InfConst k α σ C_reg * (ε ^ 2)⁻¹ * ((N :
    ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) := d2_fine_on ⟨hN, hEven, hε, hα, hσ, hτ⟩ hk hdecomp hj hx
  (deriv_eq_add_Icc (d_eq_Icc hdecomp (hw2.of_le one_le_two)) ((contDiff_succ_iff_deriv.mp
    hw2).2.2.differentiable one_ne_zero) ((contDiff_infty_iff_deriv.mp
    hdecomp.contDiff_smooth).2.differentiable (by simp)) ((contDiff_infty_iff_deriv.mp
    hdecomp.contDiff_layer).2.differentiable (by simp)) (Partition1D.closedCell_subset_Icc _ _ hx))
private lemma layer_t2 (M : ShCfg ε α σ N) {m : ℕ} (hm : m ≤ k + 1) (hd : IsShishkinDecomposition ε
    α aFn bFn f w S E (k + 1) C_reg) {x : ℝ} (hx : x ∈ M.P.closedCell M.j0) : |iteratedDeriv m E x|
    ≤ C_reg * Real.exp (2 * σ) * (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ))) ^ m * (N : ℝ) ^ (-σ) := by
  have := nn_C hd; have := M.hε; have := M.hα; have := M.hσ
  have hexp := (Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
    (sub_le_sub_left hx.2 1) (neg_nonpos.mpr M.hα.le)) M.hε.le).trans
    (shishkinMesh_exp_succ_half_le M.hN M.hEven M.hε M.hα M.hσ M.hτ)
  have hb := (hd.abs_iteratedDeriv_layer_le hm (M.P.closedCell_subset_Icc _ hx)).trans_eq
    (by rw [Real.rpow_neg M.hε.le, Real.rpow_natCast, ← inv_pow])
  have h1 : ε⁻¹ ^ m ≤ (ε⁻¹ * ((N : ℝ) / Real.log N)) ^ m := pow_le_pow_left₀ (inv_nonneg.mpr
    M.hε.le) (le_mul_of_one_le_right (inv_nonneg.mpr M.hε.le) ((one_le_div (zero_lt_one.trans
      (one_lt_log_of_four_le M.hN))).mpr (log_le_self_of_four_le M.hN))) m
  exact ((hb.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans (show _ ≤ C_reg * (ε⁻¹ *
    ((N : ℝ) / Real.log N)) ^ m * (Real.exp (2 * σ) * (N : ℝ) ^ (-σ)) by gcongr)).trans_eq (by ring)
private lemma tcell_Ioo (M : ShCfg ε α σ N) : M.P.closedCell M.j0 ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ ⟨(M.P.node_zero_eq ▸ M.P.strictMono_node (Fin.mk_lt_mk.mpr M.h1)).trans_le hx.1,
    hx.2.trans_lt ((M.P.strictMono_node (Fin.mk_lt_mk.mpr (by have := M.hN; omega))).trans_eq
      M.P.node_last_eq)⟩
private lemma tinv_len (M : ShCfg ε α σ N) : (M.P.cellLen M.j0)⁻¹ = (α / (2 * σ)) * ε⁻¹ * ((N : ℝ)
    / Real.log (N : ℝ)) := by
  rw [shishkinMesh_cellLen_fine_eq_log M.hN M.hEven M.hε M.hα M.hσ M.hτ (by simp)]
  have := (zero_lt_one.trans (one_lt_log_of_four_le M.hN)).ne'
  have : (N : ℝ) ≠ 0 := by have := M.hN; exact_mod_cast (by omega : N ≠ 0)
  field_simp [M.hε.ne', M.hα.ne', M.hσ.ne']
private lemma trans_p1 (M : ShCfg ε α σ N) (hk : 1 ≤ k) (hd : IsShishkinDecomposition ε α aFn bFn
    f w S E (k + 1) C_reg) {y : ℝ} (hy : y ∈ M.P.closedCell M.j0) : |(cellGaussLobattoPoly M.P k E
    M.j0).derivative.eval y| ≤ (k : ℝ) ^ 2 * (α / σ) * gaussLobattoStabConst k * C_reg * Real.exp
    (2 * σ) * (ε⁻¹ * ((N : ℝ) / Real.log N)) * (N : ℝ) ^ (-σ) :=
  ((abs_eval_derivative_le_cell M.P _ (natDegree_cellGaussLobattoPoly_le M.P k E _) (fun _ hz ↦
    abs_eval_cellGaussLobattoPoly_le _ hk _ (fun _ hw ↦ by
      simpa [iteratedDeriv_zero] using layer_t2 M (m := 0) (Nat.zero_le _) hd hw) hz) hy).trans_eq
    (by rw [div_eq_mul_inv, tinv_len M]; ring))
private lemma td_comb {cS cE C_reg L t2 eS eE pE : ℝ} (hp : ℝ) (hhp : 0 ≤ hp) (hcS : 0 ≤ cS)
    (hcE : 0 ≤ cE) (hC0 : 0 ≤ C_reg) (hL : 0 ≤ L) (ht2 : 0 ≤ t2) (hS : |eS| ≤ cS * L * C_reg)
    (hE1 : |eE| ≤ C_reg * cE * t2) (hE2 : |pE| ≤ hp * cE * C_reg * t2) : |eS + (eE - pE)| ≤ (cS +
    (1 + hp) * cE) * C_reg * (L + t2) :=
  have := (abs_add_le eS (eE - pE)).trans (add_le_add le_rfl (abs_sub eE pE))
  by linarith [mul_nonneg (mul_nonneg hcS hC0) ht2,
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one hhp) (mul_nonneg hcE hC0)) hL]
/-- Transition-cell `I_{N/2+1}` sharp first-derivative error bound (line 959, `1 ≤ k`). -/
theorem abs_deriv_sub_cellGaussLobattoPoly_shishkin_trans_le (hk : 1 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {x : ℝ} (hx : x ∈
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell ⟨N / 2, half_lt_of_four_le hN⟩) :
    |deriv w x - (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w ⟨N / 2,
    half_lt_of_four_le hN⟩).derivative.eval x| ≤ shishkinTransDerivInfConst k α σ C_reg *
    (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ k + ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)) := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; have hC0 := nn_C hdecomp
  set t2 := ε⁻¹ * ((N : ℝ) / Real.log N) * (N : ℝ) ^ (-σ)
  have hgi := (gaussLobattoErrInfConst1_pos hk).le; have := (gaussLobattoStabConst_pos hk).le
  have := M.P.cellLen_nonneg M.j0; have := flen_le_L M (j := M.j0) (by simp)
  rw [dsub_eval hdecomp M.P k M.j0 (d_eq_Ioo hdecomp (tcell_Ioo M hx) : _),
    shishkinTransDerivInfConst_def]
  exact td_comb _ (by positivity) hgi (Real.exp_nonneg _) hC0 (by positivity) (by positivity)
    ((abs_deriv_sub_cellGaussLobattoPoly_le M.P hk M.j0 (sm_cd hdecomp) (sm_bd hdecomp M.P M.j0)
      hx).trans (show _ ≤ gaussLobattoErrInfConst1 k * M.L ^ k * C_reg by gcongr))
    (by simpa [iteratedDeriv_one] using
      (layer_t2 M (m := 1) (by omega) hdecomp hx).trans_eq (by dsimp [t2]; ring))
    ((trans_p1 M hk hdecomp hx).trans_eq (by dsimp [t2]; ring))
/-- Transition-cell `I_{N/2+1}` sharp second-derivative error bound (line 959, `2 ≤ k`). -/
theorem abs_deriv_deriv_sub_cellGaussLobattoPoly_shishkin_trans_le (hk : 2 ≤ k)
    (hdecomp : IsShishkinDecomposition ε α aFn bFn f w S E (k + 1) C_reg) {x : ℝ} (hx : x ∈
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).closedCell ⟨N / 2, half_lt_of_four_le hN⟩) :
    |deriv (deriv w) x - (cellGaussLobattoPoly (shishkinMesh ε α σ N hN hEven hε hα hσ hτ) k w
    ⟨N / 2, half_lt_of_four_le hN⟩).derivative.derivative.eval x| ≤ shishkinTransDeriv2InfConst k
    α σ C_reg * (((N : ℝ)⁻¹ * Real.log (N : ℝ)) ^ (k - 1) + (ε⁻¹ * ((N : ℝ) / Real.log (N : ℝ)))
    ^ 2 * (N : ℝ) ^ (-σ)) := by
  let M : ShCfg ε α σ N := ⟨hN, hEven, hε, hα, hσ, hτ⟩; have hk1 : 1 ≤ k := (by omega)
  have hC0 := nn_C hdecomp; set t2 := (ε⁻¹ * ((N : ℝ) / Real.log N)) ^ 2 * (N : ℝ) ^ (-σ)
  have hgi := (gaussLobattoErrInfConst2_pos hk1).le; have := (gaussLobattoStabConst_pos hk1).le
  have := M.P.cellLen_nonneg M.j0; have := flen_le_L M (j := M.j0) (by simp)
  rw [ddsub_eval hdecomp M.P k M.j0 (dd_eq_Ioo hdecomp (tcell_Ioo M hx) : _),
    shishkinTransDeriv2InfConst_def]
  exact td_comb _ (by positivity) hgi (Real.exp_nonneg _) hC0 (by positivity) (by positivity)
    ((abs_deriv_deriv_sub_cellGaussLobattoPoly_le M.P hk M.j0 (sm_cd hdecomp) (sm_bd hdecomp M.P
      M.j0) hx).trans (show _ ≤ gaussLobattoErrInfConst2 k * M.L ^ (k - 1) * C_reg by gcongr))
    (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      (layer_t2 M (m := 2) (by omega) hdecomp hx).trans_eq (by dsimp [t2]; ring))
    ((abs_eval_derivative_le_cell M.P M.j0 ((Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans (natDegree_cellGaussLobattoPoly_le M.P k E M.j0)))
      (fun _ hy ↦ trans_p1 M hk1 hdecomp hy) hx).trans_eq (by
      rw [div_eq_mul_inv, tinv_len M]; dsimp [t2]; ring))
end S5Deriv
end Section5FineBlocks
end Papers.arxiv_2402_08912

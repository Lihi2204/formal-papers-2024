module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09776.SparseL1Setup
public import Papers.arxiv_2404_09776.SplitFeasibility

import Papers.arxiv_2404_09776.Convergence
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear Convergence of Sparse $\ell_1$ Linearized Bregman and Split Feasibility Specialization

Formalization of `Lemma \ref{lemmore1}` (`N-LBreI.tex:827–834`), quadratic growth of linear least
squares (`N-LBreI.tex:857`), repaired `Corollary \ref{coro002}` (`\eqref{EB01}`–`\eqref{linconv}`,
`N-LBreI.tex:836–865`), and the elastic-net split feasibility specialization (`\eqref{Lbi01}` /
`\eqref{iter11}`, `N-LBreI.tex:668–675, 985–992, 1007`) under standard Lean axioms in
`namespace Papers.arxiv_2404_09776`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

/-! ### Lemma `lemmore1`: Bregman Error Bound for Elastic-Net Regularization -/

section LemmaMore1

private lemma norm_softThreshold_sq_le {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ ι) : ‖EuclideanSpace.softThreshold lam z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [EuclideanSpace.softThreshold_apply]
  exact sq_le_sq.mpr (Real.abs_softThreshold_le_abs hlam (z j))

private lemma exists_dual_witness_bilevelSol_l1HalfSqNorm {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) {b : F} (hb : b ∈ Set.range A) {lam : ℝ} (hlam : 0 < lam) :
    ∃ yBar : F, A.adjoint yBar ∈ bregmanSubdiff (l1HalfSqNorm lam)
      (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)) := by
  let xBar := bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)
  by_cases hA0 : A = 0
  · obtain ⟨x₀, hx₀⟩ := hb
    have hb0 : b = 0 := by rw [← hx₀, hA0, zero_apply]
    have hopt : optSet (leastSquaresObj A b) = Set.univ := by
      ext z; simp only [mem_optSet_iff, leastSquaresObj_apply, hA0, hb0, zero_apply, sub_self,
        norm_zero, mem_univ, iff_true]; exact fun _ ↦ le_rfl
    have h0_bi : IsBilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b) 0 := by
      refine ⟨by rw [hopt]; exact mem_univ 0, fun y _ ↦ ?_⟩
      change l1HalfSqNorm lam 0 ≤ l1HalfSqNorm lam y
      rw [l1HalfSqNorm_zero, l1HalfSqNorm_apply]
      have hs : 0 ≤ ∑ j : ι, |y j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    have hxBar0 : xBar = 0 :=
      ((eq_bilevelSol_iff zero_lt_one (strongConvexOn_l1HalfSqNorm hlam.le)
        (convexOn_leastSquaresObj A b) (nonempty_optSet_leastSquaresObj A b)).mpr h0_bi).symm
    refine ⟨0, ?_⟩
    rw [map_zero, show bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b) = 0 from hxBar0]
    exact zero_mem_bregmanSubdiff_l1HalfSqNorm hlam.le
  · obtain ⟨t, x, xStar, hseq, hdual⟩ := exists_isLBreISeq_exactDualStep hA0 b hlam.le
    have hx_lim : Tendsto x atTop (𝓝 xBar) := coro001 hA0 b hlam hseq (Or.inl hdual)
    obtain ⟨R, hR⟩ := exists_norm_le_bregmanSubdiff_of_tendsto (convexOn_l1HalfSqNorm hlam.le)
      hx_lim (hseq.mem_bregmanSubdiff hlam.le)
    choose z hz using hseq.mem_range_adjoint
    obtain ⟨C, -, z₂, hz₂_eq, hz₂_norm⟩ :=
      exists_norm_le_orthogonal_repr_of_adjoint A z xStar (fun k ↦ (hz k).symm) hR
    obtain ⟨yBar, -, φ, hφ, hyBar_lim⟩ := (isCompact_closedBall (0 : F) C).tendsto_subseq
      (fun k ↦ mem_closedBall_zero_iff.mpr (hz₂_norm k))
    have hxStar_lim : Tendsto (fun l : ℕ ↦ xStar (φ l)) atTop (𝓝 (A.adjoint yBar)) := by
      rw [show (fun l ↦ xStar (φ l)) = fun l ↦ A.adjoint (z₂ (φ l)) from
        funext fun l ↦ (hz₂_eq (φ l)).symm]
      exact (A.adjoint.continuous.continuousAt.tendsto).comp hyBar_lim
    have hsoft_lim : Tendsto (fun l : ℕ ↦ x (φ l)) atTop
        (𝓝 (EuclideanSpace.softThreshold lam (A.adjoint yBar))) := by
      rw [show (fun l ↦ x (φ l)) = fun l ↦ EuclideanSpace.softThreshold lam (xStar (φ l)) from
        funext fun l ↦ (mem_bregmanSubdiff_l1HalfSqNorm_iff hlam.le).mp
          (hseq.mem_bregmanSubdiff hlam.le (φ l))]
      exact ((EuclideanSpace.continuous_softThreshold lam).continuousAt.tendsto).comp hxStar_lim
    exact ⟨yBar, (mem_bregmanSubdiff_l1HalfSqNorm_iff hlam.le).mpr
      (tendsto_nhds_unique (hx_lim.comp hφ.tendsto_atTop) hsoft_lim)⟩

private lemma bregmanDist_eq_dual_obj_sub {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) {lam : ℝ} (hlam : 0 ≤ lam) {yBar : F}
    (hyBar : A.adjoint yBar ∈ bregmanSubdiff (l1HalfSqNorm lam)
      (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)))
    (hxBar_eq : A (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)) = b) (y : F) :
    bregmanDist (l1HalfSqNorm lam) (A.adjoint y)
        (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b))
        (EuclideanSpace.softThreshold lam (A.adjoint y)) =
      (fenchelConj (l1HalfSqNorm lam) (A.adjoint y) - ⟪b, y⟫_ℝ) -
        (fenchelConj (l1HalfSqNorm lam) (A.adjoint yBar) - ⟪b, yBar⟫_ℝ) := by
  have hx : A.adjoint y ∈ bregmanSubdiff (l1HalfSqNorm lam)
      (EuclideanSpace.softThreshold lam (A.adjoint y)) :=
    mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam rfl
  rw [bregmanDist_eq_dual zero_lt_one (strongConvexOn_l1HalfSqNorm hlam) hyBar hx,
    bregmanDist_apply, ← map_sub, ContinuousLinearMap.adjoint_inner_right, hxBar_eq,
    inner_sub_right]
  ring

private noncomputable def signCellMask {ι : Type*} [Fintype ι] (σ : ι → Fin 3) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun j ↦ if σ j = 1 then 0 else u j)
      map_add' := fun u v ↦ by ext j; by_cases h1 : σ j = 1 <;> simp [h1]
      map_smul' := fun c u ↦ by ext j; by_cases h1 : σ j = 1 <;> simp [h1] }

private lemma signCellMask_apply {ι : Type*} [Fintype ι] (σ : ι → Fin 3)
    (u : EuclideanSpace ℝ ι) (j : ι) : (signCellMask σ u) j = if σ j = 1 then 0 else u j := rfl

private lemma signCellMask_adjoint {ι : Type*} [Fintype ι] (σ : ι → Fin 3) :
    (signCellMask σ).adjoint = signCellMask σ := by
  ext u j
  have h0 : ⟪(signCellMask σ).adjoint u - signCellMask σ u,
      (signCellMask σ).adjoint u - signCellMask σ u⟫_ℝ = 0 := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, sub_eq_zero,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [signCellMask_apply σ _ i, signCellMask_apply σ u i]; split_ifs <;> ring
  rw [sub_eq_zero.mp (inner_self_eq_zero.mp h0)]

private lemma signCellMask_idem {ι : Type*} [Fintype ι] (σ : ι → Fin 3)
    (u : EuclideanSpace ℝ ι) : signCellMask σ (signCellMask σ u) = signCellMask σ u := by
  ext j; rw [signCellMask_apply, signCellMask_apply]; split_ifs <;> rfl

private noncomputable def signCellShift {ι : Type*} (σ : ι → Fin 3) (lam : ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ if σ j = 0 then -lam else if σ j = 1 then 0 else lam)

private lemma signCellMask_shift {ι : Type*} [Fintype ι] (σ : ι → Fin 3) (lam : ℝ) :
    signCellMask σ (signCellShift σ lam) = signCellShift σ lam := by
  ext j; rw [signCellMask_apply]; simp only [signCellShift]; split_ifs <;> simp_all

private def signCell {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (A : EuclideanSpace ℝ ι →L[ℝ] F) (lam : ℝ)
    (σ : ι → Fin 3) : Set F :=
  {y : F | y ∈ (LinearMap.ker (A.adjoint : F →ₗ[ℝ] EuclideanSpace ℝ ι))ᗮ ∧ ∀ j : ι,
    (σ j = 0 → lam ≤ (A.adjoint y) j) ∧ (σ j = 1 → |(A.adjoint y) j| ≤ lam) ∧
      (σ j = 2 → (A.adjoint y) j ≤ -lam)}

private lemma isClosed_signCell {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : EuclideanSpace ℝ ι →L[ℝ] F)
    (lam : ℝ) (σ : ι → Fin 3) : IsClosed (signCell A lam σ) := by
  have hcoord (j : ι) : Continuous fun y : F ↦ (A.adjoint y) j :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp A.adjoint.continuous
  have hev (j : ι) : IsClosed {y : F | (σ j = 0 → lam ≤ (A.adjoint y) j) ∧
      (σ j = 1 → |(A.adjoint y) j| ≤ lam) ∧ (σ j = 2 → (A.adjoint y) j ≤ -lam)} := by
    match hσ : σ j with
    | 0 => simpa [hσ] using isClosed_le continuous_const (hcoord j)
    | 1 => simpa [hσ] using isClosed_le (hcoord j).abs continuous_const
    | 2 => simpa [hσ] using isClosed_le (hcoord j) continuous_const
  rw [show signCell A lam σ =
      ((LinearMap.ker (A.adjoint : F →ₗ[ℝ] EuclideanSpace ℝ ι))ᗮ : Set F) ∩ ⋂ j : ι,
        {y : F | (σ j = 0 → lam ≤ (A.adjoint y) j) ∧ (σ j = 1 → |(A.adjoint y) j| ≤ lam) ∧
          (σ j = 2 → (A.adjoint y) j ≤ -lam)} by ext y; simp [signCell]]
  exact (Submodule.isClosed_of_finiteDimensional _).inter (isClosed_iInter hev)

private lemma softThreshold_mem_signCell {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} (hlam : 0 ≤ lam) {σ : ι → Fin 3} {y : F}
    (hy : y ∈ signCell A lam σ) :
    EuclideanSpace.softThreshold lam (A.adjoint y) =
      (A.comp (signCellMask σ)).adjoint y + signCellShift σ lam := by
  ext j
  rw [EuclideanSpace.softThreshold_apply, PiLp.add_apply, ContinuousLinearMap.adjoint_comp,
    signCellMask_adjoint, ContinuousLinearMap.comp_apply, signCellMask_apply]
  have hyj := hy.2 j
  rw [show signCellShift σ lam j = if σ j = 0 then -lam else if σ j = 1 then 0 else lam from rfl]
  match hσ : σ j with
  | 0 => simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
         rw [Real.softThreshold_of_ge hlam (hyj.1 hσ)]; ring
  | 1 => simp only [Fin.isValue, ↓reduceIte, one_ne_zero, add_zero]
         exact Real.softThreshold_of_abs_le (hyj.2.1 hσ)
  | 2 => simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
         exact Real.softThreshold_of_le_neg hlam (hyj.2.2 hσ)

private lemma residual_mem_signCell {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) {lam : ℝ} (hlam : 0 ≤ lam) {σ : ι → Fin 3}
    {y : F} (hy : y ∈ signCell A lam σ) :
    A (EuclideanSpace.softThreshold lam (A.adjoint y)) - b =
      (A.comp (signCellMask σ)) ((A.comp (signCellMask σ)).adjoint y) +
        (A (signCellShift σ lam) - b) := by
  rw [softThreshold_mem_signCell hlam hy, map_add,
    show A ((A.comp (signCellMask σ)).adjoint y) =
        (A.comp (signCellMask σ)) ((A.comp (signCellMask σ)).adjoint y) by
      rw [ContinuousLinearMap.adjoint_comp, signCellMask_adjoint,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, signCellMask_idem]]; abel

private lemma false_of_signCell_bounded_subseq {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) {b : F} (hb : b ∈ Set.range A) {lam : ℝ} (hlam : 0 < lam)
    {yBar : F} (hyBar : A.adjoint yBar ∈ bregmanSubdiff (l1HalfSqNorm lam)
      (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)))
    (σ : ι → Fin 3) (y : ℕ → F) (hy_mem : ∀ k : ℕ, y k ∈ signCell A lam σ)
    (hy_lt : ∀ k : ℕ,
      (k + 1 : ℝ) * ‖A (EuclideanSpace.softThreshold lam (A.adjoint (y k))) - b‖ ^ 2 <
        (fenchelConj (l1HalfSqNorm lam) (A.adjoint (y k)) - ⟪b, y k⟫_ℝ) -
          (fenchelConj (l1HalfSqNorm lam) (A.adjoint yBar) - ⟪b, yBar⟫_ℝ))
    (hsub : ∃ R : ℝ, ∃ᶠ k in atTop, ‖y k‖ ≤ R) : False := by
  let gD : F → ℝ := fun w ↦ fenchelConj (l1HalfSqNorm lam) (A.adjoint w) - ⟪b, w⟫_ℝ
  let r : F → F := fun w ↦ A (EuclideanSpace.softThreshold lam (A.adjoint w)) - b
  let Bσ : EuclideanSpace ℝ ι →L[ℝ] F := A.comp (signCellMask σ)
  let xBar := bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)
  have hxBar_eq : A xBar = b := (bilevelSol_leastSquaresObj_of_mem_range hb hlam.le).1
  have hdual_eq : ∀ w : F, bregmanDist (l1HalfSqNorm lam) (A.adjoint w) xBar
      (EuclideanSpace.softThreshold lam (A.adjoint w)) = gD w - gD yBar :=
    bregmanDist_eq_dual_obj_sub A b hlam.le hyBar hxBar_eq
  have hgD_cont : Continuous gD := by
    have hfc : gD = fun w : F ↦
        (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold lam (A.adjoint w)‖ ^ 2 - ⟪b, w⟫_ℝ :=
      funext fun w ↦ by dsimp only [gD]; rw [fenchelConj_l1HalfSqNorm hlam.le]
    rw [hfc]
    have hst := (EuclideanSpace.continuous_softThreshold lam).comp A.adjoint.continuous
    exact (continuous_const.mul (hst.norm.pow 2)).sub (continuous_const.inner continuous_id)
  have hr_cont : Continuous r :=
    (A.continuous.comp
      ((EuclideanSpace.continuous_softThreshold lam).comp A.adjoint.continuous)).sub
      continuous_const
  obtain ⟨R, hfreq⟩ := hsub
  obtain ⟨φ, hφ, hφ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨yInf, -, ψ, hψ, hyInf_lim⟩ := (isCompact_closedBall (0 : F) R).tendsto_subseq
    (fun l ↦ mem_closedBall_zero_iff.mpr (hφ_le l))
  have hyInf_cell : yInf ∈ signCell A lam σ := (isClosed_signCell A lam σ).mem_of_tendsto
    hyInf_lim (Eventually.of_forall fun m ↦ hy_mem (φ (ψ m)))
  have hr_sq_lim : Tendsto (fun m : ℕ ↦ ‖r (y (φ (ψ m)))‖ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun m : ℕ ↦ (gD (y (φ (ψ m))) - gD yBar) / (m + 1 : ℝ))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((hgD_cont.continuousAt.tendsto.comp hyInf_lim).sub_const _).mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hrhs
    have hm_le : (m : ℝ) + 1 ≤ (φ (ψ m) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (le_trans (hψ.id_le m) (hφ.id_le (ψ m)))
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < m + 1)).mpr
      ((mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)).trans (hy_lt (φ (ψ m))).le)
  have hr_inf : r yInf = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique
    (((hr_cont.norm.pow 2).continuousAt.tendsto).comp hyInf_lim) hr_sq_lim))
  have hAx_inf : A (EuclideanSpace.softThreshold lam (A.adjoint yInf)) = b :=
    sub_eq_zero.mp hr_inf
  have hx_inf_bi : IsBilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)
      (EuclideanSpace.softThreshold lam (A.adjoint yInf)) := by
    refine ⟨(optSet_leastSquaresObj_eq_of_mem_range hb).symm ▸ hAx_inf, fun z hz ↦ ?_⟩
    rw [optSet_leastSquaresObj_eq_of_mem_range hb] at hz
    have hsub_inf := mem_bregmanSubdiff_iff.mp
      (mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam.le
        (xStar := A.adjoint yInf) rfl) z
    have hinner0 :
        ⟪A.adjoint yInf, z - EuclideanSpace.softThreshold lam (A.adjoint yInf)⟫_ℝ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hz, hAx_inf, sub_self,
        inner_zero_right]
    rw [hinner0, add_zero] at hsub_inf; exact hsub_inf
  have hx_inf_eq : EuclideanSpace.softThreshold lam (A.adjoint yInf) = xBar :=
    (eq_bilevelSol_iff zero_lt_one (strongConvexOn_l1HalfSqNorm hlam.le)
      (convexOn_leastSquaresObj A b) (nonempty_optSet_leastSquaresObj A b)).mpr hx_inf_bi
  have hgD_inf : gD yInf = gD yBar := by
    have hd := hdual_eq yInf; rw [hx_inf_eq, bregmanDist_self] at hd; linarith
  have hBσ_adj : Bσ.adjoint = (signCellMask σ).comp A.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, signCellMask_adjoint]
  have hquad_cell : ∀ y' ∈ signCell A lam σ,
      gD y' - gD yBar = (1 / 2 : ℝ) * ‖Bσ.adjoint (y' - yInf)‖ ^ 2 := fun y' hy' ↦ by
    let u := EuclideanSpace.softThreshold lam (A.adjoint y')
    let uInf := EuclideanSpace.softThreshold lam (A.adjoint yInf)
    have hu_diff : u - uInf = Bσ.adjoint (y' - yInf) := by
      dsimp only [u, uInf]
      rw [softThreshold_mem_signCell hlam.le hy', softThreshold_mem_signCell hlam.le hyInf_cell,
        map_sub]; abel
    have hBu_inf : Bσ uInf = b := by
      dsimp only [uInf, Bσ]; rw [softThreshold_mem_signCell hlam.le hyInf_cell] at hAx_inf ⊢
      rw [ContinuousLinearMap.comp_apply, map_add, signCellMask_shift,
        show signCellMask σ (Bσ.adjoint yInf) = Bσ.adjoint yInf by
          rw [hBσ_adj, ContinuousLinearMap.comp_apply, signCellMask_idem]]; exact hAx_inf
    have hsq : ‖u‖ ^ 2 = ‖uInf‖ ^ 2 + 2 * ⟪uInf, u - uInf⟫_ℝ + ‖u - uInf‖ ^ 2 := by
      conv_lhs => rw [show u = uInf + (u - uInf) by abel]
      exact norm_add_sq_real uInf (u - uInf)
    have hinner_b : ⟪uInf, u - uInf⟫_ℝ = ⟪b, y' - yInf⟫_ℝ := by
      rw [hu_diff, ContinuousLinearMap.adjoint_inner_right, hBu_inf]
    rw [← hgD_inf]; dsimp only [gD]
    rw [fenchelConj_l1HalfSqNorm hlam.le, fenchelConj_l1HalfSqNorm hlam.le, hsq, hinner_b,
      hu_diff, inner_sub_right]; ring
  have hr_cell_diff : ∀ y' ∈ signCell A lam σ, r y' = Bσ (Bσ.adjoint (y' - yInf)) :=
    fun y' hy' ↦ by
      rw [← sub_zero (r y'), ← hr_inf]; dsimp only [r]
      rw [residual_mem_signCell A b hlam.le hy', residual_mem_signCell A b hlam.le hyInf_cell,
        map_sub, map_sub]; abel
  let Kσ : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker (Bσ : EuclideanSpace ℝ ι →ₗ[ℝ] F)
  let Tσ : ↥Kσᗮ →ₗ[ℝ] F := (Bσ : EuclideanSpace ℝ ι →ₗ[ℝ] F).comp Kσᗮ.subtype
  have hkerσ : LinearMap.ker Tσ = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro w hw
    exact Subtype.ext (inner_self_eq_zero.mp (w.2 _ (LinearMap.mem_ker.mpr hw)))
  obtain ⟨Cσ, -, hantiσ⟩ := Tσ.exists_antilipschitzWith hkerσ
  let k₀ : ℕ := Nat.ceil ((Cσ : ℝ) ^ 2 / 2)
  have hk₀_ge : (Cσ : ℝ) ^ 2 / 2 ≤ k₀ + 1 :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ k₀)
  have hw_orth : Bσ.adjoint (y k₀ - yInf) ∈ Kσᗮ := fun z hz ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right,
      show Bσ z = 0 from LinearMap.mem_ker.mp hz, inner_zero_left]
  have hanti_k₀ :=
    ZeroHomClass.bound_of_antilipschitz Tσ hantiσ ⟨Bσ.adjoint (y k₀ - yInf), hw_orth⟩
  rw [← Submodule.norm_coe, show Tσ ⟨Bσ.adjoint (y k₀ - yInf), hw_orth⟩ = r (y k₀) from
    (hr_cell_diff (y k₀) (hy_mem k₀)).symm] at hanti_k₀
  have hnorm_sq : ‖Bσ.adjoint (y k₀ - yInf)‖ ^ 2 ≤ (Cσ : ℝ) ^ 2 * ‖r (y k₀)‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hanti_k₀; nlinarith
  have hfinal : gD (y k₀) - gD yBar ≤ ((Cσ : ℝ) ^ 2 / 2) * ‖r (y k₀)‖ ^ 2 := by
    rw [hquad_cell (y k₀) (hy_mem k₀)]; linarith
  have hk_le : ((Cσ : ℝ) ^ 2 / 2) * ‖r (y k₀)‖ ^ 2 ≤ (k₀ + 1 : ℝ) * ‖r (y k₀)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hk₀_ge (sq_nonneg _)
  linarith [hy_lt k₀]

private lemma false_of_signCell_unbounded {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F) {lam : ℝ} (hlam : 0 < lam) (yBar : F)
    (σ : ι → Fin 3) (y : ℕ → F) (hy_mem : ∀ k : ℕ, y k ∈ signCell A lam σ)
    (hy_lt : ∀ k : ℕ,
      (k + 1 : ℝ) * ‖A (EuclideanSpace.softThreshold lam (A.adjoint (y k))) - b‖ ^ 2 <
        (fenchelConj (l1HalfSqNorm lam) (A.adjoint (y k)) - ⟪b, y k⟫_ℝ) -
          (fenchelConj (l1HalfSqNorm lam) (A.adjoint yBar) - ⟪b, yBar⟫_ℝ))
    (hsub : ∀ R : ℝ, ∀ᶠ k in atTop, R < ‖y k‖) : False := by
  let gD : F → ℝ := fun w ↦ fenchelConj (l1HalfSqNorm lam) (A.adjoint w) - ⟪b, w⟫_ℝ
  let r : F → F := fun w ↦ A (EuclideanSpace.softThreshold lam (A.adjoint w)) - b
  let Bσ : EuclideanSpace ℝ ι →L[ℝ] F := A.comp (signCellMask σ)
  let dσ : EuclideanSpace ℝ ι := signCellShift σ lam
  let K : Submodule ℝ F := LinearMap.ker (A.adjoint : F →ₗ[ℝ] EuclideanSpace ℝ ι)
  have hBσ_adj : Bσ.adjoint = (signCellMask σ).comp A.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, signCellMask_adjoint]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsub 1)
  have hynorm_lim : Tendsto (fun k : ℕ ↦ ‖y k‖) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun R ↦
      let ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsub R); ⟨N, fun k hk ↦ (hN k hk).le⟩
  let y' : ℕ → F := fun k ↦ y (k + K₀)
  have hy'_gt (k : ℕ) : 1 < ‖y' k‖ := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hy'_pos (k : ℕ) : 0 < ‖y' k‖ := zero_lt_one.trans (hy'_gt k)
  have hinv_lim : Tendsto (fun k : ℕ ↦ ‖y' k‖⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hynorm_lim.comp (tendsto_add_atTop_nat K₀))
  let u : ℕ → F := fun k ↦ (‖y' k‖⁻¹) • y' k
  have hu_norm (k : ℕ) : ‖u k‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hy'_pos k).le),
      inv_mul_cancel₀ (hy'_pos k).ne']
  obtain ⟨uInf, -, φ, hφ, huInf_lim⟩ := (isCompact_closedBall (0 : F) 1).tendsto_subseq
    (fun k ↦ mem_closedBall_zero_iff.mpr (hu_norm k).le)
  have huInf_norm : ‖uInf‖ = 1 :=
    tendsto_nhds_unique ((continuous_norm.continuousAt.tendsto).comp huInf_lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun l ↦ (hu_norm (φ l)).symm))
  have huInf_F₀ : uInf ∈ Kᗮ :=
    (Submodule.isClosed_of_finiteDimensional Kᗮ).mem_of_tendsto huInf_lim
      (Eventually.of_forall fun l ↦ Kᗮ.smul_mem _ (hy_mem (φ l + K₀)).1)
  let M : ℝ := (1 / 2 : ℝ) * ‖A‖ ^ 2 + ‖b‖ + |gD yBar|
  have hM_bound (k : ℕ) : (k + 1 : ℝ) * ‖(‖y' k‖⁻¹) • r (y' k)‖ ^ 2 ≤ M := by
    have hgt1 : 1 ≤ ‖y' k‖ := (hy'_gt k).le
    have hnorm_st : ‖EuclideanSpace.softThreshold lam (A.adjoint (y' k))‖ ^ 2 ≤
        ‖A‖ ^ 2 * ‖y' k‖ ^ 2 := by
      refine (norm_softThreshold_sq_le hlam.le _).trans ?_
      have hop : ‖A.adjoint (y' k)‖ ≤ ‖A‖ * ‖y' k‖ := by
        rw [← ContinuousLinearMap.adjoint.norm_map A]; exact A.adjoint.le_opNorm (y' k)
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hop 2
    have hgD_ub : gD (y' k) - gD yBar ≤ M * ‖y' k‖ ^ 2 := by
      have hfc : fenchelConj (l1HalfSqNorm lam) (A.adjoint (y' k)) ≤
          (1 / 2 : ℝ) * ‖A‖ ^ 2 * ‖y' k‖ ^ 2 := by
        rw [fenchelConj_l1HalfSqNorm hlam.le]; linarith
      have hinner_ub : -⟪b, y' k⟫_ℝ ≤ ‖b‖ * ‖y' k‖ ^ 2 := by
        have h1 : -⟪b, y' k⟫_ℝ ≤ ‖b‖ * ‖y' k‖ := by
          simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-b) (y' k)
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by rw [sq]; exact le_mul_of_one_le_left (hy'_pos k).le hgt1) (norm_nonneg b))
      have hyBar_ub : -gD yBar ≤ |gD yBar| * ‖y' k‖ ^ 2 :=
        (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hgt1))
      have hlhs : gD (y' k) - gD yBar =
          fenchelConj (l1HalfSqNorm lam) (A.adjoint (y' k)) + (-⟪b, y' k⟫_ℝ) + (-gD yBar) := by
        dsimp only [gD]; ring
      rw [hlhs]; dsimp only [M]; linarith
    have hinv_sq_pos : 0 < (‖y' k‖⁻¹) ^ 2 := pow_pos (inv_pos.mpr (hy'_pos k)) 2
    have hscale : (‖y' k‖⁻¹) ^ 2 * (gD (y' k) - gD yBar) ≤ M :=
      (mul_le_mul_of_nonneg_left hgD_ub hinv_sq_pos.le).trans_eq (by field_simp [(hy'_pos k).ne'])
    have hk_le : (k + 1 : ℝ) ≤ (k + K₀ : ℕ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.le_add_right k K₀)
    have hmul1 : (k + 1 : ℝ) * ‖(‖y' k‖⁻¹) • r (y' k)‖ ^ 2 =
        (‖y' k‖⁻¹) ^ 2 * ((k + 1 : ℝ) * ‖r (y' k)‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hy'_pos k).le), mul_pow]; ring
    rw [hmul1]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)).trans (hy_lt (k + K₀)).le)
      hinv_sq_pos.le).trans hscale
  have hr_scaled_sq_lim :
      Tendsto (fun l : ℕ ↦ ‖(‖y' (φ l)‖⁻¹) • r (y' (φ l))‖ ^ 2) atTop (𝓝 0) := by
    have hden : Tendsto (fun l : ℕ ↦ M / (l + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun l ↦ ?_) hden
    have hl_le : (l + 1 : ℝ) ≤ (φ l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hφ.id_le l)
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < l + 1)).mpr
      ((mul_le_mul_of_nonneg_right hl_le (sq_nonneg _)).trans (hM_bound (φ l)))
  have hr_scaled_lim : Tendsto (fun l : ℕ ↦ (‖y' (φ l)‖⁻¹) • r (y' (φ l))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp hr_scaled_sq_lim
  have hr_scaled_lim2 :
      Tendsto (fun l : ℕ ↦ (‖y' (φ l)‖⁻¹) • r (y' (φ l))) atTop (𝓝 (Bσ (Bσ.adjoint uInf))) := by
    rw [show (fun l ↦ (‖y' (φ l)‖⁻¹) • r (y' (φ l))) =
        fun l ↦ Bσ (Bσ.adjoint (u (φ l))) + (‖y' (φ l)‖⁻¹) • (A dσ - b) from funext fun l ↦ by
      dsimp only [u, r]
      rw [residual_mem_signCell A b hlam.le (hy_mem (φ l + K₀)), smul_add, map_smul, map_smul]]
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (((Bσ.continuous.comp Bσ.adjoint.continuous).continuousAt.tendsto).comp huInf_lim).add
        ((hinv_lim.comp hφ.tendsto_atTop).smul_const (A dσ - b))
  have hB_adj_zero : Bσ.adjoint uInf = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_right,
      tendsto_nhds_unique hr_scaled_lim2 hr_scaled_lim, inner_zero_left]
  have hA_adj_zero : A.adjoint uInf = 0 := by
    ext j
    by_cases h1 : σ j = 1
    · have hbound (l : ℕ) : |(A.adjoint (u (φ l))) j| ≤ ‖y' (φ l)‖⁻¹ * lam := by
        have hsmul : (A.adjoint (u (φ l))) j = ‖y' (φ l)‖⁻¹ * (A.adjoint (y' (φ l))) j := by
          dsimp only [u]; rw [map_smul, PiLp.smul_apply, smul_eq_mul]
        rw [hsmul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hy'_pos (φ l)).le)]
        exact mul_le_mul_of_nonneg_left (((hy_mem (φ l + K₀)).2 j).2.1 h1)
          (inv_nonneg.mpr (hy'_pos (φ l)).le)
      have hlim_l : Tendsto (fun l : ℕ ↦ |(A.adjoint (u (φ l))) j|) atTop
          (𝓝 |(A.adjoint uInf) j|) :=
        ((((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
          A.adjoint.continuous).abs.continuousAt.tendsto).comp huInf_lim
      have hlim_r : Tendsto (fun l : ℕ ↦ ‖y' (φ l)‖⁻¹ * lam) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (hinv_lim.comp hφ.tendsto_atTop).mul_const lam
      exact abs_eq_zero.mp (le_antisymm
        (le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hbound)) (abs_nonneg _))
    · have hcoord := congr_arg (fun w : EuclideanSpace ℝ ι ↦ w j) hB_adj_zero
      rw [hBσ_adj, ContinuousLinearMap.comp_apply, signCellMask_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hcoord; exact hcoord
  have huInf_eq0 : uInf = 0 :=
    inner_self_eq_zero.mp (huInf_F₀ uInf (LinearMap.mem_ker.mpr hA_adj_zero))
  rw [huInf_eq0, norm_zero] at huInf_norm; exact zero_ne_one huInf_norm

private lemma exists_cell_bound_l1HalfSqNorm {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F) {b : F} (hb : b ∈ Set.range A) {lam : ℝ} (hlam : 0 < lam)
    {yBar : F} (hyBar : A.adjoint yBar ∈ bregmanSubdiff (l1HalfSqNorm lam)
      (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)))
    (σ : ι → Fin 3) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ y ∈ signCell A lam σ,
      (fenchelConj (l1HalfSqNorm lam) (A.adjoint y) - ⟪b, y⟫_ℝ) -
          (fenchelConj (l1HalfSqNorm lam) (A.adjoint yBar) - ⟪b, yBar⟫_ℝ) ≤
        τ * ‖A (EuclideanSpace.softThreshold lam (A.adjoint y)) - b‖ ^ 2 := by
  by_contra! hbad
  have hbadNat : ∀ k : ℕ, ∃ y ∈ signCell A lam σ,
      (k + 1 : ℝ) * ‖A (EuclideanSpace.softThreshold lam (A.adjoint y)) - b‖ ^ 2 <
        (fenchelConj (l1HalfSqNorm lam) (A.adjoint y) - ⟪b, y⟫_ℝ) -
          (fenchelConj (l1HalfSqNorm lam) (A.adjoint yBar) - ⟪b, yBar⟫_ℝ) :=
    fun k ↦ hbad (k + 1) (by positivity)
  choose y hy_mem hy_lt using hbadNat
  by_cases hsub : ∃ R : ℝ, ∃ᶠ k in atTop, ‖y k‖ ≤ R
  · exact false_of_signCell_bounded_subseq A hb hlam hyBar σ y hy_mem hy_lt hsub
  · push Not at hsub; exact false_of_signCell_unbounded A b hlam yBar σ y hy_mem hy_lt hsub

/-- **Lemma `lemmore1`** (`N-LBreI.tex:827–834`, Schöpfer–Lorenz Lemma 3.1): if `b ∈ Set.range A`
and `0 < lam`, then for `x̄ = bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)` (the unique
minimizer of `ω(x) = λ‖x‖₁ + (1/2)‖x‖₂²` subject to `Ax = b`), there exists `τ > 0` such that
`D_ω^{x*}(x̄, x) ≤ τ * ‖Ax - b‖²` for all `x` and all `x* ∈ ∂ω(x) ∩ R(A†)`. -/
theorem lemmore1 {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : EuclideanSpace ℝ ι →L[ℝ] F) (b : F)
    (hb : b ∈ Set.range A) {lam : ℝ} (hlam : 0 < lam) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ x xStar : EuclideanSpace ℝ ι,
        xStar ∈ bregmanSubdiff (l1HalfSqNorm lam) x → xStar ∈ Set.range A.adjoint →
          bregmanDist (l1HalfSqNorm lam) xStar
              (bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)) x ≤
            τ * ‖A x - b‖ ^ 2 := by
  classical
  obtain ⟨yBar, hyBar⟩ := exists_dual_witness_bilevelSol_l1HalfSqNorm A hb hlam
  let xBar := bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b)
  have hxBar_eq : A xBar = b := (bilevelSol_leastSquaresObj_of_mem_range hb hlam.le).1
  let K : Submodule ℝ F := LinearMap.ker (A.adjoint : F →ₗ[ℝ] EuclideanSpace ℝ ι)
  choose τ_fn hτ_pos hτ_bound using fun σ : ι → Fin 3 ↦
    exists_cell_bound_l1HalfSqNorm A hb hlam hyBar σ
  let σ₀ : ι → Fin 3 := fun _ ↦ 0
  let τ : ℝ := (Finset.univ : Finset (ι → Fin 3)).sup' Finset.univ_nonempty τ_fn
  refine ⟨τ, lt_of_lt_of_le (hτ_pos σ₀) (Finset.le_sup' τ_fn (Finset.mem_univ σ₀)), ?_⟩
  intro x xStar hx_sub ⟨w, hw⟩
  obtain ⟨y₁, hy₁, y, hy_orth, hsum⟩ := K.exists_add_mem_mem_orthogonal w
  have hy_eq : A.adjoint y = xStar := by
    rw [← hw, hsum, map_add, show A.adjoint y₁ = 0 from LinearMap.mem_ker.mp hy₁, zero_add]
  let σ : ι → Fin 3 := fun j ↦
    if lam ≤ (A.adjoint y) j then 0 else if (A.adjoint y) j ≤ -lam then 2 else 1
  have hy_cell : y ∈ signCell A lam σ := by
    refine ⟨hy_orth, fun j ↦ ?_⟩; dsimp only [σ]; split_ifs with hge hle
    · exact ⟨fun _ ↦ hge, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ hle⟩
    · exact ⟨fun h ↦ absurd h (by decide),
        fun _ ↦ abs_le.mpr ⟨(not_le.mp hle).le, (not_le.mp hge).le⟩,
        fun h ↦ absurd h (by decide)⟩
  have hx_soft : x = EuclideanSpace.softThreshold lam (A.adjoint y) := by
    rw [hy_eq]; exact (mem_bregmanSubdiff_l1HalfSqNorm_iff hlam.le).mp hx_sub
  have hdual := bregmanDist_eq_dual_obj_sub A b hlam.le hyBar hxBar_eq y
  have hbound := hτ_bound σ y hy_cell
  rw [← hx_soft, hy_eq] at hdual hbound; rw [← hdual] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' τ_fn (Finset.mem_univ σ)) (sq_nonneg _))

end LemmaMore1

/-! ### Least-Squares Quadratic Growth and Repaired Corollary `coro002` -/

section LeastSquaresLinearRate

/-- **Quadratic growth of least squares (`N-LBreI.tex:857`)**: in finite dimensions,
`leastSquaresObj A b` always satisfies `HasQuadraticGrowth (leastSquaresObj A b) η` for some
`η > 0`. -/
theorem exists_hasQuadraticGrowth_leastSquaresObj {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (b : F) :
    ∃ η : ℝ, HasQuadraticGrowth (leastSquaresObj A b) η := by
  let K : Submodule ℝ E := LinearMap.ker (A : E →ₗ[ℝ] F)
  let T : ↥Kᗮ →ₗ[ℝ] F := (A : E →ₗ[ℝ] F).comp Kᗮ.subtype
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro w hw
    exact Subtype.ext (inner_self_eq_zero.mp (w.2 _ (LinearMap.mem_ker.mpr hw)))
  obtain ⟨C₀, -, hanti⟩ := T.exists_antilipschitzWith hker
  let C : ℝ := max (C₀ : ℝ) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := 1 / C ^ 2
  refine ⟨η, by positivity, fun x ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_optSet_leastSquaresObj A b
  have hnorm_eq : A.adjoint (A x₀ - b) = 0 :=
    (mem_optSet_leastSquaresObj_iff_adjoint A b x₀).mp hx₀
  obtain ⟨u, hu, w, hw, hsum⟩ := K.exists_add_mem_mem_orthogonal (x - x₀)
  have hu0 : A u = 0 := LinearMap.mem_ker.mp hu
  have hz_mem : x₀ + u ∈ optSet (leastSquaresObj A b) := by
    rw [mem_optSet_leastSquaresObj_iff_adjoint, map_add, hu0, add_zero]; exact hnorm_eq
  have hdist_le : Metric.infDist x (optSet (leastSquaresObj A b)) ≤ ‖w‖ :=
    (Metric.infDist_le_dist_of_mem hz_mem).trans_eq (by
      rw [dist_eq_norm, show x - (x₀ + u) = w by rw [sub_add_eq_sub_sub, hsum]; abel])
  have hw_bound : ‖w‖ ≤ C * ‖A w‖ := by
    have h1 := ZeroHomClass.bound_of_antilipschitz T hanti ⟨w, hw⟩
    rw [← Submodule.norm_coe] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hAw : A w = A x - A x₀ := by
    have h2 : A (x - x₀) = A u + A w := by rw [hsum, map_add]
    rw [map_sub, hu0, zero_add] at h2; exact h2.symm
  have hinf_le : Metric.infDist x (optSet (leastSquaresObj A b)) ≤ C * ‖A x - A x₀‖ :=
    hdist_le.trans (hw_bound.trans_eq (by rw [hAw]))
  have hinf_sq : Metric.infDist x (optSet (leastSquaresObj A b)) ^ 2 ≤
      C ^ 2 * ‖A x - A x₀‖ ^ 2 := by
    have := mul_self_le_mul_self Metric.infDist_nonneg hinf_le; nlinarith
  have horth : ⟪A x - A x₀, A x₀ - b⟫_ℝ = 0 := by
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, hnorm_eq, inner_zero_right]
  have hpyth : ‖A x - b‖ ^ 2 = ‖A x - A x₀‖ ^ 2 + ‖A x₀ - b‖ ^ 2 := by
    rw [show A x - b = (A x - A x₀) + (A x₀ - b) by abel, norm_add_sq_real, horth]; ring
  rw [optVal_eq_of_mem_optSet hx₀, leastSquaresObj_apply, leastSquaresObj_apply, hpyth]
  have hmul := mul_le_mul_of_nonneg_left hinf_sq (by positivity : 0 ≤ η / 2)
  have hcancel : η / 2 * (C ^ 2 * ‖A x - A x₀‖ ^ 2) = (1 / 2 : ℝ) * ‖A x - A x₀‖ ^ 2 := by
    dsimp only [η]; field_simp [hC_pos.ne']
  linarith

private lemma range_adjoint_subset_range_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →L[ℝ] F) :
    Set.range A.adjoint ⊆ Set.range (A.adjoint.comp A).adjoint := by
  rintro xStar ⟨y, rfl⟩
  let R : Submodule ℝ F := LinearMap.range (A : E →ₗ[ℝ] F)
  have hR_orth : Rᗮ = LinearMap.ker (A.adjoint : F →ₗ[ℝ] E) := by
    ext v; simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      R, LinearMap.mem_range]
    exact ⟨fun hv ↦ inner_self_eq_zero.mp (by
        rw [ContinuousLinearMap.adjoint_inner_right]; exact hv _ ⟨A.adjoint v, rfl⟩),
      fun hv _ ⟨z, hz⟩ ↦ by
        rw [← hz, ← ContinuousLinearMap.adjoint_inner_right, hv, inner_zero_right]⟩
  obtain ⟨y₂, ⟨z, hz⟩, y₁, hy₁_orth, hsum⟩ := R.exists_add_mem_mem_orthogonal y
  have hy₁_ker : A.adjoint y₁ = 0 := LinearMap.mem_ker.mp (hR_orth ▸ hy₁_orth)
  refine ⟨z, ?_⟩
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply, show A z = y₂ from hz,
    ← add_zero (A.adjoint y₂), ← hy₁_ker, ← map_add, hsum]

/-- **Range-restricted Bregman distance growth (`N-LBreI.tex:837, 847–860`)**: for `0 < lam`,
nonzero `A : EuclideanSpace ℝ ι →L[ℝ] F`, and `HasQuadraticGrowth (leastSquaresObj A b) η`,
`leastSquaresObj A b` satisfies `HasBregmanGrowthOn (l1HalfSqNorm lam) (leastSquaresObj A b)
(Set.range A.adjoint) (η / (2 * τ * ‖A ∘ A†‖^2))` for some `τ > 0`. -/
theorem hasBregmanGrowthOn_leastSquaresObj_range_adjoint {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : EuclideanSpace ℝ ι →L[ℝ] F} (hAne : A ≠ 0) (b : F) {lam η : ℝ} (hlam : 0 < lam)
    (hqg : HasQuadraticGrowth (leastSquaresObj A b) η) :
    ∃ τ : ℝ, 0 < τ ∧
      HasBregmanGrowthOn (l1HalfSqNorm lam) (leastSquaresObj A b) (Set.range A.adjoint)
        (η / (2 * τ * ‖A.comp A.adjoint‖ ^ 2)) := by
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.adjoint.comp A
  let c : EuclideanSpace ℝ ι := A.adjoint b
  obtain ⟨x₀, hx₀⟩ := nonempty_optSet_leastSquaresObj A b
  have hc_range : c ∈ Set.range B := by
    refine ⟨x₀, ?_⟩; have h0 := (mem_optSet_leastSquaresObj_iff_adjoint A b x₀).mp hx₀
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  have hopt_eq : optSet (leastSquaresObj B c) = optSet (leastSquaresObj A b) := by
    rw [optSet_leastSquaresObj_eq_of_mem_range hc_range]
    ext z; rw [mem_optSet_leastSquaresObj_iff_adjoint]
    simp [B, c, ContinuousLinearMap.comp_apply, map_sub, sub_eq_zero]
  have hbi_eq : bilevelSol (l1HalfSqNorm lam) (leastSquaresObj B c) =
      bilevelSol (l1HalfSqNorm lam) (leastSquaresObj A b) := by
    refine (eq_bilevelSol_iff zero_lt_one (strongConvexOn_l1HalfSqNorm hlam.le)
      (convexOn_leastSquaresObj A b) ⟨x₀, hx₀⟩).mpr ?_
    simpa only [isBilevelSol_iff, hopt_eq] using bilevelSol_spec zero_lt_one
      (strongConvexOn_l1HalfSqNorm hlam.le) (convexOn_leastSquaresObj B c) ⟨x₀, hopt_eq ▸ hx₀⟩
  obtain ⟨τ, hτ, hEB⟩ := lemmore1 B c hc_range hlam
  rw [hbi_eq] at hEB
  let L : ℝ := ‖A.comp A.adjoint‖
  have hL : 0 < L := norm_comp_adjoint_pos_of_ne_zero hAne
  have hη : 0 < η := hqg.pos
  refine ⟨τ, hτ, by positivity, fun x xStar hx_sub hx_range ↦ ?_⟩
  have hxBar_opt := bilevelSol_mem_optSet zero_lt_one (strongConvexOn_l1HalfSqNorm hlam.le)
    (convexOn_leastSquaresObj A b) ⟨x₀, hx₀⟩
  have hinf_le := infBregmanDist_le (l1HalfSqNorm lam) hx_sub hxBar_opt
  have hEB_x := hEB x xStar hx_sub (range_adjoint_subset_range_adjoint_comp_self A hx_range)
  have hgrad_eq : B x - c = gradient (leastSquaresObj A b) x := by
    rw [gradient_leastSquaresObj]; simp [B, c, map_sub]
  have hLip := isGradientLipschitz_leastSquaresObj hAne b
  obtain ⟨xHat, hxHat_opt, hxHat_dist⟩ :=
    (isClosed_optSet (differentiable_leastSquaresObj A b).continuous).exists_infDist_eq_dist
      ⟨x₀, hx₀⟩ x
  have hgrad_hat : gradient (leastSquaresObj A b) xHat = 0 :=
    (mem_optSet_iff_gradient_eq_zero_of_isGradientLipschitz
      (convexOn_leastSquaresObj A b) hLip xHat).mp hxHat_opt
  have hgrad_le : ‖B x - c‖ ≤ L * Metric.infDist x (optSet (leastSquaresObj A b)) := by
    rw [hgrad_eq, hxHat_dist, dist_eq_norm]
    simpa only [hgrad_hat, sub_zero] using hLip.hasLipschitzGrad.lipschitz x xHat
  have hgrad_sq :
      ‖B x - c‖ ^ 2 ≤ L ^ 2 * Metric.infDist x (optSet (leastSquaresObj A b)) ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hgrad_le; nlinarith
  have h1 : ‖B x - c‖ ^ 2 ≤
      2 * L ^ 2 / η * (leastSquaresObj A b x - optVal (leastSquaresObj A b)) := by
    have hm := mul_le_mul_of_nonneg_left (hqg.bound x) (by positivity : 0 ≤ 2 * L ^ 2 / η)
    have hcoef : 2 * L ^ 2 / η * (η / 2 * Metric.infDist x (optSet (leastSquaresObj A b)) ^ 2) =
        L ^ 2 * Metric.infDist x (optSet (leastSquaresObj A b)) ^ 2 := by field_simp [hη.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (hinf_le.trans (hEB_x.trans (mul_le_mul_of_nonneg_left h1 hτ.le)))
    (by positivity : 0 ≤ η / (2 * τ * L ^ 2))
  have hcancel : η / (2 * τ * L ^ 2) * (τ * (2 * L ^ 2 / η *
      (leastSquaresObj A b x - optVal (leastSquaresObj A b)))) =
      leastSquaresObj A b x - optVal (leastSquaresObj A b) := by
    field_simp [hη.ne', hτ.ne', hL.ne']
  linarith

/-- **Repaired Corollary `coro002`** (general form, without the unneeded `A.adjoint b ≠ 0`
hypothesis): under `0 < lam`, nonzero `A : EuclideanSpace ℝ ι →L[ℝ] F`, `IsLBreISeq A b lam t x
xStar`, and either exact dual steps `\eqref{dual001}` or constant step `1 / ‖A ∘ A†‖`, `x_k`
converges linearly in Bregman distance to `optSet (leastSquaresObj A b)` with `μ = 1`, and
`Metric.infDist (x k) (optSet (leastSquaresObj A b)) → 0`. -/
theorem coro002_general {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : EuclideanSpace ℝ ι →L[ℝ] F}
    (hAne : A ≠ 0) (b : F) {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    {x xStar : ℕ → EuclideanSpace ℝ ι} (hseq : IsLBreISeq A b lam t x xStar)
    (hstep :
      (∀ k : ℕ,
        IsDualSol (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b)
          (x k) (xStar k) (t k)) ∨
        (∀ k : ℕ, t k = 1 / ‖A.comp A.adjoint‖)) :
    ∃ τ η : ℝ, 0 < τ ∧ 0 < η ∧ HasQuadraticGrowth (leastSquaresObj A b) η ∧
      HasBregmanGrowthOn (l1HalfSqNorm lam) (leastSquaresObj A b) (Set.range A.adjoint)
        (η / (2 * τ * ‖A.comp A.adjoint‖ ^ 2)) ∧
      (∀ k : ℕ,
        infBregmanDist (l1HalfSqNorm lam) (optSet (leastSquaresObj A b)) (x k) (xStar k) ≤
          (1 - (η / (4 * τ * ‖A.comp A.adjoint‖ ^ 3)) ^ 2) ^ k *
            infBregmanDist (l1HalfSqNorm lam) (optSet (leastSquaresObj A b)) (x 0) (xStar 0)) ∧
      Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (optSet (leastSquaresObj A b))) atTop (𝓝 0) := by
  obtain ⟨η, hqg⟩ := exists_hasQuadraticGrowth_leastSquaresObj A b
  obtain ⟨τ, hτ, hbg⟩ := hasBregmanGrowthOn_leastSquaresObj_range_adjoint hAne b hlam hqg
  obtain ⟨-, -, hcp⟩ := (isLBreISeq_iff_isCutProjectSeq hlam.le).mp hseq
  have hstep' : ∀ k : ℕ,
      IsDualSol (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b)
        (x k) (xStar k) (t k) ∨ t k = (1 : ℝ) / ‖A.comp A.adjoint‖ :=
    fun k ↦ hstep.elim (fun hd ↦ Or.inl (hd k)) (fun hc ↦ Or.inr (hc k))
  have hL := isGradientLipschitz_leastSquaresObj hAne b
  have hne := nonempty_optSet_leastSquaresObj A b
  have hrate_eq : (1 : ℝ) * (η / (2 * τ * ‖A.comp A.adjoint‖ ^ 2)) /
      (2 * ‖A.comp A.adjoint‖) = η / (4 * τ * ‖A.comp A.adjoint‖ ^ 3) := by
    have hLpos := hL.pos; field_simp [hLpos.ne', hτ.ne']; ring
  refine ⟨τ, η, hτ, hqg.pos, hqg, hbg, fun k ↦ ?_, ?_⟩
  · have hlin := linconv_of_hasBregmanGrowthOn zero_lt_one (strongConvexOn_l1HalfSqNorm hlam.le)
      (convexOn_leastSquaresObj A b) hL hne hcp hstep' hbg hseq.mem_range_adjoint k
    rwa [hrate_eq] at hlin
  · exact tendsto_infDist_optSet_of_trajectory_bregmanGrowth zero_lt_one
      (strongConvexOn_l1HalfSqNorm hlam.le) (convexOn_leastSquaresObj A b) hL hne hcp hstep'
      hbg.pos (fun k ↦ hbg.bound (mem_bregmanSubdiff_of_isCutProjectSeq zero_lt_one
        (strongConvexOn_l1HalfSqNorm hlam.le) hcp k) (hseq.mem_range_adjoint k))

/-- **Corollary `coro002`** (`N-LBreI.tex:836–862`, `\eqref{linconv}` verbatim with
`_hab : A† b ≠ 0`): linear convergence in infimal Bregman distance (`\eqref{linconv}`,
`μ = 1`, `x₀ = x*₀ = 0`) and `Metric.infDist (x k) (optSet (leastSquaresObj A b)) → 0`. -/
theorem coro002 {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : EuclideanSpace ℝ ι →L[ℝ] F}
    (hAne : A ≠ 0) (b : F) (_hab : A.adjoint b ≠ 0) {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    {x xStar : ℕ → EuclideanSpace ℝ ι} (hseq : IsLBreISeq A b lam t x xStar)
    (hstep :
      (∀ k : ℕ,
        IsDualSol (l1HalfSqNorm lam) ‖A.comp A.adjoint‖ (leastSquaresObj A b)
          (x k) (xStar k) (t k)) ∨
        (∀ k : ℕ, t k = 1 / ‖A.comp A.adjoint‖)) :
    ∃ τ η : ℝ, 0 < τ ∧ 0 < η ∧ HasQuadraticGrowth (leastSquaresObj A b) η ∧
      HasBregmanGrowthOn (l1HalfSqNorm lam) (leastSquaresObj A b) (Set.range A.adjoint)
        (η / (2 * τ * ‖A.comp A.adjoint‖ ^ 2)) ∧
      (∀ k : ℕ,
        infBregmanDist (l1HalfSqNorm lam) (optSet (leastSquaresObj A b)) (x k) (xStar k) ≤
          (1 - (η / (4 * τ * ‖A.comp A.adjoint‖ ^ 3)) ^ 2) ^ k *
            infBregmanDist (l1HalfSqNorm lam) (optSet (leastSquaresObj A b)) 0 0) ∧
      Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (optSet (leastSquaresObj A b))) atTop (𝓝 0) := by
  obtain ⟨τ, η, hτ, hη, hqg, hbg, hlin, htend⟩ := coro002_general hAne b hlam hseq hstep
  exact ⟨τ, η, hτ, hη, hqg, hbg, fun k ↦ by
    simpa only [hseq.init_primal, hseq.init_dual] using hlin k, htend⟩

end LeastSquaresLinearRate

/-! ### Elastic-Net Split Feasibility Specialization (`\eqref{Lbi01}`, `\eqref{iter11}`) -/

section SplitFeasibilityLBreI

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Linearized Bregman iteration `\eqref{Lbi01}` / `\eqref{iter11}` (`N-LBreI.tex:668–675,
985–992`) for single-set split feasibility with `ω = l1HalfSqNorm lam`, initialized at
`x 0 = 0`, `x* 0 = 0`:
`x_{k+1} = S_λ(x*_k - t_k • A† (A x_k - P_Q(A x_k)))`,
`x*_{k+1} = x*_k - t_k • A† (A x_k - P_Q(A x_k))`. -/
@[expose] noncomputable def IsSplitFeasLBreISeq [CompleteSpace F] (Q : Set F)
    (A : EuclideanSpace ℝ ι →L[ℝ] F) (lam : ℝ) (t : ℕ → ℝ)
    (x xStar : ℕ → EuclideanSpace ℝ ι) : Prop :=
  x 0 = 0 ∧ xStar 0 = 0 ∧
    ∀ k : ℕ,
      x (k + 1) =
          EuclideanSpace.softThreshold lam
            (xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k)))) ∧
        xStar (k + 1) =
          xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k)))

/-- Definitional unfolding of `IsSplitFeasLBreISeq`. -/
theorem isSplitFeasLBreISeq_def [CompleteSpace F] (Q : Set F) (A : EuclideanSpace ℝ ι →L[ℝ] F)
    (lam : ℝ) (t : ℕ → ℝ) (x xStar : ℕ → EuclideanSpace ℝ ι) :
    IsSplitFeasLBreISeq Q A lam t x xStar =
      (x 0 = 0 ∧ xStar 0 = 0 ∧
        ∀ k : ℕ,
          x (k + 1) =
              EuclideanSpace.softThreshold lam
                (xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k)))) ∧
            xStar (k + 1) =
              xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k)))) := rfl

/-- Characterization of `IsSplitFeasLBreISeq`. -/
@[simp, grind =]
theorem isSplitFeasLBreISeq_iff [CompleteSpace F] {Q : Set F} {A : EuclideanSpace ℝ ι →L[ℝ] F}
    {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι} :
    IsSplitFeasLBreISeq Q A lam t x xStar ↔
      x 0 = 0 ∧ xStar 0 = 0 ∧
        ∀ k : ℕ,
          x (k + 1) =
              EuclideanSpace.softThreshold lam
                (xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k)))) ∧
            xStar (k + 1) =
              xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k))) := Iff.rfl

/-- Initial primal iterate `x 0 = 0` from `IsSplitFeasLBreISeq`. -/
theorem IsSplitFeasLBreISeq.init_primal [CompleteSpace F] {Q : Set F}
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsSplitFeasLBreISeq Q A lam t x xStar) : x 0 = 0 := h.1

/-- Initial dual iterate `xStar 0 = 0` from `IsSplitFeasLBreISeq`. -/
theorem IsSplitFeasLBreISeq.init_dual [CompleteSpace F] {Q : Set F}
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsSplitFeasLBreISeq Q A lam t x xStar) : xStar 0 = 0 := h.2.1

/-- Primal update equation from `IsSplitFeasLBreISeq`. -/
theorem IsSplitFeasLBreISeq.step_primal [CompleteSpace F] {Q : Set F}
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsSplitFeasLBreISeq Q A lam t x xStar) (k : ℕ) :
    x (k + 1) =
      EuclideanSpace.softThreshold lam
        (xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k)))) :=
  (h.2.2 k).1

/-- Dual update equation from `IsSplitFeasLBreISeq`. -/
theorem IsSplitFeasLBreISeq.step_dual [CompleteSpace F] {Q : Set F}
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsSplitFeasLBreISeq Q A lam t x xStar) (k : ℕ) :
    xStar (k + 1) =
      xStar k - t k • A.adjoint (A (x k) - Optimization.metricProj Q (A (x k))) :=
  (h.2.2 k).2

/-- Primal–dual soft-thresholding link `x (k + 1) = S_λ(xStar (k + 1))` from
`IsSplitFeasLBreISeq`. -/
theorem IsSplitFeasLBreISeq.step_primal_eq_softThreshold [CompleteSpace F] {Q : Set F}
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsSplitFeasLBreISeq Q A lam t x xStar) (k : ℕ) :
    x (k + 1) = EuclideanSpace.softThreshold lam (xStar (k + 1)) := by
  rw [h.step_primal k, h.step_dual k]

/-- Along any `IsSplitFeasLBreISeq` with `0 ≤ lam`, `xStar k ∈ ∂(l1HalfSqNorm lam)(x k)`. -/
theorem IsSplitFeasLBreISeq.mem_bregmanSubdiff [CompleteSpace F] {Q : Set F}
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ → ℝ}
    {x xStar : ℕ → EuclideanSpace ℝ ι} (h : IsSplitFeasLBreISeq Q A lam t x xStar) (k : ℕ) :
    xStar k ∈ bregmanSubdiff (l1HalfSqNorm lam) (x k) := by
  cases k with
  | zero => rw [h.init_primal, h.init_dual]; exact zero_mem_bregmanSubdiff_l1HalfSqNorm hlam
  | succ k =>
    exact mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold hlam
      (h.step_primal_eq_softThreshold k)

/-- Along any `IsSplitFeasLBreISeq`, every dual iterate lies in `Set.range A.adjoint`. -/
theorem IsSplitFeasLBreISeq.mem_range_adjoint [CompleteSpace F] {Q : Set F}
    {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ} {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι}
    (h : IsSplitFeasLBreISeq Q A lam t x xStar) (k : ℕ) : xStar k ∈ Set.range A.adjoint := by
  induction k with
  | zero => exact ⟨0, by rw [h.init_dual, map_zero]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w - t k • (A (x k) - Optimization.metricProj Q (A (x k))), ?_⟩
    rw [map_sub, map_smul, hw, h.step_dual k]

/-- Exact equivalence between `\eqref{Lbi01}` (`IsSplitFeasLBreISeq`) and Algorithm `\ref{ITS}`
(`IsCutProjectSeq`) for `ω = l1HalfSqNorm lam` (`0 ≤ lam`) and `f = splitFeasSingleObj Q A`
initialized at `x 0 = 0`, `xStar 0 = 0` (`N-LBreI.tex:674–675`). -/
theorem isSplitFeasLBreISeq_iff_isCutProjectSeq [CompleteSpace F] {Q : Set F} (hneQ : Q.Nonempty)
    (hclosedQ : IsClosed Q) (hconvQ : Convex ℝ Q) {A : EuclideanSpace ℝ ι →L[ℝ] F} {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℕ → ℝ} {x xStar : ℕ → EuclideanSpace ℝ ι} :
    IsSplitFeasLBreISeq Q A lam t x xStar ↔
      x 0 = 0 ∧ xStar 0 = 0 ∧
        IsCutProjectSeq (l1HalfSqNorm lam) (splitFeasSingleObj Q A) t x xStar := by
  rw [isSplitFeasLBreISeq_iff, isCutProjectSeq_iff]
  refine ⟨fun ⟨hx0, hxs0, hstep⟩ ↦ ⟨hx0, hxs0, ?_, fun k ↦ ?_⟩,
      fun ⟨hx0, hxs0, _, hstep⟩ ↦ ⟨hx0, hxs0, fun k ↦ ?_⟩⟩
  · rw [hx0, hxs0]; exact zero_mem_bregmanSubdiff_l1HalfSqNorm hlam
  · rcases hstep k with ⟨h1, h2⟩
    rw [gradient_splitFeasSingleObj hneQ hclosedQ hconvQ A,
      gradient_fenchelConj_l1HalfSqNorm hlam]; exact ⟨h1, h2⟩
  · rcases hstep k with ⟨h1, h2⟩
    rw [gradient_splitFeasSingleObj hneQ hclosedQ hconvQ A] at h1 h2
    rw [gradient_fenchelConj_l1HalfSqNorm hlam] at h1; exact ⟨h1, h2⟩

/-- Feasible-point convergence of `\eqref{Lbi01}` (`N-LBreI.tex:674–675`). -/
theorem convinner_splitFeasLBreISeq [CompleteSpace F] {Q : Set F} (hneQ : Q.Nonempty)
    (hclosedQ : IsClosed Q) (hconvQ : Convex ℝ Q) {A : EuclideanSpace ℝ ι →L[ℝ] F} (hA : A ≠ 0)
    (hfeas : (A ⁻¹' Q).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ → ℝ}
    {x xStar : ℕ → EuclideanSpace ℝ ι} (hseq : IsSplitFeasLBreISeq Q A lam t x xStar)
    (hstep :
      IsExactDualStepSeq (l1HalfSqNorm lam) (‖A‖ ^ 2) (splitFeasSingleObj Q A) t x xStar ∨
        ∃ c ∈ Set.Ioo 0 (2 / ‖A‖ ^ 2), ∀ k : ℕ, t k = c) :
    ∃ xLim : EuclideanSpace ℝ ι, A xLim ∈ Q ∧ Tendsto x atTop (𝓝 xLim) := by
  obtain ⟨-, -, hcp⟩ :=
    (isSplitFeasLBreISeq_iff_isCutProjectSeq hneQ hclosedQ hconvQ hlam).mp hseq
  exact convinner_splitFeasSingleObj zero_lt_one (strongConvexOn_l1HalfSqNorm hlam)
    hneQ hclosedQ hconvQ hA hfeas hcp (by simpa only [mul_one] using hstep)

/-- Monotonicity and sublinear objective convergence of `\eqref{Lbi01}` (`N-LBreI.tex:675`). -/
theorem thrate_splitFeasLBreISeq [CompleteSpace F] {Q : Set F} (hneQ : Q.Nonempty)
    (hclosedQ : IsClosed Q) (hconvQ : Convex ℝ Q) {A : EuclideanSpace ℝ ι →L[ℝ] F} (hA : A ≠ 0)
    (hfeas : (A ⁻¹' Q).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℕ → ℝ}
    {x xStar : ℕ → EuclideanSpace ℝ ι} (hseq : IsSplitFeasLBreISeq Q A lam t x xStar) :
    ((∀ k : ℕ, t k ∈ Set.Ioc 0 (2 / ‖A‖ ^ 2)) →
        Antitone fun k : ℕ ↦ splitFeasSingleObj Q A (x k)) ∧
      ((∀ k : ℕ, t k ∈ Set.Ioc 0 (1 / ‖A‖ ^ 2)) → ∀ T : ℕ,
        splitFeasSingleObj Q A (x (T + 1)) ≤
          infBregmanDist (l1HalfSqNorm lam) (A ⁻¹' Q) 0 0 /
            ∑ k ∈ Finset.range (T + 1), t k) := by
  obtain ⟨hx0, hxs0, hcp⟩ :=
    (isSplitFeasLBreISeq_iff_isCutProjectSeq hneQ hclosedQ hconvQ hlam).mp hseq
  have hth := thrate_splitFeasSingleObj zero_lt_one (strongConvexOn_l1HalfSqNorm hlam)
    hneQ hclosedQ hconvQ hA hfeas hcp
  rw [hx0, hxs0] at hth
  exact ⟨by simpa only [mul_one] using hth.1, by simpa only [one_mul] using hth.2.1⟩

private lemma inner_fin2_rate (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

/-- **Negative answer for optimal-solution convergence of `\eqref{Lbi01}` (`N-LBreI.tex:675,
1007`)** initialized at `x 0 = 0`, `xStar 0 = 0` with `ω = l1HalfSqNorm 1`, `A = id`
(surjective!), `Q = {y | y 0 ≤ 9 / 5 ∧ 10 ≤ y 0 + 2 * y 1}`, and `t _ = 1`: `IsSplitFeasLBreISeq`
converges to `!₂[7 / 5, 43 / 10] ∈ optSet f`, whereas
`bilevelSol (l1HalfSqNorm 1) f = !₂[8 / 5, 21 / 5]`. -/
theorem exists_surjective_splitFeasLBreISeq_not_tendsto_bilevelSol :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let Q : Set E := {y | y 0 ≤ 9 / 5 ∧ 10 ≤ y 0 + 2 * y 1}
    let f : E → ℝ := splitFeasSingleObj Q A
    let t : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → E := fun k ↦
      if k = 0 then 0 else if k = 1 then !₂[4 / 5, 31 / 10] else !₂[7 / 5, 43 / 10]
    let xStar : ℕ → E := fun k ↦
      if k = 0 then 0 else if k = 1 then !₂[9 / 5, 41 / 10] else !₂[12 / 5, 53 / 10]
    let xLim : E := !₂[7 / 5, 43 / 10]
    Function.Surjective A ∧ A ≠ 0 ∧ Q.Nonempty ∧ IsClosed Q ∧ Convex ℝ Q ∧
      (A ⁻¹' Q).Nonempty ∧ IsSplitFeasLBreISeq Q A 1 t x xStar ∧
      (∀ k : ℕ, t k ∈ Set.Ioo 0 (2 / ‖A‖ ^ 2)) ∧
      xLim ∈ optSet f ∧ Tendsto x atTop (𝓝 xLim) ∧
      bilevelSol (l1HalfSqNorm 1) f = !₂[8 / 5, 21 / 5] ∧
      xLim ≠ bilevelSol (l1HalfSqNorm 1) f ∧
      ¬ Tendsto x atTop (𝓝 (bilevelSol (l1HalfSqNorm 1) f)) := by
  intro E A Q f t x xStar xLim
  have hAne : A ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun v : E ↦ v 0) (by rw [h0, zero_apply] : A (!₂[(1 : ℝ), 0]) = 0)
    norm_num [A] at hc
  have hxLim_mem : xLim ∈ Q := by
    change (7 / 5 : ℝ) ≤ 9 / 5 ∧ 10 ≤ 7 / 5 + 2 * (43 / 10); norm_num
  have hQne : Q.Nonempty := ⟨xLim, hxLim_mem⟩
  have hQcl : IsClosed Q :=
    (isClosed_le ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)) continuous_const).inter
      (isClosed_le continuous_const (((continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 _)).add (continuous_const.mul
        ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))))
  have hQconv : Convex ℝ Q := fun u hu v hv a b ha hb hab ↦ ⟨by
    change a * u 0 + b * v 0 ≤ 9 / 5; nlinarith [hu.1, hv.1], by
    change 10 ≤ (a * u 0 + b * v 0) + 2 * (a * u 1 + b * v 1); nlinarith [hu.2, hv.2]⟩
  have hopt_eq : optSet f = Q := by
    simpa [f, A, preimage_id] using
      optSet_splitFeasSingleObj_eq_preimage hQne hQcl (A := A) ⟨xLim, hxLim_mem⟩
  have hproj0 : Optimization.metricProj Q (0 : E) = !₂[9 / 5, 41 / 10] := by
    symm; rw [Optimization.eq_metricProj_iff hQne hQcl hQconv]
    refine ⟨by change (9 / 5 : ℝ) ≤ 9 / 5 ∧ 10 ≤ 9 / 5 + 2 * (41 / 10); norm_num, fun z hz ↦ ?_⟩
    rw [inner_fin2_rate]; change (0 - 9 / 5) * (z 0 - 9 / 5) + (0 - 41 / 10) * (z 1 - 41 / 10) ≤ 0
    linarith [hz.1, hz.2]
  have hproj1 : Optimization.metricProj Q (!₂[(4 / 5 : ℝ), 31 / 10]) = xLim := by
    symm; rw [Optimization.eq_metricProj_iff hQne hQcl hQconv]
    refine ⟨hxLim_mem, fun z hz ↦ ?_⟩; rw [inner_fin2_rate]
    change (4 / 5 - 7 / 5) * (z 0 - 7 / 5) + (31 / 10 - 43 / 10) * (z 1 - 43 / 10) ≤ 0
    linarith [hz.2]
  have hsoft_ge {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
      EuclideanSpace.softThreshold 1 (!₂[a, b] : E) = !₂[a - 1, b - 1] := by
    ext i; rw [EuclideanSpace.softThreshold_apply]; fin_cases i
    · change Real.softThreshold 1 a = a - 1; exact Real.softThreshold_of_ge zero_le_one ha
    · change Real.softThreshold 1 b = b - 1; exact Real.softThreshold_of_ge zero_le_one hb
  have hseq : IsSplitFeasLBreISeq Q A 1 t x xStar := by
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    rcases k with _ | _ | k
    · have hd : xStar 1 =
          xStar 0 - t 0 • A.adjoint (A (x 0) - Optimization.metricProj Q (A (x 0))) := by
        simp only [A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          show t 0 = 1 from rfl, one_smul, show x 0 = 0 from rfl, hproj0, zero_sub, neg_neg,
          show xStar 0 = 0 from rfl, show xStar 1 = !₂[9 / 5, 41 / 10] from rfl]
      exact ⟨by rw [← hd, show xStar 1 = !₂[9 / 5, 41 / 10] from rfl,
        hsoft_ge (by norm_num) (by norm_num)]; ext i; fin_cases i <;> norm_num [x], hd⟩
    · have hd : xStar 2 =
          xStar 1 - t 1 • A.adjoint (A (x 1) - Optimization.metricProj Q (A (x 1))) := by
        simp only [A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          show t 1 = 1 from rfl, one_smul, show x 1 = !₂[4 / 5, 31 / 10] from rfl, hproj1,
          show xStar 1 = !₂[9 / 5, 41 / 10] from rfl, show xStar 2 = !₂[12 / 5, 53 / 10] from rfl]
        dsimp only [xLim]; ext i; fin_cases i
        · change (12 / 5 : ℝ) = 9 / 5 - (4 / 5 - 7 / 5); norm_num
        · change (53 / 10 : ℝ) = 41 / 10 - (31 / 10 - 43 / 10); norm_num
      exact ⟨by rw [← hd, show xStar 2 = !₂[12 / 5, 53 / 10] from rfl,
        hsoft_ge (by norm_num) (by norm_num)]; ext i; fin_cases i <;> norm_num [x], hd⟩
    · have hxk : x (k + 2) = xLim := by simp [x, xLim]
      have hd : xStar (k + 3) = xStar (k + 2) -
          t (k + 2) • A.adjoint (A (x (k + 2)) - Optimization.metricProj Q (A (x (k + 2)))) := by
        simp only [A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hxk,
          Optimization.metricProj_eq_self hxLim_mem, sub_self, map_zero, smul_zero, sub_zero]
        simp [xStar]
      exact ⟨by rw [← hd, show xStar (k + 3) = !₂[12 / 5, 53 / 10] from by simp [xStar],
        hsoft_ge (by norm_num) (by norm_num)]; ext i; fin_cases i <;> norm_num [x], hd⟩
  have hx_tend : Tendsto x atTop (𝓝 xLim) := (tendsto_add_atTop_iff_nat 2).mp (by simp [x, xLim])
  let xBar : E := !₂[8 / 5, 21 / 5]
  have hxBar_mem : xBar ∈ optSet f := by
    rw [hopt_eq]; change (8 / 5 : ℝ) ≤ 9 / 5 ∧ 10 ≤ 8 / 5 + 2 * (21 / 5); norm_num
  have hxBar_isMin : IsMinOn (l1HalfSqNorm 1) (optSet f) xBar := fun y hy ↦ by
    rw [hopt_eq] at hy
    have hxBar_sub : (!₂[(13 / 5 : ℝ), 26 / 5] : E) ∈ bregmanSubdiff (l1HalfSqNorm 1) xBar := by
      refine mem_bregmanSubdiff_l1HalfSqNorm_of_eq_softThreshold zero_le_one ?_
      rw [hsoft_ge (by norm_num) (by norm_num)]; ext i; fin_cases i <;> norm_num [xBar]
    have hinner : 0 ≤ ⟪(!₂[(13 / 5 : ℝ), 26 / 5] : E), y - xBar⟫_ℝ := by
      rw [inner_fin2_rate]; change 0 ≤ 13 / 5 * (y 0 - 8 / 5) + 26 / 5 * (y 1 - 21 / 5)
      linarith [hy.2]
    exact le_trans (le_add_of_nonneg_right hinner) (mem_bregmanSubdiff_iff.mp hxBar_sub y)
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_splitFeasSingleObj hQne hQcl hQconv A
  have hbilevel : bilevelSol (l1HalfSqNorm 1) f = xBar :=
    ((eq_bilevelSol_iff zero_lt_one (strongConvexOn_l1HalfSqNorm zero_le_one) hf_conv
      ⟨xLim, by rw [hopt_eq]; exact hxLim_mem⟩).mpr ⟨hxBar_mem, hxBar_isMin⟩).symm
  have hne_lim : xLim ≠ bilevelSol (l1HalfSqNorm 1) f := by
    rw [hbilevel]; intro heq
    have h0 : (7 / 5 : ℝ) = 8 / 5 := congr_arg (fun v : E ↦ v 0) heq; norm_num at h0
  exact ⟨Function.surjective_id, hAne, hQne, hQcl, hQconv, ⟨xLim, hxLim_mem⟩, hseq,
    fun _ ↦ by rw [show ‖A‖ = 1 from ContinuousLinearMap.norm_id]; norm_num [t],
    by rw [hopt_eq]; exact hxLim_mem, hx_tend, hbilevel, hne_lim,
    fun hbad ↦ hne_lim (tendsto_nhds_unique hx_tend hbad)⟩

end SplitFeasibilityLBreI

end Papers.arxiv_2404_09776

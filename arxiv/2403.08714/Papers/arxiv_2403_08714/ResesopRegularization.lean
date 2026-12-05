module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gesa Sarnighausen, Anne Wald, Alexander
   Meaney, "Dynamic computerized tomography using inexact models and motion estimation",
   arXiv:2403.08714 (v1), https://arxiv.org/abs/2403.08714v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_08714.ResesopKaczmarz

import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
import Mathlib.Topology.Instances.Matrix

/-!
# Finite Stopping, Continuity, Discrepancy Counterexample, and Regularization of RESESOP-Kaczmarz

This module formalizes the regularization and stopping-rule analysis of the semi-discrete
regularizing sequential subspace optimization (RESESOP-Kaczmarz) method over arbitrary real Hilbert
spaces under standard Lean axioms:

1. **Finite Morozov discrepancy stopping**: when `1 < τ_min ≤ τ j m`, `0 < err_min ≤ η j m * ρ +
   δ j m`, `n ∈ I n`, and `semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ` is nonempty under valid
   operator and data error bounds, `resesopIter` satisfies `IsStoppedAt` after finitely many steps
   (`exists_isStoppedAt_resesopIter`).
2. **Fixed-step continuous dependence**: as `(A_eta, g_delta, η, δ) → (A, g, 0, 0)` along any
   filter `l`, the perturbed iterates `resesopIter` converge strongly to `sesopKaczmarzIter` at
   every fixed step `n` under linear independence of active exact search directions (`k < n`), and
   propagate beyond any exact solution hit via Fejér monotonicity.
3. **Discrepancy counterexample to clipped-ball projection**: on `EuclideanSpace ℝ (Fin 2)`, when
   `f₀ ≠ 0` lies in `Metric.ball 0 ρ` and `semiDiscreteSolSet A g ∩ Metric.ball 0 ρ` is nonempty,
   the stopped RESESOP-Kaczmarz iterates converge to the unconstrained affine projection
   `P_{semiDiscreteSolSet A g}(f₀)`, which can lie strictly outside `Metric.closedBall 0 ρ` and
   differ from `P_{semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ}(f₀)`.
4. **Sharp repaired regularization theorem**: whenever `P_{semiDiscreteSolSet A g}(f₀) ∈
   Metric.closedBall 0 ρ` (which holds automatically for `f₀ = 0`), the stopped RESESOP-Kaczmarz
   iterates `resesopIter ... (fullStoppingIndex * J)` converge strongly to
   `P_{semiDiscreteSolSet A g}(f₀)`.

## Main declarations

- `Papers.arxiv_2403_08714.exists_isStoppedAt_resesopIter`,
  `Papers.arxiv_2403_08714.tendsto_resesopIter_sesopKaczmarzIter`,
  `Papers.arxiv_2403_08714.tendsto_resesopIter_sesopKaczmarzIter_of_mem_solSet`,
  `Papers.arxiv_2403_08714.planar_resesopKaczmarz_discrepancy_counterexample`,
  `Papers.arxiv_2403_08714.tendsto_resesopIter_stopped_of_proj_mem_closedBall`,
  `Papers.arxiv_2403_08714.tendsto_resesopIter_stopped_zero_init`,
  `Papers.arxiv_2403_08714.planar_resesopKaczmarz_regularization_witness`.

## Source correspondence

Anchored to `SWM_arxiv.tex`:

- Convergence and regularization of RESESOP-Kaczmarz (lines 1063–1077):
  `exists_isStoppedAt_resesopIter`, `tendsto_resesopIter_sesopKaczmarzIter`,
  `tendsto_resesopIter_sesopKaczmarzIter_of_mem_solSet`,
  `tendsto_resesopIter_stopped_of_proj_mem_closedBall`,
  `tendsto_resesopIter_stopped_zero_init`.

## Formalization Notes

In the third claim of the regularization theorem for RESESOP-Kaczmarz (lines 1073–1075 of
`SWM_arxiv.tex`, `arXiv:2403.08714v1`), the limit as `(η, δ) → (0, 0)` of the stopped iterate
`f_{r_*}^{η,δ}` is written as `P_{M_{A_{j,m} f = g_{j,m}} ∩ B_ρ(0)}(f_0)` for arbitrary
`f_0 ∈ B_ρ(0)`. When `f_0 ≠ 0`, the exact SESOP-Kaczmarz iterates converge to the unconstrained
affine-subspace projection `f^+ = P_{M_{A_{j,m} f = g_{j,m}}}(f_0)`, which need not remain inside
`closedBall 0 ρ` even when both `f_0 ∈ ball 0 ρ` and `M_{A_{j,m} f = g_{j,m}} ∩ ball 0 ρ ≠ ∅`.
This is certified on `EuclideanSpace ℝ (Fin 2)` by
`planar_resesopKaczmarz_discrepancy_counterexample`, and the sharp repaired statement (assuming
`P_M(f_0) ∈ closedBall 0 ρ`, which holds automatically for `f_0 = 0`) is proved in
`tendsto_resesopIter_stopped_of_proj_mem_closedBall` and `tendsto_resesopIter_stopped_zero_init`.
-/

public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2403_08714

section RegularizationAnalysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {J : ℕ} [NeZero J] {M : Type*} [Fintype M]
variable {Y : Fin J → M → Type*} [∀ j m, NormedAddCommGroup (Y j m)]
  [∀ j m, InnerProductSpace ℝ (Y j m)] [∀ j m, CompleteSpace (Y j m)]

/-- **Finite stopping of RESESOP-Kaczmarz**: when `1 < τ_min ≤ τ j m`, `0 < err_min ≤ η j m * ρ
+ δ j m`, `n ∈ I n`, and `semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ` is nonempty under valid
error bounds, the Morozov discrepancy stopping criterion `IsStoppedAt ... n_*` is attained at some
finite step `n_* : ℕ` (and hence also at `fullStoppingIndex * J`). -/
theorem exists_isStoppedAt_resesopIter
    {A A_eta : ∀ j m, X →L[ℝ] Y j m} {g g_delta : ∀ j m, Y j m}
    {τ η δ : Fin J → M → ℝ} {ρ : ℝ}
    (hA : ∀ j m, ‖A_eta j m - A j m‖ ≤ η j m) (hg : ∀ j m, ‖g_delta j m - g j m‖ ≤ δ j m)
    (hτ : ∃ τ_min > 1, ∀ j m, τ_min ≤ τ j m)
    (hη : ∀ j m, 0 ≤ η j m) (hδ : ∀ j m, 0 ≤ δ j m) (hρ : 0 ≤ ρ)
    (herr_pos : ∃ err_min > 0, ∀ j m, err_min ≤ η j m * ρ + δ j m)
    (hsol : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty)
    {I : ℕ → Finset ℕ} (hn_mem : ∀ n, n ∈ I n) (f₀ : X) :
    ∃ n_star, IsStoppedAt A_eta g_delta τ η δ ρ I f₀ n_star := by
  classical
  obtain ⟨τ_min, hτ_gt, hτ_le⟩ := hτ
  obtain ⟨err_min, herr_gt, herr_le⟩ := herr_pos
  obtain ⟨z₀, hz₀⟩ := hsol
  let f := resesopIter A_eta g_delta τ η δ ρ I f₀
  have hdec : ∀ n, ‖f (n + 1) - z₀‖ ^ 2 ≤ ‖f n - z₀‖ ^ 2 - ‖f (n + 1) - f n‖ ^ 2 := fun n ↦ by
    linarith [norm_resesopIter_succ_sub_sq_add_le τ hA hg hη I f₀ n hz₀]
  have hsum_diff : Summable fun n ↦ ‖f (n + 1) - f n‖ ^ 2 :=
    MonotoneEquation.summable_of_fejer_decrease (fun _ ↦ sq_nonneg _) hdec
  have hdiff_zero : Tendsto (fun n ↦ ‖f (n + 1) - f n‖) atTop (𝓝 0) := by
    have hsq := hsum_diff.tendsto_atTop_zero
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦
      Real.sqrt_sq (norm_nonneg _)
  let C_op : ℝ := 1 + ∑ j : Fin J, ∑ m : M, ‖A_eta j m‖ ^ 2
  have hC_pos : 0 < C_op := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let γ : ℝ := (1 - τ_min⁻¹) * err_min / Real.sqrt C_op
  have hγ_pos : 0 < γ := by
    have h1 : 0 < 1 - τ_min⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hτ_gt)
    exact div_pos (mul_pos h1 herr_gt) (Real.sqrt_pos.mpr hC_pos)
  have hstep_lb : ∀ n, (discrepancySet A_eta g_delta τ η δ ρ n (f n)).Nonempty →
      γ ≤ ‖f (n + 1) - f n‖ := fun n hne ↦ by
    obtain ⟨hproj, hle⟩ := le_norm_resesopIter_succ_sub hA hg
      (fun j m ↦ hτ_gt.le.trans (hτ_le j m)) hη hδ hρ ⟨z₀, hz₀⟩ f₀ (hn_mem n) hne
    set D := discrepancySet A_eta g_delta τ η δ ρ n (f n)
    set w := fun m : M ↦ resesopWeight A_eta g_delta τ η δ ρ I f₀ n m
    set u_n := resesopDir A_eta g_delta τ η δ ρ I f₀ n
    have hwn_le : ‖u_n‖ ≤ Real.sqrt C_op * Real.sqrt (∑ m ∈ D, ‖w m‖ ^ 2) := by
      have hu_sum : u_n = ∑ m ∈ D, (A_eta (modIdx J n) m).adjoint (w m) := by
        dsimp only [u_n]; rw [resesopDir_def]; symm
        refine Finset.sum_subset (Finset.subset_univ D) fun m _ hm ↦ ?_
        dsimp only [w]; rw [resesopWeight_of_notMem hm, map_zero]
      have hu_norm : ‖u_n‖ ≤ ∑ m ∈ D, ‖A_eta (modIdx J n) m‖ * ‖w m‖ := by
        rw [hu_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        have hadj : ‖(A_eta (modIdx J n) m).adjoint‖ = ‖A_eta (modIdx J n) m‖ :=
          ContinuousLinearMap.adjoint.norm_map _
        exact ((A_eta (modIdx J n) m).adjoint.le_opNorm _).trans (by rw [hadj])
      have hcs : (∑ m ∈ D, ‖A_eta (modIdx J n) m‖ * ‖w m‖) ^ 2 ≤
          (∑ m ∈ D, ‖A_eta (modIdx J n) m‖ ^ 2) * ∑ m ∈ D, ‖w m‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq D _ _
      have hA_le : ∑ m ∈ D, ‖A_eta (modIdx J n) m‖ ^ 2 ≤ C_op := by
        have h1 : ∑ m ∈ D, ‖A_eta (modIdx J n) m‖ ^ 2 ≤
            ∑ m : M, ‖A_eta (modIdx J n) m‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ ↦ sq_nonneg _
        have h2 : ∑ m : M, ‖A_eta (modIdx J n) m‖ ^ 2 ≤
            ∑ j' : Fin J, ∑ m : M, ‖A_eta j' m‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' ↦ ∑ m : M, ‖A_eta j' m‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (modIdx J n))
        dsimp only [C_op]; linarith
      have hprod : ‖u_n‖ ^ 2 ≤ C_op * ∑ m ∈ D, ‖w m‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2).trans <| hcs.trans <|
          mul_le_mul_of_nonneg_right hA_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact (Real.le_sqrt_of_sq_le hprod).trans_eq (Real.sqrt_mul hC_pos.le _)
    have hexcess_lb : (1 - τ_min⁻¹) * err_min * Real.sqrt (∑ m ∈ D, ‖w m‖ ^ 2) ≤
        ∑ m ∈ D, ‖w m‖ * (‖w m‖ - (δ (modIdx J n) m + η (modIdx J n) m * ρ)) := by
      have hτ_inv_le : τ_min⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hτ_gt).le
      have hterm : ∀ m ∈ D, (1 - τ_min⁻¹) * err_min * ‖w m‖ ≤
          ‖w m‖ * (‖w m‖ - (δ (modIdx J n) m + η (modIdx J n) m * ρ)) := fun m hm ↦ by
        have hm_lt : τ (modIdx J n) m * (η (modIdx J n) m * ρ + δ (modIdx J n) m) < ‖w m‖ := by
          dsimp only [w]; rw [resesopWeight_of_mem hm]; exact mem_discrepancySet_iff.mp hm
        have herr_m : err_min ≤ δ (modIdx J n) m + η (modIdx J n) m * ρ := by
          linarith [herr_le (modIdx J n) m]
        have hτ_m : τ_min ≤ τ (modIdx J n) m := hτ_le (modIdx J n) m
        have herr_nonneg : 0 ≤ η (modIdx J n) m * ρ + δ (modIdx J n) m :=
          add_nonneg (mul_nonneg (hη _ _) hρ) (hδ _ _)
        have hm_le : τ_min * (δ (modIdx J n) m + η (modIdx J n) m * ρ) ≤ ‖w m‖ := by
          nlinarith
        have h1 : δ (modIdx J n) m + η (modIdx J n) m * ρ ≤ τ_min⁻¹ * ‖w m‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < τ_min)]; linarith
        have h2 : (1 - τ_min⁻¹) * ‖w m‖ ≤ ‖w m‖ - (δ (modIdx J n) m + η (modIdx J n) m * ρ) := by
          linarith
        have herr_w : err_min ≤ ‖w m‖ := by nlinarith
        have h4 : (1 - τ_min⁻¹) * err_min ≤
            ‖w m‖ - (δ (modIdx J n) m + η (modIdx J n) m * ρ) :=
          (mul_le_mul_of_nonneg_left herr_w (sub_nonneg.mpr hτ_inv_le)).trans h2
        exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans_eq (by ring)
      have hsqrt_le : Real.sqrt (∑ m ∈ D, ‖w m‖ ^ 2) ≤ ∑ m ∈ D, ‖w m‖ := by
        refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      have hconst_pos : 0 ≤ (1 - τ_min⁻¹) * err_min :=
        mul_nonneg (sub_nonneg.mpr hτ_inv_le) herr_gt.le
      calc (1 - τ_min⁻¹) * err_min * Real.sqrt (∑ m ∈ D, ‖w m‖ ^ 2)
          ≤ (1 - τ_min⁻¹) * err_min * ∑ m ∈ D, ‖w m‖ :=
            mul_le_mul_of_nonneg_left hsqrt_le hconst_pos
        _ = ∑ m ∈ D, (1 - τ_min⁻¹) * err_min * ‖w m‖ := by rw [Finset.mul_sum]
        _ ≤ ∑ m ∈ D, ‖w m‖ * (‖w m‖ - (δ (modIdx J n) m + η (modIdx J n) m * ρ)) :=
            Finset.sum_le_sum hterm
    have hnorm_sum_pos : 0 < Real.sqrt (∑ m ∈ D, ‖w m‖ ^ 2) := by
      rw [Real.sqrt_pos]
      refine Finset.sum_pos (fun m hm ↦ ?_) hne
      have hm_lt : τ (modIdx J n) m * (η (modIdx J n) m * ρ + δ (modIdx J n) m) < ‖w m‖ := by
        dsimp only [w]; rw [resesopWeight_of_mem hm]; exact mem_discrepancySet_iff.mp hm
      have herr_m : 0 ≤ η (modIdx J n) m * ρ + δ (modIdx J n) m :=
        add_nonneg (mul_nonneg (hη _ _) hρ) (hδ _ _)
      have hw_pos : 0 < ‖w m‖ := by nlinarith [hτ_gt, hτ_le (modIdx J n) m]
      exact sq_pos_of_pos hw_pos
    have hstripe_ne : (stripe (resesopDir A_eta g_delta τ η δ ρ I f₀ n)
        (resesopAlpha A_eta g_delta τ η δ ρ I f₀ n)
        (resesopXi A_eta g_delta τ η δ ρ I f₀ n)).Nonempty :=
      ⟨z₀, semiDiscreteSolSet_inter_closedBall_subset_stripe τ hA hg hη I f₀ n hz₀⟩
    have hu_pos : 0 < ‖u_n‖ := norm_pos_iff.mpr <| resesopDir_ne_zero
      (fun j m ↦ hτ_gt.le.trans (hτ_le j m))
      (fun j m ↦ add_nonneg (mul_nonneg (hη j m) hρ) (hδ j m)) hstripe_ne hne
    have hfrac : γ ≤
        (∑ m ∈ D, ‖w m‖ * (‖w m‖ - (δ (modIdx J n) m + η (modIdx J n) m * ρ))) / ‖u_n‖ := by
      rw [le_div_iff₀ hu_pos]
      calc γ * ‖u_n‖ ≤ γ * (Real.sqrt C_op * Real.sqrt (∑ m ∈ D, ‖w m‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hwn_le hγ_pos.le
        _ = (1 - τ_min⁻¹) * err_min * Real.sqrt (∑ m ∈ D, ‖w m‖ ^ 2) := by
            dsimp only [γ]; field_simp [Real.sqrt_ne_zero'.mpr hC_pos]
        _ ≤ ∑ m ∈ D, ‖w m‖ * (‖w m‖ - (δ (modIdx J n) m + η (modIdx J n) m * ρ)) := hexcess_lb
    exact hfrac.trans (hproj ▸ hle)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hdiff_zero).2 γ hγ_pos)
  refine ⟨N₀, ?_⟩
  rw [isStoppedAt_def]
  intro k hk
  by_contra hne_empty
  have hne : (discrepancySet A_eta g_delta τ η δ ρ k (f k)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne_empty
  exact absurd (hstep_lb k hne) (not_le_of_gt (hN₀ k (Finset.mem_Ico.mp hk).1))

private lemma tendsto_clm_apply {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter P}
    {T : P → E →L[ℝ] F} {T₀ : E →L[ℝ] F} {x : P → E} {x₀ : E}
    (hT : Tendsto T l (𝓝 T₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun p ↦ T p (x p)) l (𝓝 (T₀ x₀)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (T₀, x₀)
    |>.comp (hT.prodMk_nhds hx)

private lemma tendsto_hilbertProjection_stripeInter_of_linearIndependent
    {ι : Type*} [Fintype ι]
    {u₀ : ι → X} (hu₀ : LinearIndependent ℝ u₀) (α₀ : ι → ℝ) (f₀ : X)
    {P : Type*} {l : Filter P}
    (u : P → ι → X) (α ξ : P → ι → ℝ) (f : P → X)
    (hS : ∀ p, (stripeInter (Finset.univ : Finset ι) (u p) (α p) (ξ p)).Nonempty)
    (hu_lim : Tendsto u l (𝓝 u₀)) (hα_lim : Tendsto α l (𝓝 α₀))
    (hξ_lim : Tendsto ξ l (𝓝 0)) (hf_lim : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun p ↦ GameTheory.hilbertProjection
        (stripeInter (Finset.univ : Finset ι) (u p) (α p) (ξ p)) (hS p)
        (isClosed_stripeInter _ _ _ _).isComplete (convex_stripeInter _ _ _ _) (f p))
      l (𝓝 (GameTheory.hilbertProjection
        (hyperplaneInter u₀ α₀) (hyperplaneInter_nonempty_of_linearIndependent hu₀ α₀)
        (isClosed_hyperplaneInter u₀ α₀).isComplete (convex_hyperplaneInter u₀ α₀) f₀)) := by
  classical
  have hH₀ := hyperplaneInter_nonempty_of_linearIndependent hu₀ α₀
  obtain ⟨t₀, ⟨-, hp₀_eq, hgram₀⟩, -⟩ := existsUnique_minimizer_hyperplaneDualObj f₀ hu₀ α₀
  set p₀ := GameTheory.hilbertProjection (hyperplaneInter u₀ α₀) hH₀
    (isClosed_hyperplaneInter u₀ α₀).isComplete (convex_hyperplaneInter u₀ α₀) f₀
  let G₀ : Matrix ι ι ℝ := Matrix.gram ℝ u₀
  let G : P → Matrix ι ι ℝ := fun p ↦ Matrix.gram ℝ (u p)
  have hG₀_unit : IsUnit G₀.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hu₀)
  have hG_lim : Tendsto G l (𝓝 G₀) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      ((tendsto_pi_nhds.mp hu_lim i)).inner (tendsto_pi_nhds.mp hu_lim j)
  have hG_inv_lim : Tendsto (fun p ↦ (G p)⁻¹) l (𝓝 G₀⁻¹) := by
    have hinv_cont : ContinuousAt (Ring.inverse : ℝ → ℝ) G₀.det := by
      have h_eq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext fun x ↦ Ring.inverse_eq_inv x
      rw [h_eq]
      exact continuousAt_inv₀ hG₀_unit.ne_zero
    exact (continuousAt_matrix_inv G₀ hinv_cont).tendsto.comp hG_lim
  have hdet_ne : ∀ᶠ p in l, IsUnit (G p).det :=
    ((continuous_id.matrix_det.tendsto G₀).comp hG_lim |>.eventually_ne hG₀_unit.ne_zero).mono
      fun p hp ↦ isUnit_iff_ne_zero.mpr hp
  let p_alg : P → X := fun p ↦ GameTheory.hilbertProjection
    (stripeInter (Finset.univ : Finset ι) (u p) (α p) (ξ p)) (hS p)
    (isClosed_stripeInter _ _ _ _).isComplete (convex_stripeInter _ _ _ _) (f p)
  have hrepr : ∀ p, ∃ t : ι → ℝ, p_alg p = f p - ∑ j : ι, t j • u p j := fun p ↦ by
    obtain ⟨t, _, ht⟩ := exists_hilbertProjection_stripeInter_eq
      (Finset.univ : Finset ι) (u p) (α p) (ξ p) (hS p) (f p)
    exact ⟨t, ht⟩
  choose t ht_eq using hrepr
  let rhs : P → ι → ℝ := fun p i ↦ inner ℝ (u p i) (f p) - inner ℝ (u p i) (p_alg p)
  have hrhs_lim : Tendsto rhs l (𝓝 fun i ↦ inner ℝ (u₀ i) f₀ - α₀ i) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hmem : ∀ p, |inner ℝ (u p i) (p_alg p) - α p i| ≤ ξ p i := fun p ↦ by
      have hp := GameTheory.hilbertProjection_mem
        (stripeInter (Finset.univ : Finset ι) (u p) (α p) (ξ p)) (hS p)
        (isClosed_stripeInter _ _ _ _).isComplete (convex_stripeInter _ _ _ _) (f p)
      exact mem_stripeInter_iff.mp hp i (Finset.mem_univ i)
    have herr_lim : Tendsto (fun p ↦ inner ℝ (u p i) (p_alg p) - α p i) l (𝓝 0) :=
      squeeze_zero_norm (a := fun p ↦ ξ p i) (fun p ↦ hmem p) (tendsto_pi_nhds.mp hξ_lim i)
    have hp_inner_lim : Tendsto (fun p ↦ inner ℝ (u p i) (p_alg p)) l (𝓝 (α₀ i)) := by
      have hsum := herr_lim.add (tendsto_pi_nhds.mp hα_lim i)
      simpa using hsum
    exact ((tendsto_pi_nhds.mp hu_lim i).inner hf_lim).sub hp_inner_lim
  have ht_eq_inv : ∀ᶠ p in l, t p = (G p)⁻¹.mulVec (rhs p) := by
    refine hdet_ne.mono fun p hp ↦ ?_
    have hmul : (G p).mulVec (t p) = rhs p := by
      ext i
      dsimp only [rhs, G]
      rw [ht_eq p, inner_sub_right, sub_sub_cancel, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, mul_comm]; rfl
    calc t p = ((G p)⁻¹ * G p).mulVec (t p) := by
            rw [Matrix.nonsing_inv_mul (G p) hp, Matrix.one_mulVec]
      _ = (G p)⁻¹.mulVec ((G p).mulVec (t p)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (G p)⁻¹.mulVec (rhs p) := by rw [hmul]
  have ht0_eq : G₀⁻¹.mulVec (fun i ↦ inner ℝ (u₀ i) f₀ - α₀ i) = t₀ := by
    have hmul₀ : G₀.mulVec t₀ = fun i ↦ inner ℝ (u₀ i) f₀ - α₀ i := by
      ext i; exact hgram₀ i
    calc G₀⁻¹.mulVec (fun i ↦ inner ℝ (u₀ i) f₀ - α₀ i)
        = G₀⁻¹.mulVec (G₀.mulVec t₀) := by rw [hmul₀]
      _ = (G₀⁻¹ * G₀).mulVec t₀ := Matrix.mulVec_mulVec _ _ _
      _ = t₀ := by rw [Matrix.nonsing_inv_mul G₀ hG₀_unit, Matrix.one_mulVec]
  have ht_lim : Tendsto t l (𝓝 t₀) := by
    have hinv_rhs : Tendsto (fun p ↦ (G p)⁻¹.mulVec (rhs p)) l (𝓝 t₀) := by
      rw [← ht0_eq]
      have hcont_mv : Continuous fun q : Matrix ι ι ℝ × (ι → ℝ) ↦ q.1.mulVec q.2 :=
        Continuous.matrix_mulVec continuous_fst continuous_snd
      exact (hcont_mv.tendsto (G₀⁻¹, fun i ↦ inner ℝ (u₀ i) f₀ - α₀ i)).comp
        (hG_inv_lim.prodMk_nhds hrhs_lim)
    exact hinv_rhs.congr' (ht_eq_inv.mono fun p hp ↦ hp.symm)
  have hp_lim : Tendsto (fun p ↦ f p - ∑ i : ι, t p i • u p i) l (𝓝 p₀) := by
    have hsum_lim : Tendsto (fun p ↦ ∑ i : ι, t p i • u p i) l (𝓝 (∑ i : ι, t₀ i • u₀ i)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        (tendsto_pi_nhds.mp ht_lim i).smul (tendsto_pi_nhds.mp hu_lim i)
    rw [hp₀_eq]
    exact hf_lim.sub hsum_lim
  exact hp_lim.congr fun p ↦ (ht_eq p).symm

/-- **Fixed-step continuous dependence of RESESOP-Kaczmarz**: for each fixed iteration `n : ℕ`,
under linear independence of the exact active search directions `sesopDir A g I f₀` along active
windows `k < n`, the perturbed iterates `resesopIter A_eta g_delta τ η δ ρ I f₀ n` converge in `X`
to `sesopKaczmarzIter A g I f₀ n` as `(A_eta, g_delta, η, δ) → (A, g, 0, 0)` along any filter `l`
satisfying valid error bounds and nonempty bounded exact solution set `semiDiscreteSolSet A g ∩
Metric.closedBall 0 ρ`. -/
theorem tendsto_resesopIter_sesopKaczmarzIter
    {A : ∀ j m, X →L[ℝ] Y j m} {g : ∀ j m, Y j m} {I : ℕ → Finset ℕ} (f₀ : X)
    (τ : Fin J → M → ℝ) {ρ : ℝ}
    {P : Type*} {l : Filter P}
    (A_eta : P → ∀ j m, X →L[ℝ] Y j m) (g_delta : P → ∀ j m, Y j m)
    (η δ : P → Fin J → M → ℝ)
    (hA_bound : ∀ p j m, ‖A_eta p j m - A j m‖ ≤ η p j m)
    (hg_bound : ∀ p j m, ‖g_delta p j m - g j m‖ ≤ δ p j m)
    (hη_nonneg : ∀ p j m, 0 ≤ η p j m)
    (hsol : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty)
    (hA_lim : ∀ j m, Tendsto (fun p ↦ A_eta p j m) l (𝓝 (A j m)))
    (hg_lim : ∀ j m, Tendsto (fun p ↦ g_delta p j m) l (𝓝 (g j m)))
    (hη_lim : ∀ j m, Tendsto (fun p ↦ η p j m) l (𝓝 0))
    (hδ_lim : ∀ j m, Tendsto (fun p ↦ δ p j m) l (𝓝 0))
    {n : ℕ}
    (hli : ∀ k < n, k ∈ I k ∧
      LinearIndependent ℝ fun i : ↥((I k).filter (· ≤ k)) ↦ sesopDir A g I f₀ i.1) :
    Tendsto (fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ n) l
      (𝓝 (sesopKaczmarzIter A g I f₀ n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa only [resesopIter_zero, sesopKaczmarzIter_zero] using tendsto_const_nhds
    | succ k =>
      have hk_ih : ∀ i ≤ k,
          Tendsto (fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) l
            (𝓝 (sesopKaczmarzIter A g I f₀ i)) := fun i hi ↦
        ih i (Nat.lt_succ_of_le hi) fun m hm ↦ hli m (lt_of_lt_of_le hm (Nat.le_succ_of_le hi))
      have hres_lim : ∀ i ≤ k, ∀ m : M,
          Tendsto (fun p ↦
              A_eta p (modIdx J i) m
                (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) -
              g_delta p (modIdx J i) m)
            l (𝓝 (A (modIdx J i) m (sesopKaczmarzIter A g I f₀ i) - g (modIdx J i) m)) :=
        fun i hi m ↦
          ((tendsto_clm_apply (hA_lim (modIdx J i) m) (hk_ih i hi)).sub (hg_lim (modIdx J i) m))
      obtain ⟨hk_mem, hk_li⟩ := hli k (Nat.lt_succ_self k)
      have hne₀ : (discrepancySet A g (fun _ _ ↦ 1) 0 0 0 k
          (sesopKaczmarzIter A g I f₀ k)).Nonempty := by
        have hk_sub : k ∈ (I k).filter (· ≤ k) := Finset.mem_filter.mpr ⟨hk_mem, le_rfl⟩
        have hu_ne : sesopDir A g I f₀ k ≠ 0 := hk_li.ne_zero ⟨k, hk_sub⟩
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hu_ne
        rw [sesopDir_eq_sum]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hm : m ∉ discrepancySet A g (fun _ _ ↦ 1) 0 0 0 k (sesopKaczmarzIter A g I f₀ k) := by
          rw [hemp]; simp
        rw [mem_discrepancySet_zero_iff, not_lt] at hm
        rw [norm_eq_zero.mp (le_antisymm hm (norm_nonneg _)), map_zero]
      have hweight_lim : ∀ i ≤ k, ∀ m : M,
          Tendsto (fun p ↦
              resesopWeight (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i m)
            l (𝓝 (resesopWeight A g (fun _ _ ↦ 1) 0 0 0 I f₀ i m)) := by
        intro i hi m
        rw [sesopWeight_eq_sub]
        by_cases hm₀ : 0 < ‖A (modIdx J i) m (sesopKaczmarzIter A g I f₀ i) - g (modIdx J i) m‖
        · have hnorm_lim : Tendsto (fun p ↦
              ‖A_eta p (modIdx J i) m
                (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) -
              g_delta p (modIdx J i) m‖) l
              (𝓝 ‖A (modIdx J i) m (sesopKaczmarzIter A g I f₀ i) - g (modIdx J i) m‖) :=
            (hres_lim i hi m).norm
          have hthr_lim : Tendsto (fun p ↦
              τ (modIdx J i) m * (η p (modIdx J i) m * ρ + δ p (modIdx J i) m)) l (𝓝 0) := by
            simpa using (((hη_lim (modIdx J i) m).mul_const ρ).add
              (hδ_lim (modIdx J i) m)).const_mul (τ (modIdx J i) m)
          have hev : ∀ᶠ p in l, m ∈ discrepancySet (A_eta p) (g_delta p) τ (η p) (δ p) ρ i
              (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) := by
            have hdiff_lim : Tendsto (fun p ↦
                ‖A_eta p (modIdx J i) m
                  (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) -
                g_delta p (modIdx J i) m‖ -
                τ (modIdx J i) m * (η p (modIdx J i) m * ρ + δ p (modIdx J i) m)) l
                (𝓝 ‖A (modIdx J i) m (sesopKaczmarzIter A g I f₀ i) - g (modIdx J i) m‖) := by
              simpa using hnorm_lim.sub hthr_lim
            exact ((tendsto_order.mp hdiff_lim).1 0 hm₀).mono fun p hp ↦
              mem_discrepancySet_iff.mpr (by linarith)
          exact (hres_lim i hi m).congr' (hev.mono fun p hp ↦ (resesopWeight_of_mem hp).symm)
        · rw [not_lt] at hm₀
          have hzero : A (modIdx J i) m (sesopKaczmarzIter A g I f₀ i) - g (modIdx J i) m = 0 :=
            norm_eq_zero.mp (le_antisymm hm₀ (norm_nonneg _))
          rw [hzero]
          have hres0 : Tendsto (fun p ↦
              ‖A_eta p (modIdx J i) m
                (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) -
              g_delta p (modIdx J i) m‖) l (𝓝 0) := by
            simpa [hzero] using (hres_lim i hi m).norm
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun p ↦ ?_) hres0)
          classical
          by_cases hm_p : m ∈ discrepancySet (A_eta p) (g_delta p) τ (η p) (δ p) ρ i
              (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i)
          · rw [resesopWeight_of_mem hm_p]
          · rw [resesopWeight_of_notMem hm_p, norm_zero]; exact norm_nonneg _
      have hdir_lim : ∀ i ≤ k,
          Tendsto (fun p ↦ resesopDir (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) l
            (𝓝 (sesopDir A g I f₀ i)) := fun i hi ↦ by
        rw [sesopDir_def]
        simp only [resesopDir_def]
        exact tendsto_finsetSum Finset.univ fun m _ ↦
          tendsto_clm_apply
            ((ContinuousLinearMap.adjoint.continuous.tendsto _).comp (hA_lim (modIdx J i) m))
            (hweight_lim i hi m)
      have halpha_lim : ∀ i ≤ k,
          Tendsto (fun p ↦ resesopAlpha (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) l
            (𝓝 (sesopAlpha A g I f₀ i)) := fun i hi ↦ by
        rw [sesopAlpha_def]
        simp only [resesopAlpha_def]
        exact tendsto_finsetSum Finset.univ fun m _ ↦
          (hweight_lim i hi m).inner (hg_lim (modIdx J i) m)
      have hxi_lim : ∀ i ≤ k,
          Tendsto (fun p ↦ resesopXi (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i) l (𝓝 0) :=
        fun i hi ↦ by
          simp only [resesopXi_def]
          simpa using tendsto_finsetSum Finset.univ fun m _ ↦
            ((hδ_lim (modIdx J i) m).add ((hη_lim (modIdx J i) m).mul_const ρ)).mul
              (hweight_lim i hi m).norm
      obtain ⟨m₀, hm₀⟩ := hne₀
      rw [mem_discrepancySet_zero_iff] at hm₀
      have hev_k : ∀ᶠ p in l, (discrepancySet (A_eta p) (g_delta p) τ (η p) (δ p) ρ k
          (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k)).Nonempty := by
        have hnorm_lim := (hres_lim k le_rfl m₀).norm
        have hthr_lim : Tendsto (fun p ↦
            τ (modIdx J k) m₀ * (η p (modIdx J k) m₀ * ρ + δ p (modIdx J k) m₀)) l (𝓝 0) := by
          simpa using (((hη_lim (modIdx J k) m₀).mul_const ρ).add
            (hδ_lim (modIdx J k) m₀)).const_mul (τ (modIdx J k) m₀)
        have hdiff_lim : Tendsto (fun p ↦
            ‖A_eta p (modIdx J k) m₀
              (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k) -
            g_delta p (modIdx J k) m₀‖ -
            τ (modIdx J k) m₀ * (η p (modIdx J k) m₀ * ρ + δ p (modIdx J k) m₀)) l
            (𝓝 ‖A (modIdx J k) m₀ (sesopKaczmarzIter A g I f₀ k) - g (modIdx J k) m₀‖) := by
          simpa using hnorm_lim.sub hthr_lim
        exact ((tendsto_order.mp hdiff_lim).1 0 hm₀).mono fun p hp ↦
          ⟨m₀, mem_discrepancySet_iff.mpr (by linarith)⟩
      let J_k := (I k).filter (· ≤ k)
      let u₀ : J_k → X := fun i ↦ sesopDir A g I f₀ i.1
      let α₀ : J_k → ℝ := fun i ↦ sesopAlpha A g I f₀ i.1
      have hS_p : ∀ p, (stripeInter (Finset.univ : Finset J_k)
          (fun i : J_k ↦ resesopDir (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)
          (fun i : J_k ↦ resesopAlpha (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)
          (fun i : J_k ↦ resesopXi (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)).Nonempty :=
        fun p ↦ by
          obtain ⟨z₀, hz₀⟩ := hsol
          refine ⟨z₀, mem_stripeInter_iff.mpr fun i _ ↦ ?_⟩
          exact semiDiscreteSolSet_inter_closedBall_subset_stripe τ (hA_bound p) (hg_bound p)
            (hη_nonneg p) I f₀ i.1 hz₀
      have hu_p_lim : Tendsto (fun p (i : J_k) ↦
          resesopDir (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1) l (𝓝 u₀) :=
        tendsto_pi_nhds.mpr fun i ↦ hdir_lim i.1 (Finset.mem_filter.mp i.2).2
      have hα_p_lim : Tendsto (fun p (i : J_k) ↦
          resesopAlpha (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1) l (𝓝 α₀) :=
        tendsto_pi_nhds.mpr fun i ↦ halpha_lim i.1 (Finset.mem_filter.mp i.2).2
      have hξ_p_lim : Tendsto (fun p (i : J_k) ↦
          resesopXi (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1) l (𝓝 0) :=
        tendsto_pi_nhds.mpr fun i ↦ hxi_lim i.1 (Finset.mem_filter.mp i.2).2
      have hproj_lim := tendsto_hilbertProjection_stripeInter_of_linearIndependent
        (u₀ := u₀) hk_li α₀ (sesopKaczmarzIter A g I f₀ k)
        (u := fun p (i : J_k) ↦ resesopDir (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)
        (α := fun p (i : J_k) ↦ resesopAlpha (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)
        (ξ := fun p (i : J_k) ↦ resesopXi (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)
        (f := fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k)
        hS_p hu_p_lim hα_p_lim hξ_p_lim (hk_ih k le_rfl)
      have htarget_eq : GameTheory.hilbertProjection (hyperplaneInter u₀ α₀)
          (hyperplaneInter_nonempty_of_linearIndependent hk_li α₀)
          (isClosed_hyperplaneInter u₀ α₀).isComplete (convex_hyperplaneInter u₀ α₀)
          (sesopKaczmarzIter A g I f₀ k) = sesopKaczmarzIter A g I f₀ (k + 1) := by
        have hS₀ : (resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ k).Nonempty := by
          obtain ⟨z₀, hz₀⟩ := hsol
          exact ⟨z₀, semiDiscreteSolSet_subset_sesop_stripeSet A g I f₀ k hz₀.1⟩
        have hne₀_full : (discrepancySet A g (fun _ _ ↦ 1) 0 0 0 k
            (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ k)).Nonempty :=
          ⟨m₀, mem_discrepancySet_iff.mpr (by simpa [sesopKaczmarzIter_def] using hm₀)⟩
        rw [sesopKaczmarzIter_def A g I f₀ (k + 1), sesopKaczmarzIter_def A g I f₀ k]
        rw [resesopIter_succ_eq_hilbertProjection A g (fun _ _ ↦ 1) 0 0 0 I f₀ hne₀_full hS₀]
        have hset_eq : hyperplaneInter u₀ α₀ =
            resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ k := by
          ext x
          simp only [mem_hyperplaneInter_iff, resesopStripeSet_def, mem_stripeInter_iff,
            resesopXi_zero_err_eq, sub_eq_zero, abs_nonpos_iff, Subtype.forall, u₀, α₀, J_k,
            sesopDir_def, sesopAlpha_def]
        refine (GameTheory.eq_hilbertProjection_iff hS₀
          (isClosed_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ k).isComplete
          (convex_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ k)).mpr ⟨?_, ?_⟩
        · rw [← hset_eq]
          exact GameTheory.hilbertProjection_mem (hyperplaneInter u₀ α₀) _ _ _ _
        · intro y hy; rw [← hset_eq] at hy
          exact GameTheory.inner_hilbertProjection_le_zero (K := hyperplaneInter u₀ α₀)
            _ _ _ _ hy
      rw [htarget_eq] at hproj_lim
      refine hproj_lim.congr' (hev_k.mono fun p hp_ne ↦ ?_)
      dsimp only
      have hstep_p := resesopIter_succ_of_nonempty (hA_bound p) (hg_bound p) (hη_nonneg p) hsol
        I f₀ hp_ne
      dsimp only at hstep_p
      rw [hstep_p]
      have hS_eq_p : stripeInter (Finset.univ : Finset J_k)
          (fun i : J_k ↦ resesopDir (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)
          (fun i : J_k ↦ resesopAlpha (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1)
          (fun i : J_k ↦ resesopXi (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ i.1) =
          resesopStripeSet (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k := by
        ext x
        simp only [resesopStripeSet_def, mem_stripeInter_iff, Finset.mem_univ, forall_true_left,
          Subtype.forall]
        rfl
      refine (GameTheory.eq_hilbertProjection_iff _
        (isClosed_resesopStripeSet (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k).isComplete
        (convex_resesopStripeSet (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k)).mpr ⟨?_, ?_⟩
      · rw [← hS_eq_p]; exact GameTheory.hilbertProjection_mem _ _ _ _ _
      · intro y hy; rw [← hS_eq_p] at hy
        exact GameTheory.inner_hilbertProjection_le_zero _ _ _ _ hy

/-- Once an exact SESOP-Kaczmarz iterate hits `semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ` at
step `k₀`, Fejér monotonicity propagates fixed-step convergence `resesopIter ... n →
sesopKaczmarzIter ... n` for every `n ≥ k₀` without any linear independence beyond `k₀`. -/
theorem tendsto_resesopIter_sesopKaczmarzIter_of_mem_solSet
    {A : ∀ j m, X →L[ℝ] Y j m} {g : ∀ j m, Y j m} {I : ℕ → Finset ℕ} (f₀ : X)
    (τ : Fin J → M → ℝ) {ρ : ℝ}
    {P : Type*} {l : Filter P}
    (A_eta : P → ∀ j m, X →L[ℝ] Y j m) (g_delta : P → ∀ j m, Y j m)
    (η δ : P → Fin J → M → ℝ)
    (hA_bound : ∀ p j m, ‖A_eta p j m - A j m‖ ≤ η p j m)
    (hg_bound : ∀ p j m, ‖g_delta p j m - g j m‖ ≤ δ p j m)
    (hη_nonneg : ∀ p j m, 0 ≤ η p j m)
    {k₀ : ℕ}
    (hk₀_mem : sesopKaczmarzIter A g I f₀ k₀ ∈ semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ)
    (hk₀_lim : Tendsto (fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k₀) l
      (𝓝 (sesopKaczmarzIter A g I f₀ k₀)))
    {n : ℕ} (hn : k₀ ≤ n) :
    Tendsto (fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ n) l
      (𝓝 (sesopKaczmarzIter A g I f₀ n)) := by
  have hfejer_p : ∀ p l_idx, k₀ ≤ l_idx →
      ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ l_idx -
          sesopKaczmarzIter A g I f₀ k₀‖ ≤
        ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k₀ -
          sesopKaczmarzIter A g I f₀ k₀‖ := fun p l_idx hl ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    induction d with
    | zero => rfl
    | succ d' ih =>
      have h1 := norm_resesopIter_succ_sub_sq_add_le τ (hA_bound p) (hg_bound p) (hη_nonneg p) I
        f₀ (k₀ + d') hk₀_mem
      have hle :
          ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (k₀ + d' + 1) -
              sesopKaczmarzIter A g I f₀ k₀‖ ≤
            ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (k₀ + d') -
              sesopKaczmarzIter A g I f₀ k₀‖ := by
        nlinarith [norm_nonneg (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀
              (k₀ + d' + 1) - sesopKaczmarzIter A g I f₀ k₀),
          norm_nonneg (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (k₀ + d') -
              sesopKaczmarzIter A g I f₀ k₀),
          sq_nonneg ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (k₀ + d' + 1) -
              resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (k₀ + d')‖]
      exact hle.trans (ih (Nat.le_add_right k₀ d'))
  have hstat₀ : sesopKaczmarzIter A g I f₀ n = sesopKaczmarzIter A g I f₀ k₀ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => rfl
    | succ d' ih =>
      have hk₀_sol : sesopKaczmarzIter A g I f₀ (k₀ + d') ∈ semiDiscreteSolSet A g :=
        (ih (Nat.le_add_right k₀ d')).symm ▸ hk₀_mem.1
      have hemp : discrepancySet A g (fun _ _ ↦ 1) 0 0 0 (k₀ + d')
          (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ (k₀ + d')) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
          rw [← sesopKaczmarzIter_def, mem_discrepancySet_zero_iff,
            mem_semiDiscreteSolSet_iff.mp hk₀_sol _ m, sub_self, norm_zero] at hm
          exact lt_irrefl 0 hm
      rw [sesopKaczmarzIter_def, show k₀ + (d' + 1) = (k₀ + d') + 1 by omega,
        resesopIter_succ_of_empty A g (fun _ _ ↦ 1) 0 0 0 I f₀ hemp, ← sesopKaczmarzIter_def]
      exact ih (Nat.le_add_right k₀ d')
  rw [hstat₀, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ hfejer_p p n hn) ?_
  exact tendsto_iff_norm_sub_tendsto_zero.mp hk₀_lim

/-- **Planar counterexample to clipped-ball limit in RESESOP-Kaczmarz regularization**: on
`EuclideanSpace ℝ (Fin 2)` with `J = 1`, `M = Fin 1`, exact linear functional `A(x₀, x₁) = x₀`,
exact data `g = 2`, radius `ρ = 3`, initial point `f₀ = (0, 2.5) ∈ Metric.ball 0 3`, and
`I n = {n}`, `semiDiscreteSolSet A g ∩ Metric.ball 0 3` is nonempty (containing `(2, 0)`), all
window, bounded-dual-coefficient, and linear-independence hypotheses hold, and for perturbed data
`g_delta(p) = 2 + p` with `δ(p) = p → 0⁺`, `η = 0`, `τ = 2`, the stopped iterate
`resesopIter ... (fullStoppingIndex * 1)` equals `f⁺ = (2, 2.5)` for all `p ∈ (0, 1)`, converging
to `f⁺ ∉ Metric.closedBall 0 3`, which cannot equal
`P_{semiDiscreteSolSet A g ∩ Metric.closedBall 0 3}(f₀)`. -/
theorem planar_resesopKaczmarz_discrepancy_counterexample :
    ∃ (A : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (g : Fin 1 → Fin 1 → ℝ) (ρ : ℝ) (τ : Fin 1 → Fin 1 → ℝ)
      (I : ℕ → Finset ℕ) (f₀ : EuclideanSpace ℝ (Fin 2))
      (g_delta : ℝ → Fin 1 → Fin 1 → ℝ) (δ : ℝ → Fin 1 → Fin 1 → ℝ),
      0 < ρ ∧ (∀ j m, 1 < τ j m) ∧ f₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ ∧
      (semiDiscreteSolSet A g ∩ Metric.ball 0 ρ).Nonempty ∧
      (∃ N ≥ 1, ∀ n : ℕ, (∀ i ∈ I n, n + 1 - N ≤ i ∧ i ≤ n) ∧ n ∈ I n) ∧
      (∃ t_bound > 0, ∀ n : ℕ, ∃ t : ℕ → ℝ, (∀ i ∉ I n, t i = 0) ∧
        (∀ i ∈ I n, |t i| ≤ t_bound) ∧
        sesopKaczmarzIter A g I f₀ (n + 1) =
          sesopKaczmarzIter A g I f₀ n - ∑ i ∈ I n, t i • sesopDir A g I f₀ i) ∧
      (∀ n : ℕ, sesopKaczmarzIter A g I f₀ n ∉ semiDiscreteSolSet A g →
        LinearIndependent ℝ fun i : ↥((I n).filter (· ≤ n)) ↦ sesopDir A g I f₀ i.1) ∧
      (∀ p > 0, ∀ j m, ‖g_delta p j m - g j m‖ ≤ δ p j m ∧ 0 < δ p j m) ∧
      (∀ j m, Tendsto (fun p ↦ δ p j m) (𝓝[>] 0) (𝓝 0)) ∧
      ∃ (f_plus : EuclideanSpace ℝ (Fin 2)) (hsol : (semiDiscreteSolSet A g).Nonempty)
        (hsol_ball : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty),
        f_plus = GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
          (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ ∧
        f_plus ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ ∧
        Tendsto (fun p ↦ resesopIter A (g_delta p) τ 0 (δ p) ρ I f₀
            (fullStoppingIndex A (g_delta p) τ 0 (δ p) ρ I f₀ * 1))
          (𝓝[>] 0) (𝓝 f_plus) ∧
        f_plus ≠ GameTheory.hilbertProjection (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ)
          hsol_ball ((isClosed_semiDiscreteSolSet A g).inter Metric.isClosed_closedBall).isComplete
          ((convex_semiDiscreteSolSet A g).inter (convex_closedBall 0 ρ)) f₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun _ _ ↦ innerSL ℝ e₀
  let g : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
  let ρ : ℝ := 3
  let τ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
  let I : ℕ → Finset ℕ := fun n ↦ {n}
  let f₀ : EuclideanSpace ℝ (Fin 2) := (5 / 2 : ℝ) • e₁
  let g_delta : ℝ → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ 2 + p
  let δ : ℝ → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ p
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_e₁ : inner ℝ e₀ e₁ = 0 := by
    dsimp only [e₀, e₁]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hadj : ∀ (y : ℝ), (innerSL ℝ e₀).adjoint y = y • e₀ := fun y ↦ by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, innerSL_apply_apply]
    simp [real_inner_smul_left, mul_comm]
  have he₀_f₀ : inner ℝ e₀ f₀ = 0 := by
    dsimp only [f₀]; rw [real_inner_smul_right, he₀_e₁, mul_zero]
  have hf₀_norm : ‖f₀‖ = 5 / 2 := by
    dsimp only [f₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₁_norm, mul_one]
  have hf₀_ball : f₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    rw [Metric.mem_ball, dist_zero_right, hf₀_norm]; norm_num [ρ]
  let z₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  have hz₀_sol : z₀ ∈ semiDiscreteSolSet A g := mem_semiDiscreteSolSet_iff.mpr fun _ _ ↦ by
    dsimp only [A, g, z₀]
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have hz₀_ball : z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm]; norm_num [ρ]
  have hsol : (semiDiscreteSolSet A g).Nonempty := ⟨z₀, hz₀_sol⟩
  have hsol_ball : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty :=
    ⟨z₀, hz₀_sol, Metric.ball_subset_closedBall hz₀_ball⟩
  let f_plus : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + (5 / 2 : ℝ) • e₁
  have hfp_sol : f_plus ∈ semiDiscreteSolSet A g := mem_semiDiscreteSolSet_iff.mpr fun _ _ ↦ by
    dsimp only [A, g, f_plus]
    rw [innerSL_apply_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm, he₀_e₁]
    norm_num
  have hfp_eq : f_plus = GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ := by
    exact (GameTheory.eq_hilbertProjection_iff hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g)
      (z := f₀) (p := f_plus)).mpr ⟨hfp_sol, fun y hy ↦ by
        have hy0 : inner ℝ e₀ y = 2 := by
          simpa [A, g, innerSL_apply_apply] using mem_semiDiscreteSolSet_iff.mp hy 0 0
        have hdiff_f₀ : f₀ - f_plus = -(2 : ℝ) • e₀ := by
          dsimp only [f₀, f_plus]; rw [neg_smul]; abel
        have hdiff_y : inner ℝ e₀ (y - f_plus) = 0 := by
          rw [inner_sub_right, hy0]; dsimp only [f_plus]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, he₀_norm, he₀_e₁]; ring
        rw [hdiff_f₀, real_inner_smul_left, hdiff_y, mul_zero]⟩
  have hfp_norm_sq : ‖f_plus‖ ^ 2 = (41 / 4 : ℝ) := by
    dsimp only [f_plus]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num), he₀_norm, he₁_norm, real_inner_smul_left,
      real_inner_smul_right, he₀_e₁]
    norm_num
  have hfp_out : f_plus ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    nlinarith [norm_nonneg f_plus]
  have hsesop_dir0 : sesopDir A g I f₀ 0 = (-2 : ℝ) • e₀ := by
    rw [sesopDir_eq_sum, Fin.sum_univ_one, sesopKaczmarzIter_zero]
    simp only [A, g, innerSL_apply_apply, he₀_f₀, zero_sub, hadj]
  have hsesop_step1 : sesopKaczmarzIter A g I f₀ 1 = f_plus := by
    have hne₀ : (discrepancySet A g (fun _ _ ↦ 1) 0 0 0 0
        (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0)).Nonempty := by
      refine ⟨0, ?_⟩
      rw [resesopIter_zero, mem_discrepancySet_zero_iff]
      simp [A, g, innerSL_apply_apply, he₀_f₀]
    have hS₀ : (resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0).Nonempty :=
      ⟨f_plus, semiDiscreteSolSet_subset_sesop_stripeSet A g I f₀ 0 hfp_sol⟩
    rw [sesopKaczmarzIter_def,
      resesopIter_succ_eq_hilbertProjection A g (fun _ _ ↦ 1) 0 0 0 I f₀ hne₀ hS₀, resesopIter_zero]
    have hset : resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0 = semiDiscreteSolSet A g := by
      refine Subset.antisymm (fun y hy ↦ mem_semiDiscreteSolSet_iff.mpr fun j m ↦ ?_)
        (semiDiscreteSolSet_subset_sesop_stripeSet A g I f₀ 0)
      have hy0 := mem_stripeInter_iff.mp (by rwa [resesopStripeSet_def] at hy) 0
        (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self 0, le_rfl⟩)
      rw [← sesopDir_def, ← sesopAlpha_def, resesopXi_zero_err_eq, abs_nonpos_iff,
        sub_eq_zero, hsesop_dir0, real_inner_smul_left] at hy0
      have hα : sesopAlpha A g I f₀ 0 = -4 := by
        rw [sesopAlpha_def, resesopAlpha_def, Fin.sum_univ_one, sesopWeight_eq_sub,
          sesopKaczmarzIter_zero]
        simp only [A, g, innerSL_apply_apply, he₀_f₀, RCLike.inner_apply, conj_trivial]; ring
      rw [hα] at hy0
      have h2 : inner ℝ e₀ y = 2 := by linarith
      simpa [A, g, innerSL_apply_apply] using h2
    refine ((GameTheory.eq_hilbertProjection_iff hS₀
      (isClosed_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0).isComplete
      (convex_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0)).mpr ⟨?_, ?_⟩).symm
    · rw [hset]; exact hfp_sol
    · intro y hy; rw [hset] at hy
      have hy_proj := GameTheory.inner_hilbertProjection_le_zero hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ hy
      rwa [← hfp_eq] at hy_proj
  have hsesop_ge1 : ∀ k : ℕ, sesopKaczmarzIter A g I f₀ (k + 1) = f_plus := fun k ↦ by
    induction k with
    | zero => exact hsesop_step1
    | succ k' ih =>
      have hemp : discrepancySet A g (fun _ _ ↦ 1) 0 0 0 (k' + 1)
          (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ (k' + 1)) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
          rw [← sesopKaczmarzIter_def, ih, mem_discrepancySet_zero_iff,
            mem_semiDiscreteSolSet_iff.mp hfp_sol (modIdx 1 (k' + 1)) m, sub_self, norm_zero] at hm
          exact lt_irrefl 0 hm
      rw [sesopKaczmarzIter_def, resesopIter_succ_of_empty A g (fun _ _ ↦ 1) 0 0 0 I f₀ hemp,
        ← sesopKaczmarzIter_def, ih]
  have ht_wit : ∃ t_bound > 0, ∀ n : ℕ, ∃ t : ℕ → ℝ, (∀ i ∉ I n, t i = 0) ∧
      (∀ i ∈ I n, |t i| ≤ t_bound) ∧
      sesopKaczmarzIter A g I f₀ (n + 1) =
        sesopKaczmarzIter A g I f₀ n - ∑ i ∈ I n, t i • sesopDir A g I f₀ i := by
    refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    cases n with
    | zero =>
      refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · dsimp only; split_ifs with h
        · exact absurd h (by simpa [I] using hi)
        · rfl
      · rw [Finset.mem_singleton.mp hi]; simp
      · rw [hsesop_step1, sesopKaczmarzIter_zero]
        simp only [I, Finset.sum_singleton, ↓reduceIte, one_smul, hsesop_dir0]
        dsimp only [f₀, f_plus]; rw [neg_smul]; abel
    | succ k =>
      refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ by norm_num, ?_⟩
      rw [hsesop_ge1 (k + 1), hsesop_ge1 k]; simp
  have hli_wit : ∀ n : ℕ, sesopKaczmarzIter A g I f₀ n ∉ semiDiscreteSolSet A g →
      LinearIndependent ℝ fun i : ↥((I n).filter (· ≤ n)) ↦ sesopDir A g I f₀ i.1 := by
    intro n hn_not
    cases n with
    | zero =>
      have hsub : Subsingleton ↥((I 0).filter (· ≤ 0)) := ⟨fun x y ↦ Subtype.ext <| by
        have hx := x.2; have hy := y.2
        simp only [I, Finset.mem_filter, Finset.mem_singleton] at hx hy
        omega⟩
      refine (linearIndependent_subsingleton_index_iff _).mpr fun x ↦ ?_
      have hx0 : x.1 = 0 := by
        have hx := x.2; simp only [I, Finset.mem_filter, Finset.mem_singleton] at hx; exact hx.1
      rw [hx0, hsesop_dir0]
      intro h0
      have hnorm := congrArg norm h0
      rw [norm_smul, Real.norm_of_nonpos (by norm_num), he₀_norm, norm_zero] at hnorm
      norm_num at hnorm
    | succ k => exact False.elim (hn_not (hsesop_ge1 k ▸ hfp_sol))
  refine ⟨A, g, ρ, τ, I, f₀, g_delta, δ, by norm_num [ρ], fun _ _ ↦ by norm_num [τ], hf₀_ball,
    ⟨z₀, hz₀_sol, hz₀_ball⟩, ⟨1, le_rfl, fun n ↦ ⟨fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; omega, Finset.mem_singleton_self n⟩⟩,
    ht_wit, hli_wit,
    fun p hp _ _ ↦ ⟨by simp [g_delta, g, δ, abs_of_pos hp], hp⟩,
    fun _ _ ↦ continuousWithinAt_id.tendsto,
    ⟨f_plus, hsol, hsol_ball, hfp_eq, hfp_out, ?_, ?_⟩⟩
  · have hIoo : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    have hval : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        resesopIter A (g_delta p) τ 0 (δ p) ρ I f₀
            (fullStoppingIndex A (g_delta p) τ 0 (δ p) ρ I f₀ * 1) = f_plus := by
      intro p ⟨hp_pos, hp_lt⟩
      have hm₀ : (0 : Fin 1) ∈ discrepancySet A (g_delta p) τ 0 (δ p) ρ 0
          (resesopIter A (g_delta p) τ 0 (δ p) ρ I f₀ 0) := by
        rw [resesopIter_zero, mem_discrepancySet_iff]
        have hres : ‖A (modIdx 1 0) 0 f₀ - g_delta p (modIdx 1 0) 0‖ = 2 + p := by
          simp only [A, g_delta, innerSL_apply_apply, he₀_f₀, zero_sub, norm_neg,
            Real.norm_of_nonneg (by linarith : 0 ≤ 2 + p)]
        rw [hres]; dsimp only [τ, δ]; norm_num; linarith
      have hf₁ : resesopIter A (g_delta p) τ 0 (δ p) ρ I f₀ 1 = f_plus := by
        have hA_b : ∀ j m, ‖A j m - A j m‖ ≤ (0 : Fin 1 → Fin 1 → ℝ) j m := fun _ _ ↦ by simp
        have hg_b : ∀ j m, ‖g_delta p j m - g j m‖ ≤ δ p j m := fun _ _ ↦ by
          simp [g_delta, g, δ, abs_of_pos hp_pos]
        have hstep := resesopIter_succ_of_nonempty hA_b hg_b (fun _ _ ↦ le_rfl) hsol_ball I f₀
          ⟨0, hm₀⟩
        dsimp only at hstep
        rw [resesopIter_zero] at hstep
        have hS_eq : resesopStripeSet A (g_delta p) τ 0 (δ p) ρ I f₀ 0 =
            stripe (resesopDir A (g_delta p) τ 0 (δ p) ρ I f₀ 0)
              (resesopAlpha A (g_delta p) τ 0 (δ p) ρ I f₀ 0)
              (resesopXi A (g_delta p) τ 0 (δ p) ρ I f₀ 0) := by
          ext x; simp [resesopStripeSet_def, I]
        have hw0 : resesopWeight A (g_delta p) τ 0 (δ p) ρ I f₀ 0 0 = -(2 + p) := by
          rw [resesopWeight_of_mem hm₀, resesopIter_zero]
          simp only [A, g_delta, innerSL_apply_apply]
          rw [he₀_f₀]; ring
        have hu0 : resesopDir A (g_delta p) τ 0 (δ p) ρ I f₀ 0 = (-(2 + p)) • e₀ := by
          rw [resesopDir_def, Fin.sum_univ_one, hw0, hadj]
        have hα0 : resesopAlpha A (g_delta p) τ 0 (δ p) ρ I f₀ 0 = -(2 + p) ^ 2 := by
          rw [resesopAlpha_def, Fin.sum_univ_one, hw0]
          dsimp only [g_delta]; simp only [RCLike.inner_apply, conj_trivial]; ring
        have hξ0 : resesopXi A (g_delta p) τ 0 (δ p) ρ I f₀ 0 = p * (2 + p) := by
          rw [resesopXi_def, Fin.sum_univ_one, hw0]
          dsimp only [δ]
          change (p + 0 * ρ) * ‖-(2 + p)‖ = p * (2 + p)
          rw [zero_mul, add_zero, norm_neg, Real.norm_of_nonneg (by linarith : 0 ≤ 2 + p)]
        have htarget_mem : f_plus ∈ resesopStripeSet A (g_delta p) τ 0 (δ p) ρ I f₀ 0 := by
          rw [hS_eq, mem_stripe_iff, hu0, hα0, hξ0]
          have hinner : inner ℝ ((-(2 + p)) • e₀) f_plus = -(2 + p) * 2 := by
            dsimp only [f_plus]
            rw [real_inner_smul_left, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, he₀_e₁]
            ring
          rw [hinner]
          have hcalc : -(2 + p) * 2 - -(2 + p) ^ 2 = p * (2 + p) := by ring
          rw [hcalc, abs_of_nonneg (by positivity)]
        have hvi : ∀ y ∈ resesopStripeSet A (g_delta p) τ 0 (δ p) ρ I f₀ 0,
            inner ℝ (f₀ - f_plus) (y - f_plus) ≤ 0 := fun y hy ↦ by
          rw [hS_eq, mem_stripe_iff, hu0, hα0, hξ0] at hy
          have hiy : inner ℝ ((-(2 + p)) • e₀) y = -(2 + p) * inner ℝ e₀ y := by
            rw [real_inner_smul_left]
          rw [hiy, abs_le] at hy
          have hy_lb : 2 ≤ inner ℝ e₀ y := by nlinarith [hy.2]
          have hdiff : f₀ - f_plus = -(2 : ℝ) • e₀ := by
            dsimp only [f₀, f_plus]; rw [neg_smul]; abel
          have hinner_diff : inner ℝ (-(2 : ℝ) • e₀) (y - f_plus) =
              -2 * (inner ℝ e₀ y - 2) := by
            dsimp only [f_plus]
            rw [real_inner_smul_left, inner_sub_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, he₀_e₁]
            ring
          rw [hdiff, hinner_diff]
          nlinarith
        have hproj_eq : GameTheory.hilbertProjection
            (resesopStripeSet A (g_delta p) τ 0 (δ p) ρ I f₀ 0)
            (hsol_ball.mono (semiDiscreteSolSet_inter_closedBall_subset_resesopStripeSet τ hA_b hg_b
              (fun _ _ ↦ le_rfl) I f₀ 0))
            (isClosed_resesopStripeSet A (g_delta p) τ 0 (δ p) ρ I f₀ 0).isComplete
            (convex_resesopStripeSet A (g_delta p) τ 0 (δ p) ρ I f₀ 0) f₀ = f_plus :=
          ((GameTheory.eq_hilbertProjection_iff _ _ _).mpr ⟨htarget_mem, hvi⟩).symm
        rw [hstep, hproj_eq]
      have hnot_stop₀ : ¬ IsStoppedAt A (g_delta p) τ 0 (δ p) ρ I f₀ (0 * 1) := by
        intro hstop
        rw [isStoppedAt_def] at hstop
        have h0 := hstop 0 (Finset.mem_Ico.mpr ⟨le_rfl, zero_lt_one⟩)
        rw [h0] at hm₀
        exact Finset.notMem_empty 0 hm₀
      have hstop₁ : IsStoppedAt A (g_delta p) τ 0 (δ p) ρ I f₀ (1 * 1) := by
        rw [isStoppedAt_def]
        intro k hk
        have hk1 : k = 1 := by simp only [Finset.mem_Ico, one_mul] at hk; omega
        rw [hk1, hf₁]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
        rw [mem_discrepancySet_iff] at hm
        have hres1 : ‖A (modIdx 1 1) m f_plus - g_delta p (modIdx 1 1) m‖ = p := by
          have hin : inner ℝ e₀ f_plus = 2 := by
            dsimp only [f_plus]
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq, he₀_norm, he₀_e₁]; ring
          simp only [A, g_delta, innerSL_apply_apply, hin]
          have hsub : (2 : ℝ) - (2 + p) = -p := by ring
          rw [hsub, norm_neg, Real.norm_of_nonneg hp_pos.le]
        rw [hres1] at hm
        dsimp only [τ, δ] at hm
        change 2 * (0 * ρ + p) < p at hm
        linarith
      have hfind : fullStoppingIndex A (g_delta p) τ 0 (δ p) ρ I f₀ = 1 := by
        obtain ⟨hr_stop, hr_min⟩ := isStoppedAt_fullStoppingIndex ⟨1, hstop₁⟩
        have hge : 1 ≤ fullStoppingIndex A (g_delta p) τ 0 (δ p) ρ I f₀ :=
          Nat.pos_of_ne_zero fun hz ↦ hnot_stop₀ (by rwa [hz] at hr_stop)
        have hle : fullStoppingIndex A (g_delta p) τ 0 (δ p) ρ I f₀ ≤ 1 := by
          by_contra hlt; exact hr_min 1 (not_le.mp hlt) hstop₁
        exact le_antisymm hle hge
      rw [hfind, one_mul, hf₁]
    exact tendsto_const_nhds.congr' (hIoo.mono fun p hp ↦ (hval p hp).symm)
  · intro heq
    have hmem := GameTheory.hilbertProjection_mem
      (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ) hsol_ball
      ((isClosed_semiDiscreteSolSet A g).inter Metric.isClosed_closedBall).isComplete
      ((convex_semiDiscreteSolSet A g).inter (convex_closedBall 0 ρ)) f₀
    rw [← heq] at hmem
    exact hfp_out hmem.2

/-- **Sharp repaired regularization theorem for RESESOP-Kaczmarz**: whenever the unconstrained
minimum-distance projection `f⁺ = P_{semiDiscreteSolSet A g}(f₀)` belongs to `Metric.closedBall 0 ρ`
(which holds automatically for `f₀ = 0`), the stopped RESESOP-Kaczmarz iterates
`resesopIter ... (fullStoppingIndex * J)` converge strongly in `X` to `f⁺` as
`(A_eta, g_delta, η, δ) → (A, g, 0, 0)`. -/
theorem tendsto_resesopIter_stopped_of_proj_mem_closedBall
    {A : ∀ j m, X →L[ℝ] Y j m} {g : ∀ j m, Y j m} {I : ℕ → Finset ℕ} (f₀ : X)
    (τ : Fin J → M → ℝ) {ρ : ℝ}
    {P : Type*} {l : Filter P}
    (A_eta : P → ∀ j m, X →L[ℝ] Y j m) (g_delta : P → ∀ j m, Y j m)
    (η δ : P → Fin J → M → ℝ)
    (hA_bound : ∀ p j m, ‖A_eta p j m - A j m‖ ≤ η p j m)
    (hg_bound : ∀ p j m, ‖g_delta p j m - g j m‖ ≤ δ p j m)
    (hτ : ∃ τ_min > 1, ∀ j m, τ_min ≤ τ j m)
    (hη_nonneg : ∀ p j m, 0 ≤ η p j m) (hδ_nonneg : ∀ p j m, 0 ≤ δ p j m) (hρ : 0 ≤ ρ)
    (herr_pos : ∀ p, ∃ err_min > 0, ∀ j m, err_min ≤ η p j m * ρ + δ p j m)
    (hsol : (semiDiscreteSolSet A g).Nonempty)
    (hproj_ball : GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ ∈
      Metric.closedBall 0 ρ)
    (hI : ∃ N ≥ 1, ∀ n, (∀ i ∈ I n, n + 1 - N ≤ i ∧ i ≤ n) ∧ n ∈ I n)
    (ht : ∃ t_bound > 0, ∀ n, ∃ t : ℕ → ℝ, (∀ i ∉ I n, t i = 0) ∧
      (∀ i ∈ I n, |t i| ≤ t_bound) ∧
      sesopKaczmarzIter A g I f₀ (n + 1) =
        sesopKaczmarzIter A g I f₀ n - ∑ i ∈ I n, t i • sesopDir A g I f₀ i)
    (hA_lim : ∀ j m, Tendsto (fun p ↦ A_eta p j m) l (𝓝 (A j m)))
    (hg_lim : ∀ j m, Tendsto (fun p ↦ g_delta p j m) l (𝓝 (g j m)))
    (hη_lim : ∀ j m, Tendsto (fun p ↦ η p j m) l (𝓝 0))
    (hδ_lim : ∀ j m, Tendsto (fun p ↦ δ p j m) l (𝓝 0))
    (hli : ∀ n, sesopKaczmarzIter A g I f₀ n ∉ semiDiscreteSolSet A g →
      LinearIndependent ℝ fun i : ↥((I n).filter (· ≤ n)) ↦ sesopDir A g I f₀ i.1) :
    Tendsto
      (fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀
        (fullStoppingIndex (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ * J))
      l
      (𝓝 (GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀)) := by
  classical
  obtain ⟨N, hN_ge, hI_spec⟩ := hI
  set f_plus := GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
    (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀
  have hfp_sol : f_plus ∈ semiDiscreteSolSet A g := GameTheory.hilbertProjection_mem
    (semiDiscreteSolSet A g) hsol (isClosed_semiDiscreteSolSet A g).isComplete
    (convex_semiDiscreteSolSet A g) f₀
  have hfp_mem : f_plus ∈ semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ := ⟨hfp_sol, hproj_ball⟩
  have hsol_ball : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty := ⟨f_plus, hfp_mem⟩
  have hex_stop : ∀ p, ∃ n, IsStoppedAt (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ n := fun p ↦
    exists_isStoppedAt_resesopIter (hA_bound p) (hg_bound p) hτ (hη_nonneg p) (hδ_nonneg p) hρ
      (herr_pos p) hsol_ball (fun n ↦ (hI_spec n).2) f₀
  have hsesop_lim : Tendsto (sesopKaczmarzIter A g I f₀) atTop (𝓝 f_plus) :=
    tendsto_sesopKaczmarzIter A g I f₀ hsol ⟨N, hN_ge, hI_spec⟩ ht
  have hstat_exact : ∀ {k₀ m : ℕ}, sesopKaczmarzIter A g I f₀ k₀ ∈ semiDiscreteSolSet A g →
      k₀ ≤ m → sesopKaczmarzIter A g I f₀ m = sesopKaczmarzIter A g I f₀ k₀ := by
    intro k₀ m hk₀ hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => rfl
    | succ d' ih =>
      have hk_sol : sesopKaczmarzIter A g I f₀ (k₀ + d') ∈ semiDiscreteSolSet A g :=
        (ih (Nat.le_add_right k₀ d')).symm ▸ hk₀
      have hemp : discrepancySet A g (fun _ _ ↦ 1) 0 0 0 (k₀ + d')
          (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ (k₀ + d')) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun m' hm' ↦ by
          rw [← sesopKaczmarzIter_def, mem_discrepancySet_zero_iff,
            mem_semiDiscreteSolSet_iff.mp hk_sol _ m', sub_self, norm_zero] at hm'
          exact lt_irrefl 0 hm'
      rw [sesopKaczmarzIter_def, show k₀ + (d' + 1) = (k₀ + d') + 1 by omega,
        resesopIter_succ_of_empty A g (fun _ _ ↦ 1) 0 0 0 I f₀ hemp, ← sesopKaczmarzIter_def]
      exact ih (Nat.le_add_right k₀ d')
  have hstep_conv : ∀ n : ℕ,
      Tendsto (fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ n) l
        (𝓝 (sesopKaczmarzIter A g I f₀ n)) := fun n ↦ by
    by_cases hex : ∃ k, sesopKaczmarzIter A g I f₀ k ∈ semiDiscreteSolSet A g
    · let k₀ := Nat.find hex
      have hk₀_sol : sesopKaczmarzIter A g I f₀ k₀ ∈ semiDiscreteSolSet A g := Nat.find_spec hex
      have hk₀_eq : sesopKaczmarzIter A g I f₀ k₀ = f_plus := by
        have hconst : Tendsto (fun _ : ℕ ↦ sesopKaczmarzIter A g I f₀ k₀) atTop
            (𝓝 (sesopKaczmarzIter A g I f₀ k₀)) := tendsto_const_nhds
        have hlim : Tendsto (fun m ↦ sesopKaczmarzIter A g I f₀ (m + k₀)) atTop (𝓝 f_plus) :=
          hsesop_lim.comp (tendsto_add_atTop_nat k₀)
        have hcongr : Tendsto (fun m ↦ sesopKaczmarzIter A g I f₀ (m + k₀)) atTop
            (𝓝 (sesopKaczmarzIter A g I f₀ k₀)) :=
          hconst.congr fun m ↦ (hstat_exact hk₀_sol (Nat.le_add_left k₀ m)).symm
        exact tendsto_nhds_unique hcongr hlim
      have hk₀_mem : sesopKaczmarzIter A g I f₀ k₀ ∈
          semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ := by rwa [hk₀_eq]
      have hli_k₀ : ∀ k < k₀, k ∈ I k ∧
          LinearIndependent ℝ fun i : ↥((I k).filter (· ≤ k)) ↦ sesopDir A g I f₀ i.1 :=
        fun k hk ↦ ⟨(hI_spec k).2, hli k (Nat.find_min hex hk)⟩
      have hk₀_lim := tendsto_resesopIter_sesopKaczmarzIter f₀ τ A_eta g_delta η δ
        hA_bound hg_bound hη_nonneg hsol_ball hA_lim hg_lim hη_lim hδ_lim hli_k₀
      rcases le_or_gt n k₀ with hle | hlt
      · exact tendsto_resesopIter_sesopKaczmarzIter f₀ τ A_eta g_delta η δ
          hA_bound hg_bound hη_nonneg hsol_ball hA_lim hg_lim hη_lim hδ_lim
          fun k hk ↦ hli_k₀ k (lt_of_lt_of_le hk hle)
      · exact tendsto_resesopIter_sesopKaczmarzIter_of_mem_solSet f₀ τ A_eta g_delta η δ
          hA_bound hg_bound hη_nonneg hk₀_mem hk₀_lim hlt.le
    · exact tendsto_resesopIter_sesopKaczmarzIter f₀ τ A_eta g_delta η δ
        hA_bound hg_bound hη_nonneg hsol_ball hA_lim hg_lim hη_lim hδ_lim
        fun k _ ↦ ⟨(hI_spec k).2, hli k fun hk ↦ hex ⟨k, hk⟩⟩
  have hfejer_p : ∀ p {m n : ℕ}, m ≤ n →
      ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ n - f_plus‖ ≤
        ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ m - f_plus‖ := fun p m n hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => rfl
    | succ d' ih =>
      have h1 := norm_resesopIter_succ_sub_sq_add_le τ (hA_bound p) (hg_bound p) (hη_nonneg p) I
        f₀ (m + d') hfp_mem
      have hstep : ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (m + d' + 1) -
            f_plus‖ ≤
          ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (m + d') - f_plus‖ := by
        nlinarith [norm_nonneg (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀
              (m + d' + 1) - f_plus),
          norm_nonneg (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (m + d') - f_plus),
          sq_nonneg ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (m + d' + 1) -
            resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ (m + d')‖]
      exact hstep.trans (ih (Nat.le_add_right m d'))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsesop_lim (ε / 2) (half_pos hε))
  have hN₀_dist : dist (sesopKaczmarzIter A g I f₀ N₀) f_plus < ε / 2 := hN₀ N₀ le_rfl
  have hN₀_ev : ∀ᶠ p in l,
      ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ N₀ - f_plus‖ < ε := by
    have hconv := Metric.tendsto_nhds.mp (hstep_conv N₀) (ε / 2) (half_pos hε)
    refine hconv.mono fun p hp ↦ ?_
    rw [dist_eq_norm] at hp hN₀_dist
    have htri := norm_add_le
      (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ N₀ - sesopKaczmarzIter A g I f₀ N₀)
      (sesopKaczmarzIter A g I f₀ N₀ - f_plus)
    have hsum : (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ N₀ -
          sesopKaczmarzIter A g I f₀ N₀) + (sesopKaczmarzIter A g I f₀ N₀ - f_plus) =
        resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ N₀ - f_plus := by abel
    rw [hsum] at htri
    linarith
  have hm_ev : ∀ m ∈ Finset.range N₀, ∀ᶠ p in l,
      fullStoppingIndex (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ * J = m →
        ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ m - f_plus‖ < ε := by
    intro m _
    let S_m : Set P := {p | fullStoppingIndex (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ * J = m}
    by_cases hfreq : ∃ᶠ p in l, p ∈ S_m
    · have hl_m : (l ⊓ Filter.principal S_m).NeBot := Filter.frequently_iff_neBot.mp hfreq
      have hm_sol : sesopKaczmarzIter A g I f₀ m ∈ semiDiscreteSolSet A g :=
        mem_semiDiscreteSolSet_iff.mpr fun j m_idx ↦ by
          refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
          let l_m := l ⊓ Filter.principal S_m
          have hlim_res : Tendsto (fun p ↦
              ‖A_eta p j m_idx (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ m) -
                g_delta p j m_idx‖) l_m
              (𝓝 ‖A j m_idx (sesopKaczmarzIter A g I f₀ m) - g j m_idx‖) :=
            ((tendsto_clm_apply (hA_lim j m_idx) (hstep_conv m)).sub
              (hg_lim j m_idx)).norm.mono_left inf_le_left
          have hlim_thr : Tendsto (fun p ↦ τ j m_idx * (η p j m_idx * ρ + δ p j m_idx)) l_m
              (𝓝 0) := by
            have h0 := (((hη_lim j m_idx).mul_const ρ).add (hδ_lim j m_idx)).const_mul (τ j m_idx)
            simpa using h0.mono_left inf_le_left
          have hle_ev : ∀ᶠ p in l_m,
              ‖A_eta p j m_idx (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ m) -
                g_delta p j m_idx‖ ≤ τ j m_idx * (η p j m_idx * ρ + δ p j m_idx) := by
            have hp_mem : ∀ᶠ p in l_m, p ∈ S_m :=
              Filter.eventually_iff.mpr (Filter.mem_inf_of_right (Filter.mem_principal_self S_m))
            refine hp_mem.mono fun p hp ↦ ?_
            have hstop_m : IsStoppedAt (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ m := by
              rw [← hp]
              exact (isStoppedAt_fullStoppingIndex_and_eq (hex_stop p)).1
            obtain ⟨k, hk_mem, hk_mod⟩ := exists_mem_Ico_modIdx_eq J m j
            have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk_mem).1
            have hk_eq : resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k =
                resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ m :=
              resesopIter_eq_of_isStoppedAt hstop_m hk_ge
            rw [isStoppedAt_def] at hstop_m
            have hemp_k := hstop_m k hk_mem
            have hm_not : m_idx ∉ discrepancySet (A_eta p) (g_delta p) τ (η p) (δ p) ρ k
                (resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ k) := by
              rw [hemp_k]; simp
            rw [mem_discrepancySet_iff, not_lt, hk_mod, hk_eq] at hm_not
            exact hm_not
          exact le_of_tendsto_of_tendsto hlim_res hlim_thr hle_ev
      have hm_eq : sesopKaczmarzIter A g I f₀ m = f_plus := by
        have hconst : Tendsto (fun _ : ℕ ↦ sesopKaczmarzIter A g I f₀ m) atTop
            (𝓝 (sesopKaczmarzIter A g I f₀ m)) := tendsto_const_nhds
        have hlim : Tendsto (fun d ↦ sesopKaczmarzIter A g I f₀ (d + m)) atTop (𝓝 f_plus) :=
          hsesop_lim.comp (tendsto_add_atTop_nat m)
        have hcongr : Tendsto (fun d ↦ sesopKaczmarzIter A g I f₀ (d + m)) atTop
            (𝓝 (sesopKaczmarzIter A g I f₀ m)) :=
          hconst.congr fun d ↦ (hstat_exact hm_sol (Nat.le_add_left m d)).symm
        exact tendsto_nhds_unique hcongr hlim
      have hconv_m := Metric.tendsto_nhds.mp (hm_eq ▸ hstep_conv m) ε hε
      exact hconv_m.mono fun p hp _ ↦ by simpa [dist_eq_norm] using hp
    · rw [Filter.not_frequently] at hfreq
      exact hfreq.mono fun p hp hpm ↦ absurd hpm hp
  have hall_ev : ∀ᶠ p in l,
      ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ N₀ - f_plus‖ < ε ∧
      ∀ m ∈ Finset.range N₀,
        fullStoppingIndex (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ * J = m →
          ‖resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ m - f_plus‖ < ε :=
    hN₀_ev.and ((Filter.eventually_all_finset (Finset.range N₀)).mpr hm_ev)
  refine hall_ev.mono fun p ⟨hpN, hpm⟩ ↦ ?_
  rw [dist_eq_norm]
  by_cases hle : N₀ ≤ fullStoppingIndex (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ * J
  · exact (hfejer_p p hle).trans_lt hpN
  · exact hpm _ (Finset.mem_range.mpr (not_le.mp hle)) rfl

/-- Zero-initial-guess corollary of `tendsto_resesopIter_stopped_of_proj_mem_closedBall`: when
`f₀ = 0` and `(semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty`, `P_M(0) ∈
Metric.closedBall 0 ρ` automatically, so the stopped RESESOP-Kaczmarz iterates converge to
`P_M(0)`. -/
theorem tendsto_resesopIter_stopped_zero_init
    {A : ∀ j m, X →L[ℝ] Y j m} {g : ∀ j m, Y j m} {I : ℕ → Finset ℕ}
    (τ : Fin J → M → ℝ) {ρ : ℝ}
    {P : Type*} {l : Filter P}
    (A_eta : P → ∀ j m, X →L[ℝ] Y j m) (g_delta : P → ∀ j m, Y j m)
    (η δ : P → Fin J → M → ℝ)
    (hA_bound : ∀ p j m, ‖A_eta p j m - A j m‖ ≤ η p j m)
    (hg_bound : ∀ p j m, ‖g_delta p j m - g j m‖ ≤ δ p j m)
    (hτ : ∃ τ_min > 1, ∀ j m, τ_min ≤ τ j m)
    (hη_nonneg : ∀ p j m, 0 ≤ η p j m) (hδ_nonneg : ∀ p j m, 0 ≤ δ p j m) (hρ : 0 ≤ ρ)
    (herr_pos : ∀ p, ∃ err_min > 0, ∀ j m, err_min ≤ η p j m * ρ + δ p j m)
    (hsol_ball : (semiDiscreteSolSet A g ∩ Metric.closedBall 0 ρ).Nonempty)
    (hI : ∃ N ≥ 1, ∀ n, (∀ i ∈ I n, n + 1 - N ≤ i ∧ i ≤ n) ∧ n ∈ I n)
    (ht : ∃ t_bound > 0, ∀ n, ∃ t : ℕ → ℝ, (∀ i ∉ I n, t i = 0) ∧
      (∀ i ∈ I n, |t i| ≤ t_bound) ∧
      sesopKaczmarzIter A g I 0 (n + 1) =
        sesopKaczmarzIter A g I 0 n - ∑ i ∈ I n, t i • sesopDir A g I 0 i)
    (hA_lim : ∀ j m, Tendsto (fun p ↦ A_eta p j m) l (𝓝 (A j m)))
    (hg_lim : ∀ j m, Tendsto (fun p ↦ g_delta p j m) l (𝓝 (g j m)))
    (hη_lim : ∀ j m, Tendsto (fun p ↦ η p j m) l (𝓝 0))
    (hδ_lim : ∀ j m, Tendsto (fun p ↦ δ p j m) l (𝓝 0))
    (hli : ∀ n, sesopKaczmarzIter A g I 0 n ∉ semiDiscreteSolSet A g →
      LinearIndependent ℝ fun i : ↥((I n).filter (· ≤ n)) ↦ sesopDir A g I 0 i.1) :
    let hsol : (semiDiscreteSolSet A g).Nonempty :=
      ⟨hsol_ball.choose, hsol_ball.choose_spec.1⟩
    Tendsto
      (fun p ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I 0
        (fullStoppingIndex (A_eta p) (g_delta p) τ (η p) (δ p) ρ I 0 * J))
      l
      (𝓝 (GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0)) := by
  intro hsol
  obtain ⟨z₀, hz₀_sol, hz₀_ball⟩ := hsol_ball
  have hproj_ball : GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0 ∈
      Metric.closedBall 0 ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpyth := MonotoneEquation.norm_hilbertProjection_sub_sq_add_le hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0 hz₀_sol
    have hsq :
        ‖GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
          (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0‖ ^ 2 ≤
          ‖z₀‖ ^ 2 := by
      have h0p : ‖0 - GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
          (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0‖ =
          ‖GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
          (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0‖ := by
        rw [zero_sub, norm_neg]
      have h0z : ‖(0 : X) - z₀‖ = ‖z₀‖ := by rw [zero_sub, norm_neg]
      rw [h0p, h0z] at hpyth
      linarith [sq_nonneg ‖GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0 - z₀‖]
    have hnorm_le :
        ‖GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
          (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0‖ ≤
          ‖z₀‖ := by
      nlinarith [norm_nonneg (GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) 0),
        norm_nonneg z₀]
    exact hnorm_le.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hz₀_ball)
  exact tendsto_resesopIter_stopped_of_proj_mem_closedBall 0 τ A_eta g_delta η δ
    hA_bound hg_bound hτ hη_nonneg hδ_nonneg hρ herr_pos hsol hproj_ball hI ht
    hA_lim hg_lim hη_lim hδ_lim hli

/-- **Joint non-vacuity witness for repaired RESESOP-Kaczmarz regularization**: on
`EuclideanSpace ℝ (Fin 2)` with non-zero initial point `f₀ = (0, 1)`, radius `ρ = 3`, exact
operator `A(x₀, x₁) = x₀`, exact data `g = 2`, perturbed operators `A_eta(p)(x₀, x₁) = (1 + p) x₀`,
and perturbed data `g_delta(p) = 2 + p` over `p : {p : ℝ // 0 < p}` as `p → 0⁺`, all hypotheses of
`tendsto_resesopIter_stopped_of_proj_mem_closedBall` hold simultaneously (with `f⁺ = (2, 1) ∈
Metric.closedBall 0 3`), and the stopped RESESOP-Kaczmarz iterates converge strongly to `(2, 1)`. -/
theorem planar_resesopKaczmarz_regularization_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let A : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun _ _ ↦ innerSL ℝ e₀
    let g : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
    let I : ℕ → Finset ℕ := fun n ↦ {n}
    let f₀ : EuclideanSpace ℝ (Fin 2) := e₁
    let τ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
    let ρ : ℝ := 3
    let P := {p : ℝ // 0 < p}
    let l : Filter P := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))
    let A_eta : P → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun p _ _ ↦ (1 + p.1) • innerSL ℝ e₀
    let g_delta : P → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ 2 + p.1
    let η : P → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ p.1
    let δ : P → Fin 1 → Fin 1 → ℝ := fun p _ _ ↦ p.1
    f₀ ≠ 0 ∧ l.NeBot ∧
      ∃ hsol : (semiDiscreteSolSet A g).Nonempty,
        GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
            (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ =
          (2 : ℝ) • e₀ + e₁ ∧
        ((2 : ℝ) • e₀ + e₁) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ ∧
        Tendsto
          (fun p : P ↦ resesopIter (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀
            (fullStoppingIndex (A_eta p) (g_delta p) τ (η p) (δ p) ρ I f₀ * 1))
          l (𝓝 ((2 : ℝ) • e₀ + e₁)) := by
  intro e₀ e₁ A g I f₀ τ ρ P l A_eta g_delta η δ
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_e₁ : inner ℝ e₀ e₁ = 0 := by
    dsimp only [e₀, e₁]; rw [EuclideanSpace.inner_single_left]; simp
  have hadj : ∀ (y : ℝ), (innerSL ℝ e₀).adjoint y = y • e₀ := fun y ↦ by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, innerSL_apply_apply]
    simp [real_inner_smul_left, mul_comm]
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0; have := congrArg norm h0; simp [f₀, he₁_norm] at this
  have hl_neBot : l.NeBot := by
    refine Filter.comap_neBot fun s hs ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    have hr2_mem : (r / 2) ∈ Metric.ball (0 : ℝ) r ∩ Set.Ioi 0 := by
      refine ⟨?_, half_pos hr_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
      linarith
    exact ⟨⟨r / 2, half_pos hr_pos⟩, hr_sub hr2_mem⟩
  let f_plus : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + e₁
  have hfp_sol : f_plus ∈ semiDiscreteSolSet A g := mem_semiDiscreteSolSet_iff.mpr fun _ _ ↦ by
    dsimp only [A, g, f_plus]
    rw [innerSL_apply_apply, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm, he₀_e₁]
    norm_num
  let hsol : (semiDiscreteSolSet A g).Nonempty := ⟨f_plus, hfp_sol⟩
  have hfp_eq : GameTheory.hilbertProjection (semiDiscreteSolSet A g) hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ = f_plus := by
    refine ((GameTheory.eq_hilbertProjection_iff hsol
      (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g)
      (z := f₀) (p := f_plus)).mpr ⟨hfp_sol, fun y hy ↦ ?_⟩).symm
    have hy0 : inner ℝ e₀ y = 2 := by
      simpa [A, g, innerSL_apply_apply] using mem_semiDiscreteSolSet_iff.mp hy 0 0
    have hdiff_f₀ : f₀ - f_plus = -(2 : ℝ) • e₀ := by
      dsimp only [f₀, f_plus]; rw [neg_smul]; abel
    have hdiff_y : inner ℝ e₀ (y - f_plus) = 0 := by
      rw [inner_sub_right, hy0]; dsimp only [f_plus]
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, he₀_e₁]
      ring
    rw [hdiff_f₀, real_inner_smul_left, hdiff_y, mul_zero]
  have hfp_ball : f_plus ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖f_plus‖ ^ 2 = 5 := by
      dsimp only [f_plus]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, he₁_norm,
        real_inner_smul_left, he₀_e₁]
      norm_num
    have hρ : ρ = 3 := rfl
    nlinarith [norm_nonneg f_plus]
  have hsesop_dir0 : sesopDir A g I f₀ 0 = (-2 : ℝ) • e₀ := by
    rw [sesopDir_eq_sum, Fin.sum_univ_one, sesopKaczmarzIter_zero]
    simp only [A, g, f₀, innerSL_apply_apply, he₀_e₁, zero_sub, hadj]
  have hsesop_step1 : sesopKaczmarzIter A g I f₀ 1 = f_plus := by
    have hne₀ : (discrepancySet A g (fun _ _ ↦ 1) 0 0 0 0
        (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0)).Nonempty := by
      refine ⟨0, ?_⟩
      rw [resesopIter_zero, mem_discrepancySet_zero_iff]
      simp [A, g, f₀, innerSL_apply_apply, he₀_e₁]
    have hS₀ : (resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0).Nonempty :=
      ⟨f_plus, semiDiscreteSolSet_subset_sesop_stripeSet A g I f₀ 0 hfp_sol⟩
    rw [sesopKaczmarzIter_def,
      resesopIter_succ_eq_hilbertProjection A g (fun _ _ ↦ 1) 0 0 0 I f₀ hne₀ hS₀, resesopIter_zero]
    have hset : resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0 = semiDiscreteSolSet A g := by
      refine Subset.antisymm (fun y hy ↦ mem_semiDiscreteSolSet_iff.mpr fun _ _ ↦ ?_)
        (semiDiscreteSolSet_subset_sesop_stripeSet A g I f₀ 0)
      have hy0 := mem_stripeInter_iff.mp (by rwa [resesopStripeSet_def] at hy) 0
        (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self 0, le_rfl⟩)
      rw [← sesopDir_def, ← sesopAlpha_def, resesopXi_zero_err_eq, abs_nonpos_iff,
        sub_eq_zero, hsesop_dir0, real_inner_smul_left] at hy0
      have hα : sesopAlpha A g I f₀ 0 = -4 := by
        rw [sesopAlpha_def, resesopAlpha_def, Fin.sum_univ_one, sesopWeight_eq_sub,
          sesopKaczmarzIter_zero]
        simp only [A, g, f₀, innerSL_apply_apply, he₀_e₁, RCLike.inner_apply, conj_trivial]; ring
      rw [hα] at hy0
      have h2 : inner ℝ e₀ y = 2 := by linarith
      simpa [A, g, innerSL_apply_apply] using h2
    refine ((GameTheory.eq_hilbertProjection_iff hS₀
      (isClosed_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0).isComplete
      (convex_resesopStripeSet A g (fun _ _ ↦ 1) 0 0 0 I f₀ 0)).mpr ⟨?_, ?_⟩).symm
    · rw [hset]; exact hfp_sol
    · intro y hy; rw [hset] at hy
      have hy_proj := GameTheory.inner_hilbertProjection_le_zero hsol
        (isClosed_semiDiscreteSolSet A g).isComplete (convex_semiDiscreteSolSet A g) f₀ hy
      rwa [hfp_eq] at hy_proj
  have hsesop_ge1 : ∀ k : ℕ, sesopKaczmarzIter A g I f₀ (k + 1) = f_plus := fun k ↦ by
    induction k with
    | zero => exact hsesop_step1
    | succ k' ih =>
      have hemp : discrepancySet A g (fun _ _ ↦ 1) 0 0 0 (k' + 1)
          (resesopIter A g (fun _ _ ↦ 1) 0 0 0 I f₀ (k' + 1)) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
          rw [← sesopKaczmarzIter_def, ih, mem_discrepancySet_zero_iff,
            mem_semiDiscreteSolSet_iff.mp hfp_sol (modIdx 1 (k' + 1)) m, sub_self, norm_zero] at hm
          exact lt_irrefl 0 hm
      rw [sesopKaczmarzIter_def, resesopIter_succ_of_empty A g (fun _ _ ↦ 1) 0 0 0 I f₀ hemp,
        ← sesopKaczmarzIter_def, ih]
  have hA_b : ∀ (p : P) j m, ‖A_eta p j m - A j m‖ ≤ η p j m := fun p _ _ ↦ by
    dsimp only [A_eta, A, η]
    have hsub : ((1 + p.1) • innerSL ℝ e₀ - innerSL ℝ e₀) = p.1 • innerSL ℝ e₀ := by
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg p.2.le, innerSL_apply_norm, he₀_norm, mul_one]
  have hg_b : ∀ (p : P) j m, ‖g_delta p j m - g j m‖ ≤ δ p j m := fun p _ _ ↦ by
    simp [g_delta, g, δ, abs_of_pos p.2]
  have hval_lim : Tendsto (fun p : P ↦ p.1) l (𝓝 0) :=
    continuousWithinAt_id.tendsto.comp Filter.tendsto_comap
  have hA_lim : ∀ j m, Tendsto (fun p : P ↦ A_eta p j m) l (𝓝 (A j m)) := fun _ _ ↦ by
    dsimp only [A_eta, A]
    have h1 : Tendsto (fun p : P ↦ (1 : ℝ) + p.1) l (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hval_lim
    rw [add_zero] at h1
    simpa only [one_smul] using h1.smul_const (innerSL ℝ e₀)
  have hg_lim : ∀ j m, Tendsto (fun p : P ↦ g_delta p j m) l (𝓝 (g j m)) := fun _ _ ↦ by
    dsimp only [g_delta, g]
    simpa using tendsto_const_nhds.add hval_lim
  have hconv := tendsto_resesopIter_stopped_of_proj_mem_closedBall (ρ := ρ) f₀ τ A_eta g_delta η δ
    hA_b hg_b ⟨2, by norm_num, fun _ _ ↦ le_rfl⟩
    (fun p _ _ ↦ p.2.le) (fun p _ _ ↦ p.2.le) (by norm_num [ρ])
    (fun p ↦ ⟨p.1, p.2, fun _ _ ↦ by dsimp only [η, δ, ρ]; linarith [p.2]⟩)
    hsol (by rwa [hfp_eq])
    ⟨1, le_rfl, fun n ↦ ⟨fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; omega,
      Finset.mem_singleton_self n⟩⟩
    ⟨1, zero_lt_one, fun n ↦ by
      cases n with
      | zero =>
        refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i hi ↦ ?_,
          fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; simp, ?_⟩
        · dsimp only; split_ifs with h
          · exact absurd h (by simpa [I] using hi)
          · rfl
        · rw [hsesop_step1, sesopKaczmarzIter_zero]
          simp only [I, Finset.sum_singleton, ↓reduceIte, one_smul, hsesop_dir0]
          dsimp only [f₀, f_plus]; rw [neg_smul]; abel
      | succ k =>
        refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ by norm_num, ?_⟩
        rw [hsesop_ge1 (k + 1), hsesop_ge1 k]; simp⟩
    hA_lim hg_lim (fun _ _ ↦ hval_lim) (fun _ _ ↦ hval_lim)
    (fun n hn_not ↦ by
      cases n with
      | zero =>
        have hsub : Subsingleton ↥((I 0).filter (· ≤ 0)) := ⟨fun x y ↦ Subtype.ext <| by
          have hx := x.2; have hy := y.2
          simp only [I, Finset.mem_filter, Finset.mem_singleton] at hx hy
          omega⟩
        refine (linearIndependent_subsingleton_index_iff _).mpr fun x ↦ ?_
        have hx0 : x.1 = 0 := by
          have hx := x.2; simp only [Finset.mem_filter, Finset.mem_singleton] at hx; exact hx.1
        rw [hx0, hsesop_dir0]
        intro h0
        have hnorm := congrArg norm h0
        rw [norm_smul, Real.norm_of_nonpos (by norm_num), he₀_norm, norm_zero] at hnorm
        norm_num at hnorm
      | succ k => exact False.elim (hn_not (hsesop_ge1 k ▸ hfp_sol)))
  rw [hfp_eq] at hconv
  exact ⟨hf₀_ne, hl_neBot, hsol, hfp_eq, hfp_ball, hconv⟩

end RegularizationAnalysis

end Papers.arxiv_2403_08714

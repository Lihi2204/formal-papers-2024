module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v1, https://arxiv.org/abs/2408.09661v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.SensitivityConsistency
public import Papers.arxiv_2408_09661.SubproblemAndArmijo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# EBSA Descent Convergence and Counterexample to Unguarded Theorem 4.4

Subsequential KKT convergence on $K_1$, uniform sensitivity-matrix boundedness along $K_1$,
repaired global descent convergence (Theorem 4.4) showing infinitely many approximate-stationarity
steps $k \in K_1$ with $\|d_k\| < \tau_k$ and $\tau_k \to 0$ under trial-point consistency, and a
smooth strongly regular 2-cycle counterexample refuting the unguarded Theorem 4.4 statement.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.isLowerKKT_of_inK1_subseq`: limit of any convergent
  $K_1$-subsequence (with $\gamma_k \to 0$) is a lower-level KKT pair.
- `Papers.arxiv_2408_09661.BilevelProblem.exists_norm_vtilde_bound_of_inK1`: uniform boundedness
  of $\{\tilde{V}_k : k \in K_1\}$ under bounded iterates and cluster-point regularity.
- `Papers.arxiv_2408_09661.BilevelProblem.infinite_inStationary_of_bounded_of_trial_consistent`:
  repaired Theorem 4.4.
- `Papers.arxiv_2408_09661.exists_counterexample_thm_4_4_two_cycle`: genuine 2-cycle
  counterexample satisfying all assumptions of Theorem 4.4 (and Theorem 4.5 without
  $K_S$-infinitude) where $K_1 = \mathbb{N}$ yet $\|d_k\| \ge \tau_k$ for all $k$.

## Source correspondence

- `arXiv:2408.09661v1`, Section 4.1 (`Theorem \ref{al-d}`, lines 2595-2689).

## Formalization Notes

- In `arXiv:2408.09661v1`, Section 4.1, Theorem 4.4 (`\label{al-d}`, lines 2595-2689) omits both
  iterate boundedness and lower-level trial-point consistency
  $\tilde{y}_{k+1} - y(x_{k+1}) \to 0$ along $K_1$; even with bounded iterates, exact lower-level
  solutions $y_{k+1} = y(x_k)$, $K_1 = \mathbb{N}$, and all regularity assumptions globally, an
  alternating 2-cycle can keep $\|d_k\| = 1 \ge \tau_k$ forever
  (`exists_counterexample_thm_4_4_two_cycle`).
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sol (l m : ℕ) := WithLp 2 (Euc l × Euc m)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma tendsto_finset_sum {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {l : Filter α} {f : ι → α → E} {b : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Lower-Level KKT Limit and Sensitivity Boundedness Along $K_1$ -/

/-- Any cluster point $(\bar{x}, \bar{y}, \bar{u})$ of a convergent $K_1$-subsequence
$(x_{\varphi(j)}, y_{\varphi(j)+1}, s_{\varphi(j)+1})$ is a KKT pair of $(P_{\bar{x}})$. -/
theorem isLowerKKT_of_inK1_subseq (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hK1 : ∀ j, tr.inK1 P (φ j)) {xBar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin l)} {uBar : EuclideanSpace ℝ (Fin m)}
    (hconv_x : Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar))
    (hconv_y : Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar))
    (hconv_s : Tendsto (fun j ↦ tr.s (φ j + 1)) atTop (𝓝 uBar)) :
    P.IsLowerKKT xBar yBar uBar := by
  have hInfK1 : Set.Infinite {k | tr.inK1 P k} :=
    (Set.infinite_range_of_injective hφ.injective).mono (by rintro _ ⟨j, rfl⟩; exact hK1 j)
  have hγ0 : Tendsto (fun j ↦ tr.γ (φ j)) atTop (𝓝 0) :=
    (hrun.tendsto_γ_zero_of_infinite_inK1 hcfg hInfK1).comp hφ.tendsto_atTop
  have hr0 : Tendsto (fun j ↦ tr.r (φ j)) atTop (𝓝 0) :=
    (hrun.tendsto_r_zero hcfg).comp hφ.tendsto_atTop
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hsm' := P.hasStandingSmoothness_def.mp hsmooth
  have hg_cont : Continuous (fun xy : Euc d × Euc l ↦ P.lowerIneq xy.1 xy.2) :=
    hsm'.2.2.2.2.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hgradf_cont : Continuous (fun xy : Euc d × Euc l ↦ ∇ (P.lowerObj xy.1) xy.2) :=
    (P.contDiff_grad_lowerObj_sm hsmooth).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hgradg_cont : ∀ i : Fin m, Continuous (fun xy : Euc d × Euc l ↦
      ∇ (fun y' ↦ P.lowerIneq xy.1 y' i) xy.2) := fun i ↦
    (P.contDiff_grad_lowerIneq_sm hsmooth i).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.continuous
  have hxy := hconv_x.prodMk_nhds hconv_y
  have hs_eq : ∀ j (i : Fin m), tr.s (φ j + 1) i =
      P.sbalKappa (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j)) i /
        tr.ρ (φ j) := fun j i ↦ by
    rw [(hrunD.2.2.2.2 (φ j) (hK1 j)).2.2.2.1, hrunD.2.2.1 (φ j) i]
  have hpsi0 : ∀ i : Fin m, Tendsto (fun j ↦
      P.sbalPsi (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j)) i)
      atTop (𝓝 0) := fun i ↦ squeeze_zero_norm
    (fun j ↦ (PiLp.norm_apply_le _ i).trans (EBSASequence.inK1_iff.mp (hK1 j))) hγ0
  have hz_lim : ∀ i : Fin m, Tendsto (fun j ↦
      P.sbalZ (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j)) (tr.y (φ j + 1)) (tr.s (φ j)) i)
      atTop (𝓝 (-P.lowerIneq xBar yBar i)) := fun i ↦ by
    have hgi : Tendsto (fun j ↦ P.lowerIneq (tr.x (φ j)) (tr.y (φ j + 1)) i) atTop
        (𝓝 (P.lowerIneq xBar yBar i)) :=
      ((ep i).continuous.comp hg_cont).tendsto (xBar, yBar) |>.comp hxy
    simpa [sbalPsi_apply] using (hpsi0 i).sub hgi
  have hs_coord : ∀ i : Fin m, Tendsto (fun j ↦ tr.s (φ j + 1) i) atTop (𝓝 (uBar i)) :=
    fun i ↦ ((ep i).continuous.tendsto uBar).comp hconv_s
  refine (P.isLowerKKT_iff_gradient).mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hnn : 0 ≤ -P.lowerIneq xBar yBar i := ge_of_tendsto (hz_lim i)
      (Eventually.of_forall fun j ↦ P.sbalZ_nonneg (hrun.r_pos hcfg (φ j)).le
        (hrun.ρ_pos hcfg (φ j)) _ _ _ i)
    linarith
  · exact ge_of_tendsto (hs_coord i)
      (Eventually.of_forall fun j ↦ (hrun.s_pos_succ hcfg (φ j) i).le)
  · have hprod0 : Tendsto (fun j ↦ P.sbalZ (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
        (tr.y (φ j + 1)) (tr.s (φ j)) i * tr.s (φ j + 1) i) atTop (𝓝 0) :=
      hr0.congr fun j ↦ by
        rw [hs_eq j i, mul_div_assoc', P.sbalZ_mul_sbalKappa (hrun.r_pos hcfg _).le
          (hrun.ρ_pos hcfg _), mul_div_cancel_left₀ _ (hrun.ρ_pos hcfg _).ne']
    have hmul := tendsto_nhds_unique ((hz_lim i).mul (hs_coord i)) hprod0
    linarith
  · have hphi0 : Tendsto (fun j ↦ P.sbalPhi (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
        (tr.y (φ j + 1)) (tr.s (φ j))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j ↦ hrunD.2.1 (φ j)) hγ0
    have hphi_lim : Tendsto (fun j ↦ P.sbalPhi (tr.r (φ j)) (tr.ρ (φ j)) (tr.x (φ j))
        (tr.y (φ j + 1)) (tr.s (φ j))) atTop (𝓝 (∇ (P.lowerObj xBar) yBar +
          ∑ i : Fin m, uBar i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)) := by
      have h1 := (hgradf_cont.tendsto (xBar, yBar)).comp hxy
      have h2 := tendsto_finset_sum Finset.univ fun i _ ↦
        (hs_coord i).smul ((hgradg_cont i).tendsto (xBar, yBar) |>.comp hxy)
      exact (h1.add h2).congr fun j ↦ by
        rw [P.sbalPhi_def]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Function.comp_apply]; rw [hs_eq j i]
    exact tendsto_nhds_unique hphi_lim hphi0

/-- Under bounded iterates $(x_k, y_{k+1})$ and extended LICQ plus strong regularity at every
$K_1$-cluster point, the sensitivity operators $\{\tilde{V}_k : k \in K_1\}$ are uniformly
bounded. -/
theorem exists_norm_vtilde_bound_of_inK1 (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {cfg : EBSASettings} {tr : EBSASequence d l m p q}
    (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    {Rxy : ℝ} (hBdd : ∀ k : ℕ, ‖WithLp.toLp 2 (tr.x k, tr.y (k + 1))‖ ≤ Rxy)
    (hreg : ∀ (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, tr.inK1 P (φ j)) ∧
        Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar) ∧
        Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar)) →
      P.HasExtendedLowerLICQ xBar yBar ∧
        ∀ uBar : EuclideanSpace ℝ (Fin m), P.IsLowerKKT xBar yBar uBar →
          P.HasLowerStrongRegularity xBar yBar uBar) :
    ∃ B_v : ℝ, 0 ≤ B_v ∧ ∀ k : ℕ, tr.inK1 P k → ‖tr.Vtilde k‖ ≤ B_v := by
  classical
  by_contra hUnbdd
  have hex : ∀ (M : ℝ) (J : ℕ), ∃ k > J, tr.inK1 P k ∧ M < ‖tr.Vtilde k‖ := fun M J ↦ by
    let F := (Finset.range (J + 1)).fold max (0 : ℝ) fun k ↦
      if tr.inK1 P k then ‖tr.Vtilde k‖ else 0
    by_contra hnone; push Not at hnone
    refine hUnbdd ⟨max M F, le_max_of_le_right <| by_contra fun hlt ↦ lt_irrefl 0
        ((Finset.fold_max_lt (0 : ℝ)).mp (not_le.mp hlt)).1, fun k hk ↦ ?_⟩
    by_cases hle : k ≤ J
    · have hF := ((Finset.fold_max_le F).mp le_rfl).2 k
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hF
      exact hF.trans (le_max_right _ _)
    · exact (hnone k (not_le.mp hle) hk).trans (le_max_left _ _)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex (1 : ℝ) 0))
    fun n prev ↦ Classical.choose (hex ((n : ℝ) + 2) prev)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hex ((n : ℝ) + 2) (φ n))).1
  have hφK1 : ∀ n, tr.inK1 P (φ n) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex (1 : ℝ) 0)).2.1
    | succ m => exact (Classical.choose_spec (hex ((m : ℝ) + 2) (φ m))).2.1
  have hφ_gt : ∀ n : ℕ, (n + 1 : ℝ) < ‖tr.Vtilde (φ n)‖ := fun n ↦ by
    cases n with
    | zero => rw [Nat.cast_zero, zero_add]; exact (Classical.choose_spec (hex (1 : ℝ) 0)).2.2
    | succ m =>
      have hm := (Classical.choose_spec (hex ((m : ℝ) + 2) (φ m))).2.2; push_cast; linarith
  have hxy_sub : ∀ n, WithLp.toLp 2 (tr.x (φ n), tr.y (φ n + 1)) ∈
      Metric.closedBall (0 : WithLp 2 (Euc d × Euc l)) Rxy := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hBdd (φ n)
  obtain ⟨xyBar, _, θ₁, hθ₁, hxy_lim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (Euc d × Euc l)) Rxy).tendsto_subseq hxy_sub
  let xBar := xyBar.ofLp.1; let yBar := xyBar.ofLp.2
  have hx_lim : Tendsto (fun j ↦ tr.x (φ (θ₁ j))) atTop (𝓝 xBar) :=
    ((WithLp.fstL 2 ℝ (Euc d) (Euc l)).continuous.tendsto xyBar).comp hxy_lim
  have hy_lim : Tendsto (fun j ↦ tr.y (φ (θ₁ j) + 1)) atTop (𝓝 yBar) :=
    ((WithLp.sndL 2 ℝ (Euc d) (Euc l)).continuous.tendsto xyBar).comp hxy_lim
  have hxy_lim' : Tendsto (fun j ↦ WithLp.toLp 2 (tr.x (φ (θ₁ j)), tr.y (φ (θ₁ j) + 1))) atTop
      (𝓝 (WithLp.toLp 2 (xBar, yBar))) := by
    rw [show WithLp.toLp 2 (xBar, yBar) = xyBar from WithLp.toLp_ofLp 2 xyBar]; exact hxy_lim
  have hreg_pt := hreg xBar yBar ⟨φ ∘ θ₁, hφ.comp hθ₁, fun j ↦ hφK1 (θ₁ j), hx_lim, hy_lim⟩
  obtain ⟨Bs, hBs⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (P.isBounded_s_of_inK1_subseq hsmooth hcfg hrun (hφ.comp hθ₁) (fun j ↦ hφK1 (θ₁ j))
      hxy_lim' hreg_pt.1)
  obtain ⟨uBar, _, θ₂, hθ₂, hs_lim⟩ :=
    (isCompact_closedBall (0 : Euc m) Bs).tendsto_subseq fun j ↦ hBs ⟨j, rfl⟩
  let ψ : ℕ → ℕ := fun j ↦ φ (θ₁ (θ₂ j))
  have hψ : StrictMono ψ := hφ.comp (hθ₁.comp hθ₂)
  have hψK1 : ∀ j, tr.inK1 P (ψ j) := fun j ↦ hφK1 (θ₁ (θ₂ j))
  have hkkt := P.isLowerKKT_of_inK1_subseq hsmooth hcfg hrun hψ hψK1
    (hx_lim.comp hθ₂.tendsto_atTop) (hy_lim.comp hθ₂.tendsto_atTop) hs_lim
  have hsr := hreg_pt.2 uBar hkkt
  obtain ⟨VFull, _, θ₃, hθ₃, hV_lim, _⟩ := P.exists_subseq_vtilde_mem_clarkeBoundSet hsmooth hcfg
    hrun hψ hψK1 (hx_lim.comp hθ₂.tendsto_atTop) (hy_lim.comp hθ₂.tendsto_atTop) hs_lim hkkt hsr
  have hnorm_lim := hV_lim.norm
  have hnorm_top : Tendsto (fun j ↦ ‖tr.Vtilde (ψ (θ₃ j))‖) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (hφ_gt (θ₁ (θ₂ (θ₃ j)))).le)
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (hθ₁.comp (hθ₂.comp hθ₃)).tendsto_atTop).atTop_add tendsto_const_nhds)
  exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim hnorm_top

private lemma grad_upperAugLagrangian_slices (P : BilevelProblem d l m p q)
    (hU : P.HasUpperRegularity) {c : ℝ} (hc : 0 < c)
    (lam : Euc p) (mu : Euc q) (x : Euc d) (y : Euc l) :
    ∇ (fun x' ↦ P.upperAugLagrangian c lam mu x' y) x =
      (∇ (fun z : WithLp 2 (Euc d × Euc l) ↦
        P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) (WithLp.toLp 2 (x, y))).ofLp.1 ∧
    ∇ (P.upperAugLagrangian c lam mu x) y =
      (∇ (fun z : WithLp 2 (Euc d × Euc l) ↦
        P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2) (WithLp.toLp 2 (x, y))).ofLp.2 := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm
  let θ : WithLp 2 (Euc d × Euc l) → ℝ := fun z ↦ P.upperAugLagrangian c lam mu z.ofLp.1 z.ofLp.2
  have hθ := hasGradientAt_iff_hasFDerivAt.mp
    (P.differentiableAt_upperAugLagrangian hU hc lam mu (e (x, y))).hasGradientAt
  refine ⟨(hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient,
      (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient⟩
  · convert hθ.comp x (e.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)))
      using 1 <;> [ext x'; ext dx]
    · rfl
    · change inner ℝ (∇ θ (e (x, y))).ofLp.1 dx = inner ℝ (∇ θ (e (x, y))) (e (dx, 0))
      rw [show e (dx, 0) = WithLp.toLp 2 (dx, (0 : Euc l)) from rfl, WithLp.prod_inner_apply]
      simp
  · convert hθ.comp y (e.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)))
      using 1 <;> [ext y'; ext dy]
    · rfl
    · change inner ℝ (∇ θ (e (x, y))).ofLp.2 dy = inner ℝ (∇ θ (e (x, y))) (e (0, dy))
      rw [show e (0, dy) = WithLp.toLp 2 ((0 : Euc d), dy) from rfl, WithLp.prod_inner_apply]
      simp

private lemma bddBelow_decrease_contradiction {φ : ℕ → ℝ} {K : ℕ → Prop} {K₂ : ℕ} {Δ M : ℝ}
    (hΔ : 0 < Δ) (hInf : Set.Infinite {k | K k}) (hM : ∀ k, M ≤ φ k)
    (hstep : ∀ k ≥ K₂, (K k → φ (k + 1) - φ k ≤ -Δ) ∧ (¬ K k → φ (k + 1) - φ k ≤ 0)) :
    False := by
  classical
  have hind : ∀ n : ℕ, ∃ N ≥ K₂,
      φ N ≤ φ K₂ - (((Finset.Ico K₂ N).filter K).card : ℝ) * Δ ∧
      n ≤ ((Finset.Ico K₂ N).filter K).card := by
    have hbound : ∀ N ≥ K₂, φ N ≤ φ K₂ - (((Finset.Ico K₂ N).filter K).card : ℝ) * Δ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        rw [Nat.Ico_succ_right_eq_insert_Ico hN, Finset.filter_insert]
        split_ifs with hKN
        · rw [Finset.card_insert_of_notMem (by simp)]
          push_cast; linarith [(hstep N hN).1 hKN]
        · linarith [(hstep N hN).2 hKN]
    intro n
    induction n with
    | zero => exact ⟨K₂, le_rfl, hbound K₂ le_rfl, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨N, hN_ge, _, hcard⟩ := ih
      obtain ⟨m, hmK, hm_gt⟩ := hInf.exists_gt N
      have hsub : insert m ((Finset.Ico K₂ N).filter K) ⊆ (Finset.Ico K₂ (m + 1)).filter K := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hN_ge.trans hm_gt.le, by omega⟩, hmK⟩
        · rcases Finset.mem_filter.mp hx' with ⟨hI, hKx⟩
          rcases Finset.mem_Ico.mp hI with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by omega⟩, hKx⟩
      have hcard' := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem fun hm ↦
        lt_asymm hm_gt (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2] at hcard'
      exact ⟨m + 1, by omega, hbound (m + 1) (by omega), by omega⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((φ K₂ - M) / Δ)
  obtain ⟨N, _, hφN, hcard⟩ := hind n
  have h1 : (n : ℝ) * Δ ≤ (((Finset.Ico K₂ N).filter K).card : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hΔ.le
  have h2 := (div_lt_iff₀ hΔ).mp hn
  linarith [hM N]

/-- Repaired **Theorem 4.4**: assuming iterate boundedness, cluster-point
regularity along $K_1$, and lower-level trial consistency $y_{k+1} - y(x_k) \to 0$ and
$\tilde{y}_{k+1} - y(x_{k+1}) \to 0$ along $K_1$, the approximate stationarity step
$\|d_k\| < \tau_k$ holds infinitely often and $\tau_k \to 0$. -/
theorem infinite_inStationary_of_bounded_of_trial_consistent (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (hU : P.HasUpperRegularity) {cfg : EBSASettings}
    {tr : EBSASequence d l m p q} (hcfg : cfg.WellFormed) (hrun : P.IsEBSARun cfg tr)
    (hK1_inf : Set.Infinite {k | tr.inK1 P k})
    {Rxy : ℝ} (hBdd : ∀ k : ℕ, ‖WithLp.toLp 2 (tr.x k, tr.y (k + 1))‖ ≤ Rxy)
    (hreg : ∀ (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, tr.inK1 P (φ j)) ∧
        Tendsto (fun j ↦ tr.x (φ j)) atTop (𝓝 xBar) ∧
        Tendsto (fun j ↦ tr.y (φ j + 1)) atTop (𝓝 yBar)) →
      P.HasExtendedLowerLICQ xBar yBar ∧
        ∀ uBar : EuclideanSpace ℝ (Fin m), P.IsLowerKKT xBar yBar uBar →
          P.HasLowerStrongRegularity xBar yBar uBar)
    {ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    (htrial_y : Tendsto (fun k ↦ tr.y (k + 1) - ySol (tr.x k))
      (atTop ⊓ Filter.principal {k | tr.inK1 P k}) (𝓝 0))
    (htrial_yTilde : Tendsto (fun k ↦ tr.yTilde (k + 1) - ySol (tr.x (k + 1)))
      (atTop ⊓ Filter.principal {k | tr.inK1 P k}) (𝓝 0)) :
    Set.Infinite {k | tr.inStationary P k} ∧ Tendsto tr.τ atTop (𝓝 0) := by
  suffices hStat : Set.Infinite {k | tr.inStationary P k} from
    ⟨hStat, hrun.tendsto_τ_zero_of_infinite_inStationary hcfg hStat⟩
  by_contra hNotStat
  obtain ⟨K₀, hK₀⟩ := (Set.not_infinite.mp hNotStat).bddAbove
  set k₀ := K₀ + 1
  have hns : ∀ k ≥ k₀, ¬ tr.inStationary P k := fun k hk hS ↦
    not_le_of_gt (Nat.lt_of_succ_le hk) (hK₀ hS)
  have hrunD := (isEBSARun_def P cfg tr).mp hrun
  have hcfgD := (EBSASettings.wellFormed_def cfg).mp hcfg
  have hconst : ∀ k ≥ k₀,
      tr.c k = tr.c k₀ ∧ tr.lam k = tr.lam k₀ ∧ tr.mu k = tr.mu k₀ ∧ tr.τ k = tr.τ k₀ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k hk ih =>
      have hc1 : tr.c (k + 1) = tr.c k := (hrun.c_step k).2 fun h ↦ hns k hk h.1
      have hτ1 : tr.τ (k + 1) = tr.τ k := (hrun.τ_step k).2 (hns k hk)
      have hlm : tr.lam (k + 1) = tr.lam k ∧ tr.mu (k + 1) = tr.mu k := by
        by_cases hK : tr.inK1 P k
        · have hnd : ¬ ‖tr.dDir k‖ < tr.τ k := fun hd ↦
            hns k hk (EBSASequence.inStationary_iff.mpr ⟨hK, hd⟩)
          have ht := (hrunD.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.2.2.2 hnd
          exact ⟨ht.1, ht.2.1⟩
        · have hf := hrunD.2.2.2.1 k hK
          exact ⟨hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2⟩
      exact ⟨hc1.trans ih.1, hlm.1.trans ih.2.1, hlm.2.trans ih.2.2.1, hτ1.trans ih.2.2.2⟩
  set c₀ := tr.c k₀; set lam₀ := tr.lamBar cfg k₀; set mu₀ := tr.muBar cfg k₀
  set τ₀ := tr.τ k₀
  have hbar_const : ∀ k ≥ k₀, tr.lamBar cfg k = lam₀ ∧ tr.muBar cfg k = mu₀ := fun k hk ↦
    ⟨by ext i; rw [EBSASequence.lamBar_apply, (hconst k hk).2.1, ← EBSASequence.lamBar_apply],
     by ext j; rw [EBSASequence.muBar_apply, (hconst k hk).2.2.1, ← EBSASequence.muBar_apply]⟩
  have hc₀ : 0 < c₀ := hrun.c_pos hcfg k₀
  have hτ₀ : 0 < τ₀ := hrun.τ_pos hcfg k₀
  have hRxy : 0 ≤ Rxy := (norm_nonneg _).trans (hBdd 0)
  have hx_le : ∀ k, ‖tr.x k‖ ≤ Rxy := fun k ↦
    (WithLp.norm_fst_le _ (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))).trans (hBdd k)
  have hy_le : ∀ k, ‖tr.y (k + 1)‖ ≤ Rxy := fun k ↦
    (WithLp.norm_snd_le _ (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))).trans (hBdd k)
  obtain ⟨B_v, hBv_nn, hBv⟩ :=
    P.exists_norm_vtilde_bound_of_inK1 hsmooth hcfg hrun hBdd hreg
  have hVk_le : ∀ k, tr.inK1 P k → ‖tr.V k‖ ≤ B_v := fun k hK ↦
    ContinuousLinearMap.opNorm_le_bound _ hBv_nn fun dx ↦ by
      rw [EBSASequence.V_apply]
      exact (WithLp.norm_fst_le _ (tr.Vtilde k dx)).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hBv k hK) (norm_nonneg dx)))
  let E := WithLp 2 (Euc d × Euc l)
  let θ : E → ℝ := fun z ↦ P.upperAugLagrangian c₀ lam₀ mu₀ z.ofLp.1 z.ofLp.2
  obtain ⟨_, _, hLg₀⟩ :=
    P.exists_lipschitzOnWith_gradient_upperAugLagrangian_closedBall hU hc₀ lam₀ mu₀ Rxy
  obtain ⟨zMax, _, hzMax⟩ := (isCompact_closedBall (0 : E) Rxy).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hRxy⟩ hLg₀.continuousOn.norm
  set M_g := ‖∇ θ zMax‖
  have hMg_nn : 0 ≤ M_g := norm_nonneg _
  have hgrad_bd : ∀ k, ‖∇ θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))‖ ≤ M_g := fun k ↦
    hzMax (by rw [Metric.mem_closedBall, dist_zero_right]; exact hBdd k)
  set B_d := (1 + B_v) * M_g
  have hBd_nn : 0 ≤ B_d := by positivity
  have hd_le : ∀ k ≥ k₀, tr.inK1 P k → ‖tr.dDir k‖ ≤ B_d := fun k hk hK ↦ by
    have hck := (hconst k hk).1
    have hlamk := (hbar_const k hk).1; have hmuk := (hbar_const k hk).2
    have hd_eq := (hrunD.2.2.2.2 k hK).2.2.2.2.2.1
    rw [hck, hlamk, hmuk] at hd_eq
    have hsl := P.grad_upperAugLagrangian_slices hU hc₀ lam₀ mu₀ (tr.x k) (tr.y (k + 1))
    rw [hd_eq, norm_neg, hsl.1, hsl.2]
    have h1 := WithLp.norm_fst_le _ (∇ θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1))))
    have h2 := WithLp.norm_snd_le _ (∇ θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1))))
    have hadj : ‖(tr.V k).adjoint‖ = ‖tr.V k‖ :=
      (ContinuousLinearMap.adjoint : (Euc d →L[ℝ] Euc l) ≃ₗᵢ[ℝ] (Euc l →L[ℝ] Euc d)).norm_map _
    calc ‖(∇ θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))).ofLp.1 +
          (tr.V k).adjoint (∇ θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))).ofLp.2‖
        ≤ ‖(∇ θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))).ofLp.1‖ +
          ‖(tr.V k).adjoint‖ * ‖(∇ θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))).ofLp.2‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ M_g + B_v * M_g := by
          gcongr
          · exact h1.trans (hgrad_bd k)
          · rw [hadj]; exact hVk_le k hK
          · exact h2.trans (hgrad_bd k)
      _ = B_d := by dsimp [B_d]; ring
  set R_θ := 2 * Rxy + B_d + B_v * B_d + 2
  have hR_le : Rxy ≤ R_θ := by dsimp [R_θ]; nlinarith [mul_nonneg hBv_nn hBd_nn]
  obtain ⟨L_θ, hLθ, hLipGrad⟩ :=
    P.exists_lipschitzOnWith_gradient_upperAugLagrangian_closedBall hU hc₀ lam₀ mu₀ R_θ
  obtain ⟨K_θ, hKθ, hLipθ⟩ :=
    P.exists_lipschitzOnWith_upperAugLagrangian_closedBall hU hc₀ lam₀ mu₀ R_θ
  set αMin := min 1 (cfg.β * (2 * (1 - cfg.δ₀)) / ((L_θ : ℝ) * (1 + B_v ^ 2)))
  have hαMin_pos : 0 < αMin := lt_min zero_lt_one
    (div_pos (mul_pos hcfgD.2.1 (by linarith [hcfgD.2.2.2.2.1]))
      (mul_pos (by exact_mod_cast hLθ) (by positivity)))
  set Δ := αMin * cfg.δ₀ * τ₀ ^ 2
  have hΔ_pos : 0 < Δ := mul_pos (mul_pos hαMin_pos hcfgD.2.2.2.1) (sq_pos_of_pos hτ₀)
  have hKθ_pos : (0 : ℝ) < (K_θ : ℝ) := by exact_mod_cast hKθ
  set η := min 1 (Δ / (4 * (K_θ : ℝ)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hΔ_pos (by positivity))
  have hev_y : ∀ᶠ k in atTop, tr.inK1 P k → ‖tr.y (k + 1) - ySol (tr.x k)‖ < η :=
    (eventually_inf_principal.mp (Metric.tendsto_nhds.mp htrial_y η hη_pos)).mono fun k hk hK ↦ by
      simpa [dist_zero_right] using hk hK
  have hev_yT : ∀ᶠ k in atTop, tr.inK1 P k → ‖tr.yTilde (k + 1) - ySol (tr.x (k + 1))‖ < η :=
    (eventually_inf_principal.mp (Metric.tendsto_nhds.mp htrial_yTilde η hη_pos)).mono
      fun k hk hK ↦ by simpa [dist_zero_right] using hk hK
  obtain ⟨K_y, hKy⟩ := hev_y.exists_forall_of_atTop
  obtain ⟨K_yT, hKyT⟩ := hev_yT.exists_forall_of_atTop
  set K₂ := max k₀ (max K_y K_yT)
  obtain ⟨M, hMlb⟩ := ((P.hasUpperRegularity_def).mp hU).2.2.2 c₀ lam₀ mu₀ hc₀
  refine bddBelow_decrease_contradiction (φ := fun k ↦ θ (WithLp.toLp 2 (tr.x k, ySol (tr.x k))))
    (K := fun k ↦ tr.inK1 P k) (K₂ := K₂) (half_pos hΔ_pos) hK1_inf
    (fun k ↦ hMlb ⟨(tr.x k, ySol (tr.x k)), rfl⟩) fun k hk ↦ ⟨fun hK ↦ ?_, fun hnK ↦ ?_⟩
  · have hkk₀ : k ≥ k₀ := (le_max_left _ _).trans hk
    have hk_y : k ≥ K_y := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hk_yT : k ≥ K_yT := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hck := (hconst k hkk₀).1
    have hlamk := (hbar_const k hkk₀).1; have hmuk := (hbar_const k hkk₀).2
    have hτk := (hconst k hkk₀).2.2.2
    have hd_bd := hd_le k hkk₀ hK
    have hV_bd := hVk_le k hK
    have hz0 : WithLp.toLp 2 (tr.x k, tr.y (k + 1)) ∈ Metric.closedBall (0 : E) R_θ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hBdd k).trans hR_le
    have hz1 : WithLp.toLp 2 (tr.x k + tr.dDir k, tr.y (k + 1) + tr.V k (tr.dDir k)) ∈
        Metric.closedBall (0 : E) R_θ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (lpNormLe _ _).trans ?_
      have hx1 : ‖tr.x k + tr.dDir k‖ ≤ Rxy + B_d :=
        (norm_add_le _ _).trans (add_le_add (hx_le k) hd_bd)
      have hy1 : ‖tr.y (k + 1) + tr.V k (tr.dDir k)‖ ≤ Rxy + B_v * B_d :=
        (norm_add_le _ _).trans (add_le_add (hy_le k) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hV_bd hd_bd (norm_nonneg _) hBv_nn)))
      dsimp [R_θ]; linarith
    have hα_ge : αMin ≤ tr.α k := by
      have hmin := hrun.min_le_α hU hcfg hK (by exact_mod_cast hLθ) hz0 hz1
        (fun z₁ hz₁ z₂ hz₂ ↦ by
          rw [hck, hlamk, hmuk]
          simpa [dist_eq_norm] using hLipGrad.dist_le_mul z₁ hz₁ z₂ hz₂)
      refine le_trans ?_ hmin
      refine min_le_min_left 1 (div_le_div_of_nonneg_left
        (mul_pos hcfgD.2.1 (by linarith [hcfgD.2.2.2.2.1])).le
        (mul_pos (by exact_mod_cast hLθ) (by positivity)) ?_)
      have hV_sq : ‖tr.V k‖ ^ 2 ≤ B_v ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hV_bd 2
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hV_sq) (by exact_mod_cast hLθ.le)
    have hα_le1 : tr.α k ≤ 1 := by
      rw [(hrunD.2.2.2.2 k hK).2.2.2.2.2.2.1]
      exact pow_le_one₀ hcfgD.2.1.le hcfgD.2.2.1.le
    have hα_nn : 0 ≤ tr.α k := by
      rw [(hrunD.2.2.2.2 k hK).2.2.2.2.2.2.1]; exact pow_nonneg hcfgD.2.1.le _
    have hx_next : ‖tr.x (k + 1)‖ ≤ Rxy + B_d := by
      rw [(hrunD.2.2.2.2 k hK).2.2.2.2.2.2.2.1]
      refine (norm_add_le _ _).trans (add_le_add (hx_le k) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
      nlinarith [norm_nonneg (tr.dDir k)]
    have hyT_next : ‖tr.yTilde (k + 1)‖ ≤ Rxy + B_v * B_d := by
      rw [(hrunD.2.2.2.2 k hK).2.2.2.2.2.2.2.2.1]
      refine (norm_add_le _ _).trans (add_le_add (hy_le k) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
      have hVd := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hV_bd hd_bd (norm_nonneg _) hBv_nn)
      nlinarith [norm_nonneg (tr.V k (tr.dDir k))]
    have hz_arm : WithLp.toLp 2 (tr.x (k + 1), tr.yTilde (k + 1)) ∈
        Metric.closedBall (0 : E) R_θ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (lpNormLe _ _).trans (by dsimp [R_θ]; linarith)
    have herr_y : ‖tr.y (k + 1) - ySol (tr.x k)‖ < η := hKy k hk_y hK
    have herr_yT : ‖tr.yTilde (k + 1) - ySol (tr.x (k + 1))‖ < η := hKyT k hk_yT hK
    have hz_yS : WithLp.toLp 2 (tr.x k, ySol (tr.x k)) ∈ Metric.closedBall (0 : E) R_θ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hyS : ‖ySol (tr.x k)‖ ≤ Rxy + 1 := by
        have h1 : ‖ySol (tr.x k)‖ ≤ ‖tr.y (k + 1)‖ + ‖tr.y (k + 1) - ySol (tr.x k)‖ :=
          calc ‖ySol (tr.x k)‖ = ‖tr.y (k + 1) - (tr.y (k + 1) - ySol (tr.x k))‖ := by simp
            _ ≤ ‖tr.y (k + 1)‖ + ‖tr.y (k + 1) - ySol (tr.x k)‖ := norm_sub_le _ _
        linarith only [h1, hy_le k, herr_y, min_le_left (1 : ℝ) (Δ / (4 * (K_θ : ℝ)))]
      have hBvBd : 0 ≤ B_v * B_d := mul_nonneg hBv_nn hBd_nn
      refine (lpNormLe _ _).trans ?_
      dsimp [R_θ]; linarith only [hx_le k, hyS, hBd_nn, hBvBd]
    have hz_yTS : WithLp.toLp 2 (tr.x (k + 1), ySol (tr.x (k + 1))) ∈
        Metric.closedBall (0 : E) R_θ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hyTS : ‖ySol (tr.x (k + 1))‖ ≤ Rxy + B_v * B_d + 1 := by
        have h1 : ‖ySol (tr.x (k + 1))‖ ≤
            ‖tr.yTilde (k + 1)‖ + ‖tr.yTilde (k + 1) - ySol (tr.x (k + 1))‖ :=
          calc ‖ySol (tr.x (k + 1))‖
              = ‖tr.yTilde (k + 1) - (tr.yTilde (k + 1) - ySol (tr.x (k + 1)))‖ := by simp
            _ ≤ ‖tr.yTilde (k + 1)‖ + ‖tr.yTilde (k + 1) - ySol (tr.x (k + 1))‖ := norm_sub_le _ _
        linarith only [h1, hyT_next, herr_yT, min_le_left (1 : ℝ) (Δ / (4 * (K_θ : ℝ)))]
      refine (lpNormLe _ _).trans ?_
      dsimp [R_θ]; linarith only [hx_next, hyTS]
    have hdiff_next : θ (WithLp.toLp 2 (tr.x (k + 1), ySol (tr.x (k + 1)))) -
        θ (WithLp.toLp 2 (tr.x (k + 1), tr.yTilde (k + 1))) ≤ Δ / 4 := by
      have hL := hLipθ.dist_le_mul _ hz_yTS _ hz_arm
      have hdist : dist (WithLp.toLp 2 (tr.x (k + 1), ySol (tr.x (k + 1))))
          (WithLp.toLp 2 (tr.x (k + 1), tr.yTilde (k + 1))) =
          ‖tr.yTilde (k + 1) - ySol (tr.x (k + 1))‖ := by
        rw [dist_eq_norm, show WithLp.toLp 2 (tr.x (k + 1), ySol (tr.x (k + 1))) -
            WithLp.toLp 2 (tr.x (k + 1), tr.yTilde (k + 1)) =
            WithLp.toLp 2 ((0 : Euc d), ySol (tr.x (k + 1)) - tr.yTilde (k + 1)) from
              lpInj (sub_self _) rfl,
          ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        change Real.sqrt (‖(0 : Euc d)‖ ^ 2 + ‖ySol (tr.x (k + 1)) - tr.yTilde (k + 1)‖ ^ 2) = _
        rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
      rw [Real.dist_eq, hdist] at hL
      have hK_mul := mul_le_mul_of_nonneg_left
        (herr_yT.le.trans (min_le_right 1 (Δ / (4 * (K_θ : ℝ))))) hKθ_pos.le
      have hK_eq : (K_θ : ℝ) * (Δ / (4 * (K_θ : ℝ))) = Δ / 4 := by
        field_simp [hKθ_pos.ne']
      linarith only [hL, hK_mul, hK_eq,
        le_abs_self (θ (WithLp.toLp 2 (tr.x (k + 1), ySol (tr.x (k + 1)))) -
          θ (WithLp.toLp 2 (tr.x (k + 1), tr.yTilde (k + 1))))]
    have hdiff_cur : θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1))) -
        θ (WithLp.toLp 2 (tr.x k, ySol (tr.x k))) ≤ Δ / 4 := by
      have hL := hLipθ.dist_le_mul _ hz0 _ hz_yS
      have hdist : dist (WithLp.toLp 2 (tr.x k, tr.y (k + 1)))
          (WithLp.toLp 2 (tr.x k, ySol (tr.x k))) = ‖tr.y (k + 1) - ySol (tr.x k)‖ := by
        rw [dist_eq_norm, show WithLp.toLp 2 (tr.x k, tr.y (k + 1)) -
            WithLp.toLp 2 (tr.x k, ySol (tr.x k)) =
            WithLp.toLp 2 ((0 : Euc d), tr.y (k + 1) - ySol (tr.x k)) from
              lpInj (sub_self _) rfl,
          ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        change Real.sqrt (‖(0 : Euc d)‖ ^ 2 + ‖tr.y (k + 1) - ySol (tr.x k)‖ ^ 2) = _
        rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
      rw [Real.dist_eq, hdist] at hL
      have hK_mul := mul_le_mul_of_nonneg_left
        (herr_y.le.trans (min_le_right 1 (Δ / (4 * (K_θ : ℝ))))) hKθ_pos.le
      have hK_eq : (K_θ : ℝ) * (Δ / (4 * (K_θ : ℝ))) = Δ / 4 := by
        field_simp [hKθ_pos.ne']
      linarith only [hL, hK_mul, hK_eq,
        le_abs_self (θ (WithLp.toLp 2 (tr.x k, tr.y (k + 1))) -
          θ (WithLp.toLp 2 (tr.x k, ySol (tr.x k))))]
    have harm := (hrunD.2.2.2.2 k hK).2.2.2.2.2.2.2.2.2.1
    rw [hck, hlamk, hmuk] at harm
    have hd_ge : τ₀ ≤ ‖tr.dDir k‖ := by
      by_contra hlt; push Not at hlt
      exact hns k hkk₀ (EBSASequence.inStationary_iff.mpr ⟨hK, hτk ▸ hlt⟩)
    have hdec : Δ ≤ tr.α k * cfg.δ₀ * ‖tr.dDir k‖ ^ 2 := by
      have hsq : τ₀ ^ 2 ≤ ‖tr.dDir k‖ ^ 2 := pow_le_pow_left₀ hτ₀.le hd_ge 2
      have hmul1 : αMin * cfg.δ₀ ≤ tr.α k * cfg.δ₀ :=
        mul_le_mul_of_nonneg_right hα_ge hcfgD.2.2.2.1.le
      exact mul_le_mul hmul1 hsq (sq_nonneg _) (mul_nonneg hα_nn hcfgD.2.2.2.1.le)
    dsimp [θ] at hdiff_next hdiff_cur harm ⊢
    linarith only [hdiff_next, hdiff_cur, harm, hdec]
  · rw [(hrunD.2.2.2.1 k hnK).2.2.2.1, sub_self]

end BilevelProblem

/-- Genuine smooth, strongly regular, bounded-iterate, exact-`ySol` 2-cycle counterexample
refuting unguarded Theorem 4.4 when lower-level trial-point consistency
$\tilde{y}_{k+1} - y(x_{k+1}) \to 0$ fails: here `K_1 = Set.univ`, `y (k + 1) = ySol (x k)`
for all `k`, and all global regularity assumptions hold, yet `‖dDir k‖ = 1 ≥ 1/2 = τ k`
for all `k` (`inStationary = ∅`). -/
theorem exists_counterexample_thm_4_4_two_cycle :
    ∃ (P : BilevelProblem 1 1 1 1 0) (cfg : EBSASettings) (tr : EBSASequence 1 1 1 1 0)
      (ySol : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      P.HasStandingSmoothness ∧ P.HasUpperRegularity ∧ P.HasLowerSmoothnessBounds 4 1 ∧
      cfg.WellFormed ∧ P.IsEBSARun cfg tr ∧
      (∀ k : ℕ, tr.inK1 P k) ∧
      (∀ k : ℕ, ‖WithLp.toLp 2 (tr.x k, tr.y (k + 1))‖ ≤ 1) ∧
      (∀ x y, P.HasExtendedLowerLICQ x y) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), P.IsLowerKKT x (ySol x) 0 ∧
        P.HasLowerStrongRegularity x (ySol x) 0 ∧ P.HasENNAMCQ x (ySol x) 0) ∧
      (∀ k : ℕ, tr.y (k + 1) = ySol (tr.x k)) ∧
      (∀ k : ℕ, ¬ tr.inStationary P k ∧ tr.τ k = tr.τ 0 ∧ 0 < tr.τ 0 ∧ ‖tr.dDir k‖ = 1) := by
  let e0 : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let phiFn : Euc 1 → ℝ := fun x ↦ (1 / Real.pi) * Real.sin (Real.pi * x 0)
  let ySol : Euc 1 → Euc 1 := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ phiFn x
  let P : BilevelProblem 1 1 1 1 0 :=
    { upperObj := fun _ y ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2
      upperIneq := fun _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)
      upperEq := 0
      lowerObj := fun x y ↦ (1 / 2 : ℝ) * (y 0 - phiFn x) ^ 2
      lowerIneq := fun _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ) }
  let cfg : EBSASettings :=
    { ε := 1, β := 1 / 2, δ₀ := 1 / 2, δ₁ := 1 / 2, δ₂ := 3 / 4, ρBar := 1 / 2,
      lamMax := 1, muMin := -1, muMax := 1 }
  let xSeq : ℕ → Euc 1 := fun k ↦ if Even k then 0 else e0
  let rSeq : ℕ → ℝ := fun k ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k
  let γSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let sRec : ℕ → ℝ := Nat.rec (0 : ℝ) fun k prev ↦
    P.sbalKappa (rSeq k) 1 (xSeq k) 0 (WithLp.toLp 2 fun _ ↦ prev) 0
  let sgn : ℕ → ℝ := fun k ↦ if Even k then 1 else -1
  let mkV : ℕ → (Euc 1 →L[ℝ] Euc 1) := fun k ↦ sgn k • ContinuousLinearMap.id ℝ (Euc 1)
  let tr : EBSASequence 1 1 1 1 0 :=
    { x := xSeq, y := fun _ ↦ 0, yTilde := fun _ ↦ e0,
      s := fun k ↦ WithLp.toLp 2 fun _ ↦ sRec k,
      sTilde := fun k ↦ match k with
        | 0 => 0
        | k + 1 => WithLp.toLp 2 fun _ ↦ sRec (k + 1),
      r := rSeq, ρ := fun _ ↦ 1, c := fun _ ↦ 1, γ := γSeq, τ := fun _ ↦ 1 / 2,
      εSeq := fun _ ↦ 1, lam := fun _ ↦ 0, mu := fun _ ↦ 0,
      Vtilde := fun k ↦ colCLM (mkV k) 0,
      dDir := fun k ↦ sgn k • e0, lStep := fun _ ↦ 0, α := fun _ ↦ 1 }
  have he0_norm : ‖e0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [e0]
  have hsgn_sq (k : ℕ) : sgn k * sgn k = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hphi_deriv (x : Euc 1) :
      HasFDerivAt phiFn (Real.cos (Real.pi * x 0) • ep 0) x := by
    have h1 := ((Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x
      ((ep 0).hasFDerivAt.const_mul Real.pi)).const_mul (1 / Real.pi)
    refine h1.congr_fderiv ?_
    ext dx; simp only [smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul]
    field_simp [hpi_ne]
  have hphi_at_xSeq (k : ℕ) : phiFn (xSeq k) = 0 := by
    dsimp [phiFn, xSeq]; split_ifs
    · simp
    · rw [show e0 0 = 1 from rfl, mul_one, Real.sin_pi, mul_zero]
  have hcos_at_xSeq (k : ℕ) : Real.cos (Real.pi * xSeq k 0) = sgn k := by
    dsimp [xSeq, sgn]; split_ifs
    · simp
    · rw [show e0 0 = 1 from rfl, mul_one, Real.cos_pi]
  have hgrad_f (x y : Euc 1) : ∇ (P.lowerObj x) y = (y 0 - phiFn x) • e0 := by
    have h1 : HasFDerivAt (P.lowerObj x) ((y 0 - phiFn x) • ep 0) y := by
      have hsq := ((hasDerivAt_pow 2 (y 0 - phiFn x)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt y
        ((ep 0).hasFDerivAt.sub_const (phiFn x))
      refine hsq.congr_fderiv ?_
      ext dy; simp only [smul_apply, ep, EuclideanSpace.coe_proj, smul_eq_mul, Nat.cast_ofNat]; ring
    have h2 : (y 0 - phiFn x) • ep 0 =
        InnerProductSpace.toDual ℝ (Euc 1) ((y 0 - phiFn x) • e0) := by
      ext dy
      simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, e0, ep]
    rw [h2] at h1
    exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient
  have hfd_f_x (x y : Euc 1) : fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y) x =
      ContinuousLinearMap.smulRight ((-Real.cos (Real.pi * x 0)) • ep 0) e0 := by
    rw [show (fun x' ↦ ∇ (P.lowerObj x') y) = fun x' ↦ (y 0 - phiFn x') • e0 from
      funext fun x' ↦ hgrad_f x' y]
    exact ((((hasFDerivAt_const (y 0) x).sub (hphi_deriv x)).smul_const e0).congr_fderiv
      (by ext dx; simp)).fderiv
  have hfd_f_y (x y : Euc 1) : fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y =
      ContinuousLinearMap.id ℝ (Euc 1) := by
    have heq : (fun y' : Euc 1 ↦ ∇ (P.lowerObj x) y') = fun y' ↦ y' - phiFn x • e0 := by
      ext y' i; fin_cases i; simp [hgrad_f, e0]
    rw [heq]; exact ((hasFDerivAt_id y).sub_const (phiFn x • e0)).fderiv
  have hgrad_g (x y : Euc 1) (i : Fin 1) : ∇ (fun y' ↦ P.lowerIneq x y' i) y = 0 := by
    change ∇ (fun _ : Euc 1 ↦ (-1 : ℝ)) y = 0; simp
  have hfg_y (x y : Euc 1) : fderiv ℝ (P.lowerIneq x) y = 0 := by
    change fderiv ℝ (fun _ : Euc 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) y = 0; simp
  have hfg_x (x y : Euc 1) : fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x = 0 := by
    change fderiv ℝ (fun _ : Euc 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (-1 : ℝ)) x = 0; simp
  have hsmooth : P.HasStandingSmoothness := by
    let fstP := WithLp.fstL 2 ℝ (Euc 1) (Euc 1)
    let sndP := WithLp.sndL 2 ℝ (Euc 1) (Euc 1)
    have hF : ContDiff ℝ 2 (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ P.upperObj xy.ofLp.1 xy.ofLp.2) :=
      (contDiff_const.mul (((((ep 0).comp sndP).contDiff).sub contDiff_const).pow 2)).of_le le_top
    have hf : ContDiff ℝ 2 (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ P.lowerObj xy.ofLp.1 xy.ofLp.2) :=
      (contDiff_const.mul (((((ep 0).comp sndP).contDiff).sub (contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_const.mul ((ep 0).comp fstP).contDiff)))).pow 2)).of_le
          le_top
    exact (P.hasStandingSmoothness_def).mpr
      ⟨hF.of_le (by norm_num), contDiff_const, contDiff_const, hf, contDiff_const⟩
  have hupper : P.HasUpperRegularity := by
    let sndP := WithLp.sndL 2 ℝ (Euc 1) (Euc 1)
    have hF : ContDiff ℝ 2 (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ P.upperObj xy.ofLp.1 xy.ofLp.2) :=
      (contDiff_const.mul (((((ep 0).comp sndP).contDiff).sub contDiff_const).pow 2)).of_le le_top
    refine (P.hasUpperRegularity_def).mpr ⟨hF, contDiff_const, contDiff_const, fun c lam mu hc ↦ ?_⟩
    refine ⟨-(1 / (2 * c)) * lam 0 ^ 2, ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    dsimp only; rw [P.upperAugLagrangian_def]
    simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hF0 : P.upperObj x y = (1 / 2 : ℝ) * (y 0 - 1) ^ 2 := rfl
    have hG0 : P.upperIneq x y 0 = -1 := rfl
    rw [hF0, hG0]
    have hdiv : 0 ≤ 1 / (2 * c) := by positivity
    nlinarith [sq_nonneg (y 0 - 1), mul_nonneg hdiv (sq_nonneg (max (0 : ℝ) (lam 0 + c * (-1))))]
  have hlsb : P.HasLowerSmoothnessBounds 4 1 := by
    have abs_sub_mvt : ∀ {g g' : ℝ → ℝ} {M : ℝ}, 0 ≤ M → (∀ t, HasDerivAt g (g' t) t) →
        (∀ t, |g' t| ≤ M) → ∀ a b : ℝ, |g a - g b| ≤ M * |a - b| := by
      intro g g' M hM hg hbd a b
      have hle : ∀ u v : ℝ, u ≤ v → |g v - g u| ≤ M * (v - u) := fun u v huv ↦ by
        simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment' (C := M)
          (fun t _ ↦ (hg t).hasDerivWithinAt)
          (fun t _ ↦ by simpa [Real.norm_eq_abs] using hbd t) v (Set.right_mem_Icc.mpr huv)
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm (g a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hle a b hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
        exact hle b a hba
    have norm_smul_ep_le : ∀ (a : ℝ), ‖ContinuousLinearMap.smulRight (a • ep 0) e0‖ ≤ |a| :=
      fun a ↦ ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun (v : Euc 1) ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, smul_apply,
          ep, EuclideanSpace.coe_proj, smul_eq_mul, abs_mul, he0_norm, mul_one]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0) (abs_nonneg _)
    rw [P.hasLowerSmoothnessBounds_def]
    refine ⟨by norm_num, by norm_num, fun xy₁ xy₂ ↦ ?_, fun x y ↦ ?_⟩
    · have hx_le : |xy₁.ofLp.1 0 - xy₂.ofLp.1 0| ≤ ‖xy₁ - xy₂‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (xy₁.ofLp.1 - xy₂.ofLp.1) 0).trans (WithLp.norm_fst_le _ (xy₁ - xy₂))
      have hy_le : |xy₁.ofLp.2 0 - xy₂.ofLp.2 0| ≤ ‖xy₁ - xy₂‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (xy₁.ofLp.2 - xy₂.ofLp.2) 0).trans (WithLp.norm_snd_le _ (xy₁ - xy₂))
      have hphi_lip : |phiFn xy₁.ofLp.1 - phiFn xy₂.ofLp.1| ≤ ‖xy₁ - xy₂‖ := by
        have h1 := abs_sub_mvt zero_le_one (g := fun t ↦ (1 / Real.pi) * Real.sin (Real.pi * t))
          (g' := fun t ↦ Real.cos (Real.pi * t)) (fun t ↦ by
            have h := ((Real.hasDerivAt_sin (Real.pi * t)).comp t
              ((hasDerivAt_id t).const_mul Real.pi)).const_mul (1 / Real.pi)
            refine h.congr_deriv ?_; simp; field_simp [hpi_ne])
          (fun t ↦ Real.abs_cos_le_one _) (xy₁.ofLp.1 0) (xy₂.ofLp.1 0)
        linarith only [h1, hx_le]
      have hcos_lip : |Real.cos (Real.pi * xy₁.ofLp.1 0) - Real.cos (Real.pi * xy₂.ofLp.1 0)| ≤
          4 * ‖xy₁ - xy₂‖ := by
        have h1 := abs_sub_mvt (by positivity : (0 : ℝ) ≤ Real.pi)
          (g := fun t ↦ Real.cos (Real.pi * t)) (g' := fun t ↦ -Real.pi * Real.sin (Real.pi * t))
          (fun t ↦ by
            have h := (Real.hasDerivAt_cos (Real.pi * t)).comp t
              ((hasDerivAt_id t).const_mul Real.pi)
            refine h.congr_deriv ?_; simp; ring)
          (fun t ↦ by
            rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos]
            exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _))
          (xy₁.ofLp.1 0) (xy₂.ofLp.1 0)
        exact h1.trans (mul_le_mul Real.pi_le_four hx_le (abs_nonneg _) zero_le_four)
      refine ⟨?_, ?_, by rw [hfd_f_y, hfd_f_y, sub_self, norm_zero]; positivity,
        by simp [P], by rw [hfg_x, hfg_x, sub_self, norm_zero]; positivity,
        by rw [hfg_y, hfg_y, sub_self, norm_zero]; positivity,
        fun i ↦ by simp [hgrad_g], fun i ↦ by simp [hgrad_g]⟩
      · rw [hgrad_f, hgrad_f, ← sub_smul, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
          show (xy₁.ofLp.2 0 - phiFn xy₁.ofLp.1) - (xy₂.ofLp.2 0 - phiFn xy₂.ofLp.1) =
            (xy₁.ofLp.2 0 - xy₂.ofLp.2 0) - (phiFn xy₁.ofLp.1 - phiFn xy₂.ofLp.1) by ring]
        exact (abs_sub _ _).trans (by linarith only [hy_le, hphi_lip, norm_nonneg (xy₁ - xy₂)])
      · rw [hfd_f_x, hfd_f_x, show ContinuousLinearMap.smulRight ((-Real.cos (Real.pi *
            xy₁.ofLp.1 0)) • ep 0) e0 -
          ContinuousLinearMap.smulRight ((-Real.cos (Real.pi * xy₂.ofLp.1 0)) • ep 0) e0 =
          ContinuousLinearMap.smulRight ((-(Real.cos (Real.pi * xy₁.ofLp.1 0) -
            Real.cos (Real.pi * xy₂.ofLp.1 0))) • ep 0) e0 from by ext v j; simp; ring]
        exact le_trans (norm_smul_ep_le _) (by rw [abs_neg]; exact hcos_lip)
    · refine ⟨?_, ?_, by rw [hfg_x, norm_zero]; norm_num, by rw [hfg_y, norm_zero]; norm_num,
        fun i ↦ by simp [hgrad_g], fun i ↦ by simp [hgrad_g]⟩
      · rw [hfd_f_x]
        exact le_trans (norm_smul_ep_le _) (by rw [abs_neg]; exact Real.abs_cos_le_one _)
      · rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        change Real.sqrt (‖(-1 : ℝ)‖ ^ 2) ≤ 1; simp
  have hs_bound : ∀ k : ℕ, 0 ≤ sRec k ∧ sRec k ≤ (1 / 6 : ℝ) * γSeq k := fun k ↦ by
    induction k with
    | zero => dsimp [sRec, γSeq]; norm_num
    | succ k ih =>
      have hrk : 0 < rSeq k := by dsimp [rSeq]; positivity
      have hnn : 0 ≤ sRec (k + 1) :=
        P.sbalKappa_nonneg hrk.le one_pos (xSeq k) 0 (WithLp.toLp 2 fun _ ↦ sRec k) 0
      set sv : Euc 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ sRec k
      have hγ_le1 : γSeq k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hs_le : sRec k ≤ 1 / 6 := ih.2.trans (by linarith)
      have hz_ge : 5 / 6 ≤ P.sbalZ (rSeq k) 1 (xSeq k) 0 sv 0 := by
        rw [BilevelProblem.sbalZ_apply]
        have hg0 : P.lowerIneq (xSeq k) 0 0 = -1 := rfl
        have hs0 : sv 0 = sRec k := rfl
        rw [one_mul, hg0, hs0]
        have hsq : 1 - sRec k ≤ Real.sqrt ((sRec k + -1) ^ 2 + 4 * rSeq k * 1) :=
          Real.le_sqrt_of_sq_le (by nlinarith [hrk])
        linarith
      have hprod := P.sbalZ_mul_sbalKappa hrk.le one_pos (xSeq k) 0 sv 0
      change P.sbalZ (rSeq k) 1 (xSeq k) 0 sv 0 * sRec (k + 1) = 1 * rSeq k at hprod
      have hstep : sRec (k + 1) ≤ (6 / 5 : ℝ) * rSeq k := by
        nlinarith [mul_le_mul_of_nonneg_right hz_ge hnn]
      have hγ_next : γSeq (k + 1) = (1 / 2 : ℝ) * γSeq k := by dsimp [γSeq]; rw [pow_succ']
      have hr_val : rSeq k = (1 / 16 : ℝ) * γSeq k := rfl
      exact ⟨hnn, by linarith⟩
  have hK1_all : ∀ k : ℕ, tr.inK1 P k := fun k ↦ by
    rw [EBSASequence.inK1_iff]
    have hpsi0 : P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) 0 =
        sRec (k + 1) - sRec k := by
      rw [BilevelProblem.sbalPsi_apply, P.sbalZ_add_lowerIneq_eq_sub]
      change P.sbalKappa (rSeq k) 1 (xSeq k) 0 (WithLp.toLp 2 fun _ ↦ sRec k) 0 - 1 * sRec k = _
      simp [sRec]
    have hnorm : ‖P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k)‖ =
        |sRec (k + 1) - sRec k| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      change Real.sqrt (‖P.sbalPsi (tr.r k) (tr.ρ k) (tr.x k) (tr.y (k + 1)) (tr.s k) 0‖ ^ 2) = _
      rw [hpsi0, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hb0 := hs_bound k; have hb1 := hs_bound (k + 1)
    have hγ_next : γSeq (k + 1) ≤ γSeq k := by
      dsimp [γSeq]; rw [pow_succ']; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    rw [hnorm]; change |sRec (k + 1) - sRec k| ≤ γSeq k
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hd_norm (k : ℕ) : ‖tr.dDir k‖ = 1 := by
    change ‖sgn k • e0‖ = 1
    rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]; dsimp [sgn]; split_ifs <;> norm_num
  have hrun : P.IsEBSARun cfg tr := by
    rw [P.isEBSARun_def]
    have hlamBar (k : ℕ) : tr.lamBar cfg k = 0 := by
      ext i; fin_cases i; simp [EBSASequence.lamBar_apply, tr, cfg]
    have hmuBar (k : ℕ) : tr.muBar cfg k = 0 := by
      ext j; exact Fin.elim0 j
    have haug (x' y' : Euc 1) :
        P.upperAugLagrangian 1 0 0 x' y' = (1 / 2 : ℝ) * (y' 0 - 1) ^ 2 := by
      rw [P.upperAugLagrangian_def]
      simp [P]
    refine ⟨by norm_num [tr, cfg, rSeq, γSeq], fun k ↦ ?_,
      fun k i ↦ by fin_cases i; simp [tr, sRec],
      fun k hnK ↦ absurd (hK1_all k) hnK, fun k _ ↦ ?_⟩
    · rw [BilevelProblem.sbalPhi_def]
      have hgf : ∇ (P.lowerObj (tr.x k)) (tr.y (k + 1)) = 0 := by
        change ∇ (P.lowerObj (xSeq k)) 0 = 0
        rw [hgrad_f, hphi_at_xSeq k]; simp
      simp only [hgf, hgrad_g, Fin.sum_univ_one, smul_zero, add_zero, norm_zero]
      dsimp [tr, γSeq]; positivity
    · refine ⟨by dsimp [tr, cfg, γSeq]; rw [pow_succ'],
        by dsimp [tr, cfg, rSeq]; rw [pow_succ']; ring, rfl, rfl, ?_, ?_,
        by norm_num [tr, cfg], ?_, ?_, ?_, fun l hl ↦ absurd hl (Nat.not_lt_zero l), ?_, ?_⟩
      · ext dx : 1
        rw [add_apply, ContinuousLinearMap.comp_apply,
          BilevelProblem.sbalOperatorRhs_apply, BilevelProblem.sbalOperatorB_apply]
        apply WithLp.ofLp_injective 2; ext : 1
        · have hVt1 : (tr.Vtilde k dx).ofLp.1 = mkV k dx := by simp [tr, colCLM_apply]
          have hVt2 : (tr.Vtilde k dx).ofLp.2 = 0 := by simp [tr, colCLM_apply]
          have hgf_x : (fun x' : Euc 1 ↦ ∇ (fun z ↦ P.lowerIneq x' z 0) 0) = fun _ ↦ 0 :=
            funext fun x' ↦ hgrad_g x' 0 0
          have hgf_y : (fun y' : Euc 1 ↦ ∇ (fun z ↦ P.lowerIneq (xSeq k) z 0) y') = fun _ ↦ 0 :=
            funext fun y' ↦ hgrad_g (xSeq k) y' 0
          simp only [WithLp.ofLp_add, Prod.fst_add, hVt1, hVt2, hfg_x, hfg_y, map_zero, add_zero]
          simp only [BilevelProblem.lowerLagrangianHessianXY_apply,
            BilevelProblem.lowerLagrangianHessianYY_apply, Fin.sum_univ_one, tr, hfd_f_x,
            hcos_at_xSeq k, hfd_f_y, hgf_x, hgf_y]
          ext i; fin_cases i; simp [mkV, e0, ep]
        · have hVt2 : (tr.Vtilde k dx).ofLp.2 = 0 := by simp [tr, colCLM_apply]
          simp only [WithLp.ofLp_add, WithLp.ofLp_zero, Prod.snd_add, Prod.snd_zero, hVt2,
            hfg_x, hfg_y, zero_apply, map_zero, add_zero, tr]
      · have hgx : ∇ (fun x' ↦ P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k)
            (tr.muBar cfg k) x' (tr.y (k + 1))) (tr.x k) = 0 := by
          rw [show tr.c k = 1 from rfl, hlamBar, hmuBar]
          have heq : (fun x' : Euc 1 ↦ P.upperAugLagrangian 1 0 0 x' (tr.y (k + 1))) =
              fun _ ↦ (1 / 2 : ℝ) := by ext x'; rw [haug]; simp [tr]
          rw [heq]; simp
        have hgy : ∇ (P.upperAugLagrangian (tr.c k) (tr.lamBar cfg k)
            (tr.muBar cfg k) (tr.x k)) (tr.y (k + 1)) = -e0 := by
          rw [show tr.c k = 1 from rfl, hlamBar, hmuBar]
          have heq : P.upperAugLagrangian 1 0 0 (tr.x k) = fun y' ↦ (1 / 2 : ℝ) * (y' 0 - 1) ^ 2 :=
            funext fun y' ↦ haug _ y'
          rw [heq]
          have h1 : HasFDerivAt (fun y' : Euc 1 ↦ (1 / 2 : ℝ) * (y' 0 - 1) ^ 2)
              ((-1 : ℝ) • ep 0) 0 := by
            have hsq := ((hasDerivAt_pow 2 ((0 : Euc 1) 0 - 1)).const_mul
              (1 / 2 : ℝ)).comp_hasFDerivAt (0 : Euc 1) ((ep 0).hasFDerivAt.sub_const 1)
            refine hsq.congr_fderiv ?_; ext dy; simp [ep]
          have h2 : (-1 : ℝ) • ep 0 = InnerProductSpace.toDual ℝ (Euc 1) (-e0) := by
            ext dy; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, e0, ep]
          change ∇ (fun y' : Euc 1 ↦ (1 / 2 : ℝ) * (y' 0 - 1) ^ 2) 0 = -e0
          rw [h2] at h1; exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient
        have hVadj : (tr.V k).adjoint (-e0) = -(sgn k • e0) := by
          refine ext_inner_right ℝ fun v ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_left]
          have hv : tr.V k v = sgn k • v := by
            rw [EBSASequence.V_apply]; dsimp [tr, mkV]; ext i; fin_cases i; simp
          rw [hv, inner_smul_right, inner_neg_left, inner_neg_left, inner_smul_left, conj_trivial]
          ring
        rw [hgx, hgy, zero_add, hVadj, neg_neg]
      · ext i; fin_cases i
        change xSeq (k + 1) 0 = (xSeq k + (1 : ℝ) • (sgn k • e0)) 0
        dsimp [xSeq, sgn]
        rcases Nat.even_or_odd k with hk | hk
        · have hk1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (hk.add_one)
          simp [hk, hk1, e0]
        · have hk1 : Even (k + 1) := hk.add_one
          simp [Nat.not_even_iff_odd.mpr hk, hk1, e0]
      · have hVk : tr.V k (sgn k • e0) = e0 := by
          rw [EBSASequence.V_apply]; change (colCLM (mkV k) 0 (sgn k • e0)).ofLp.1 = e0
          rw [colCLM_apply]; change mkV k (sgn k • e0) = e0
          dsimp [mkV]
          rw [smul_apply, ContinuousLinearMap.id_apply, ← mul_smul, hsgn_sq k, one_smul]
        change tr.yTilde (k + 1) = tr.y (k + 1) + (1 : ℝ) • tr.V k (sgn k • e0)
        rw [hVk]; simp [tr]
      · rw [show tr.c k = 1 from rfl, hlamBar, hmuBar, haug, haug, hd_norm k]
        change (1 / 2 : ℝ) * (e0 0 - 1) ^ 2 - (1 / 2 : ℝ) * ((0 : Euc 1) 0 - 1) ^ 2 ≤
          -(1 : ℝ) * (1 / 2 : ℝ) * 1 ^ 2
        norm_num [e0]
      · intro hd; rw [hd_norm k] at hd; change (1 : ℝ) < 1 / 2 at hd; linarith
      · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨P, cfg, tr, ySol, hsmooth, hupper, hlsb,
    by rw [EBSASettings.wellFormed_def]; norm_num [cfg], hrun, hK1_all, fun k ↦ ?_,
    fun x y ↦ ?_, fun x ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change Real.sqrt (‖xSeq k‖ ^ 2 + ‖(0 : Euc 1)‖ ^ 2) ≤ 1
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    dsimp [xSeq]; split_ifs <;> [simp; exact he0_norm.le]
  · rw [P.hasExtendedLowerLICQ_iff]
    have hempty : IsEmpty {i : Fin 1 // 0 ≤ P.lowerIneq x y i} := ⟨fun ⟨i, hi⟩ ↦ by
      fin_cases i; change (0 : ℝ) ≤ -1 at hi; linarith⟩
    exact linearIndependent_empty_type
  · have hKKT : P.IsLowerKKT x (ySol x) 0 := (P.isLowerKKT_iff_gradient).mpr
      ⟨fun i ↦ by fin_cases i; norm_num [P], fun i ↦ by fin_cases i; rfl,
       fun i ↦ by fin_cases i; simp, by simp [hgrad_f, ySol]⟩
    have hSR : P.HasLowerStrongRegularity x (ySol x) 0 := by
      rw [P.hasLowerStrongRegularity_iff, P.lowerLevelNLP_hasLICQ_iff]
      refine ⟨fun lam hsupp _ i ↦ by fin_cases i; exact hsupp 0 (by norm_num [P]),
        fun dy _ hdy ↦ ?_⟩
      have hH : P.lowerLagrangianHessianYY x (ySol x) 0 dy = dy := by
        simp [BilevelProblem.lowerLagrangianHessianYY_apply, hfd_f_y]
      rw [hH, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hdy)
    have hEnn : P.HasENNAMCQ x (ySol x) 0 := by
      rw [P.hasENNAMCQ_def]; intro lam mu hlam _ hsum
      simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum
      have h0 := hlam 0
      have hg0 : P.upperIneq x (ySol x) 0 = -1 := rfl
      rw [hg0] at hsum
      refine ⟨?_, ?_⟩
      · ext i; fin_cases i; simp; linarith
      · ext j; exact Fin.elim0 j
    exact ⟨hKKT, hSR, hEnn⟩
  · ext i; fin_cases i; change 0 = phiFn (xSeq k); exact (hphi_at_xSeq k).symm
  · refine ⟨fun hS ↦ ?_, rfl, by norm_num [tr], hd_norm k⟩
    have hd := (EBSASequence.inStationary_iff.mp hS).2
    rw [hd_norm k] at hd; change (1 : ℝ) < 1 / 2 at hd; linarith

end Papers.arxiv_2408_09661


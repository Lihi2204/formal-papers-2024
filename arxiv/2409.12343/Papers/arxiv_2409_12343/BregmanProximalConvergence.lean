module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_12343.BregmanProximalSparse
public import Papers.arxiv_2409_12343.IWHTConvergence

import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman Proximal Gradient Convergence and Objective Rates

This module formalizes the second half of Appendix A of Fatih Selim Aktaş and Mustafa Çelebi Pınar,
"Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization" (`arXiv:2409.12343`),
including subsequential convergence and limit-point stationarity, the three-point descent
inequalities, full-sequence convergence under point-convergence compatibility, and the $O(1/k)$
objective convergence rate.

## Main declarations

- **Subsequential convergence and limit-point stationarity**:
  `Papers.arxiv_2409_12343.bpg_sufficient_decrease`,
  `Papers.arxiv_2409_12343.bpg_antitone`,
  `Papers.arxiv_2409_12343.bpg_summable_and_tendsto`,
  `Papers.arxiv_2409_12343.bpg_min_stationarity_gap_rate`,
  `Papers.arxiv_2409_12343.bpg_subsequential_convergence`,
  `Papers.arxiv_2409_12343.isBregmanStationary_of_bpg_limit_point`.
- **Point-convergence assumptions, three-point descent, full convergence, and rate**:
  `Papers.arxiv_2409_12343.BregmanPointConvergenceAssumptions`,
  `Papers.arxiv_2409_12343.bregmanPointConvergenceAssumptions_of_strongConvexOn`,
  `Papers.arxiv_2409_12343.bregman_three_point_subspace`,
  `Papers.arxiv_2409_12343.bregman_three_point_unconstrained`,
  `Papers.arxiv_2409_12343.bregman_three_point_obj_descent_subspace`,
  `Papers.arxiv_2409_12343.bregman_three_point_obj_descent`,
  `Papers.arxiv_2409_12343.bpg_tendsto_of_limit_point`,
  `Papers.arxiv_2409_12343.bpg_sublinear_rate`,
  `Papers.arxiv_2409_12343.bpg_sublinear_rate_of_bdd`,
  `Papers.arxiv_2409_12343.bpg_bddAbove_norm_of_isSparseCoercive`,
  `Papers.arxiv_2409_12343.bpg_tendsto_of_isSparseCoercive`.
- **Concrete non-vacuity witness**:
  `Papers.arxiv_2409_12343.fin3_bpg_cw_witness`.

## Source correspondence

Corresponds to Appendix A of `main.tex`:
- `\label{thm:BPG_convergence_subsequential}` and sparse-coercivity prose (`main.tex:1466`):
  `bpg_sufficient_decrease`, `bpg_antitone`, `bpg_summable_and_tendsto`,
  `bpg_min_stationarity_gap_rate`, `bpg_subsequential_convergence`,
  `bpg_bddAbove_norm_of_isSparseCoercive`.
- `\label{lemma:BPG_convergence_subsequential_limit}`: `isBregmanStationary_of_bpg_limit_point`.
- Assumption 2: `BregmanPointConvergenceAssumptions`,
  `bregmanPointConvergenceAssumptions_of_strongConvexOn`.
- `\label{lemma:three_points_descent}`: `bregman_three_point_subspace`,
  `bregman_three_point_unconstrained`, `bregman_three_point_obj_descent_subspace`,
  `bregman_three_point_obj_descent`.
- `\label{thm:bpg_convergence}`: `bpg_tendsto_of_limit_point`, `bpg_tendsto_of_isSparseCoercive`.
- `\label{cor:convergence_rate_bregman}`: `bpg_sublinear_rate`, `bpg_sublinear_rate_of_bdd`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2409_12343

/-! ### Private Helpers -/
private noncomputable def coordCLM {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z : EuclideanSpace ℝ ι ↦ z i, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by change |z i| ≤ 1 * ‖z‖; rw [one_mul]; exact PiLp.norm_apply_le z i)

@[simp]
private lemma coordCLM_apply {ι : Type*} [Fintype ι] (i : ι) (z : EuclideanSpace ℝ ι) :
    coordCLM i z = z i := rfl

private lemma contDiff_one_iff_differentiable_and_continuous_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} :
    ContDiff ℝ 1 f ↔ Differentiable ℝ f ∧ Continuous (gradient f) := by
  rw [contDiff_one_iff_fderiv]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ (InnerProductSpace.toDual ℝ E).symm.continuous.comp h,
    fun h ↦ ?_⟩
  rw [show fderiv ℝ f = fun x ↦ InnerProductSpace.toDual ℝ E (gradient f x) from
    funext fun x ↦ ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ f x)).symm]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp h


private lemma tendsto_of_antitone_of_subseq {u : ℕ → ℝ} (hu : Antitone u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : ℝ} (hlim : Tendsto (u ∘ φ) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) ∧ ∀ k : ℕ, L ≤ u k := by
  have hlb : ∀ k : ℕ, L ≤ u k := fun k ↦ le_of_tendsto hlim
    (eventually_atTop.mpr ⟨k, fun m hm ↦ hu (hm.trans (hφ.id_le m))⟩)
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hlb⟩
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) ε hε; refine ⟨φ M, fun k hk ↦ ?_⟩
  have h3 := hM M le_rfl; dsimp only [Function.comp_def] at h3; rw [Real.dist_eq, abs_lt] at h3 ⊢
  exact ⟨by linarith [hlb k, hu hk], by linarith [hlb k, hu hk]⟩

private lemma exists_strictMono_tendsto_of_mapClusterPt {E : Type*} [PseudoMetricSpace E]
    {xbar : E} {x : ℕ → E} (hxbar : MapClusterPt xbar atTop x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xbar) := by
  classical
  have hfreq : ∀ (ε : ℝ) (hε : 0 < ε) (N : ℕ), ∃ k ≥ N, dist (x k) xbar < ε := fun ε hε N ↦
    frequently_atTop.mp ((mapClusterPt_iff_frequently.mp hxbar)
      (Metric.ball xbar ε) (Metric.ball_mem_nhds xbar hε)) N
  let step : ℕ → ℕ := fun N ↦ Nat.rec (Classical.choose (hfreq 1 zero_lt_one 0))
    (fun n prev ↦ Classical.choose (hfreq (1 / ((n : ℝ) + 2)) (by positivity) (prev + 1))) N
  have hstep_mono : StrictMono step := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hfreq (1 / ((n : ℝ) + 2)) (by positivity) (step n + 1))).1
  have hstep_dist : ∀ n : ℕ, dist (x (step n)) xbar < 1 / ((n : ℝ) + 1) := fun n ↦ by
    cases n with
    | zero => dsimp only [step]; simpa using (Classical.choose_spec (hfreq 1 zero_lt_one 0)).2
    | succ n =>
      have hs := (Classical.choose_spec
        (hfreq (1 / ((n : ℝ) + 2)) (by positivity) (step n + 1))).2
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rwa [hcast]
  exact ⟨step, hstep_mono, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
    (fun _ ↦ dist_nonneg) (fun n ↦ (hstep_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

private lemma bregmanDivergence_real_eq {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : DifferentiableAt ℝ g x₀) (z : ℝ) :
    bregmanDivergence g z x₀ = g z - g x₀ - deriv g x₀ * (z - x₀) := by
  rw [hg.hasDerivAt.hasFDerivAt.bregmanDivergence_eq z]; simp [smul_eq_mul, mul_comm]

private lemma hasDerivAt_bregmanDivergence_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x₀ z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ bregmanDivergence g y x₀) (deriv g z - deriv g x₀) z := by
  rw [show (fun y : ℝ ↦ bregmanDivergence g y x₀) =
      fun y : ℝ ↦ g y - g x₀ - deriv g x₀ * (y - x₀) from
    funext (bregmanDivergence_real_eq (hg x₀))]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - x₀) 1 z := by simpa using (hasDerivAt_id z).sub_const x₀
  convert ((hg z).hasDerivAt.sub_const (g x₀)).sub (hlin.const_mul (deriv g x₀)) using 1; ring

private lemma bregmanDivergence_quad_add_const (a b y x : ℝ) :
    bregmanDivergence (fun t : ℝ ↦ a * t ^ 2 + b) y x = a * (y - x) ^ 2 := by
  have hd : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b) (2 * a * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul a).add_const b using 1; ring
  rw [bregmanDivergence_real_eq hd.differentiableAt y, hd.deriv]; ring


private lemma hasGradientAt_sum_weighted_sq {ι : Type*} [Fintype ι]
    (w c : ι → ℝ) (z : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (y i - c i) ^ 2)
      (WithLp.toLp 2 (fun i ↦ 2 * w i * (z i - c i))) z := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ w i * (y i - c i) ^ 2)
        (w i • (2 • (z i - c i) ^ (2 - 1)) • coordCLM i) z := fun i _ ↦
    (((coordCLM i).hasFDerivAt.sub_const (c i)).pow 2).const_mul (w i)
  refine ((HasFDerivAt.sum hterm).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp)).congr_fderiv ?_
  ext v; simp only [innerSL_apply_apply, PiLp.inner_apply, sum_apply, smul_apply, coordCLM_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma contDiff_sum_weighted_sq {ι : Type*} [Fintype ι] (w c : ι → ℝ) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (y i - c i) ^ 2) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul (((coordCLM i).contDiff.sub contDiff_const).pow 2)

private lemma strongConvexOn_sum_weighted_sq {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (c : ι → ℝ) {m : ℝ} (hm : ∀ i : ι, m / 2 ≤ w i) :
    StrongConvexOn Set.univ m (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (y i - c i) ^ 2) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_sum_weighted_sq w c z)]
  intro x _ y _; rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  linarith [mul_le_mul_of_nonneg_right (by linarith [hm i] : m ≤ 2 * w i) (sq_nonneg (y i - x i))]

private lemma tendsto_cobounded_atTop_iff {E : Type*} [SeminormedAddCommGroup E] (g : E → ℝ) :
    Tendsto g (cobounded E) atTop ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R < ‖x‖ → M < g x := by
  constructor
  · intro hg M; have hmem : g ⁻¹' Ioi M ∈ cobounded E := hg (Ioi_mem_atTop M)
    rw [← compl_compl (g ⁻¹' Ioi M), ← Bornology.isBounded_def] at hmem
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hmem
    exact ⟨R, fun x hx ↦ by by_contra hle; exact hx.not_ge (hR x hle)⟩
  · intro hM; rw [Filter.tendsto_atTop]; intro M; obtain ⟨R, hR⟩ := hM M
    rw [Filter.eventually_iff, ← compl_compl {x | M ≤ g x}, ← Bornology.isBounded_def]
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; exact hx.not_gt (hR x (not_le.mp hlt))

/-! ### 1. Subsequential Convergence and Limit-Point Stationarity -/

section SubsequentialConvergence

variable {ι : Type*} [Fintype ι]

/-- **One-step sufficient decrease for BPG**: when `f` is `Lh`-smooth relative to `h`, every BPG
step satisfies `f (x (k + 1)) ≤ f (x k) - (L - Lh) * D_h(x (k + 1), x k)`. -/
theorem bpg_sufficient_decrease {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hh_c1 : ContDiff ℝ 1 h)
    (hf_c1 : ContDiff ℝ 1 f) (hrel : IsRelativelySmooth Lh h f)
    (hx : IsBpgSeq f h L s x) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) - (L - Lh) * bregmanDivergence h (x (k + 1)) (x k) := by
  have hdesc := hrel.bregman_descent hh_c1 hf_c1 (x k) (x (k + 1))
  have hmin := (hx.2 k).2 (hx.mem_sparseSet k); dsimp only [Set.mem_ofPred_eq] at hmin
  simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero] at hmin
  linarith

/-- **Monotonicity of BPG objective values**: when `h` is convex, `f` is `Lh`-smooth relative to
`h`, and `Lh ≤ L`, the sequence `k ↦ f (x k)` is nonincreasing. -/
theorem bpg_antitone {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hh_c1 : ContDiff ℝ 1 h)
    (hh_conv : ConvexOn ℝ Set.univ h) (hf_c1 : ContDiff ℝ 1 f)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh ≤ L)
    (hx : IsBpgSeq f h L s x) : Antitone (fun k ↦ f (x k)) := by
  have hbreg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg
    (hh_c1.differentiable one_ne_zero)).mp hh_conv
  exact antitone_nat_of_succ_le fun k ↦ by
    linarith [bpg_sufficient_decrease hh_c1 hf_c1 hrel hx k,
      mul_nonneg (sub_nonneg.mpr hL) (hbreg_nn (x (k + 1)) (x k))]

/-- **Summability and vanishing of consecutive Bregman steps**: when `h` is convex, `f` is
`Lh`-smooth relative to `h` with `Lh < L`, and `f` is bounded below on `C_s`, the series
`∑ k, D_h(x (k + 1), x k)` converges and `D_h(x (k + 1), x k) → 0`. -/
theorem bpg_summable_and_tendsto {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hh_c1 : ContDiff ℝ 1 h)
    (hh_conv : ConvexOn ℝ Set.univ h) (hf_c1 : ContDiff ℝ 1 f)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hf_bdd : BddBelow (f '' sparseSet ι s)) (hx : IsBpgSeq f h L s x) :
    Summable (fun k ↦ bregmanDivergence h (x (k + 1)) (x k)) ∧
      Tendsto (fun k ↦ bregmanDivergence h (x (k + 1)) (x k)) atTop (𝓝 0) := by
  have hbreg_nn : ∀ k : ℕ, 0 ≤ bregmanDivergence h (x (k + 1)) (x k) := fun k ↦
    (convexOn_univ_iff_bregmanDivergence_nonneg (hh_c1.differentiable one_ne_zero)).mp
      hh_conv (x (k + 1)) (x k)
  obtain ⟨fMin, hfMin⟩ := hf_bdd
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, bregmanDivergence h (x (k + 1)) (x k) ≤
      (f (x 0) - fMin) / (L - Lh) := fun N ↦ by
    refine (le_div_iff₀' (sub_pos.mpr hL)).mpr ?_; rw [Finset.mul_sum]
    have hterm : ∑ k ∈ Finset.range N, (L - Lh) * bregmanDivergence h (x (k + 1)) (x k) ≤
        ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [bpg_sufficient_decrease hh_c1 hf_c1 hrel hx k]
    have htele : ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) = f (x 0) - f (x N) := by
      simpa using Finset.sum_range_sub' (fun k ↦ f (x k)) N
    linarith [hfMin ⟨x N, hx.mem_sparseSet N, rfl⟩]
  have hsumm := summable_of_sum_range_le hbreg_nn hsum_le; exact ⟨hsumm, hsumm.tendsto_atTop_zero⟩

/-- **Subsequential $O(1/n)$ stationarity gap rate**: when `f` is `Lh`-smooth relative to `h` with
`Lh < L` and bounded below on `C_s`, the running minimum `min_{k ≤ n} D_h(x (k + 1), x k)` decays
as `O(1 / (n + 1))`. -/
theorem bpg_min_stationarity_gap_rate {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hh_c1 : ContDiff ℝ 1 h)
    (hf_c1 : ContDiff ℝ 1 f) (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hf_bdd : BddBelow (f '' sparseSet ι s)) (hx : IsBpgSeq f h L s x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        (fun k ↦ bregmanDivergence h (x (k + 1)) (x k)) ≤ C / (n + 1) := by
  obtain ⟨fMin, hfMin⟩ := hf_bdd
  refine ⟨max 0 ((f (x 0) - fMin) / (L - Lh)), le_max_left _ _, fun n ↦ ?_⟩
  let d : ℕ → ℝ := fun k ↦ bregmanDivergence h (x (k + 1)) (x k)
  let μ : ℝ := (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ d
  have hμ_sum : ((n + 1 : ℕ) : ℝ) * μ ≤ ∑ k ∈ Finset.range (n + 1), d k := by
    calc ((n + 1 : ℕ) : ℝ) * μ = ∑ _k ∈ Finset.range (n + 1), μ := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (n + 1), d k := Finset.sum_le_sum fun k hk ↦ Finset.inf'_le d hk
  have hmul_sum : (L - Lh) * ∑ k ∈ Finset.range (n + 1), d k ≤ f (x 0) - fMin := by
    rw [Finset.mul_sum]
    have hterm : ∑ k ∈ Finset.range (n + 1), (L - Lh) * d k ≤
        ∑ k ∈ Finset.range (n + 1), (f (x k) - f (x (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [bpg_sufficient_decrease hh_c1 hf_c1 hrel hx k]
    have htele : ∑ k ∈ Finset.range (n + 1), (f (x k) - f (x (k + 1))) =
        f (x 0) - f (x (n + 1)) := by simpa using Finset.sum_range_sub' (fun k ↦ f (x k)) (n + 1)
    linarith [hfMin ⟨x (n + 1), hx.mem_sparseSet (n + 1), rfl⟩]
  have hsum_le : ∑ k ∈ Finset.range (n + 1), d k ≤ max 0 ((f (x 0) - fMin) / (L - Lh)) :=
    ((le_div_iff₀' (sub_pos.mpr hL)).mpr hmul_sum).trans (le_max_right _ _)
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at hμ_sum
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (hμ_sum.trans hsum_le)

/-- **Combined subsequential convergence of BPG**: collects one-step sufficient decrease,
objective antitonicity, summability and vanishing of consecutive Bregman steps, and the `O(1/n)`
running-minimum stationarity gap rate. -/
theorem bpg_subsequential_convergence {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hh_c1 : ContDiff ℝ 1 h)
    (hh_conv : ConvexOn ℝ Set.univ h) (hf_c1 : ContDiff ℝ 1 f)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hf_bdd : BddBelow (f '' sparseSet ι s)) (hx : IsBpgSeq f h L s x) :
    (∀ k : ℕ, f (x (k + 1)) ≤ f (x k) - (L - Lh) * bregmanDivergence h (x (k + 1)) (x k)) ∧
    Antitone (fun k ↦ f (x k)) ∧
    Summable (fun k ↦ bregmanDivergence h (x (k + 1)) (x k)) ∧
    Tendsto (fun k ↦ bregmanDivergence h (x (k + 1)) (x k)) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        (fun k ↦ bregmanDivergence h (x (k + 1)) (x k)) ≤ C / (n + 1) := by
  obtain ⟨hsumm, htend⟩ := bpg_summable_and_tendsto hh_c1 hh_conv hf_c1 hrel hL hf_bdd hx
  exact ⟨bpg_sufficient_decrease hh_c1 hf_c1 hrel hx,
    bpg_antitone hh_c1 hh_conv hf_c1 hrel hL.le hx, hsumm, htend,
    bpg_min_stationarity_gap_rate hh_c1 hf_c1 hrel hL hf_bdd hx⟩

/-- **Bregman stationarity of BPG limit points**: any cluster point `xbar` of a BPG sequence
generated with `Lh < L` is `L`-Bregman stationary. -/
theorem isBregmanStationary_of_bpg_limit_point {f h : EuclideanSpace ℝ ι → ℝ}
    {Lh L : ℝ} {s : ℕ} {x : ℕ → EuclideanSpace ℝ ι} {xbar : EuclideanSpace ℝ ι}
    (hh_c1 : ContDiff ℝ 1 h) (hh_sc : StrictConvexOn ℝ Set.univ h)
    (hf_c1 : ContDiff ℝ 1 f) (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hx : IsBpgSeq f h L s x) (hxbar : MapClusterPt xbar atTop x) :
    IsBregmanStationary f h L s xbar := by
  have hxbar_mem : xbar ∈ sparseSet ι s :=
    (isClosed_sparseSet ι s).mem_of_mapClusterPt hxbar (Eventually.of_forall hx.mem_sparseSet)
  by_contra hnot_stat; rw [isBregmanStationary_iff, isMinOn_iff] at hnot_stat; push Not at hnot_stat
  obtain ⟨y, hy_mem, hy_lt⟩ := hnot_stat hxbar_mem
  simp only [sub_self, inner_zero_right, bregmanDivergence_self, mul_zero, add_zero] at hy_lt
  let δ : ℝ := -(⟪gradient f xbar, y - xbar⟫_ℝ + L * bregmanDivergence h y xbar)
  have hδ_pos : 0 < δ := neg_pos.mpr hy_lt
  let G : EuclideanSpace ℝ ι → ℝ := fun z ↦ ⟪gradient f z, y - z⟫_ℝ + L * bregmanDivergence h y z
  have hG_cont : Continuous G := by
    have hbreg_cont : Continuous (fun z ↦ bregmanDivergence h y z) := by
      rw [show (fun z ↦ bregmanDivergence h y z) = fun z ↦ h y - h z - fderiv ℝ h z (y - z)
        from funext fun z ↦ bregmanDivergence_def h y z]
      exact (continuous_const.sub hh_c1.continuous).sub
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ ι) (F := ℝ)).continuous.comp
          ((contDiff_one_iff_fderiv.mp hh_c1).2.prodMk (continuous_const.sub continuous_id)))
    exact ((contDiff_one_iff_differentiable_and_continuous_gradient.mp hf_c1).2.inner
      (continuous_const.sub continuous_id)).add (continuous_const.mul hbreg_cont)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hxbar
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar)) :=
    (tendsto_of_antitone_of_subseq (bpg_antitone hh_c1 hh_sc.convexOn hf_c1 hrel hL.le hx)
      hφ_mono ((hf_c1.continuous.tendsto xbar).comp hφ_lim)).1
  have hf_diff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    simpa only [sub_self] using hf_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr hf_lim)
  have hG_ev : ∀ᶠ m in atTop, G (x (φ m)) < -(δ / 2) :=
    ((hG_cont.tendsto xbar).comp hφ_lim).eventually
      (Iio_mem_nhds (by dsimp only [G, δ]; linarith))
  have hf_ev : ∀ᶠ m in atTop, f (x (φ m)) - f (x (φ m + 1)) < δ / 2 :=
    (hf_diff_lim.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds (half_pos hδ_pos))
  obtain ⟨m, hGm, hfm⟩ := (hG_ev.and hf_ev).exists; set n : ℕ := φ m
  have hdesc := hrel.bregman_descent hh_c1 hf_c1 (x n) (x (n + 1))
  have hmin := (hx.2 n).2 hy_mem
  change ⟪gradient f (x n), x (n + 1) - x n⟫_ℝ + L * bregmanDivergence h (x (n + 1)) (x n) ≤
    G (x n) at hmin
  have hbreg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg
    (hh_c1.differentiable one_ne_zero)).mp hh_sc.convexOn (x (n + 1)) (x n)
  linarith [mul_nonneg (sub_pos.mpr hL).le hbreg_nn]

end SubsequentialConvergence

/-! ### 2. Point-Convergence Assumptions, Three-Point Descent, Full Convergence, and Rate -/

section FullSequenceConvergence

/-- Sequential convergence compatibility assumptions for a Bregman kernel `h` on
`EuclideanSpace ℝ ι`:
1. `x_k → x` implies `D_h(x, x_k) → 0`;
2. `D_h(x, x_k) → 0` implies `x_k → x`;
3. `D_h(x_{k+1}, x_k) → 0` implies `‖x_{k+1} - x_k‖ → 0`. -/
structure BregmanPointConvergenceAssumptions {ι : Type*} [Fintype ι]
    (h : EuclideanSpace ℝ ι → ℝ) : Prop where
  tendsto_bregmanDivergence_left :
    ∀ (x : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ ι),
      Tendsto u atTop (𝓝 x) → Tendsto (fun k ↦ bregmanDivergence h x (u k)) atTop (𝓝 0)
  tendsto_of_bregmanDivergence_left :
    ∀ (x : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ ι),
      Tendsto (fun k ↦ bregmanDivergence h x (u k)) atTop (𝓝 0) → Tendsto u atTop (𝓝 x)
  tendsto_norm_sub_of_bregmanDivergence :
    ∀ (u : ℕ → EuclideanSpace ℝ ι),
      Tendsto (fun k ↦ bregmanDivergence h (u (k + 1)) (u k)) atTop (𝓝 0) →
        Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0)

/-- Definitional unfolding of `BregmanPointConvergenceAssumptions`. -/
theorem bregmanPointConvergenceAssumptions_def {ι : Type*} [Fintype ι]
    (h : EuclideanSpace ℝ ι → ℝ) : BregmanPointConvergenceAssumptions h =
      ((∀ (x : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ ι),
          Tendsto u atTop (𝓝 x) → Tendsto (fun k ↦ bregmanDivergence h x (u k)) atTop (𝓝 0)) ∧
       (∀ (x : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ ι),
          Tendsto (fun k ↦ bregmanDivergence h x (u k)) atTop (𝓝 0) → Tendsto u atTop (𝓝 x)) ∧
       (∀ u : ℕ → EuclideanSpace ℝ ι, Tendsto (fun k ↦ bregmanDivergence h (u (k + 1)) (u k)) atTop
         (𝓝 0) → Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0))) := by
  ext; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Characterization of `BregmanPointConvergenceAssumptions`. -/
theorem bregmanPointConvergenceAssumptions_iff {ι : Type*} [Fintype ι]
    {h : EuclideanSpace ℝ ι → ℝ} : BregmanPointConvergenceAssumptions h ↔
      (∀ (x : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ ι),
        Tendsto u atTop (𝓝 x) → Tendsto (fun k ↦ bregmanDivergence h x (u k)) atTop (𝓝 0)) ∧
      (∀ (x : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ ι),
        Tendsto (fun k ↦ bregmanDivergence h x (u k)) atTop (𝓝 0) → Tendsto u atTop (𝓝 x)) ∧
      (∀ u : ℕ → EuclideanSpace ℝ ι, Tendsto (fun k ↦ bregmanDivergence h (u (k + 1)) (u k)) atTop
        (𝓝 0) → Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0)) :=
  ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

private lemma tendsto_norm_zero_of_strongConvex_bregman {ι : Type*} [Fintype ι]
    {h : EuclideanSpace ℝ ι → ℝ} {m : ℝ} (hm : 0 < m)
    (hh_sc : StrongConvexOn Set.univ m h) (hh_diff : Differentiable ℝ h)
    {a b : ℕ → EuclideanSpace ℝ ι}
    (hb : Tendsto (fun k ↦ bregmanDivergence h (a k) (b k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖a k - b k‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖a k - b k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_) (by simpa using hb.const_mul (2 / m))
    have hdiv := Optimization.bregmanDivergence_ge_half_mul_norm_sq hh_sc
      (mem_univ (a k)) (mem_univ (b k)) (hh_diff (b k))
    have hm0 : m ≠ 0 := hm.ne'; rw [← mul_le_mul_iff_right₀ (half_pos hm)]
    calc m / 2 * ‖a k - b k‖ ^ 2 ≤ bregmanDivergence h (a k) (b k) := hdiv
      _ = m / 2 * (2 / m * bregmanDivergence h (a k) (b k)) := by field_simp
  have hsqrt : Tendsto (fun k ↦ √(‖a k - b k‖ ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Every `m`-strongly convex `C^1` potential with `0 < m` satisfies
`BregmanPointConvergenceAssumptions`. -/
theorem bregmanPointConvergenceAssumptions_of_strongConvexOn {ι : Type*} [Fintype ι]
    {h : EuclideanSpace ℝ ι → ℝ} {m : ℝ} (hm : 0 < m)
    (hh_sc : StrongConvexOn Set.univ m h) (hh_c1 : ContDiff ℝ 1 h) :
    BregmanPointConvergenceAssumptions h := by
  have hh_diff : Differentiable ℝ h := hh_c1.differentiable one_ne_zero
  refine ⟨fun x u hu ↦ ?_, fun x u hu ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [norm_sub_rev] using
        tendsto_norm_zero_of_strongConvex_bregman hm hh_sc hh_diff hu),
    fun u hu ↦ tendsto_norm_zero_of_strongConvex_bregman hm hh_sc hh_diff hu⟩
  rw [show (fun k ↦ bregmanDivergence h x (u k)) =
      fun k ↦ h x - h (u k) - fderiv ℝ h (u k) (x - u k)
    from funext fun k ↦ bregmanDivergence_def h x (u k)]
  have h1 : Tendsto (fun k ↦ h x - h (u k)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using
      Filter.Tendsto.const_sub (h x) ((hh_c1.continuous.tendsto x).comp hu)
  have hnorm_sub : Tendsto (fun k ↦ ‖x - u k‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hu
  have h2 : Tendsto (fun k ↦ fderiv ℝ h (u k) (x - u k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (fderiv ℝ h (u k)).le_opNorm (x - u k))
      (by simpa using (((contDiff_one_iff_fderiv.mp hh_c1).2.norm.tendsto x).comp hu).mul hnorm_sub)
  simpa only [sub_zero] using h1.sub h2

private lemma exists_pos_norm_sub_lt_of_bregmanDivergence_lt {ι : Type*} [Fintype ι]
    {h : EuclideanSpace ℝ ι → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_diff : Differentiable ℝ h) (hassump : BregmanPointConvergenceAssumptions h)
    (xbar : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ y : EuclideanSpace ℝ ι,
      bregmanDivergence h xbar y < η → ‖y - xbar‖ < ε := by
  by_contra hnot; push Not at hnot
  choose u hu_lt hu_ge using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hbreg_nn : ∀ n : ℕ, 0 ≤ bregmanDivergence h xbar (u n) := fun n ↦
    (convexOn_univ_iff_bregmanDivergence_nonneg hh_diff).mp hh_conv xbar (u n)
  have htend_norm : Tendsto (fun n ↦ ‖u n - xbar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hassump.tendsto_of_bregmanDivergence_left xbar u
      (squeeze_zero hbreg_nn (fun n ↦ (hu_lt n).le) tendsto_one_div_add_atTop_nhds_zero_nat))
  obtain ⟨N, hN⟩ := (htend_norm.eventually (Iio_mem_nhds hε)).exists; exact (hu_ge N).not_gt hN

variable {ι : Type*} [Fintype ι]

/-- **Subspace Bregman three-point proximal inequality**: if `xPlus` minimizes
`y ↦ ⟪∇f(x), y - x⟫_ℝ + L * D_h(y, x)` over the coordinate subspace supported on `S`, then for
every `u` supported on `S`, `⟪∇f(x), xPlus - x⟫_ℝ + L * D_h(xPlus, x) + L * D_h(u, xPlus)`
is bounded above by `⟪∇f(x), u - x⟫_ℝ + L * D_h(u, x)`. -/
theorem bregman_three_point_subspace {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh_conv : ConvexOn ℝ Set.univ h) {xPlus : EuclideanSpace ℝ ι}
    (hh_diff : DifferentiableAt ℝ h xPlus) (S : Finset ι) {x u : EuclideanSpace ℝ ι}
    (hxPlus_mem : ∀ i ∉ S, xPlus i = 0) (hu_mem : ∀ i ∉ S, u i = 0)
    (hmin : IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
      {y : EuclideanSpace ℝ ι | ∀ i ∉ S, y i = 0} xPlus) :
    ⟪gradient f x, xPlus - x⟫_ℝ + L * bregmanDivergence h xPlus x +
      L * bregmanDivergence h u xPlus ≤
      ⟪gradient f x, u - x⟫_ℝ + L * bregmanDivergence h u x := by
  let X : Set (EuclideanSpace ℝ ι) := {y | ∀ i ∉ S, y i = 0}
  have hX_conv : Convex ℝ X := fun y₁ hy₁ y₂ hy₂ a b _ _ _ i hi ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy₁ i hi, hy₂ i hi, mul_zero, add_zero]
  have hmin_prox :
      IsMinOn (Optimization.bregmanProxObj h (innerSL ℝ (gradient f x)) L x) X xPlus := by
    intro y hy
    change ⟪gradient f x, xPlus⟫_ℝ + L * bregmanDivergence h xPlus x ≤
      ⟪gradient f x, y⟫_ℝ + L * bregmanDivergence h y x
    have hle := hmin hy; dsimp only [Set.mem_ofPred_eq] at hle
    have h1 : ⟪gradient f x, xPlus⟫_ℝ = ⟪gradient f x, xPlus - x⟫_ℝ + ⟪gradient f x, x⟫_ℝ := by
      rw [inner_sub_right]; ring
    have h2 : ⟪gradient f x, y⟫_ℝ = ⟪gradient f x, y - x⟫_ℝ + ⟪gradient f x, x⟫_ℝ := by
      rw [inner_sub_right]; ring
    linarith
  have h3 := Optimization.bregman_three_point_prox_le
    (hh_conv.subset (subset_univ X) hX_conv) hL hxPlus_mem hu_mem hmin_prox hh_diff
  simp only [innerSL_apply_apply] at h3
  have hsub : ⟪gradient f x, xPlus - x⟫_ℝ - ⟪gradient f x, u - x⟫_ℝ =
      ⟪gradient f x, xPlus - u⟫_ℝ := by rw [← inner_sub_right]; congr 1; abel
  linarith

/-- **Unconstrained Bregman three-point proximal inequality**: if `xPlus` globally minimizes
`y ↦ ⟪∇f(x), y - x⟫_ℝ + L * D_h(y, x)`, then for every `u`,
`⟪∇f(x), xPlus - x⟫_ℝ + L * D_h(xPlus, x) + L * D_h(u, xPlus)` is bounded above by
`⟪∇f(x), u - x⟫_ℝ + L * D_h(u, x)`. -/
theorem bregman_three_point_unconstrained {f h : EuclideanSpace ℝ ι → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hh_conv : ConvexOn ℝ Set.univ h) {xPlus : EuclideanSpace ℝ ι}
    (hh_diff : DifferentiableAt ℝ h xPlus) (x u : EuclideanSpace ℝ ι)
    (hmin : IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
      Set.univ xPlus) :
    ⟪gradient f x, xPlus - x⟫_ℝ + L * bregmanDivergence h xPlus x +
      L * bregmanDivergence h u xPlus ≤ ⟪gradient f x, u - x⟫_ℝ + L * bregmanDivergence h u x := by
  rw [show (Set.univ : Set (EuclideanSpace ℝ ι)) =
    {y | ∀ i ∉ (Finset.univ : Finset ι), y i = 0} from by ext y; simp] at hmin
  exact bregman_three_point_subspace hL hh_conv hh_diff Finset.univ
    (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))
    (fun i hi ↦ False.elim (hi (Finset.mem_univ i))) hmin

/-- **Subspace Bregman three-point objective descent**: for convex `C^1` functions `f, h` with `f`
`Lh`-smooth relative to `h` and `0 ≤ L`, if `xPlus` minimizes the BPG surrogate over the subspace
supported on `S` and `xPlus, u` are supported on `S`, then
`f xPlus - f u ≤ L * D_h(u, x) - L * D_h(u, xPlus) - (L - Lh) * D_h(xPlus, x)`. -/
theorem bregman_three_point_obj_descent_subspace {f h : EuclideanSpace ℝ ι → ℝ}
    {Lh L : ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_c1 : ContDiff ℝ 1 h)
    (hrel : IsRelativelySmooth Lh h f) (hL : 0 ≤ L) (S : Finset ι)
    {x xPlus u : EuclideanSpace ℝ ι}
    (hxPlus_mem : ∀ i ∉ S, xPlus i = 0) (hu_mem : ∀ i ∉ S, u i = 0)
    (hmin : IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
      {y : EuclideanSpace ℝ ι | ∀ i ∉ S, y i = 0} xPlus) :
    f xPlus - f u ≤ L * bregmanDivergence h u x - L * bregmanDivergence h u xPlus -
      (L - Lh) * bregmanDivergence h xPlus x := by
  have h3 := bregman_three_point_subspace hL hh_conv ((hh_c1.differentiable one_ne_zero) xPlus)
    S hxPlus_mem hu_mem hmin
  have hdesc := hrel.bregman_descent hh_c1 hf_c1 x xPlus
  have hconv := ConvexOn.inner_gradient_sub_le hf_conv ((hf_c1.differentiable one_ne_zero) x) u
  linarith

/-- **Bregman three-point objective descent**: for convex `C^1` functions `f, h` with `f`
`Lh`-smooth relative to `h` and `0 ≤ L`, if `xPlus` globally minimizes
`y ↦ ⟪∇f(x), y - x⟫_ℝ + L * D_h(y, x)`, then for every `u`,
`f xPlus - f u ≤ L * D_h(u, x) - L * D_h(u, xPlus) - (L - Lh) * D_h(xPlus, x)`. -/
theorem bregman_three_point_obj_descent {f h : EuclideanSpace ℝ ι → ℝ}
    {Lh L : ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_c1 : ContDiff ℝ 1 h)
    (hrel : IsRelativelySmooth Lh h f) (hL : 0 ≤ L) (x xPlus u : EuclideanSpace ℝ ι)
    (hmin : IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + L * bregmanDivergence h y x)
      Set.univ xPlus) :
    f xPlus - f u ≤ L * bregmanDivergence h u x - L * bregmanDivergence h u xPlus -
      (L - Lh) * bregmanDivergence h xPlus x := by
  rw [show (Set.univ : Set (EuclideanSpace ℝ ι)) =
    {y | ∀ i ∉ (Finset.univ : Finset ι), y i = 0} from by ext y; simp] at hmin
  exact bregman_three_point_obj_descent_subspace hf_conv hf_c1 hh_conv hh_c1 hrel hL Finset.univ
    (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))
    (fun i hi ↦ False.elim (hi (Finset.mem_univ i))) hmin

private lemma exists_bpg_tail_bregman_descent {f h : EuclideanSpace ℝ ι → ℝ}
    {Lh L : ℝ} {s : ℕ} {x : ℕ → EuclideanSpace ℝ ι} {xbar : EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hh_c1 : ContDiff ℝ 1 h) (hh_conv : ConvexOn ℝ Set.univ h)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hassump : BregmanPointConvergenceAssumptions h)
    (hx : IsBpgSeq f h L s x) (hxbar : MapClusterPt xbar atTop x) :
    (∀ k : ℕ, f xbar ≤ f (x k)) ∧
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f (x (k + 1)) - f xbar ≤
      L * bregmanDivergence h xbar (x k) - L * bregmanDivergence h xbar (x (k + 1)) -
        (L - Lh) * bregmanDivergence h (x (k + 1)) (x k) := by
  have hh_diff : Differentiable ℝ h := hh_c1.differentiable one_ne_zero
  have hbreg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg hh_diff).mp hh_conv
  have hLpos : 0 < L := lt_trans hrel.pos hL
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hxbar
  obtain ⟨hf_lim, hf_lb⟩ := tendsto_of_antitone_of_subseq
    (bpg_antitone hh_c1 hh_conv hf_c1 hrel hL.le hx) hφ_mono
    ((hf_c1.continuous.tendsto xbar).comp hφ_lim)
  refine ⟨hf_lb, ?_⟩
  have hstep_breg : Tendsto (fun k ↦ bregmanDivergence h (x (k + 1)) (x k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ hbreg_nn (x (k + 1)) (x k)) (fun k ↦ ?_) (by
      have hdiff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
        simpa only [sub_self] using hf_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr hf_lim)
      simpa using hdiff_lim.div_const (L - Lh))
    rw [le_div_iff₀' (sub_pos.mpr hL)]; linarith [bpg_sufficient_decrease hh_c1 hf_c1 hrel hx k]
  have hstep_norm := hassump.tendsto_norm_sub_of_bregmanDivergence x hstep_breg
  have hdescent_at : ∀ k : ℕ, activeSupport xbar ⊆ activeSupport (x (k + 1)) →
      f (x (k + 1)) - f xbar ≤ L * bregmanDivergence h xbar (x k) -
        L * bregmanDivergence h xbar (x (k + 1)) -
          (L - Lh) * bregmanDivergence h (x (k + 1)) (x k) := fun k hsupp ↦ by
    let S : Finset ι := activeSupport (x (k + 1))
    have hmin_sub : IsMinOn
        (fun y ↦ ⟪gradient f (x k), y - x k⟫_ℝ + L * bregmanDivergence h y (x k))
        {y : EuclideanSpace ℝ ι | ∀ i ∉ S, y i = 0} (x (k + 1)) := fun y hy ↦ by
      refine (hx.2 k).2 (mem_sparseSet_iff.mpr ?_); rw [← card_activeSupport_eq_l0Norm]
      calc (activeSupport y).card ≤ S.card := Finset.card_le_card fun i hi ↦ by
            by_contra hiS; exact (mem_activeSupport_iff.mp hi) (hy i hiS)
        _ = EuclideanSpace.l0Norm (x (k + 1)) := card_activeSupport_eq_l0Norm (x (k + 1))
        _ ≤ s := mem_sparseSet_iff.mp (hx.mem_sparseSet (k + 1))
    exact bregman_three_point_obj_descent_subspace hf_conv hf_c1 hh_conv hh_c1 hrel hLpos.le S
      (fun i hi ↦ mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi))
      (fun i hi ↦ mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun ha ↦ hi (hsupp ha)))
      hmin_sub
  by_cases hxbar0 : xbar = 0
  · exact ⟨0, fun k _ ↦ hdescent_at k (by rw [hxbar0, activeSupport_zero]; simp)⟩
  · have hne : (activeSupport xbar).Nonempty := activeSupport_nonempty_of_ne_zero hxbar0
    let r : ℝ := (activeSupport xbar).inf' hne (fun i ↦ |xbar i|)
    have hr_pos : 0 < r :=
      (Finset.lt_inf'_iff hne).mpr fun i hi ↦ abs_pos.mpr (mem_activeSupport_iff.mp hi)
    obtain ⟨η, hη_pos, hη⟩ := exists_pos_norm_sub_lt_of_bregmanDivergence_lt
      hh_conv hh_diff hassump xbar (half_pos hr_pos)
    obtain ⟨K₁, hK₁⟩ :=
      eventually_atTop.mp (hstep_norm.eventually (Iio_mem_nhds (half_pos hr_pos)))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((hassump.tendsto_bregmanDivergence_left xbar (x ∘ φ) hφ_lim).eventually
        (Iio_mem_nhds hη_pos))
    let K : ℕ := φ (max M₀ K₁); have hKK₁ : K₁ ≤ K := (le_max_right M₀ K₁).trans (hφ_mono.id_le _)
    have hsupp_step : ∀ k : ℕ, K₁ ≤ k → bregmanDivergence h xbar (x k) < η →
        activeSupport xbar ⊆ activeSupport (x (k + 1)) := fun k hkK₁ hk_eta ↦
      activeSupport_subset_of_norm_sub_lt hne <| by
        calc ‖x (k + 1) - xbar‖ = ‖(x (k + 1) - x k) + (x k - xbar)‖ := by congr 1; abel
          _ ≤ ‖x (k + 1) - x k‖ + ‖x k - xbar‖ := norm_add_le _ _
          _ < r / 2 + r / 2 := add_lt_add (hK₁ k hkK₁) (hη (x k) hk_eta)
          _ = r := add_halves r
    have hind : ∀ d : ℕ, bregmanDivergence h xbar (x (K + d)) < η := fun d ↦ by
      induction d with
      | zero => simpa using hM₀ (max M₀ K₁) (le_max_left M₀ K₁)
      | succ d ih =>
        have hdesc := hdescent_at (K + d)
          (hsupp_step (K + d) (hKK₁.trans (Nat.le_add_right K d)) ih)
        have hf_nn := sub_nonneg.mpr (hf_lb (K + d + 1))
        have hmul_nn := mul_nonneg (sub_pos.mpr hL).le (hbreg_nn (x (K + d + 1)) (x (K + d)))
        rw [← Nat.add_assoc]; exact (le_of_mul_le_mul_left (by linarith) hLpos).trans_lt ih
    refine ⟨K, fun k hk ↦ hdescent_at k ?_⟩; rw [← Nat.add_sub_of_le hk]
    exact hsupp_step (K + (k - K)) (hKK₁.trans (Nat.le_add_right K (k - K))) (hind (k - K))

/-- **Global sequence convergence of BPG**: under `BregmanPointConvergenceAssumptions h`, if `f` is
convex and `C^1`, `h` is strictly convex and `C^1`, `f` is `Lh`-smooth relative to `h` with
`Lh < L`, and `xbar` is any limit point of a BPG sequence `(x k)` (whether `‖xbar‖_0 = s` or
`‖xbar‖_0 < s`), then the entire sequence `(x k)` converges to `xbar`. -/
theorem bpg_tendsto_of_limit_point {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} {xbar : EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hh_c1 : ContDiff ℝ 1 h) (hh_sc : StrictConvexOn ℝ Set.univ h)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hassump : BregmanPointConvergenceAssumptions h)
    (hx : IsBpgSeq f h L s x) (hxbar : MapClusterPt xbar atTop x) : Tendsto x atTop (𝓝 xbar) := by
  have hbreg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg
    (hh_c1.differentiable one_ne_zero)).mp hh_sc.convexOn
  have hLpos : 0 < L := lt_trans hrel.pos hL
  obtain ⟨hf_lb, K, hK⟩ := exists_bpg_tail_bregman_descent
    hf_conv hf_c1 hh_c1 hh_sc.convexOn hrel hL hassump hx hxbar
  let d : ℕ → ℝ := fun m ↦ bregmanDivergence h xbar (x (K + m))
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun m ↦ by
    have hdesc := hK (K + m) (Nat.le_add_right K m)
    have hf_nn := sub_nonneg.mpr (hf_lb (K + m + 1))
    have hmul_nn := mul_nonneg (sub_pos.mpr hL).le (hbreg_nn (x (K + m + 1)) (x (K + m)))
    exact le_of_mul_le_mul_left (by dsimp only [d]; rw [← Nat.add_assoc]; linarith) hLpos
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hxbar
  let ψ : ℕ → ℕ := fun m ↦ φ (m + K) - K
  have hψ_mono : StrictMono ψ := fun m₁ m₂ hm ↦ Nat.sub_lt_sub_right
    ((Nat.le_add_left K m₁).trans (hφ_mono.id_le (m₁ + K))) (hφ_mono (Nat.add_lt_add_right hm K))
  have hψ_lim : Tendsto (d ∘ ψ) atTop (𝓝 0) := by
    rw [show (d ∘ ψ) = fun m ↦ bregmanDivergence h xbar (x (φ (m + K))) from funext fun m ↦ by
      simp [d, ψ, Nat.add_sub_of_le ((Nat.le_add_left K m).trans (hφ_mono.id_le (m + K)))]]
    exact (hassump.tendsto_bregmanDivergence_left xbar (x ∘ φ) hφ_lim).comp
      (tendsto_add_atTop_nat K)
  exact hassump.tendsto_of_bregmanDivergence_left xbar x ((tendsto_add_atTop_iff_nat K).mp (by
    simpa [d, Nat.add_comm] using (tendsto_of_antitone_of_subseq hd_anti hψ_mono hψ_lim).1))

/-- **Sublinear `O(1 / k)` objective convergence rate of BPG**: in the setting of full-sequence
convergence, there exists `K : ℕ` such that for all `k > K`,
`0 ≤ f (x k) - f xbar ≤ L * D_h(xbar, x K) / (k - K)`. -/
theorem bpg_sublinear_rate {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} {xbar : EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hh_c1 : ContDiff ℝ 1 h) (hh_sc : StrictConvexOn ℝ Set.univ h)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hassump : BregmanPointConvergenceAssumptions h)
    (hx : IsBpgSeq f h L s x) (hxbar : MapClusterPt xbar atTop x) :
    ∃ K : ℕ, ∀ k : ℕ, K < k →
      0 ≤ f (x k) - f xbar ∧ f (x k) - f xbar ≤ L * bregmanDivergence h xbar (x K) / (k - K) := by
  have hbreg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg
    (hh_c1.differentiable one_ne_zero)).mp hh_sc.convexOn
  have hLpos : 0 < L := lt_trans hrel.pos hL
  have hf_anti := bpg_antitone hh_c1 hh_sc.convexOn hf_c1 hrel hL.le hx
  obtain ⟨hf_lb, K, hK⟩ := exists_bpg_tail_bregman_descent
    hf_conv hf_c1 hh_c1 hh_sc.convexOn hrel hL hassump hx hxbar
  refine ⟨K, fun k hk ↦ ⟨sub_nonneg.mpr (hf_lb k), ?_⟩⟩
  have hmul_sum : (f (x k) - f xbar) * ((k - K : ℕ) : ℝ) ≤ L * bregmanDivergence h xbar (x K) := by
    have hconst : (f (x k) - f xbar) * ((k - K : ℕ) : ℝ) =
        ∑ _j ∈ Finset.Ico K k, (f (x k) - f xbar) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    have hstep_sum : ∑ _j ∈ Finset.Ico K k, (f (x k) - f xbar) ≤ ∑ j ∈ Finset.Ico K k,
        (L * bregmanDivergence h xbar (x j) - L * bregmanDivergence h xbar (x (j + 1))) :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hfk := sub_le_sub_right (hf_anti hj.2) (f xbar); have hdesc := hK j hj.1
        have hmul_nn := mul_nonneg (sub_pos.mpr hL).le (hbreg_nn (x (j + 1)) (x j)); linarith
    have htele : ∑ j ∈ Finset.Ico K k,
        (L * bregmanDivergence h xbar (x j) - L * bregmanDivergence h xbar (x (j + 1))) =
        L * bregmanDivergence h xbar (x K) - L * bregmanDivergence h xbar (x k) := by
      let g : ℕ → ℝ := fun j ↦ L * bregmanDivergence h xbar (x j)
      rw [Finset.sum_Ico_eq_sub (fun j ↦ g j - g (j + 1)) hk.le,
        show ∑ j ∈ Finset.range k, (g j - g (j + 1)) = g 0 - g k by
          simpa using Finset.sum_range_sub' g k,
        show ∑ j ∈ Finset.range K, (g j - g (j + 1)) = g 0 - g K by
          simpa using Finset.sum_range_sub' g K]; ring
    linarith [mul_nonneg hLpos.le (hbreg_nn xbar (x k))]
  rw [Nat.cast_sub hk.le] at hmul_sum
  exact (le_div_iff₀ (sub_pos.mpr (Nat.cast_lt.mpr hk))).mpr hmul_sum

/-- **Bounded-sequence sublinear `O(1 / k)` objective convergence rate of BPG**: under
`BregmanPointConvergenceAssumptions h`, if `f` is convex and `C^1`, `h` is strictly convex and
`C^1`, `f` is `Lh`-smooth relative to `h` with `Lh < L`, and `(x k)` is a norm-bounded BPG
sequence, then `(x k)` converges to an `L`-Bregman stationary point `xbar` and there exists `K : ℕ`
such that `0 ≤ f (x k) - f xbar ≤ L * D_h(xbar, x K) / (k - K)` for all `k > K`. -/
theorem bpg_sublinear_rate_of_bdd {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hh_c1 : ContDiff ℝ 1 h) (hh_sc : StrictConvexOn ℝ Set.univ h)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hassump : BregmanPointConvergenceAssumptions h) (hx : IsBpgSeq f h L s x)
    (hbdd : ∃ B : ℝ, ∀ k : ℕ, ‖x k‖ ≤ B) :
    ∃ (xbar : EuclideanSpace ℝ ι) (K : ℕ),
      IsBregmanStationary f h L s xbar ∧ Tendsto x atTop (𝓝 xbar) ∧
        ∀ k : ℕ, K < k → 0 ≤ f (x k) - f xbar ∧
          f (x k) - f xbar ≤ L * bregmanDivergence h xbar (x K) / (k - K) := by
  obtain ⟨B, hB⟩ := hbdd
  have hball : Filter.map x atTop ≤
      Filter.principal (Metric.closedBall (0 : EuclideanSpace ℝ ι) (max B 0)) :=
    Filter.le_principal_iff.mpr <| Filter.eventually_map.mpr <| Eventually.of_forall fun k ↦ by
      rw [dist_zero_right]
      exact (hB k).trans (le_max_left B 0)
  obtain ⟨xbar, _, hxbar⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (max B 0)).exists_clusterPt hball
  obtain ⟨K, hK⟩ := bpg_sublinear_rate hf_conv hf_c1 hh_c1 hh_sc hrel hL hassump hx hxbar
  exact ⟨xbar, K, isBregmanStationary_of_bpg_limit_point hh_c1 hh_sc hf_c1 hrel hL hx hxbar,
    bpg_tendsto_of_limit_point hf_conv hf_c1 hh_c1 hh_sc hrel hL hassump hx hxbar, hK⟩

/-- **Boundedness of BPG iterates under `s`-sparse coercivity**: if `h` is convex and `C^1`, `f` is
`C^1`, `Lh`-smooth relative to `h` (`Lh ≤ L`), and `s`-sparse coercive, then any BPG sequence
`(x k)` is norm-bounded. -/
theorem bpg_bddAbove_norm_of_isSparseCoercive {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι}
    (hh_c1 : ContDiff ℝ 1 h) (hh_conv : ConvexOn ℝ Set.univ h) (hf_c1 : ContDiff ℝ 1 f)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh ≤ L)
    (hcoerc : IsSparseCoercive s f) (hx : IsBpgSeq f h L s x) :
    BddAbove (Set.range fun k ↦ ‖x k‖) := by
  have hanti := bpg_antitone hh_c1 hh_conv hf_c1 hrel hL hx
  obtain ⟨M, hM⟩ := hcoerc (f (x 0))
  refine ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_contra hlt
  push Not at hlt
  exact (hM (x k) (hx.mem_sparseSet k) hlt).not_ge (hanti (Nat.zero_le k))

/-- **Global convergence and `O(1 / k)` rate of BPG under `s`-sparse coercivity**: under
`BregmanPointConvergenceAssumptions h`, if `f` is convex, `C^1`, `Lh`-smooth relative to strictly
convex `C^1` `h` (`Lh < L`), and `s`-sparse coercive, then any BPG sequence `(x k)` converges to an
`L`-Bregman stationary point `xbar` at objective rate `O(1 / k)`. -/
theorem bpg_tendsto_of_isSparseCoercive {f h : EuclideanSpace ℝ ι → ℝ} {Lh L : ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hh_c1 : ContDiff ℝ 1 h) (hh_sc : StrictConvexOn ℝ Set.univ h)
    (hrel : IsRelativelySmooth Lh h f) (hL : Lh < L)
    (hassump : BregmanPointConvergenceAssumptions h)
    (hcoerc : IsSparseCoercive s f) (hx : IsBpgSeq f h L s x) :
    ∃ (xbar : EuclideanSpace ℝ ι) (K : ℕ),
      IsBregmanStationary f h L s xbar ∧ Tendsto x atTop (𝓝 xbar) ∧
        ∀ k : ℕ, K < k → 0 ≤ f (x k) - f xbar ∧
          f (x k) - f xbar ≤ L * bregmanDivergence h xbar (x K) / (k - K) := by
  obtain ⟨B, hB⟩ := bpg_bddAbove_norm_of_isSparseCoercive hh_c1 hh_sc.convexOn hf_c1 hrel hL.le
    hcoerc hx
  exact bpg_sublinear_rate_of_bdd hf_conv hf_c1 hh_c1 hh_sc hrel hL hassump hx
    ⟨B, fun k ↦ hB ⟨k, rfl⟩⟩

end FullSequenceConvergence

/-! ### 3. Concrete `Fin 3` (`s = 2`) BPG and CW-Minimality Witness -/

section Fin3Witness

/-- **Concrete `Fin 3` (`s = 2`) non-vacuity witness**: instantiates a non-isotropic separable
kernel generating distance `h(z) = (1/2) z₀² + z₁² + (3/2) z₂²`, a `1`-relatively smooth convex
objective `f`, supercoercivity of `h`, `BregmanPointConvergenceAssumptions`, a strictly non-constant
infinite BPG sequence `(x k)` with `L = 2` converging to `xStar = (2, 1, 0)` of sparsity `2`, and
verifies `IsCWMinimum` and `IsBregmanStationary` at `xStar` both via
`isBregmanStationary_of_isCWMinimum` and via `isBregmanStationary_iff_fenchelConjugate`. -/
theorem fin3_bpg_cw_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (h_i : Fin 3 → ℝ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 3)) (xStar : EuclideanSpace ℝ (Fin 3)),
      let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ∑ i : Fin 3, h_i i (z i)
      IsKernelGeneratingDistance Set.univ (fun z ↦ (h z : EReal)) ∧
      IsRelativelySmooth 1 h f ∧ IsSupercoercive h ∧ BregmanPointConvergenceAssumptions h ∧
      IsBpgSeq f h 2 2 x ∧ (∀ k : ℕ, x (k + 1) ≠ x k) ∧ Tendsto x atTop (𝓝 xStar) ∧
      EuclideanSpace.l0Norm xStar = 2 ∧ IsCWMinimum f 2 xStar ∧
      IsBregmanStationary f h 2 2 xStar ∧
      (∀ i ∈ activeSupport xStar, ∀ j ∈ zeroSupport xStar,
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i j t : EReal))
          (deriv (h_i j) 0 - gradient f xStar j / 2) + (h_i j 0 : EReal) ≤
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i i t : EReal))
          (deriv (h_i i) (xStar i)) + (h_i i 0 : EReal)) := by
  let a : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]; let h_i : Fin 3 → ℝ → ℝ := fun i t ↦ a i * t ^ 2 + 0
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ∑ i : Fin 3, h_i i (z i)
  let w : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]; let c : Fin 3 → ℝ := ![2, 1, 1]
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ ∑ i : Fin 3, w i * (z i - c i) ^ 2
  let x : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 ![2 - (1 / 2 : ℝ) ^ k, 1 - (1 / 2 : ℝ) ^ k, 0]
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
  have hh_eq : h = fun z : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, a i * (z i - 0) ^ 2 := by
    ext z; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [h_i]
  have hh_c1_i : ∀ i : Fin 3, ContDiff ℝ 1 (h_i i) :=
    fun _ ↦ (contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const
  have hh_conv_i : ∀ i : Fin 3, ConvexOn ℝ Set.univ (h_i i) := fun i ↦
    ((Even.convexOn_pow (by decide : Even 2)).smul (by fin_cases i <;> norm_num [a])).add
      (convexOn_const 0 convex_univ)
  have hh_c1 : ContDiff ℝ 1 h := hh_eq ▸ contDiff_sum_weighted_sq a (fun _ ↦ 0)
  have hh_strong : StrongConvexOn Set.univ 1 h :=
    hh_eq ▸ strongConvexOn_sum_weighted_sq (fun _ ↦ 0) (fun i ↦ by fin_cases i <;> norm_num [a])
  have hh_conv : ConvexOn ℝ Set.univ h := by
    have hterm : ∀ i : Fin 3,
        ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 3) ↦ h_i i (z i)) := fun i ↦ by
      simpa only [Set.preimage_univ, Function.comp_def, ContinuousLinearMap.coe_coe,
        coordCLM_apply] using (hh_conv_i i).comp_linearMap (coordCLM i).toLinearMap
    convert (hterm 0).add ((hterm 1).add (hterm 2)) using 1
    ext z; simp [h, Fin.sum_univ_three, add_assoc]
  have hh_kernel : IsKernelGeneratingDistance Set.univ (fun z ↦ (h z : EReal)) := by
    have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) × ℝ | (h p.1 : EReal) ≤ p.2} := by
      convert convexOn_iff_convex_epigraph.mp hh_conv using 1; ext p; simp
    have hsub : {z : EuclideanSpace ℝ (Fin 3) |
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
          (fun y ↦ (h y : EReal)) z).Nonempty} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨gradient h z, TauCeti.gradient_toReal_mem_subdifferential hepi
        (fun y ↦ EReal.coe_ne_bot (h y)) (EReal.coe_ne_top (h z))
        ((hh_c1.differentiable one_ne_zero) z)⟩
    exact ⟨univ_nonempty, convex_univ, isOpen_univ, TauCeti.isProper_coe h,
      (continuous_coe_real_ereal.comp hh_c1.continuous).lowerSemicontinuous, hepi,
      by rw [closure_univ]; exact subset_univ _, hsub,
      by simpa only [EReal.toReal_coe] using hh_c1.contDiffOn⟩
  have hrel : IsRelativelySmooth 1 h f := by
    refine ⟨zero_lt_one, ?_⟩
    rw [show (fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 * h z - f z) =
        fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 2) ^ 2 + (2 * z 0 + 2 * z 1 + z 2 - 7 / 2)
      from funext fun z ↦ by simp only [h, f, Fin.sum_univ_three, h_i]; norm_num [a, w, c]; ring]
    have hq : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 2) ^ 2) := by
      have hc := (Even.convexOn_pow (by decide : Even 2)).comp_linearMap
        (coordCLM (2 : Fin 3)).toLinearMap
      rwa [Set.preimage_univ] at hc
    let ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (2 : ℝ) • (coordCLM (0 : Fin 3)).toLinearMap +
      (2 : ℝ) • (coordCLM (1 : Fin 3)).toLinearMap + (coordCLM (2 : Fin 3)).toLinearMap
    have haff : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 0 + 2 * z 1 + z 2 - 7 / 2) := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 3) ↦ 2 * z 0 + 2 * z 1 + z 2 - 7 / 2) =
          fun z ↦ ℓ z + (-7 / 2 : ℝ) from funext fun z ↦ by
        simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          coordCLM_apply, smul_eq_mul]; ring]
      exact (ℓ.convexOn convex_univ).add (convexOn_const (-7 / 2 : ℝ) convex_univ)
    exact hq.add haff
  have hh_coerc := isSupercoercive_of_strongConvexOn zero_lt_one hh_strong hh_c1
  have hassump := bregmanPointConvergenceAssumptions_of_strongConvexOn zero_lt_one hh_strong hh_c1
  have hh_diff_i : ∀ i : Fin 3, Differentiable ℝ (h_i i) :=
    fun i ↦ (hh_c1_i i).differentiable one_ne_zero
  have hbpg_seq : IsBpgSeq f h 2 2 x := by
    refine ⟨?_, fun k ↦ ?_⟩
    · rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
      refine (Finset.card_le_card (t := {0}) fun i hi ↦ ?_).trans (by simp)
      rcases i with ⟨_ | _ | _ | _, _⟩ <;> [simp;
        exact False.elim (mem_activeSupport_iff.mp hi (by simp [x]));
        exact False.elim (mem_activeSupport_iff.mp hi (by simp [x])); omega]
    · have hgrad_k := (hasGradientAt_sum_weighted_sq w c (x k)).gradient
      let φ : Fin 3 → ℝ → ℝ :=
        fun i z ↦ gradient f (x k) i * (z - x k i) + 2 * bregmanDivergence (h_i i) z (x k i)
      let u : Fin 3 → ℝ := ![2 - (1 / 2 : ℝ) ^ (k + 1), 1 - (1 / 2 : ℝ) ^ (k + 1), 1 / 6]
      have hφ_eval : ∀ (i : Fin 3) (z : ℝ),
          φ i z = 2 * w i * (x k i - c i) * (z - x k i) + 2 * a i * (z - x k i) ^ 2 := by
        intro i z; dsimp only [φ, h_i]
        rw [hgrad_k, PiLp.toLp_apply, bregmanDivergence_quad_add_const]; ring
      have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      have hu_min : ∀ i : Fin 3, IsMinOn (fun z : ℝ ↦ φ i z) Set.univ (u i) := by
        intro i z _; change φ i (u i) ≤ φ i z; rw [hφ_eval, hφ_eval]
        rcases i with ⟨_ | _ | _ | _, _⟩
        · change 2 * (1 / 2) * (2 - (1 / 2 : ℝ) ^ k - 2) * (2 - (1 / 2 : ℝ) ^ (k + 1) -
              (2 - (1 / 2 : ℝ) ^ k)) + 2 * (1 / 2) * (2 - (1 / 2 : ℝ) ^ (k + 1) -
              (2 - (1 / 2 : ℝ) ^ k)) ^ 2 ≤ 2 * (1 / 2) * (2 - (1 / 2 : ℝ) ^ k - 2) *
              (z - (2 - (1 / 2 : ℝ) ^ k)) + 2 * (1 / 2) * (z - (2 - (1 / 2 : ℝ) ^ k)) ^ 2
          rw [hpow_succ]; nlinarith [sq_nonneg (z - (2 - 1 / 2 * (1 / 2 : ℝ) ^ k))]
        · change 2 * 1 * (1 - (1 / 2 : ℝ) ^ k - 1) * (1 - (1 / 2 : ℝ) ^ (k + 1) -
              (1 - (1 / 2 : ℝ) ^ k)) + 2 * 1 * (1 - (1 / 2 : ℝ) ^ (k + 1) -
              (1 - (1 / 2 : ℝ) ^ k)) ^ 2 ≤ 2 * 1 * (1 - (1 / 2 : ℝ) ^ k - 1) *
              (z - (1 - (1 / 2 : ℝ) ^ k)) + 2 * 1 * (z - (1 - (1 / 2 : ℝ) ^ k)) ^ 2
          rw [hpow_succ]; nlinarith [sq_nonneg (z - (1 - 1 / 2 * (1 / 2 : ℝ) ^ k))]
        · change 2 * (1 / 2) * (0 - 1) * (1 / 6 - 0) + 2 * (3 / 2) * (1 / 6 - 0) ^ 2 ≤
            2 * (1 / 2) * (0 - 1) * (z - 0) + 2 * (3 / 2) * (z - 0) ^ 2
          nlinarith [sq_nonneg (z - 1 / 6)]
        · omega
      have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
        linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hS_top : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ j ∉ ({0, 1} : Finset (Fin 3)),
          φ j 0 - φ j (u j) ≤ φ i 0 - φ i (u i) := by
        intro i hi j hj; have hj2 : j = 2 := by fin_cases j <;> simp at hj ⊢
        subst hj2
        rw [show φ 2 0 - φ 2 (u 2) = 1 / 12 by
          rw [hφ_eval, hφ_eval]; norm_num [u, x, w, a, c]]
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · rw [show φ 0 0 - φ 0 (u 0) = (2 - (1 / 2 : ℝ) ^ (k + 1)) ^ 2 by
            rw [hφ_eval, hφ_eval]; dsimp [u, x, w, a, c]; rw [hpow_succ]; ring]; nlinarith
        · have hi1' : i = 1 := Finset.mem_singleton.mp hi1; subst hi1'
          rw [show φ 1 0 - φ 1 (u 1) = 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ 2 by
            rw [hφ_eval, hφ_eval]; dsimp [u, x, w, a, c]; rw [hpow_succ]; ring]; nlinarith
      have htop := isMinOn_separable_bregman_of_top_s f h_i hh_diff_i 2 2 (x k) u hu_min
        ({0, 1} : Finset (Fin 3)) (by decide) hS_top
      dsimp only at htop
      rwa [show WithLp.toLp 2 (fun i : Fin 3 ↦ if i ∈ ({0, 1} : Finset (Fin 3)) then u i else 0) =
        x (k + 1) by ext i; fin_cases i <;> simp [u, x]] at htop
  have hx_ne : ∀ k : ℕ, x (k + 1) ≠ x k := fun k hk ↦ by
    have h0 : x (k + 1) 0 = x k 0 := congr_fun (congrArg WithLp.ofLp hk) 0
    change 2 - (1 / 2 : ℝ) ^ (k + 1) = 2 - (1 / 2 : ℝ) ^ k at h0
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    linarith
  have hx_lim : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ 2 * (2 ^ k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using Filter.Tendsto.const_mul (2 : ℝ)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    have hsq_le : ‖x k - xStar‖ ^ 2 ≤ (2 * (2 ^ k : ℝ)⁻¹) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (x k 0 - xStar 0) ^ 2 + (x k 1 - xStar 1) ^ 2 + (x k 2 - xStar 2) ^ 2 ≤ _
      rw [show x k 0 - xStar 0 = -(2 ^ k : ℝ)⁻¹ by
          change (2 - (1 / 2 : ℝ) ^ k) - 2 = _; rw [one_div, inv_pow]; ring,
        show x k 1 - xStar 1 = -(2 ^ k : ℝ)⁻¹ by
          change (1 - (1 / 2 : ℝ) ^ k) - 1 = _; rw [one_div, inv_pow]; ring,
        show x k 2 - xStar 2 = 0 by change (0 : ℝ) - 0 = 0; ring]
      nlinarith [sq_nonneg ((2 ^ k : ℝ)⁻¹)]
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (2 ^ k : ℝ)⁻¹)]
    exact Real.sqrt_le_sqrt hsq_le
  have hxStar_act : activeSupport xStar = {0, 1} := by ext i; fin_cases i <;> simp [xStar]
  have hxStar_l0 : EuclideanSpace.l0Norm xStar = 2 := by
    rw [← card_activeSupport_eq_l0Norm, hxStar_act]; decide
  have hxStar_cw : IsCWMinimum f 2 xStar := by
    refine ⟨hxStar_l0.le, Or.inr ⟨hxStar_l0, fun i hi j t ↦ ?_⟩⟩
    rw [show f xStar = 1 / 2 by simp only [f, Fin.sum_univ_three]; norm_num [xStar, w, c]]
    fin_cases i
    · fin_cases j <;> simp only [f, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply,
        PiLp.single_apply] <;> norm_num [xStar, w, c] <;>
        nlinarith [sq_nonneg t, sq_nonneg (t - 2), sq_nonneg (t - 1)]
    · fin_cases j <;> simp only [f, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply,
        PiLp.single_apply] <;> norm_num [xStar, w, c] <;> nlinarith [sq_nonneg t, sq_nonneg (t - 1)]
    · exact False.elim (hi rfl)
  have hxStar_stat : IsBregmanStationary f h 2 2 xStar :=
    isBregmanStationary_of_isCWMinimum hxStar_cw hh_c1_i hh_conv_i
      (contDiff_sum_weighted_sq w c) hrel (by norm_num)
  have hh_coerc_i : ∀ i : Fin 3, Tendsto (fun t : ℝ ↦ h_i i t / |t|) (cobounded ℝ) atTop :=
    fun i ↦ by
      rw [tendsto_cobounded_atTop_iff]; intro M
      have hai : 0 < a i := by fin_cases i <;> norm_num [a]
      refine ⟨max 1 (M / a i), fun t ht ↦ ?_⟩; rw [Real.norm_eq_abs] at ht
      have htpos : 0 < |t| := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) ht)
      rw [show h_i i t / |t| = a i * |t| by
        dsimp only [h_i]; rw [← sq_abs t]; field_simp [htpos.ne']; ring]
      exact (div_lt_iff₀' hai).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hconj_ineq : ∀ i ∈ activeSupport xStar, ∀ j ∈ zeroSupport xStar,
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i j t : EReal))
        (deriv (h_i j) 0 - gradient f xStar j / 2) + (h_i j 0 : EReal) ≤
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t ↦ (h_i i t : EReal))
        (deriv (h_i i) (xStar i)) + (h_i i 0 : EReal) := by
    have hiff := (isBregmanStationary_iff_fenchelConjugate f (by norm_num)
      hh_c1_i hh_conv_i hh_coerc_i hxStar_l0.le).mp hxStar_stat
    rcases hiff.2 with ⟨hlt, _⟩ | ⟨_, hconj⟩
    · exact absurd hxStar_l0 hlt.ne
    · exact hconj
  exact ⟨f, h_i, x, xStar, hh_kernel, hrel, hh_coerc, hassump, hbpg_seq, hx_ne,
    hx_lim, hxStar_l0, hxStar_cw, hxStar_stat, hconj_ineq⟩

end Fin3Witness

end Papers.arxiv_2409_12343

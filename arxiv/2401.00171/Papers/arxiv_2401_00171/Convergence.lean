module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
   "Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of
   Richards' Equation", arXiv:2401.00171, https://arxiv.org/abs/2401.00171. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, Sabrina F. Pellegrino,
"Convergence Analysis of a Spectral Numerical Method for a Peridynamic Formulation of Richards'
Equation", arXiv:2401.00171 (v1), https://arxiv.org/abs/2401.00171. Original paper copyright (c)
2023 Fabio V. Difonzo, Sabrina F. Pellegrino, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_00171/README.md.
-/

public import Papers.arxiv_2401_00171.FullyDiscrete

/-!
# Convergence of the Fully-Discrete Spectral Scheme (Theorem 3.6) and Haverkamp Instantiation

This module completes the formalization of Section 3 (`\label{sec:fully}`, Theorem 3.6
`\label{eq:convthm}`) and connects the analytical pipeline to the Van Genuchten--Mualem
Haverkamp sand profile of Section 4 of Difonzo and Pellegrino (arXiv:2401.00171v1)
under standard Lean axioms:

1. **Uniform spectral projection convergence on compact trajectory images
   (`tendsto_sup_sub_chebyshevProjector_of_continuousOn`)**:
   for any continuous map $g : [0, T] \to L^2_w([-1, 1])$,
   $\sup_{t \in [0, T]} \|g(t) - P_N g(t)\|_{L^2_w} \to 0$ as $N \to \infty$.
2. **Quantitative $L^2(0, T; L^2_w)$ error estimates
   (`piecewiseConstRight_sub_strongL2Solution_l2_bound`,
   `piecewiseLinearDeriv_sub_strongL2Solution_deriv_l2_bound`)**:
   explicit error bounds in terms of the initial approximation error
   $\|\theta^0_{0,N} - \theta^0\|_{L^2_w}$, spectral projection residuals, and time step $\Delta t$.
3. **Theorem 3.6 (`\label{eq:convthm}`, `fullyDiscrete_convergence`)**:
   as $(N, N_T) \to (\infty, \infty)$ ($\Delta t = T / N_T \to 0$), the piecewise-linear
   interpolant $\theta^N_{\Delta t}$ and piecewise-constant extensions
   $\tilde{\theta}^N_{\Delta t}, \hat{\theta}^N_{\Delta t}$ converge strongly to the unique strong
   $L^2_w$-solution $\theta$ in $L^2(0, T; L^2_w([-1, 1]))$ and in $L^2(0, T; L^q_w([-1, 1]))$
   for every $1 \le q \le 2$, as well as weakly in $L^2(0, T; L^2_w([-1, 1]))$, while
   $\partial_t \theta^N_{\Delta t} \to \partial_t \theta = \mathcal{L}(\theta) + S$ strongly and
   weakly in $L^2(0, T; L^2_w([-1, 1]))$.
4. **End-to-end instantiation on Example 4.1 (`\label{ex:1}`,
   `vanGenuchten_haverkamp_fullyDiscrete_wellPosed`)**:
   combines the Haverkamp sand constitutive bounds (`VanGenuchten.lean`), strong $L^2_w$
   well-posedness (`Model.lean`), and fully-discrete solvability and stability
   (`FullyDiscrete.lean`).

## Main declarations

* `Papers.arxiv_2401_00171.fullyDiscrete_convergence`: Theorem 3.6,
  strong $L^2(0, T; L^2_w)$ and $L^2(0, T; L^q_w)$ ($1 \le q \le 2$) convergence, weak
  $L^2(0, T; L^2_w)$ convergence of $\tilde{\theta}^N_{\Delta t}$, $\hat{\theta}^N_{\Delta t}$,
  $\theta^N_{\Delta t}$, and strong/weak $L^2(0, T; L^2_w)$ convergence of
  $\partial_t \theta^N_{\Delta t}$ to $\partial_t \theta = \mathcal{L}(\theta) + S$.
* `Papers.arxiv_2401_00171.vanGenuchten_haverkamp_fullyDiscrete_wellPosed`: concrete
  end-to-end instantiation on Example 4.1.
-/

@[expose] public section

open MeasureTheory Polynomial.Chebyshev PaperLib.Polynomial.Chebyshev Filter
open scoped RealInnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_00171

/-! ### 1. Uniform Spectral Projection Convergence on Continuous Trajectories -/

/-- For any continuous map $g : [0, T] \to L^2_w([-1, 1])$, the spectral projection error
$\|g(t) - P_N g(t)\|_{L^2_w}$ converges to $0$ uniformly in $t \in [0, T]$ as $N \to \infty$. -/
theorem tendsto_sup_sub_chebyshevProjector_of_continuousOn {T : ℝ} (_hT : 0 ≤ T)
    {g : ℝ → Lp ℝ 2 measureT} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Set.Icc 0 T, ‖g t - chebyshevProjector N (g t)‖ ≤ ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have hcomp : IsCompact (g '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨s, _hs_sub, hs_cov⟩ := hcomp.elim_nhds_subcover (fun y ↦ Metric.ball y (ε / 3))
    (fun y _ ↦ Metric.ball_mem_nhds y hε3)
  have hfin : ∀ᶠ N : ℕ in atTop, ∀ y ∈ s, ‖y - chebyshevProjector N y‖ ≤ ε / 3 := by
    refine Filter.eventually_all_finset s |>.mpr fun y _ ↦ ?_
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_chebyshevProjector y)).eventually
      (eventually_le_nhds hε3)
    filter_upwards [ht] with N hN
    rw [norm_sub_rev]
    exact hN
  filter_upwards [hfin] with N hN t ht
  have hmem : g t ∈ ⋃ y ∈ s, Metric.ball y (ε / 3) := hs_cov (Set.mem_image_of_mem g ht)
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨y, hy_s, hy_ball⟩ := hmem
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  have hdecomp : g t - chebyshevProjector N (g t) =
      (g t - y) + (y - chebyshevProjector N y) + chebyshevProjector N (y - g t) := by
    rw [map_sub]
    abel
  have hproj_bd : ‖chebyshevProjector N (y - g t)‖ ≤ ε / 3 := by
    refine (norm_chebyshevProjector_le N _).trans ?_
    rw [norm_sub_rev]
    exact hy_ball.le
  have hy_bd : ‖y - chebyshevProjector N y‖ ≤ ε / 3 := hN y hy_s
  rw [hdecomp]
  have htri1 := norm_add_le
    ((g t - y) + (y - chebyshevProjector N y)) (chebyshevProjector N (y - g t))
  have htri2 := norm_add_le (g t - y) (y - chebyshevProjector N y)
  linarith

/-! ### 2. Quantitative $L^2(0, T; L^2_w)$ Error Estimates -/

private theorem integral_Icc_grid_sum_conv {T : ℝ} {N_T : ℕ} (hNT : 1 ≤ N_T)
    {g : ℝ → ℝ}
    (hg : ∀ k < N_T, IntervalIntegrable g volume (timeNode T N_T k) (timeNode T N_T (k + 1))) :
    (∫ t in (0 : ℝ)..T, g t) =
      ∑ k ∈ Finset.range N_T, ∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), g t := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hg
  rw [timeNode_zero, timeNode_last T hNT] at hsum
  exact hsum.symm

private theorem cell_integral_le_const_conv {T : ℝ} (hT : 0 < T) {N_T k : ℕ}
    {g : ℝ → ℝ} {c : ℝ}
    (hg_int : IntervalIntegrable g volume (timeNode T N_T k) (timeNode T N_T (k + 1)))
    (hgc : ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)), g t ≤ c) :
    (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), g t) ≤ timeStep T N_T * c := by
  have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
    timeNode_mono hT.le N_T (Nat.le_succ k)
  calc (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), g t)
    _ ≤ ∫ _t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), c := by
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_on (hg_int.1.mono_set Set.Ioo_subset_Ioc_self)
          (integrableOn_const (C := c)
            (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo hgc
    _ = timeStep T N_T * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul, timeNode_succ, add_sub_cancel_left]

private theorem strongL2Solution_lip_bound_conv {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ) :
    ∃ M_d ≥ 0, ∀ s t : ℝ, s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T →
      ‖θ t - θ s‖ ≤ M_d * |t - s| := by
  obtain ⟨C_bd, hC_bd0, hC_bd⟩ := exists_norm_peridynamicOpL2_le hδ₀ hδ₁ K h_m
  let M_d : ℝ := C_bd + ‖S‖
  refine ⟨M_d, by positivity, fun s t hs ht ↦ ?_⟩
  have hderiv_bd : ∀ τ ∈ Set.Icc 0 T,
      ‖peridynamicOpL2 δ K h_m (θ τ) + S‖ ≤ M_d := fun τ _ ↦
    (norm_add_le _ _).trans (add_le_add (hC_bd _) le_rfl)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hθ.2.2 hderiv_bd (convex_Icc 0 T) hs ht
  simpa only [Real.norm_eq_abs] using hmv

private theorem intervalIntegrable_of_grid {T : ℝ} {N_T : ℕ} (hNT : 1 ≤ N_T)
    {g : ℝ → ℝ}
    (hcell : ∀ k < N_T, IntervalIntegrable g volume (timeNode T N_T k) (timeNode T N_T (k + 1))) :
    IntervalIntegrable g volume 0 T := by
  have h_ind : ∀ m ≤ N_T, IntervalIntegrable g volume 0 (timeNode T N_T m) := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [timeNode_zero]
    | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans (hcell k hk)
  have hT_eq := h_ind N_T le_rfl
  rwa [timeNode_last T hNT] at hT_eq

private theorem cell_Icc_subset_Icc_zero_T {T : ℝ} (hT : 0 < T) {N_T k : ℕ} (hNT : 1 ≤ N_T)
    (hk : k < N_T) :
    Set.Icc (timeNode T N_T k) (timeNode T N_T (k + 1)) ⊆ Set.Icc 0 T :=
  Set.Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) (timeStep_nonneg hT.le N_T))
    (by
      calc timeNode T N_T (k + 1) ≤ timeNode T N_T N_T :=
            timeNode_mono hT.le N_T (Nat.succ_le_of_lt hk)
        _ = T := timeNode_last T hNT)

private theorem intervalIntegrable_of_piecewise_continuous {T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) {g : ℝ → ℝ}
    (hpiece : ∀ k < N_T, ∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Icc (timeNode T N_T k) (timeNode T N_T (k + 1))) ∧
      ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)), g t = f t) :
    IntervalIntegrable g volume 0 T := by
  refine intervalIntegrable_of_grid hNT fun k hk ↦ ?_
  obtain ⟨f, hf_cont, hf_eq⟩ := hpiece k hk
  have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
    timeNode_mono hT.le N_T (Nat.le_succ k)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
  exact (hf_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun t ht ↦ (hf_eq t ht).symm) measurableSet_Ioo

private theorem intervalIntegrable_piecewiseConstRight_sub_sq {T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (u : ℕ → Lp ℝ 2 measureT)
    {θ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2) volume 0 T :=
  intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦
    ⟨fun t ↦ ‖u (k + 1) - θ t‖ ^ 2,
      ((continuousOn_const.sub (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).norm).pow 2,
      fun t ht ↦ by rw [piecewiseConstRight_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]⟩

private theorem intervalIntegrable_piecewiseLinearInterp_sub_sq {T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (u : ℕ → Lp ℝ 2 measureT)
    {θ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ‖piecewiseLinearInterp T N_T u t - θ t‖ ^ 2) volume 0 T := by
  refine intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦ ?_
  let g : ℝ → Lp ℝ 2 measureT := fun t ↦
    ((t - timeNode T N_T k) / timeStep T N_T) • u (k + 1) +
      ((timeNode T N_T (k + 1) - t) / timeStep T N_T) • u k
  have hg_cont : Continuous g := by fun_prop
  refine ⟨fun t ↦ ‖g t - θ t‖ ^ 2,
    ((hg_cont.continuousOn.sub (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).norm).pow 2,
    fun t ht ↦ ?_⟩
  rw [piecewiseLinearInterp_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht, Nat.add_sub_cancel]

private theorem intervalIntegrable_piecewiseConstLeft_sub_sq {T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (u : ℕ → Lp ℝ 2 measureT)
    {θ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ‖piecewiseConstLeft T N_T u t - θ t‖ ^ 2) volume 0 T :=
  intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦
    ⟨fun t ↦ ‖u k - θ t‖ ^ 2,
      ((continuousOn_const.sub (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).norm).pow 2,
      fun t ht ↦ by
        rw [piecewiseConstLeft_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht, Nat.add_sub_cancel]⟩

private theorem intervalIntegrable_piecewiseLinearDeriv_sub_sq {δ T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {L_lip : ℝ≥0} (hL_lip : LipschitzWith L_lip (peridynamicOpL2 δ K h_m))
    (S : Lp ℝ 2 measureT) (u : ℕ → Lp ℝ 2 measureT)
    {θ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T)) :
    IntervalIntegrable
      (fun t ↦ ‖piecewiseLinearDeriv T N_T u t - (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2)
      volume 0 T :=
  intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦
    ⟨fun t ↦ ‖backwardDiff (timeStep T N_T) u (k + 1) -
        (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2,
      ((continuousOn_const.sub
        ((hL_lip.continuous.comp_continuousOn
          (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).add
            continuousOn_const)).norm).pow 2,
      fun t ht ↦ by rw [piecewiseLinearDeriv_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]⟩

private theorem intervalIntegrable_inner_piecewiseConstRight_sub {T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (u : ℕ → Lp ℝ 2 measureT)
    {θ φ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T))
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) :
    IntervalIntegrable
      (fun t ↦ inner ℝ (piecewiseConstRight T N_T u t - θ t) (φ t)) volume 0 T :=
  intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦
    ⟨fun t ↦ inner ℝ (u (k + 1) - θ t) (φ t),
      (continuousOn_const.sub (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).inner
        (hφ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk)),
      fun t ht ↦ by rw [piecewiseConstRight_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]⟩

private theorem intervalIntegrable_inner_piecewiseLinearInterp_sub {T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (u : ℕ → Lp ℝ 2 measureT)
    {θ φ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T))
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ inner ℝ (piecewiseLinearInterp T N_T u t - θ t) (φ t)) volume
      0 T := by
  refine intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦ ?_
  let g : ℝ → Lp ℝ 2 measureT := fun t ↦
    ((t - timeNode T N_T k) / timeStep T N_T) • u (k + 1) +
      ((timeNode T N_T (k + 1) - t) / timeStep T N_T) • u k
  have hg_cont : Continuous g := by fun_prop
  refine ⟨fun t ↦ inner ℝ (g t - θ t) (φ t),
    (hg_cont.continuousOn.sub (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).inner
      (hφ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk)),
    fun t ht ↦ ?_⟩
  rw [piecewiseLinearInterp_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht, Nat.add_sub_cancel]

private theorem intervalIntegrable_inner_piecewiseConstLeft_sub {T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (u : ℕ → Lp ℝ 2 measureT)
    {θ φ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T))
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ inner ℝ (piecewiseConstLeft T N_T u t - θ t) (φ t)) volume 0 T :=
  intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦
    ⟨fun t ↦ inner ℝ (u k - θ t) (φ t),
      (continuousOn_const.sub (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).inner
        (hφ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk)),
      fun t ht ↦ by
        rw [piecewiseConstLeft_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht, Nat.add_sub_cancel]⟩

private theorem intervalIntegrable_inner_piecewiseLinearDeriv_sub {δ T : ℝ} (hT : 0 < T)
    {N_T : ℕ} (hNT : 1 ≤ N_T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {L_lip : ℝ≥0} (hL_lip : LipschitzWith L_lip (peridynamicOpL2 δ K h_m))
    (S : Lp ℝ 2 measureT) (u : ℕ → Lp ℝ 2 measureT)
    {θ φ : ℝ → Lp ℝ 2 measureT} (hθ_cont : ContinuousOn θ (Set.Icc 0 T))
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) :
    IntervalIntegrable
      (fun t ↦ inner ℝ (piecewiseLinearDeriv T N_T u t - (peridynamicOpL2 δ K h_m (θ t) + S))
        (φ t)) volume 0 T :=
  intervalIntegrable_of_piecewise_continuous hT hNT fun k hk ↦
    ⟨fun t ↦ inner ℝ (backwardDiff (timeStep T N_T) u (k + 1) -
        (peridynamicOpL2 δ K h_m (θ t) + S)) (φ t),
      (continuousOn_const.sub
        ((hL_lip.continuous.comp_continuousOn
          (hθ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk))).add
            continuousOn_const)).inner
        (hφ_cont.mono (cell_Icc_subset_Icc_zero_T hT hNT hk)),
      fun t ht ↦ by rw [piecewiseLinearDeriv_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]⟩

private theorem exists_nodal_and_lip_bound_conv {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ) :
    ∃ M ≥ 0,
      (∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ‖θ t₁ - θ t₂‖ ≤ M * |t₁ - t₂|) ∧
      (∀ {N N_T : ℕ}, 1 ≤ N_T →
        ∀ {L_lip : ℝ≥0}, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) →
        timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
        ∀ {θ₀_init : Lp ℝ 2 measureT} {u : ℕ → Lp ℝ 2 measureT},
        IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
        ∀ {ε_L : ℝ}, 0 ≤ ε_L →
        (∀ t ∈ Set.Icc 0 T,
          ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
            ε_L) →
        ∀ n ≤ N_T,
          ‖u n - θ (timeNode T N_T n)‖ ≤
            Real.exp (2 * (L_lip : ℝ) * T) *
              (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
                T * (ε_L + ‖S - chebyshevProjector N S‖ +
                  (L_lip : ℝ) * M * timeStep T N_T))) := by
  obtain ⟨M_d, hM_d0, hnodal⟩ := fullyDiscrete_nodal_error_bound hδ₀ hδ₁ hT K h_m hθ
  obtain ⟨M_lip, _hM_lip0, hθ_lip⟩ := strongL2Solution_lip_bound_conv hδ₀ hδ₁ K h_m hθ
  let M : ℝ := max M_d M_lip
  have hM0 : 0 ≤ M := le_trans hM_d0 (le_max_left _ _)
  refine ⟨M, hM0, ?_, ?_⟩
  · intro t₁ t₂ ht₁ ht₂
    exact (hθ_lip t₂ t₁ ht₂ ht₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right M_d M_lip) (abs_nonneg _))
  · intro N N_T hNT L_lip hL_lip hCFL θ₀_init u hu ε_L hε_L0 hε_L n hn
    have hΔt0 : 0 ≤ timeStep T N_T := timeStep_nonneg hT.le N_T
    refine (hnodal hNT hL_lip hCFL hu hε_L0 hε_L n hn).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hMd_le : (L_lip : ℝ) * M_d * timeStep T N_T ≤ (L_lip : ℝ) * M * timeStep T N_T :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left M_d M_lip) L_lip.coe_nonneg) hΔt0
    have hT_mul :
        T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_d * timeStep T N_T) ≤
          T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M * timeStep T N_T) :=
      mul_le_mul_of_nonneg_left (by linarith) hT.le
    linarith

private theorem trajectory_sub_strongL2Solution_l2_bound {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ)
    (v : ℕ → (ℕ → Lp ℝ 2 measureT) → ℝ → Lp ℝ 2 measureT)
    (hv_int : ∀ {N_T : ℕ}, 1 ≤ N_T → ∀ (u : ℕ → Lp ℝ 2 measureT),
      IntervalIntegrable (fun t ↦ ‖v N_T u t - θ t‖ ^ 2) volume 0 T)
    (hv_pt : ∀ {M : ℝ}, 0 ≤ M →
      (∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ‖θ t₁ - θ t₂‖ ≤ M * |t₁ - t₂|) →
      ∀ {N N_T : ℕ}, 1 ≤ N_T →
      ∀ {L_lip : ℝ≥0}, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) →
      timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      ∀ {θ₀_init : Lp ℝ 2 measureT} {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      ∀ {ε_L : ℝ}, 0 ≤ ε_L →
      (∀ t ∈ Set.Icc 0 T,
        ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
          ε_L) →
      (∀ n ≤ N_T,
        ‖u n - θ (timeNode T N_T n)‖ ≤
          Real.exp (2 * (L_lip : ℝ) * T) *
            (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
              T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M * timeStep T N_T))) →
      ∀ k < N_T, ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)),
        ‖v N_T u t - θ t‖ ≤
          Real.exp (2 * (L_lip : ℝ) * T) *
            (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
              T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M * timeStep T N_T)) +
            M * timeStep T N_T) :
    ∃ M_d ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      ∀ {L_lip : ℝ≥0}, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) →
      timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      ∀ {θ₀_init : Lp ℝ 2 measureT} {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      ∀ {ε_L : ℝ}, 0 ≤ ε_L →
      (∀ t ∈ Set.Icc 0 T,
        ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
          ε_L) →
      (∫ t in (0 : ℝ)..T, ‖v N_T u t - θ t‖ ^ 2) ≤
        T * (Real.exp (2 * (L_lip : ℝ) * T) *
          (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
            T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_d * timeStep T N_T)) +
          M_d * timeStep T N_T) ^ 2 := by
  obtain ⟨M, hM0, hθ_lip, hnodal⟩ := exists_nodal_and_lip_bound_conv hδ₀ hδ₁ hT K h_m hθ
  refine ⟨M, hM0, fun {N N_T} hNT {L_lip} hL_lip hCFL {θ₀_init u} hu {ε_L} hε_L0 hε_L ↦ ?_⟩
  have hΔt0 : 0 ≤ timeStep T N_T := timeStep_nonneg hT.le N_T
  let E_nodal : ℝ := Real.exp (2 * (L_lip : ℝ) * T) *
    (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
      T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M * timeStep T N_T))
  have hE0 : 0 ≤ E_nodal := by dsimp only [E_nodal]; positivity
  have hint := hv_int hNT u
  have hcell_int : ∀ k < N_T,
      IntervalIntegrable (fun t ↦ ‖v N_T u t - θ t‖ ^ 2) volume
        (timeNode T N_T k) (timeNode T N_T (k + 1)) := by
    intro k hk
    have hsub : Set.uIcc (timeNode T N_T k) (timeNode T N_T (k + 1)) ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le (timeNode_mono hT.le N_T (Nat.le_succ k)), Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg _) hΔt0)
        (by
          calc timeNode T N_T (k + 1) ≤ timeNode T N_T N_T :=
                timeNode_mono hT.le N_T (Nat.succ_le_of_lt hk)
            _ = T := timeNode_last T hNT)
    exact hint.mono_set hsub
  rw [integral_Icc_grid_sum_conv hNT hcell_int]
  have hcell_le : ∀ k < N_T,
      (∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), ‖v N_T u t - θ t‖ ^ 2) ≤
      timeStep T N_T * (E_nodal + M * timeStep T N_T) ^ 2 := by
    intro k hk
    refine cell_integral_le_const_conv hT (hcell_int k hk) fun t ht ↦ ?_
    have htri := hv_pt hM0 hθ_lip hNT hL_lip hCFL hu hε_L0 hε_L
      (hnodal hNT hL_lip hCFL hu hε_L0 hε_L) k hk t ht
    nlinarith [norm_nonneg (v N_T u t - θ t)]
  have hcard : ((Finset.range N_T).card : ℝ) = (N_T : ℝ) := by simp
  calc (∑ k ∈ Finset.range N_T,
        ∫ t in (timeNode T N_T k)..(timeNode T N_T (k + 1)), ‖v N_T u t - θ t‖ ^ 2)
    _ ≤ ∑ _k ∈ Finset.range N_T, timeStep T N_T * (E_nodal + M * timeStep T N_T) ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ hcell_le k (Finset.mem_range.mp hk)
    _ = ((N_T : ℝ) * timeStep T N_T) * (E_nodal + M * timeStep T N_T) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ = T * (E_nodal + M * timeStep T N_T) ^ 2 := by
        rw [← timeNode_def, timeNode_last T hNT]

private theorem cell_bounds_in_Icc_zero_T {T : ℝ} (hT : 0 < T) {N_T k : ℕ}
    (hNT : 1 ≤ N_T) (hk : k < N_T) {t : ℝ}
    (ht : t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1))) :
    timeNode T N_T k ∈ Set.Icc 0 T ∧
      timeNode T N_T (k + 1) ∈ Set.Icc 0 T ∧ t ∈ Set.Icc 0 T := by
  have hΔt0 : 0 ≤ timeStep T N_T := timeStep_nonneg hT.le N_T
  have htk : timeNode T N_T k ∈ Set.Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hΔt0, by
      calc timeNode T N_T k ≤ timeNode T N_T N_T := timeNode_mono hT.le N_T (le_of_lt hk)
        _ = T := timeNode_last T hNT⟩
  have htk1 : timeNode T N_T (k + 1) ∈ Set.Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hΔt0, by
      calc timeNode T N_T (k + 1) ≤ timeNode T N_T N_T :=
            timeNode_mono hT.le N_T (Nat.succ_le_of_lt hk)
        _ = T := timeNode_last T hNT⟩
  exact ⟨htk, htk1, ⟨le_trans htk.1 ht.1.le, le_trans ht.2.le htk1.2⟩⟩

/-- Quantitative $L^2(0, T; L^2_w)$ error bound between the right-constant discrete trajectory
$\tilde{\theta}^N_{\Delta t}$ and the exact strong $L^2_w$-solution $\theta$, with constant
$M_d \ge 0$ independent of $N$ and $N_T$. -/
theorem piecewiseConstRight_sub_strongL2Solution_l2_bound {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ) :
    ∃ M_d ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      ∀ {L_lip : ℝ≥0}, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) →
      timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      ∀ {θ₀_init : Lp ℝ 2 measureT} {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      ∀ {ε_L : ℝ}, 0 ≤ ε_L →
      (∀ t ∈ Set.Icc 0 T,
        ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
          ε_L) →
      (∫ t in (0 : ℝ)..T, ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2) ≤
        T * (Real.exp (2 * (L_lip : ℝ) * T) *
          (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
            T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_d * timeStep T N_T)) +
          M_d * timeStep T N_T) ^ 2 := by
  refine trajectory_sub_strongL2Solution_l2_bound hδ₀ hδ₁ hT K h_m hθ
    (fun N_T u ↦ piecewiseConstRight T N_T u)
    (fun hNT u ↦ intervalIntegrable_piecewiseConstRight_sub_sq hT hNT u hθ.2.1) ?_
  intro M hM0 hθ_lip N N_T hNT L_lip _hL_lip _hCFL θ₀_init u _hu ε_L _hε_L0 _hε_L hnodal k hk t ht
  rw [piecewiseConstRight_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]
  obtain ⟨_, htk1_mem, ht_mem⟩ := cell_bounds_in_Icc_zero_T hT hNT hk ht
  have h1 := hnodal (k + 1) (Nat.succ_le_of_lt hk)
  have h2 : ‖θ (timeNode T N_T (k + 1)) - θ t‖ ≤ M * timeStep T N_T := by
    refine (hθ_lip _ _ htk1_mem ht_mem).trans ?_
    have h_abs : |timeNode T N_T (k + 1) - t| ≤ timeStep T N_T := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le), timeNode_succ]; linarith [ht.1]
    exact mul_le_mul_of_nonneg_left h_abs hM0
  have hdecomp : u (k + 1) - θ t =
      (u (k + 1) - θ (timeNode T N_T (k + 1))) + (θ (timeNode T N_T (k + 1)) - θ t) := by abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Quantitative $L^2(0, T; L^2_w)$ error bound between the left-constant discrete trajectory
$\hat{\theta}^N_{\Delta t}$ and the exact strong $L^2_w$-solution $\theta$, with constant
$M_d \ge 0$ independent of $N$ and $N_T$. -/
theorem piecewiseConstLeft_sub_strongL2Solution_l2_bound {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ) :
    ∃ M_d ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      ∀ {L_lip : ℝ≥0}, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) →
      timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      ∀ {θ₀_init : Lp ℝ 2 measureT} {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      ∀ {ε_L : ℝ}, 0 ≤ ε_L →
      (∀ t ∈ Set.Icc 0 T,
        ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
          ε_L) →
      (∫ t in (0 : ℝ)..T, ‖piecewiseConstLeft T N_T u t - θ t‖ ^ 2) ≤
        T * (Real.exp (2 * (L_lip : ℝ) * T) *
          (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
            T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_d * timeStep T N_T)) +
          M_d * timeStep T N_T) ^ 2 := by
  refine trajectory_sub_strongL2Solution_l2_bound hδ₀ hδ₁ hT K h_m hθ
    (fun N_T u ↦ piecewiseConstLeft T N_T u)
    (fun hNT u ↦ intervalIntegrable_piecewiseConstLeft_sub_sq hT hNT u hθ.2.1) ?_
  intro M hM0 hθ_lip N N_T hNT L_lip _hL_lip _hCFL θ₀_init u _hu ε_L _hε_L0 _hε_L hnodal k hk t ht
  rw [piecewiseConstLeft_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht, Nat.add_sub_cancel]
  obtain ⟨htk_mem, _, ht_mem⟩ := cell_bounds_in_Icc_zero_T hT hNT hk ht
  have h1 := hnodal k (le_of_lt hk)
  have h2 : ‖θ (timeNode T N_T k) - θ t‖ ≤ M * timeStep T N_T := by
    refine (hθ_lip _ _ htk_mem ht_mem).trans ?_
    have h_abs : |timeNode T N_T k - t| ≤ timeStep T N_T := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]
      have hsucc := timeNode_succ T N_T k
      linarith [ht.2]
    exact mul_le_mul_of_nonneg_left h_abs hM0
  have hdecomp : u k - θ t =
      (u k - θ (timeNode T N_T k)) + (θ (timeNode T N_T k) - θ t) := by abel
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Quantitative $L^2(0, T; L^2_w)$ error bound between the piecewise-linear discrete trajectory
$\theta^N_{\Delta t}$ and the exact strong $L^2_w$-solution $\theta$, with constant
$M_d \ge 0$ independent of $N$ and $N_T$. -/
theorem piecewiseLinearInterp_sub_strongL2Solution_l2_bound {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hT : 0 < T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ) :
    ∃ M_d ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      ∀ {L_lip : ℝ≥0}, LipschitzWith L_lip (peridynamicOpL2 δ K h_m) →
      timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      ∀ {θ₀_init : Lp ℝ 2 measureT} {u : ℕ → Lp ℝ 2 measureT},
      IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u →
      ∀ {ε_L : ℝ}, 0 ≤ ε_L →
      (∀ t ∈ Set.Icc 0 T,
        ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
          ε_L) →
      (∫ t in (0 : ℝ)..T, ‖piecewiseLinearInterp T N_T u t - θ t‖ ^ 2) ≤
        T * (Real.exp (2 * (L_lip : ℝ) * T) *
          (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
            T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_d * timeStep T N_T)) +
          M_d * timeStep T N_T) ^ 2 := by
  refine trajectory_sub_strongL2Solution_l2_bound hδ₀ hδ₁ hT K h_m hθ
    (fun N_T u ↦ piecewiseLinearInterp T N_T u)
    (fun hNT u ↦ intervalIntegrable_piecewiseLinearInterp_sub_sq hT hNT u hθ.2.1) ?_
  intro M hM0 hθ_lip N N_T hNT L_lip _hL_lip _hCFL θ₀_init u _hu ε_L _hε_L0 _hε_L hnodal k hk t ht
  rw [piecewiseLinearInterp_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht, Nat.add_sub_cancel]
  obtain ⟨htk_mem, htk1_mem, ht_mem⟩ := cell_bounds_in_Icc_zero_T hT hNT hk ht
  have hΔt0 : 0 ≤ timeStep T N_T := timeStep_nonneg hT.le N_T
  have hΔt_pos : 0 < timeStep T N_T := timeStep_pos hT hNT
  let B : ℝ := Real.exp (2 * (L_lip : ℝ) * T) *
    (‖θ₀_init - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
      T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M * timeStep T N_T)) +
    M * timeStep T N_T
  have h_right_t : ‖u (k + 1) - θ t‖ ≤ B := by
    have h2 : ‖θ (timeNode T N_T (k + 1)) - θ t‖ ≤ M * timeStep T N_T := by
      refine (hθ_lip _ _ htk1_mem ht_mem).trans ?_
      have h_abs : |timeNode T N_T (k + 1) - t| ≤ timeStep T N_T := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le), timeNode_succ]; linarith [ht.1]
      exact mul_le_mul_of_nonneg_left h_abs hM0
    have hdecomp : u (k + 1) - θ t =
        (u (k + 1) - θ (timeNode T N_T (k + 1))) + (θ (timeNode T N_T (k + 1)) - θ t) := by abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add (hnodal (k + 1) (Nat.succ_le_of_lt hk)) h2)
  have h_left_t : ‖u k - θ t‖ ≤ B := by
    have h2 : ‖θ (timeNode T N_T k) - θ t‖ ≤ M * timeStep T N_T := by
      refine (hθ_lip _ _ htk_mem ht_mem).trans ?_
      have h_abs : |timeNode T N_T k - t| ≤ timeStep T N_T := by
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le), neg_sub]
        have hsucc := timeNode_succ T N_T k
        linarith [ht.2]
      exact mul_le_mul_of_nonneg_left h_abs hM0
    have hdecomp : u k - θ t =
        (u k - θ (timeNode T N_T k)) + (θ (timeNode T N_T k) - θ t) := by abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add (hnodal k (le_of_lt hk)) h2)
  let α : ℝ := (t - timeNode T N_T k) / timeStep T N_T
  let βw : ℝ := (timeNode T N_T (k + 1) - t) / timeStep T N_T
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht.1.le) hΔt0
  have hβw0 : 0 ≤ βw := div_nonneg (sub_nonneg.mpr ht.2.le) hΔt0
  have hsum1 : α + βw = 1 := by
    dsimp only [α, βw]
    rw [← add_div, timeNode_succ]
    have hnum : t - timeNode T N_T k + (timeNode T N_T k + timeStep T N_T - t) =
        timeStep T N_T := by ring
    rw [hnum, div_self hΔt_pos.ne']
  rw [show α • u (k + 1) + βw • u k - θ t = α • (u (k + 1) - θ t) + βw • (u k - θ t) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum1, one_smul]]
  change ‖α • (u (k + 1) - θ t) + βw • (u k - θ t)‖ ≤ B
  calc ‖α • (u (k + 1) - θ t) + βw • (u k - θ t)‖
    _ ≤ ‖α • (u (k + 1) - θ t)‖ + ‖βw • (u k - θ t)‖ := norm_add_le _ _
    _ = α * ‖u (k + 1) - θ t‖ + βw * ‖u k - θ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hα0, Real.norm_of_nonneg hβw0]
    _ ≤ α * B + βw * B :=
        add_le_add (mul_le_mul_of_nonneg_left h_right_t hα0)
          (mul_le_mul_of_nonneg_left h_left_t hβw0)
    _ = (α + βw) * B := by ring
    _ = B := by rw [hsum1, one_mul]

/-- Quantitative $L^2(0, T; L^2_w)$ error bound between the discrete time derivative
$\partial_t \theta^N_{\Delta t}$ and $\mathcal{L}(\theta) + S$. -/
theorem piecewiseLinearDeriv_sub_strongL2Solution_deriv_l2_bound {N N_T : ℕ} (hNT : 1 ≤ N_T)
    {δ T : ℝ} (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {L_lip : ℝ≥0} (hL_lip : LipschitzWith L_lip (peridynamicOpL2 δ K h_m))
    {S θ₀ θ₀_init : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    {u : ℕ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ)
    (hu : IsFullyDiscreteScheme N N_T δ T K h_m S θ₀_init u)
    {ε_L : ℝ} (_hε_L0 : 0 ≤ ε_L)
    (hε_L : ∀ t ∈ Set.Icc 0 T,
      ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
        ε_L) :
    (∫ t in (0 : ℝ)..T,
        ‖piecewiseLinearDeriv T N_T u t - (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2) ≤
      3 * (L_lip : ℝ) ^ 2 *
          (∫ t in (0 : ℝ)..T, ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2) +
        3 * T * (ε_L ^ 2 + ‖S - chebyshevProjector N S‖ ^ 2) := by
  have hΔt_pos : 0 < timeStep T N_T := timeStep_pos hT hNT
  have hΔt_ne : timeStep T N_T ≠ 0 := hΔt_pos.ne'
  have hint_lhs := intervalIntegrable_piecewiseLinearDeriv_sub_sq hT hNT K h_m hL_lip S u hθ.2.1
  have hint_rhs : IntervalIntegrable
      (fun t ↦ 3 * (L_lip : ℝ) ^ 2 * ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2 +
        3 * (ε_L ^ 2 + ‖S - chebyshevProjector N S‖ ^ 2)) volume 0 T :=
    ((intervalIntegrable_piecewiseConstRight_sub_sq hT hNT u hθ.2.1).const_mul _).add
      intervalIntegrable_const
  have h_pt_cell : ∀ k < N_T, ∀ t ∈ Set.Ioo (timeNode T N_T k) (timeNode T N_T (k + 1)),
      ‖piecewiseLinearDeriv T N_T u t - (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2 ≤
        3 * (L_lip : ℝ) ^ 2 * ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2 +
          3 * (ε_L ^ 2 + ‖S - chebyshevProjector N S‖ ^ 2) := by
    intro k hk t ht
    have hk1_le : k + 1 ≤ N_T := Nat.succ_le_of_lt hk
    have htk1_mem : timeNode T N_T (k + 1) ∈ Set.Icc 0 T :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hΔt_pos.le, by
        calc timeNode T N_T (k + 1) ≤ timeNode T N_T N_T := timeNode_mono hT.le N_T hk1_le
          _ = T := timeNode_last T hNT⟩
    have ht_mem : t ∈ Set.Icc 0 T :=
      ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hΔt_pos.le) ht.1.le, le_trans ht.2.le htk1_mem.2⟩
    rw [piecewiseLinearDeriv_def, piecewiseConstRight_def,
      timeCellIndex_eq_succ_of_mem_Ioo hT hk ht, backwardDiff_def]
    conv_lhs => rw [hu.2 (k + 1) (Nat.succ_pos k) hk1_le]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΔt_ne, one_smul]
    have hdecomp :
        chebyshevProjector N (peridynamicOpL2 δ K h_m (u (k + 1))) + chebyshevProjector N S -
          (peridynamicOpL2 δ K h_m (θ t) + S) =
        chebyshevProjector N (peridynamicOpL2 δ K h_m (u (k + 1)) - peridynamicOpL2 δ K h_m (θ t)) +
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t)) -
            peridynamicOpL2 δ K h_m (θ t)) +
          (chebyshevProjector N S - S) := by
      rw [map_sub]
      abel
    have h1 : ‖chebyshevProjector N
        (peridynamicOpL2 δ K h_m (u (k + 1)) - peridynamicOpL2 δ K h_m (θ t))‖ ≤
        (L_lip : ℝ) * ‖u (k + 1) - θ t‖ := by
      have hlip_dist := hL_lip.dist_le_mul (u (k + 1)) (θ t)
      rw [dist_eq_norm, dist_eq_norm] at hlip_dist
      exact (norm_chebyshevProjector_le N _).trans hlip_dist
    have h2 : ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t)) -
        peridynamicOpL2 δ K h_m (θ t)‖ ≤ ε_L := by
      rw [norm_sub_rev]
      exact hε_L t ht_mem
    have htri : ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (u (k + 1))) +
        chebyshevProjector N S - (peridynamicOpL2 δ K h_m (θ t) + S)‖ ≤
        (L_lip : ℝ) * ‖u (k + 1) - θ t‖ + ε_L + ‖S - chebyshevProjector N S‖ := by
      rw [hdecomp]
      have htri1 := norm_add_le
        (chebyshevProjector N
          (peridynamicOpL2 δ K h_m (u (k + 1)) - peridynamicOpL2 δ K h_m (θ t)) +
          (chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t)) -
            peridynamicOpL2 δ K h_m (θ t)))
        (chebyshevProjector N S - S)
      have htri2 := norm_add_le
        (chebyshevProjector N
          (peridynamicOpL2 δ K h_m (u (k + 1)) - peridynamicOpL2 δ K h_m (θ t)))
        (chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t)) -
          peridynamicOpL2 δ K h_m (θ t))
      rw [norm_sub_rev (chebyshevProjector N S) S] at htri1
      linarith
    let a : ℝ := (L_lip : ℝ) * ‖u (k + 1) - θ t‖
    let b : ℝ := ε_L
    let c : ℝ := ‖S - chebyshevProjector N S‖
    have ha0 : 0 ≤ a := mul_nonneg L_lip.coe_nonneg (norm_nonneg _)
    have hsq_abc : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    have ha_sq : a ^ 2 = (L_lip : ℝ) ^ 2 * ‖u (k + 1) - θ t‖ ^ 2 := by dsimp only [a]; ring
    have hnorm_sq :
        ‖chebyshevProjector N (peridynamicOpL2 δ K h_m (u (k + 1))) + chebyshevProjector N S -
          (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2 ≤ (a + b + c) ^ 2 := by
      dsimp only [a, b, c]
      nlinarith [norm_nonneg (chebyshevProjector N (peridynamicOpL2 δ K h_m (u (k + 1))) +
          chebyshevProjector N S - (peridynamicOpL2 δ K h_m (θ t) + S)),
        norm_nonneg (S - chebyshevProjector N S)]
    linarith
  have h_mono :
      (∫ t in (0 : ℝ)..T,
        ‖piecewiseLinearDeriv T N_T u t - (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T,
        (3 * (L_lip : ℝ) ^ 2 * ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2 +
          3 * (ε_L ^ 2 + ‖S - chebyshevProjector N S‖ ^ 2)) := by
    rw [integral_Icc_grid_sum_conv hNT (fun k hk ↦ by
          have hsub : Set.uIcc (timeNode T N_T k) (timeNode T N_T (k + 1)) ⊆ Set.uIcc 0 T := by
            rw [Set.uIcc_of_le (timeNode_mono hT.le N_T (Nat.le_succ k)), Set.uIcc_of_le hT.le]
            exact cell_Icc_subset_Icc_zero_T hT hNT hk
          exact hint_lhs.mono_set hsub),
      integral_Icc_grid_sum_conv hNT (fun k hk ↦ by
          have hsub : Set.uIcc (timeNode T N_T k) (timeNode T N_T (k + 1)) ⊆ Set.uIcc 0 T := by
            rw [Set.uIcc_of_le (timeNode_mono hT.le N_T (Nat.le_succ k)), Set.uIcc_of_le hT.le]
            exact cell_Icc_subset_Icc_zero_T hT hNT hk
          exact hint_rhs.mono_set hsub)]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hle : timeNode T N_T k ≤ timeNode T N_T (k + 1) :=
      timeNode_mono hT.le N_T (Nat.le_succ k)
    have hsub : Set.uIcc (timeNode T N_T k) (timeNode T N_T (k + 1)) ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le hT.le]
      exact cell_Icc_subset_Icc_zero_T hT hNT hk'
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on ((hint_lhs.mono_set hsub).1.mono_set Set.Ioo_subset_Ioc_self)
      ((hint_rhs.mono_set hsub).1.mono_set Set.Ioo_subset_Ioc_self)
      measurableSet_Ioo (h_pt_cell k hk')
  calc (∫ t in (0 : ℝ)..T,
        ‖piecewiseLinearDeriv T N_T u t - (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2)
    _ ≤ ∫ t in (0 : ℝ)..T,
          (3 * (L_lip : ℝ) ^ 2 * ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2 +
            3 * (ε_L ^ 2 + ‖S - chebyshevProjector N S‖ ^ 2)) := h_mono
    _ = 3 * (L_lip : ℝ) ^ 2 *
          (∫ t in (0 : ℝ)..T, ‖piecewiseConstRight T N_T u t - θ t‖ ^ 2) +
        3 * T * (ε_L ^ 2 + ‖S - chebyshevProjector N S‖ ^ 2) := by
        rw [intervalIntegral.integral_add
              ((intervalIntegrable_piecewiseConstRight_sub_sq hT hNT u hθ.2.1).const_mul _)
              intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul]
        ring

private theorem tendsto_bochner_integral_inner_of_tendsto_l2 {α : Type*} {l : Filter α}
    {T : ℝ} (hT : 0 < T) {e : α → ℝ → Lp ℝ 2 measureT}
    (he_int : ∀ᶠ n in l, IntervalIntegrable (fun t ↦ ‖e n t‖ ^ 2) volume 0 T)
    (he_inner_int : ∀ (φ : ℝ → Lp ℝ 2 measureT),
      ContinuousOn φ (Set.Icc 0 T) →
      ∀ᶠ n in l, IntervalIntegrable (fun t ↦ inner ℝ (e n t) (φ t)) volume 0 T)
    (he_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖e n t‖ ^ 2) l (𝓝 0))
    {φ : ℝ → Lp ℝ 2 measureT} (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, inner ℝ (e n t) (φ t)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hφ_int : IntervalIntegrable (fun t ↦ ‖φ t‖ ^ 2) volume 0 T :=
    ((hφ.norm).pow 2).intervalIntegrable_of_Icc hT.le
  set Iφ : ℝ := ∫ t in (0 : ℝ)..T, ‖φ t‖ ^ 2
  have hIφ0 : 0 ≤ Iφ :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg (‖φ t‖)
  let η : ℝ := ε / (Iφ + 1)
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hδ0 : 0 < η * ε := mul_pos hη0 hε
  have h_lim_ev := Metric.tendsto_nhds.mp he_lim (η * ε) hδ0
  filter_upwards [he_int, he_inner_int φ hφ, h_lim_ev] with n hn_int hn_inner hn_small
  have h_en_small : ∫ t in (0 : ℝ)..T, ‖e n t‖ ^ 2 < η * ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _)] at hn_small
    exact hn_small
  have h_abs_le : |∫ t in (0 : ℝ)..T, inner ℝ (e n t) (φ t)| ≤
      ∫ t in (0 : ℝ)..T, ((1 / (2 * η)) * ‖e n t‖ ^ 2 + (η / 2) * ‖φ t‖ ^ 2) := by
    have h1 : |∫ t in (0 : ℝ)..T, inner ℝ (e n t) (φ t)| ≤
        ∫ t in (0 : ℝ)..T, ‖inner ℝ (e n t) (φ t)‖ :=
      intervalIntegral.abs_integral_le_integral_abs hT.le
    have h2 : (∫ t in (0 : ℝ)..T, ‖inner ℝ (e n t) (φ t)‖) ≤
        ∫ t in (0 : ℝ)..T, ((1 / (2 * η)) * ‖e n t‖ ^ 2 + (η / 2) * ‖φ t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on hT.le hn_inner.norm
        ((hn_int.const_mul _).add (hφ_int.const_mul _)) fun t _ ↦ ?_
      have hcs : ‖inner ℝ (e n t) (φ t)‖ ≤ ‖e n t‖ * ‖φ t‖ := abs_real_inner_le_norm _ _
      have hyoung : ‖e n t‖ * ‖φ t‖ ≤
          (1 / (2 * η)) * ‖e n t‖ ^ 2 + (η / 2) * ‖φ t‖ ^ 2 := by
        have hsq : 0 ≤ (‖e n t‖ - η * ‖φ t‖) ^ 2 := sq_nonneg _
        have hmul : 2 * η * (‖e n t‖ * ‖φ t‖) ≤ ‖e n t‖ ^ 2 + η ^ 2 * ‖φ t‖ ^ 2 := by
          nlinarith
        calc ‖e n t‖ * ‖φ t‖ = (2 * η)⁻¹ * (2 * η * (‖e n t‖ * ‖φ t‖)) := by
              field_simp [hη0.ne']
          _ ≤ (2 * η)⁻¹ * (‖e n t‖ ^ 2 + η ^ 2 * ‖φ t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = (1 / (2 * η)) * ‖e n t‖ ^ 2 + (η / 2) * ‖φ t‖ ^ 2 := by
              field_simp [hη0.ne']
      exact hcs.trans hyoung
    exact h1.trans h2
  have h_rhs :
      (∫ t in (0 : ℝ)..T, ((1 / (2 * η)) * ‖e n t‖ ^ 2 + (η / 2) * ‖φ t‖ ^ 2)) =
        (1 / (2 * η)) * (∫ t in (0 : ℝ)..T, ‖e n t‖ ^ 2) + (η / 2) * Iφ := by
    rw [intervalIntegral.integral_add (hn_int.const_mul _) (hφ_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h_term1 : (1 / (2 * η)) * (∫ t in (0 : ℝ)..T, ‖e n t‖ ^ 2) < ε / 2 := by
    calc (1 / (2 * η)) * (∫ t in (0 : ℝ)..T, ‖e n t‖ ^ 2)
      _ < (1 / (2 * η)) * (η * ε) :=
          mul_lt_mul_of_pos_left h_en_small (by positivity)
      _ = ε / 2 := by field_simp [hη0.ne']
  have h_term2 : (η / 2) * Iφ < ε / 2 := by
    have h_lt : Iφ < Iφ + 1 := by linarith
    have h_eq : (η / 2) * Iφ = (ε * Iφ) / (2 * (Iφ + 1)) := by
      dsimp only [η]
      rw [div_div, div_mul_eq_mul_div, mul_comm (Iφ + 1) 2]
    have h_eq2 : ε / 2 = (ε * (Iφ + 1)) / (2 * (Iφ + 1)) := by
      rw [mul_div_mul_right _ _ (by linarith : Iφ + 1 ≠ 0)]
    rw [h_eq, h_eq2]
    gcongr
  rw [Real.dist_eq, sub_zero]
  linarith

private theorem tendsto_lpTwoToLq_l2_of_tendsto_l2 {α : Type*} {l : Filter α}
    {T : ℝ} (hT : 0 < T) {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)]
    {e : α → ℝ → Lp ℝ 2 measureT}
    (he_int : ∀ᶠ n in l, IntervalIntegrable (fun t ↦ ‖e n t‖ ^ 2) volume 0 T)
    (he_q_int : ∀ᶠ n in l,
      IntervalIntegrable (fun t ↦ ‖lpTwoToLqMeasureT q hq1 hq2 (e n t)‖ ^ 2) volume 0 T)
    (he_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖e n t‖ ^ 2) l (𝓝 0)) :
    Tendsto
      (fun n ↦ ∫ t in (0 : ℝ)..T, ‖lpTwoToLqMeasureT q hq1 hq2 (e n t)‖ ^ 2) l (𝓝 0) := by
  let C_q : ℝ := (Real.pi ^ (1 / q - 1 / 2)) ^ 2
  have hCq0 : 0 ≤ C_q := sq_nonneg _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using he_lim.const_mul C_q)
    (by
      filter_upwards with n
      exact intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _)
    (by
      filter_upwards [he_int, he_q_int] with n hn_int hn_q_int
      calc (∫ t in (0 : ℝ)..T, ‖lpTwoToLqMeasureT q hq1 hq2 (e n t)‖ ^ 2)
        _ ≤ ∫ t in (0 : ℝ)..T, C_q * ‖e n t‖ ^ 2 := by
            refine intervalIntegral.integral_mono_on hT.le hn_q_int (hn_int.const_mul C_q)
              fun t _ ↦ ?_
            have hnorm := norm_lpTwoToLqMeasureT_le hq1 hq2 (e n t)
            have h0 : 0 ≤ ‖lpTwoToLqMeasureT q hq1 hq2 (e n t)‖ := norm_nonneg _
            dsimp only [C_q]
            nlinarith [Real.rpow_nonneg Real.pi_pos.le (1 / q - 1 / 2), norm_nonneg (e n t)]
        _ = C_q * (∫ t in (0 : ℝ)..T, ‖e n t‖ ^ 2) :=
            intervalIntegral.integral_const_mul _ _)

private theorem tendsto_family_l2_of_abstract_bound {δ T : ℝ} (_hδ₀ : 0 < δ) (_hδ₁ : δ < 1)
    (hT : 0 < T) (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {L_lip : ℝ≥0} (hL_lip : LipschitzWith L_lip (peridynamicOpL2 δ K h_m))
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ)
    {θ₀_init : ℕ → Lp ℝ 2 measureT}
    (hθ₀_tendsto : Tendsto θ₀_init atTop (𝓝 θ₀))
    {u : ℕ → ℕ → ℕ → Lp ℝ 2 measureT}
    (hu : ∀ N N_T : ℕ, 1 ≤ N_T → timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      IsFullyDiscreteScheme N N_T δ T K h_m S (θ₀_init N) (u N N_T))
    (v : ℕ → ℕ → ℝ → Lp ℝ 2 measureT)
    (hv_bd : ∃ M_unif ≥ 0, ∀ {N N_T : ℕ}, 1 ≤ N_T →
      timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      IsFullyDiscreteScheme N N_T δ T K h_m S (θ₀_init N) (u N N_T) →
      ∀ {ε_L : ℝ}, 0 ≤ ε_L →
      (∀ t ∈ Set.Icc 0 T,
        ‖peridynamicOpL2 δ K h_m (θ t) - chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖ ≤
          ε_L) →
      (∫ t in (0 : ℝ)..T, ‖v N N_T t - θ t‖ ^ 2) ≤
        T * (Real.exp (2 * (L_lip : ℝ) * T) *
          (‖θ₀_init N - θ₀‖ + ‖θ₀ - chebyshevProjector N θ₀‖ +
            T * (ε_L + ‖S - chebyshevProjector N S‖ + (L_lip : ℝ) * M_unif * timeStep T N_T)) +
          M_unif * timeStep T N_T) ^ 2) :
    Tendsto
      (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..T, ‖v p.1 p.2 t - θ t‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have h_dt_tendsto : Tendsto (fun N_T : ℕ ↦ timeStep T N_T) atTop (𝓝 0) := by
    simpa [timeStep_def, div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul T)
  have h_NT_ev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      1 ≤ p.2 ∧ timeStep T p.2 * (L_lip : ℝ) ≤ 1 / 2 := by
    have h1 : ∀ᶠ N_T : ℕ in atTop, 1 ≤ N_T := eventually_ge_atTop 1
    have hhalf : ∀ᶠ x : ℝ in 𝓝 0, x ≤ 1 / 2 := eventually_le_nhds (by norm_num)
    have h0_eq : 𝓝 ((0 : ℝ) * (L_lip : ℝ)) = 𝓝 0 := by rw [zero_mul]
    have h3 : ∀ᶠ N_T : ℕ in atTop, timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 :=
      (h_dt_tendsto.mul_const (L_lip : ℝ)).eventually (h0_eq.symm ▸ hhalf)
    exact tendsto_snd.eventually (h1.and h3)
  obtain ⟨M_unif, hM_unif0, h_v_bd⟩ := hv_bd
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_exp : ℝ := Real.exp (2 * (L_lip : ℝ) * T)
  have hC_exp_pos : 0 < C_exp := Real.exp_pos _
  let η : ℝ := Real.sqrt (ε / (2 * T))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have h_sup_L := tendsto_sup_sub_chebyshevProjector_of_continuousOn hT.le
    (hL_lip.continuous.comp_continuousOn hθ.2.1) (η / (8 * C_exp * T)) (by positivity)
  have h_init1 : ∀ᶠ N : ℕ in atTop, ‖θ₀_init N - θ₀‖ ≤ η / (8 * C_exp) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hθ₀_tendsto).eventually
      (eventually_le_nhds (by positivity))
  have h_init2 : ∀ᶠ N : ℕ in atTop, ‖θ₀ - chebyshevProjector N θ₀‖ ≤ η / (8 * C_exp) := by
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_chebyshevProjector θ₀)).eventually
      (eventually_le_nhds (by positivity : 0 < η / (8 * C_exp)))
    filter_upwards [ht] with N hN
    rw [norm_sub_rev]
    exact hN
  have h_S : ∀ᶠ N : ℕ in atTop, ‖S - chebyshevProjector N S‖ ≤ η / (8 * C_exp * T) := by
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_chebyshevProjector S)).eventually
      (eventually_le_nhds (by positivity : 0 < η / (8 * C_exp * T)))
    filter_upwards [ht] with N hN
    rw [norm_sub_rev]
    exact hN
  have h_dt_small : ∀ᶠ N_T : ℕ in atTop,
      (C_exp * T * (L_lip : ℝ) + 1) * M_unif * timeStep T N_T ≤ η / 4 := by
    have ht := (h_dt_tendsto.const_mul ((C_exp * T * (L_lip : ℝ) + 1) * M_unif)).eventually
      (by simpa using (eventually_le_nhds (by positivity : 0 < η / 4)))
    filter_upwards [ht] with N_T hN_T
    simpa [mul_assoc] using hN_T
  have hN_ev := (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually
    (h_sup_L.and (h_init1.and (h_init2.and h_S)))
  have hNT_ev2 := (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually
    h_dt_small
  filter_upwards [h_NT_ev, hN_ev, hNT_ev2] with p hpNT hpN hdt_p
  rcases hpNT with ⟨hNT1, hCFL⟩
  rcases hpN with ⟨hεL_p, hinit1_p, hinit2_p, hS_p⟩
  have hΔt0 : 0 ≤ timeStep T p.2 := timeStep_nonneg hT.le p.2
  have h_bd := h_v_bd hNT1 hCFL (hu p.1 p.2 hNT1 hCFL)
    (by positivity : 0 ≤ η / (8 * C_exp * T)) hεL_p
  let A : ℝ := Real.exp (2 * (L_lip : ℝ) * T) *
    (‖θ₀_init p.1 - θ₀‖ + ‖θ₀ - chebyshevProjector p.1 θ₀‖ +
      T * (η / (8 * C_exp * T) + ‖S - chebyshevProjector p.1 S‖ +
        (L_lip : ℝ) * M_unif * timeStep T p.2)) +
    M_unif * timeStep T p.2
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hA_le : A ≤ η := by
    have h1 : C_exp * (‖θ₀_init p.1 - θ₀‖ + ‖θ₀ - chebyshevProjector p.1 θ₀‖) ≤ η / 4 := by
      calc C_exp * (‖θ₀_init p.1 - θ₀‖ + ‖θ₀ - chebyshevProjector p.1 θ₀‖)
        _ ≤ C_exp * (η / (8 * C_exp) + η / (8 * C_exp)) :=
            mul_le_mul_of_nonneg_left (by linarith) hC_exp_pos.le
        _ = η / 4 := by field_simp [hC_exp_pos.ne']; ring
    have h2 : C_exp * (T * (η / (8 * C_exp * T) + ‖S - chebyshevProjector p.1 S‖)) ≤ η / 4 := by
      calc C_exp * (T * (η / (8 * C_exp * T) + ‖S - chebyshevProjector p.1 S‖))
        _ ≤ C_exp * (T * (η / (8 * C_exp * T) + η / (8 * C_exp * T))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) hT.le) hC_exp_pos.le
        _ = η / 4 := by field_simp [hC_exp_pos.ne', hT.ne']; ring
    have h3 : C_exp * (T * ((L_lip : ℝ) * M_unif * timeStep T p.2)) +
        M_unif * timeStep T p.2 =
        (C_exp * T * (L_lip : ℝ) + 1) * M_unif * timeStep T p.2 := by ring
    dsimp only [A]
    change C_exp * (‖θ₀_init p.1 - θ₀‖ + ‖θ₀ - chebyshevProjector p.1 θ₀‖ +
        T * (η / (8 * C_exp * T) + ‖S - chebyshevProjector p.1 S‖ +
          (L_lip : ℝ) * M_unif * timeStep T p.2)) +
      M_unif * timeStep T p.2 ≤ η
    linarith
  have h_int_nonneg :
      0 ≤ ∫ t in (0 : ℝ)..T, ‖v p.1 p.2 t - θ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _
  have h_sq_le : T * A ^ 2 ≤ ε / 2 := by
    have hA_sq : A ^ 2 ≤ η ^ 2 := by nlinarith
    calc T * A ^ 2 ≤ T * η ^ 2 := mul_le_mul_of_nonneg_left hA_sq hT.le
      _ = T * (ε / (2 * T)) := by
          dsimp only [η]
          rw [Real.sq_sqrt (by positivity)]
      _ = ε / 2 := by field_simp [hT.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_int_nonneg]
  linarith

/-! ### 3. Main Fully-Discrete Convergence Theorem (Theorem 3.6) -/

/-- **Theorem 3.6 (`\label{eq:convthm}`, lines 493--522)**: convergence of the fully-discrete
backward-Euler Chebyshev spectral method as $N \to \infty$ and $\Delta t = T / N_T \to 0$
(i.e. $(N, N_T) \to (\infty, \infty)$ along `atTop ×ˢ atTop`) to the unique strong $L^2_w$-solution
$\theta$ of `\eqref{eq:model}`:
1. Strong convergence in $L^2(0, T; L^2_w([-1, 1]))$:
   $\int_0^T \|\tilde{\theta}^N_{\Delta t}(t) - \theta(t)\|_{L^2_w}^2\,\mathrm{d}t \to 0$,
   $\int_0^T \|\hat{\theta}^N_{\Delta t}(t) - \theta(t)\|_{L^2_w}^2\,\mathrm{d}t \to 0$, and
   $\int_0^T \|\theta^N_{\Delta t}(t) - \theta(t)\|_{L^2_w}^2\,\mathrm{d}t \to 0$.
2. Strong convergence in $L^2(0, T; L^q_w([-1, 1]))$ for every $1 \le q \le 2$
   (`\eqref{eq:convthm}`, line 500) via the continuous embedding `lpTwoToLqMeasureT`.
3. Weak convergence in $L^2(0, T; L^2_w([-1, 1]))$ (`\eqref{eq:convthm}`, line 498) of
   $\tilde{\theta}^N_{\Delta t}$, $\hat{\theta}^N_{\Delta t}$, and $\theta^N_{\Delta t}$ to $\theta$
   tested against any continuous test trajectory $\varphi : [0, T] \to L^2_w([-1, 1])$.
4. Strong and weak $L^2(0, T; L^2_w([-1, 1]))$ convergence of the discrete time derivative
   $\partial_t \theta^N_{\Delta t}$ to $\partial_t \theta = \mathcal{L}(\theta) + S$
   (`\eqref{eq:convthm}`, line 499). -/
theorem fullyDiscrete_convergence {δ T : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hT : 0 < T)
    (K h_m : ℝ → ℝ) [IsBoundedLipschitzConstitutive K h_m]
    {L_lip : ℝ≥0} (hL_lip : LipschitzWith L_lip (peridynamicOpL2 δ K h_m))
    {S θ₀ : Lp ℝ 2 measureT} {θ : ℝ → Lp ℝ 2 measureT}
    (hθ : IsStrongL2Solution δ T K h_m S θ₀ θ)
    {θ₀_init : ℕ → Lp ℝ 2 measureT}
    (hθ₀_tendsto : Tendsto θ₀_init atTop (𝓝 θ₀))
    {u : ℕ → ℕ → ℕ → Lp ℝ 2 measureT}
    (hu : ∀ N N_T : ℕ, 1 ≤ N_T → timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 →
      IsFullyDiscreteScheme N N_T δ T K h_m S (θ₀_init N) (u N N_T)) :
    Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T, ‖piecewiseConstRight T p.2 (u p.1 p.2) t - θ t‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T, ‖piecewiseConstLeft T p.2 (u p.1 p.2) t - θ t‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T, ‖piecewiseLinearInterp T p.2 (u p.1 p.2) t - θ t‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) ∧
      (∀ (q : ℝ) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) [Fact (1 ≤ ENNReal.ofReal q)],
        Tendsto
          (fun p : ℕ × ℕ ↦
            ∫ t in (0 : ℝ)..T,
              ‖lpTwoToLqMeasureT q hq1 hq2
                (piecewiseConstRight T p.2 (u p.1 p.2) t - θ t)‖ ^ 2)
          (atTop ×ˢ atTop) (𝓝 0) ∧
        Tendsto
          (fun p : ℕ × ℕ ↦
            ∫ t in (0 : ℝ)..T,
              ‖lpTwoToLqMeasureT q hq1 hq2
                (piecewiseConstLeft T p.2 (u p.1 p.2) t - θ t)‖ ^ 2)
          (atTop ×ˢ atTop) (𝓝 0) ∧
        Tendsto
          (fun p : ℕ × ℕ ↦
            ∫ t in (0 : ℝ)..T,
              ‖lpTwoToLqMeasureT q hq1 hq2
                (piecewiseLinearInterp T p.2 (u p.1 p.2) t - θ t)‖ ^ 2)
          (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∀ φ : ℝ → Lp ℝ 2 measureT, ContinuousOn φ (Set.Icc 0 T) →
        Tendsto
          (fun p : ℕ × ℕ ↦
            ∫ t in (0 : ℝ)..T,
              inner ℝ (piecewiseConstRight T p.2 (u p.1 p.2) t - θ t) (φ t))
          (atTop ×ˢ atTop) (𝓝 0) ∧
        Tendsto
          (fun p : ℕ × ℕ ↦
            ∫ t in (0 : ℝ)..T,
              inner ℝ (piecewiseConstLeft T p.2 (u p.1 p.2) t - θ t) (φ t))
          (atTop ×ˢ atTop) (𝓝 0) ∧
        Tendsto
          (fun p : ℕ × ℕ ↦
            ∫ t in (0 : ℝ)..T,
              inner ℝ (piecewiseLinearInterp T p.2 (u p.1 p.2) t - θ t) (φ t))
          (atTop ×ˢ atTop) (𝓝 0)) ∧
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T,
            ‖piecewiseLinearDeriv T p.2 (u p.1 p.2) t -
              (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) ∧
      (∀ φ : ℝ → Lp ℝ 2 measureT, ContinuousOn φ (Set.Icc 0 T) →
        Tendsto
          (fun p : ℕ × ℕ ↦
            ∫ t in (0 : ℝ)..T,
              inner ℝ (piecewiseLinearDeriv T p.2 (u p.1 p.2) t -
                (peridynamicOpL2 δ K h_m (θ t) + S)) (φ t))
          (atTop ×ˢ atTop) (𝓝 0)) := by
  have h_dt_tendsto : Tendsto (fun N_T : ℕ ↦ timeStep T N_T) atTop (𝓝 0) := by
    simpa [timeStep_def, div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul T)
  have h_NT1_ev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 1)
  have h_NT_ev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      1 ≤ p.2 ∧ timeStep T p.2 * (L_lip : ℝ) ≤ 1 / 2 := by
    have hhalf : ∀ᶠ x : ℝ in 𝓝 0, x ≤ 1 / 2 := eventually_le_nhds (by norm_num)
    have h0_eq : 𝓝 ((0 : ℝ) * (L_lip : ℝ)) = 𝓝 0 := by rw [zero_mul]
    have h3 : ∀ᶠ N_T : ℕ in atTop, timeStep T N_T * (L_lip : ℝ) ≤ 1 / 2 :=
      (h_dt_tendsto.mul_const (L_lip : ℝ)).eventually (h0_eq.symm ▸ hhalf)
    exact h_NT1_ev.and (tendsto_snd.eventually h3)
  have h_right_tendsto :
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T, ‖piecewiseConstRight T p.2 (u p.1 p.2) t - θ t‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
    obtain ⟨M_d, hM_d0, hbd⟩ :=
      piecewiseConstRight_sub_strongL2Solution_l2_bound hδ₀ hδ₁ hT K h_m hθ
    exact tendsto_family_l2_of_abstract_bound hδ₀ hδ₁ hT K h_m hL_lip hθ hθ₀_tendsto hu
      (fun N N_T ↦ piecewiseConstRight T N_T (u N N_T))
      ⟨M_d, hM_d0, fun {N N_T} hNT hCFL hu' {ε_L} hε0 hε ↦ hbd hNT hL_lip hCFL hu' hε0 hε⟩
  have h_left_tendsto :
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T, ‖piecewiseConstLeft T p.2 (u p.1 p.2) t - θ t‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
    obtain ⟨M_d, hM_d0, hbd⟩ :=
      piecewiseConstLeft_sub_strongL2Solution_l2_bound hδ₀ hδ₁ hT K h_m hθ
    exact tendsto_family_l2_of_abstract_bound hδ₀ hδ₁ hT K h_m hL_lip hθ hθ₀_tendsto hu
      (fun N N_T ↦ piecewiseConstLeft T N_T (u N N_T))
      ⟨M_d, hM_d0, fun {N N_T} hNT hCFL hu' {ε_L} hε0 hε ↦ hbd hNT hL_lip hCFL hu' hε0 hε⟩
  have h_linear_tendsto :
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T, ‖piecewiseLinearInterp T p.2 (u p.1 p.2) t - θ t‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
    obtain ⟨M_d, hM_d0, hbd⟩ :=
      piecewiseLinearInterp_sub_strongL2Solution_l2_bound hδ₀ hδ₁ hT K h_m hθ
    exact tendsto_family_l2_of_abstract_bound hδ₀ hδ₁ hT K h_m hL_lip hθ hθ₀_tendsto hu
      (fun N N_T ↦ piecewiseLinearInterp T N_T (u N N_T))
      ⟨M_d, hM_d0, fun {N N_T} hNT hCFL hu' {ε_L} hε0 hε ↦ hbd hNT hL_lip hCFL hu' hε0 hε⟩
  have h_deriv_tendsto :
      Tendsto
        (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..T,
            ‖piecewiseLinearDeriv T p.2 (u p.1 p.2) t -
              (peridynamicOpL2 δ K h_m (θ t) + S)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
    let g_err : ℕ → ℝ := fun N ↦
      sSup ((fun t ↦ ‖peridynamicOpL2 δ K h_m (θ t) -
        chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖) '' Set.Icc 0 T)
    have hg_nonneg : ∀ N : ℕ, 0 ≤ g_err N := fun N ↦
      Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ norm_nonneg _
    have hg_bdd : ∀ N : ℕ, BddAbove ((fun t ↦ ‖peridynamicOpL2 δ K h_m (θ t) -
        chebyshevProjector N (peridynamicOpL2 δ K h_m (θ t))‖) '' Set.Icc 0 T) := by
      intro N
      refine (isCompact_Icc.image_of_continuousOn ?_).bddAbove
      exact ((hL_lip.continuous.comp_continuousOn hθ.2.1).sub
        ((chebyshevProjector N).continuous.comp_continuousOn
          (hL_lip.continuous.comp_continuousOn hθ.2.1))).norm
    have hg_tendsto : Tendsto g_err atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hsup := tendsto_sup_sub_chebyshevProjector_of_continuousOn hT.le
        (hL_lip.continuous.comp_continuousOn hθ.2.1) (ε / 2) (by positivity)
      filter_upwards [hsup] with N hN
      have hle : g_err N ≤ ε / 2 :=
        csSup_le ((Set.Nonempty.image _ ⟨0, Set.left_mem_Icc.mpr hT.le⟩))
          fun _ ⟨t, ht, h_eq⟩ ↦ h_eq ▸ hN t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg N)]
      linarith
    have h_S_tendsto : Tendsto (fun N : ℕ ↦ ‖S - chebyshevProjector N S‖ ^ 2) atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ ↦ ‖S - chebyshevProjector N S‖) atTop (𝓝 0) := by
        have ht0 := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_chebyshevProjector S)
        simpa [norm_sub_rev] using ht0
      simpa using ht.pow 2
    have h_rhs_tendsto :
        Tendsto
          (fun p : ℕ × ℕ ↦
            3 * (L_lip : ℝ) ^ 2 *
                (∫ t in (0 : ℝ)..T, ‖piecewiseConstRight T p.2 (u p.1 p.2) t - θ t‖ ^ 2) +
              3 * T * (g_err p.1 ^ 2 + ‖S - chebyshevProjector p.1 S‖ ^ 2))
          (atTop ×ˢ atTop) (𝓝 0) := by
      have h1 := h_right_tendsto.const_mul (3 * (L_lip : ℝ) ^ 2)
      have h2 := Filter.Tendsto.comp ((hg_tendsto.pow 2).add h_S_tendsto)
        (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
      have h3 := h2.const_mul (3 * T)
      simpa using h1.add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tendsto
      (by
        filter_upwards with p
        exact intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _)
      (by
        filter_upwards [h_NT_ev] with p ⟨hNT1, hCFL⟩
        refine piecewiseLinearDeriv_sub_strongL2Solution_deriv_l2_bound
          hNT1 hT K h_m hL_lip hθ (hu p.1 p.2 hNT1 hCFL) (hg_nonneg p.1) fun t ht ↦ ?_
        exact le_csSup (hg_bdd p.1) (Set.mem_image_of_mem _ ht))
  refine ⟨h_right_tendsto, h_left_tendsto, h_linear_tendsto, ?_, ?_, h_deriv_tendsto, ?_⟩
  · intro q hq1 hq2 _hq_fact
    let ι := lpTwoToLqMeasureT q hq1 hq2
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_lpTwoToLq_l2_of_tendsto_l2 hT hq1 hq2
        (by filter_upwards [h_NT1_ev] with p hp
            exact intervalIntegrable_piecewiseConstRight_sub_sq hT hp (u p.1 p.2) hθ.2.1)
        (by
          filter_upwards [h_NT1_ev] with p hp
          refine intervalIntegrable_of_piecewise_continuous hT hp fun k hk ↦ ?_
          exact ⟨fun t ↦ ‖ι (u p.1 p.2 (k + 1) - θ t)‖ ^ 2,
            ((ι.continuous.comp_continuousOn
              (continuousOn_const.sub
                (hθ.2.1.mono (cell_Icc_subset_Icc_zero_T hT hp hk)))).norm).pow 2,
            fun t ht ↦ by
              rw [piecewiseConstRight_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht]⟩)
        h_right_tendsto
    · refine tendsto_lpTwoToLq_l2_of_tendsto_l2 hT hq1 hq2
        (by filter_upwards [h_NT1_ev] with p hp
            exact intervalIntegrable_piecewiseConstLeft_sub_sq hT hp (u p.1 p.2) hθ.2.1)
        (by
          filter_upwards [h_NT1_ev] with p hp
          refine intervalIntegrable_of_piecewise_continuous hT hp fun k hk ↦ ?_
          exact ⟨fun t ↦ ‖ι (u p.1 p.2 k - θ t)‖ ^ 2,
            ((ι.continuous.comp_continuousOn
              (continuousOn_const.sub
                (hθ.2.1.mono (cell_Icc_subset_Icc_zero_T hT hp hk)))).norm).pow 2,
            fun t ht ↦ by
              rw [piecewiseConstLeft_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht,
                Nat.add_sub_cancel]⟩)
        h_left_tendsto
    · refine tendsto_lpTwoToLq_l2_of_tendsto_l2 hT hq1 hq2
        (by filter_upwards [h_NT1_ev] with p hp
            exact intervalIntegrable_piecewiseLinearInterp_sub_sq hT hp (u p.1 p.2) hθ.2.1)
        (by
          filter_upwards [h_NT1_ev] with p hp
          refine intervalIntegrable_of_piecewise_continuous hT hp fun k hk ↦ ?_
          let g : ℝ → Lp ℝ 2 measureT := fun t ↦
            ((t - timeNode T p.2 k) / timeStep T p.2) • u p.1 p.2 (k + 1) +
              ((timeNode T p.2 (k + 1) - t) / timeStep T p.2) • u p.1 p.2 k
          have hg_cont : Continuous g := by fun_prop
          refine ⟨fun t ↦ ‖ι (g t - θ t)‖ ^ 2,
            ((ι.continuous.comp_continuousOn
              (hg_cont.continuousOn.sub
                (hθ.2.1.mono (cell_Icc_subset_Icc_zero_T hT hp hk)))).norm).pow 2,
            fun t ht ↦ ?_⟩
          rw [piecewiseLinearInterp_def, timeCellIndex_eq_succ_of_mem_Ioo hT hk ht,
            Nat.add_sub_cancel])
        h_linear_tendsto
  · intro φ hφ
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_bochner_integral_inner_of_tendsto_l2 hT
        (by filter_upwards [h_NT1_ev] with p hp
            exact intervalIntegrable_piecewiseConstRight_sub_sq hT hp (u p.1 p.2) hθ.2.1)
        (fun ψ hψ ↦ by
          filter_upwards [h_NT1_ev] with p hp
          exact intervalIntegrable_inner_piecewiseConstRight_sub hT hp (u p.1 p.2) hθ.2.1 hψ)
        h_right_tendsto hφ
    · refine tendsto_bochner_integral_inner_of_tendsto_l2 hT
        (by filter_upwards [h_NT1_ev] with p hp
            exact intervalIntegrable_piecewiseConstLeft_sub_sq hT hp (u p.1 p.2) hθ.2.1)
        (fun ψ hψ ↦ by
          filter_upwards [h_NT1_ev] with p hp
          exact intervalIntegrable_inner_piecewiseConstLeft_sub hT hp (u p.1 p.2) hθ.2.1 hψ)
        h_left_tendsto hφ
    · refine tendsto_bochner_integral_inner_of_tendsto_l2 hT
        (by filter_upwards [h_NT1_ev] with p hp
            exact intervalIntegrable_piecewiseLinearInterp_sub_sq hT hp (u p.1 p.2) hθ.2.1)
        (fun ψ hψ ↦ by
          filter_upwards [h_NT1_ev] with p hp
          exact intervalIntegrable_inner_piecewiseLinearInterp_sub hT hp (u p.1 p.2) hθ.2.1 hψ)
        h_linear_tendsto hφ
  · intro φ hφ
    refine tendsto_bochner_integral_inner_of_tendsto_l2 hT
      (by filter_upwards [h_NT1_ev] with p hp
          exact intervalIntegrable_piecewiseLinearDeriv_sub_sq hT hp K h_m hL_lip S (u p.1 p.2)
            hθ.2.1)
      (fun ψ hψ ↦ by
        filter_upwards [h_NT1_ev] with p hp
        exact intervalIntegrable_inner_piecewiseLinearDeriv_sub hT hp K h_m hL_lip S (u p.1 p.2)
          hθ.2.1 hψ)
      h_deriv_tendsto hφ

/-! ### 4. End-to-End Instantiation on Example 4.1 -/

/-- **End-to-end well-posedness and discrete stability on the Haverkamp sand benchmark
(Example 4.1)**: with the clamped Van Genuchten--Mualem constitutive laws on
$[0.1, 0.25] \subset (0.075, 0.287)$, horizon $\delta = 0.15 \in (0, 1)$, and final time
$T = 60 > 0$, the continuous peridynamic Richards problem has a unique strong $L^2_w$-solution on
$[0, T]$, and for every spatial degree $N$ and time grid $N_T \ge 1$ satisfying the backward-Euler
CFL condition $\Delta t \cdot L_{\mathcal{L}} < 1$, the fully-discrete Chebyshev spectral scheme
has a unique solution satisfying the uniform a priori stability estimate of Lemma 3.3. -/
theorem vanGenuchten_haverkamp_fullyDiscrete_wellPosed
    (S θ₀ θ₀_init : Lp ℝ 2 measureT) (N N_T : ℕ) (hNT : 1 ≤ N_T) :
    let K_ex1 := vanGenuchtenKClamped ex1KS ex1ThetaR ex1ThetaS ex1Alpha ex1N 0.1 0.25
    let h_ex1 := vanGenuchtenHeadClamped ex1ThetaR ex1ThetaS ex1Alpha ex1N 0.1 0.25
    (∃! θ : C(Set.Icc 0 ex1FinalTime, Lp ℝ 2 measureT),
      θ ⟨0, Set.left_mem_Icc.mpr (by norm_num [ex1FinalTime_def])⟩ = θ₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 ex1FinalTime),
        HasDerivWithinAt
          (fun τ ↦ θ (Set.projIcc 0 ex1FinalTime (by norm_num [ex1FinalTime_def]) τ))
          (peridynamicOpL2 ex1Delta K_ex1 h_ex1 (θ ⟨t, ht⟩) + S)
          (Set.Icc 0 ex1FinalTime) t) ∧
    (∃ L_lip : ℝ≥0,
      LipschitzWith L_lip (peridynamicOpL2 ex1Delta K_ex1 h_ex1) ∧
      (timeStep ex1FinalTime N_T * (L_lip : ℝ) < 1 →
        ∃! u : Fin (N_T + 1) → Lp ℝ 2 measureT,
          u 0 = chebyshevProjector N θ₀_init ∧
          ∀ n : Fin N_T,
            u n.succ = u n.castSucc + timeStep ex1FinalTime N_T •
              (chebyshevProjector N (peridynamicOpL2 ex1Delta K_ex1 h_ex1 (u n.succ)) +
                chebyshevProjector N S))) ∧
    (∀ {u : ℕ → Lp ℝ 2 measureT},
      timeStep ex1FinalTime N_T ≤ 1 / 2 →
      IsFullyDiscreteScheme N N_T ex1Delta ex1FinalTime K_ex1 h_ex1 S θ₀_init u →
      ∃ C₀ ≥ 0, ∀ m : ℕ, 1 ≤ m → m ≤ N_T →
        (∑ n ∈ Finset.Icc 1 m, ‖u n - u (n - 1)‖ ^ 2) + ‖u m‖ ^ 2 +
          timeStep ex1FinalTime N_T *
            (∑ n ∈ Finset.Icc 1 m, ‖peridynamicOpL2 ex1Delta K_ex1 h_ex1 (u n)‖ ^ 2) ≤ C₀) := by
  intro K_ex1 h_ex1
  have hδ₀ : 0 < ex1Delta := by norm_num [ex1Delta_def]
  have hδ₁ : ex1Delta < 1 := by norm_num [ex1Delta_def]
  have hT : 0 < ex1FinalTime := by norm_num [ex1FinalTime_def]
  refine ⟨existsUnique_strongL2Solution hδ₀ hδ₁ hT K_ex1 h_ex1 S θ₀, ?_, ?_⟩
  · obtain ⟨L_lip, hL_lip⟩ := exists_lipschitzWith_peridynamicOpL2 hδ₀ hδ₁ K_ex1 h_ex1
    exact ⟨L_lip, hL_lip, fun hCFL ↦
      existsUnique_fullyDiscreteScheme N hNT hδ₀ hδ₁ hT K_ex1 h_ex1 hL_lip hCFL S θ₀_init⟩
  · intro u hdt_half hu
    obtain ⟨C₀, hC₀0, hstab⟩ :=
      fullyDiscrete_stability hδ₀ hδ₁ hT K_ex1 h_ex1 (S := S) (θ₀_init := θ₀_init)
    exact ⟨C₀, hC₀0, hstab hNT hdt_half hu⟩

end Papers.arxiv_2401_00171

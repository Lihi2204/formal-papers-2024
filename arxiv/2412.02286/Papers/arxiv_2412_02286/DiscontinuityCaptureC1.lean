module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02286.DiscontinuityCapture

import Mathlib.Analysis.Calculus.MeanValue

/-!
# $C^1$ and Lipschitz Discontinuity Capture Near Codimension-One Hypersurfaces

Formalization under standard Lean axioms of WENO-Shepard discontinuity-capture error estimates
under the $C^1$ (and local Lipschitz) branch regularity hypothesis
$f_1 \in \mathcal{C}^1(\overline{\Omega^+})$, $f_2 \in \mathcal{C}^1(\overline{\Omega^-})$,
without requiring $C^2$ regularity or Hessian bounds on either branch:

1. **First-order smoothness-indicator bounds**: on any ball $B(\mathbf{x}_i, c h)$ where $f$ is
   $L_1$-Lipschitz (in particular, $C^1$ with $\|Df\| \le L_1$), testing against the constant
   polynomial $p \equiv f(\mathbf{x}_i)$ yields $I_i \le L_1 c h$.
2. **$C^1$ / Lipschitz discontinuity-capture error bounds**: when $x_0$ lies at distance strictly
   greater than $2h$ from a $C^2$ hypersurface $\Gamma = \gamma^{-1}(0)$, a smooth-side witness
   node $x_{i_0} \in B(x_0, c h)$ satisfies $I_{i_0} \le L_1 c h$, giving cross-interface
   leakage $O(h^t)$ for any $t > 0$ under $\varepsilon \le C_\varepsilon h$, and linear $O(h)$
   total error whenever $t \ge 1$, $h \le 1$, and $\varepsilon \le C_\varepsilon h^2$.

## Main declarations

* **First-order smoothness-indicator bounds**:
  `Papers.arxiv_2412_02286.smoothnessIndicator_le_of_lipschitz`,
  `Papers.arxiv_2412_02286.smoothnessIndicator_le_of_contDiffOn_one`.
* **Error-bound abbreviations**:
  `Papers.arxiv_2412_02286.wenoPiecewiseErrorBoundC1`,
  `Papers.arxiv_2412_02286.wenoPiecewiseErrorLinearBoundC1`.
* **Witness-based $C^1$ and Lipschitz discontinuity capture**:
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_lipschitz_of_witness`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_of_witness`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_linear_of_witness`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_neg_of_witness`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_neg_linear_of_witness`.
* **Sharp $> 2h$ $C^2$-level-set and unisolvent-jump $C^1$ theorems**:
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_of_dist_gt_two_h`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_of_unisolvent_jump`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_linear_of_unisolvent_jump`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_neg_of_dist_gt_two_h`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_neg_linear_of_dist_gt_two_h`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_neg_of_unisolvent_jump`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_piecewise_error_c1_neg_linear_of_unisolvent_jump`.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v3`):
* Section 2.1, Property P1 (`\label{P1sm1d}`, first-order $C^1$ / Lipschitz bound):
  `smoothnessIndicator_le_of_lipschitz`, `smoothnessIndicator_le_of_contDiffOn_one`.
* Section 3, Theorem 3.3 (`\label{teo3new}`, lines 208–216, 223–229, 254, under the $C^1$ branch
  hypotheses $f_1 \in \mathcal{C}^1(\overline{\Omega^+})$ and
  $f_2 \in \mathcal{C}^1(\overline{\Omega^-})$):
  `wenoPiecewiseErrorBoundC1`, `wenoPiecewiseErrorLinearBoundC1`,
  `wenoShepardInterp_piecewise_error_lipschitz_of_witness`,
  `wenoShepardInterp_piecewise_error_c1_of_witness`,
  `wenoShepardInterp_piecewise_error_c1_linear_of_witness`,
  `wenoShepardInterp_piecewise_error_c1_neg_of_witness`,
  `wenoShepardInterp_piecewise_error_c1_neg_linear_of_witness`,
  `wenoShepardInterp_piecewise_error_c1_of_dist_gt_two_h`,
  `wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h`,
  `wenoShepardInterp_piecewise_error_c1_of_unisolvent_jump`,
  `wenoShepardInterp_piecewise_error_c1_linear_of_unisolvent_jump`,
  `wenoShepardInterp_piecewise_error_c1_neg_of_dist_gt_two_h`,
  `wenoShepardInterp_piecewise_error_c1_neg_linear_of_dist_gt_two_h`,
  `wenoShepardInterp_piecewise_error_c1_neg_of_unisolvent_jump`, and
  `wenoShepardInterp_piecewise_error_c1_neg_linear_of_unisolvent_jump`.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v3` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. Under $C^1$ branch
regularity alone, the smoothness indicator satisfies $I_{i_0} = O(h)$ rather than $O(h^2)$, so
the cross-interface leakage scales as $O(h^t)$ (yielding $O(h)$ accuracy for $t \ge 1$ and
$h \le 1$, together with distance $> 2h$ from $\Gamma$, a $C^2$ curvature bound on $\gamma$, and
$\varepsilon = O(h^2)$ scaling).
-/

@[expose] public section

namespace Papers.arxiv_2412_02286

/-! ### 1. First-Order Smoothness-Indicator Bounds -/

section SmoothnessBoundsC1

private lemma abs_sub_le_of_contDiffOn_one_ball {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r L₁ : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball x₀ r))
    (hf_df : ∀ y ∈ Metric.ball x₀ r, ‖fderiv ℝ f y‖ ≤ L₁) :
    0 ≤ L₁ ∧ ∀ y ∈ Metric.ball x₀ r, |f y - f x₀| ≤ L₁ * ‖y - x₀‖ := by
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans (hf_df x₀ (Metric.mem_ball_self hr))
  have hf_diff : DifferentiableOn ℝ f (Metric.ball x₀ r) := hf.differentiableOn one_ne_zero
  have hbound : ∀ z ∈ Metric.ball x₀ r,
      ‖fderivWithin ℝ f (Metric.ball x₀ r) z‖ ≤ L₁ := fun z hz ↦ by
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
    exact hf_df z hz
  refine ⟨hL₁, fun y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_ball x₀ r).norm_image_sub_le_of_norm_fderivWithin_le hf_diff hbound
      (Metric.mem_ball_self hr) hy

/-- **First-order smoothness-indicator bound for locally Lipschitz functions**: if `0 < c`,
`0 < h`, `0 ≤ L₁`, and `|f y - f (nodes i)| ≤ L₁ * ‖y - nodes i‖` for all
`y ∈ Metric.ball (nodes i) (c * h)`, then `smoothnessIndicator nodes (c * h) f i ≤ L₁ * c * h`. -/
theorem smoothnessIndicator_le_of_lipschitz {N n : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) {c h L₁ : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hL₁ : 0 ≤ L₁)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlip : ∀ y ∈ Metric.ball (nodes i) (c * h), |f y - f (nodes i)| ≤ L₁ * ‖y - nodes i‖) :
    smoothnessIndicator nodes (c * h) f i ≤ L₁ * c * h := by
  let S := stencil nodes (c * h) i
  have hS : S.Nonempty := Finset.card_pos.mp (card_stencil_pos nodes (mul_pos hc hh) i)
  let p : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ f (nodes i)
  have hp : p ∈ RadialBasis.euclideanPolySubspace n 1 :=
    RadialBasis.const_mem_euclideanPolySubspace n 1 (f (nodes i))
  rw [smoothnessIndicator_def]
  refine (smoothnessIndicatorOn_le_rms_sub hS f hp).trans ?_
  let B : ℝ := L₁ * c * h
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ y ∈ S, (f y - p y) ^ 2 ≤ B ^ 2 := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := (mem_stencil_iff nodes (c * h) i y).mp hy
    have hmem : nodes j ∈ Metric.ball (nodes i) (c * h) :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hj)
    have habs : |f (nodes j) - p (nodes j)| ≤ B := by
      calc |f (nodes j) - p (nodes j)|
          = |f (nodes j) - f (nodes i)| := rfl
        _ ≤ L₁ * ‖nodes j - nodes i‖ := hlip (nodes j) hmem
        _ ≤ L₁ * (c * h) := mul_le_mul_of_nonneg_left hj.le hL₁
        _ = B := by simp only [B]; ring
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum : (S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - p y) ^ 2 ≤ B ^ 2 := by
    have hm : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    calc (S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - p y) ^ 2
        ≤ (S.card : ℝ)⁻¹ * ∑ _y ∈ S, B ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hm.le)
      _ = B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hB)

/-- **First-order smoothness-indicator bound for $C^1$ functions**: if `0 < c`, `0 < h`, `f` is
$C^1$ on `Metric.ball (nodes i) (c * h)`, and `‖fderiv ℝ f y‖ ≤ L₁` for all
`y ∈ Metric.ball (nodes i) (c * h)`, then `smoothnessIndicator nodes (c * h) f i ≤ L₁ * c * h`. -/
theorem smoothnessIndicator_le_of_contDiffOn_one {N n : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) {c h L₁ : ℝ}
    (hc : 0 < c) (hh : 0 < h) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball (nodes i) (c * h)))
    (hf_df : ∀ y ∈ Metric.ball (nodes i) (c * h), ‖fderiv ℝ f y‖ ≤ L₁) :
    smoothnessIndicator nodes (c * h) f i ≤ L₁ * c * h := by
  obtain ⟨hL₁, hlip⟩ := abs_sub_le_of_contDiffOn_one_ball (mul_pos hc hh) hf hf_df
  exact smoothnessIndicator_le_of_lipschitz nodes i hc hh hL₁ hlip

end SmoothnessBoundsC1

/-! ### 2. $C^1$ and Lipschitz Discontinuity Capture Near a Hypersurface -/

section DiscontinuityCaptureC1

private lemma card_filter_norm_sub_lt_le_c1 {N n : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R q : ℝ} (hR : 0 ≤ R) (hq : 0 < q)
    (hq_sep : q ≤ Metric.separationRadius (Set.range nodes)) :
    ((Finset.univ.filter fun j : Fin N ↦ ‖nodes j - x₀‖ < R).card : ℝ) ≤
      (1 + R / q) ^ n := by
  classical
  let X : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image nodes
  have hX_coe : (X : Set (EuclideanSpace ℝ (Fin n))) = Set.range nodes := by simp [X]
  have hq_pos : 0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin n))) :=
    hX_coe ▸ hq.trans_le hq_sep
  have hle_filter : (Finset.univ.filter fun j : Fin N ↦ ‖nodes j - x₀‖ < R).card ≤
      (X.filter fun y ↦ y ∈ Metric.ball x₀ R).card := by
    refine Finset.card_le_card_of_injOn nodes (fun j hj ↦ ?_) hinj.injOn
    obtain ⟨-, hj_lt⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hj_lt)⟩
  have hcard_le : ((Finset.univ.filter fun j : Fin N ↦ ‖nodes j - x₀‖ < R).card : ℝ) ≤
      (1 + R / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin n)))) ^ n :=
    (Nat.cast_le.mpr hle_filter).trans
      (Metric.finset_card_filter_ball_le X hq_pos x₀ hR)
  have hdiv : R / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin n))) ≤ R / q :=
    div_le_div_of_nonneg_left hR hq (hX_coe ▸ hq_sep)
  exact hcard_le.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)

/-- Explicit $O(h) + O(h^t)$ error-bound statement for `wenoShepardInterp` on
`piecewiseJumpFunc γ f₁ f₂` under $C^1$ / Lipschitz branch regularity with parameter `L₁`. -/
abbrev wenoPiecewiseErrorBoundC1 {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (c h C₀ q₀ L₁ c_eps eps t I_min M_jump : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  let f := piecewiseJumpFunc γ f₁ f₂
  let ind := smoothnessIndicator nodes (c * h) f
  |f x₀ - wenoShepardInterp ω h nodes ind eps t f x₀| ≤
    L₁ * c * h +
      (1 + c / q₀) ^ (2 * n) *
        (ω 0 * (c_eps + L₁ * c) ^ t / (C₀ * I_min ^ t)) *
        M_jump * h ^ t

/-- Explicit linear $O(h)$ error-bound statement for `wenoShepardInterp` on
`piecewiseJumpFunc γ f₁ f₂` under $C^1$ / Lipschitz branch regularity when $t \ge 1$ and
$h \le 1$. -/
abbrev wenoPiecewiseErrorLinearBoundC1 {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (c h C₀ q₀ L₁ c_eps eps t I_min M_jump : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  let f := piecewiseJumpFunc γ f₁ f₂
  let ind := smoothnessIndicator nodes (c * h) f
  |f x₀ - wenoShepardInterp ω h nodes ind eps t f x₀| ≤
    (L₁ * c +
      (1 + c / q₀) ^ (2 * n) *
        (ω 0 * (c_eps + L₁ * c) ^ t / (C₀ * I_min ^ t)) *
        M_jump) * h

/-- **Discontinuity capture (Lipschitz witness and $O(h) + O(h^t)$ bound)**: near a hypersurface
$\Gamma = \gamma^{-1}(0)$, if `x₀` lies in $\{z \mid 0 \le \gamma(z)\}$ and there is an active
smooth-region node `nodes i₀` within distance `(c - eps₀) * h` whose `c * h`-ball lies in
$\{z \mid 0 \le \gamma(z)\}$ where `f₁` is `L₁`-Lipschitz relative to `nodes i₀`, while every
active jump-side node has smoothness indicator at least `I_min > 0` and jump amplitude at most
`M_jump`, then $|\tilde{f}(x_0) - \mathcal{I}_{\mathrm{WENO-S}}(x_0)| \le L_1 c h +
C_{\mathrm{jump}} h^t$ whenever `eps ≤ c_eps * h`. -/
theorem wenoShepardInterp_piecewise_error_lipschitz_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ c_eps eps t I_min M_jump : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 0 ≤ γ x₀)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | 0 ≤ γ z} ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), |f₁ y - f₁ (nodes i₀)| ≤ L₁ * ‖y - nodes i₀‖)
    (hL₁ : 0 ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h) :
    wenoPiecewiseErrorBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₁ c_eps eps t I_min M_jump x₀ := by
  unfold wenoPiecewiseErrorBoundC1
  classical
  dsimp only
  set f : EuclideanSpace ℝ (Fin n) → ℝ := piecewiseJumpFunc γ f₁ f₂
  set ind : Fin N → ℝ := smoothnessIndicator nodes (c * h) f
  obtain ⟨i₀, hi₀_dist, hi₀_ball, hi₀_lip⟩ := h_witness
  have hch_pos : 0 < c * h := mul_pos hc hh
  have hc_eps_nn : 0 ≤ c_eps := nonneg_of_mul_nonneg_left (heps.le.trans heps_le) hh
  have hind_i₀_le : ind i₀ ≤ L₁ * c * h := by
    have hcongr : ind i₀ = smoothnessIndicator nodes (c * h) f₁ i₀ :=
      smoothnessIndicator_congr_ball nodes (c * h) i₀
        fun y hy ↦ piecewiseJumpFunc_of_nonneg f₁ f₂ (hi₀_ball hy)
    rw [hcongr]
    exact smoothnessIndicator_le_of_lipschitz nodes i₀ hc hh hL₁ hi₀_lip
  have hind_nn : ∀ j : Fin N, 0 ≤ ind j := fun j ↦ smoothnessIndicator_nonneg nodes (c * h) f j
  have heps_ind_pos : ∀ j : Fin N, 0 < eps + ind j := fun j ↦ by linarith [hind_nn j]
  have hrpow_i₀ : (eps + ind i₀) ^ t ≤ (c_eps + L₁ * c) ^ t * h ^ t := by
    have hbase : 0 ≤ c_eps + L₁ * c := by positivity
    have h1 : (eps + ind i₀) ^ t ≤ ((c_eps + L₁ * c) * h) ^ t :=
      Real.rpow_le_rpow (heps_ind_pos i₀).le (by linarith) ht.le
    rw [Real.mul_rpow hbase hh.le] at h1
    exact h1
  have hω_i₀ : C₀ ≤ shiftedWeight ω h (nodes i₀) x₀ := by
    rw [shiftedWeight_def]
    exact hω_C₀.trans (hω_anti (div_nonneg (norm_nonneg _) hh.le) (sub_nonneg.mpr hε₀_le)
      ((div_le_iff₀ hh).mpr hi₀_dist))
  have hω_le_zero : ∀ j : Fin N, shiftedWeight ω h (nodes j) x₀ ≤ ω 0 := fun j ↦ by
    rw [shiftedWeight_def]
    exact hω_anti le_rfl (div_nonneg (norm_nonneg _) hh.le) (div_nonneg (norm_nonneg _) hh.le)
  let A : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ‖nodes j - x₀‖ < c * h
  have hω_eq_zero_of_notMem : ∀ j : Fin N, j ∉ A → shiftedWeight ω h (nodes j) x₀ = 0 := by
    intro j hj
    rw [Finset.mem_filter, not_and, not_lt] at hj
    rw [shiftedWeight_def]
    exact hω_supp _ ((le_div_iff₀ hh).mpr (hj (Finset.mem_univ j)))
  have hcard_A : (A.card : ℝ) ≤ (1 + c / q₀) ^ n := by
    have hle := card_filter_norm_sub_lt_le_c1 nodes hinj x₀ hch_pos.le (mul_pos hq₀ hh) hq₀_sep
    rwa [mul_div_mul_right c q₀ hh.ne'] at hle
  have hsum_shifted_pos : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x₀ :=
    lt_of_lt_of_le (hC₀.trans_le hω_i₀) (Finset.single_le_sum
      (fun j _ ↦ shiftedWeight_nonneg hω_nonneg h (nodes j) x₀) (Finset.mem_univ i₀))
  have hsum_unnorm_pos : 0 < ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x₀ :=
    sum_wenoUnnormWeight_pos hω_nonneg h nodes t x₀ hsum_shifted_pos heps_ind_pos
  have hweno_nonneg : ∀ i : Fin N, 0 ≤ wenoWeight ω h nodes ind eps t i x₀ := fun i ↦
    wenoWeight_nonneg hω_nonneg h nodes t (fun j ↦ (heps_ind_pos j).le) i x₀
  have hweno_jump_le : ∀ i ∈ A, γ (nodes i) < 0 →
      wenoWeight ω h nodes ind eps t i x₀ ≤
        (ω 0 * (c_eps + L₁ * c) ^ t / (C₀ * I_min ^ t)) * h ^ t := by
    intro i hi hγi
    obtain ⟨hI_le, _⟩ := h_jump i (Finset.mem_filter.mp hi).2.le hγi
    have hrpow_i : I_min ^ t ≤ (eps + ind i) ^ t :=
      Real.rpow_le_rpow hI_min.le (by linarith) ht.le
    have hden_i₀_pos : 0 < (eps + ind i₀) ^ t := Real.rpow_pos_of_pos (heps_ind_pos i₀) t
    have hunnorm_i₀_pos : 0 < wenoUnnormWeight ω h nodes ind eps t i₀ x₀ := by
      rw [wenoUnnormWeight_def, linearShepardWeight_def]
      exact div_pos (div_pos (hC₀.trans_le hω_i₀) hsum_shifted_pos) hden_i₀_pos
    have hdiv_sum : wenoWeight ω h nodes ind eps t i x₀ ≤
        wenoUnnormWeight ω h nodes ind eps t i x₀ / wenoUnnormWeight ω h nodes ind eps t i₀ x₀ := by
      rw [wenoWeight_def]
      exact div_le_div_of_nonneg_left
        (wenoUnnormWeight_nonneg hω_nonneg h nodes t (heps_ind_pos i).le x₀) hunnorm_i₀_pos
        (Finset.single_le_sum
          (fun j _ ↦ wenoUnnormWeight_nonneg hω_nonneg h nodes t (heps_ind_pos j).le x₀)
          (Finset.mem_univ i₀))
    have hratio_eq : wenoUnnormWeight ω h nodes ind eps t i x₀ /
        wenoUnnormWeight ω h nodes ind eps t i₀ x₀ =
        (shiftedWeight ω h (nodes i) x₀ / shiftedWeight ω h (nodes i₀) x₀) *
          ((eps + ind i₀) ^ t / (eps + ind i) ^ t) := by
      rw [wenoUnnormWeight_def, wenoUnnormWeight_def,
        linearShepardWeight_def, linearShepardWeight_def]
      have hS_ne : (∑ j : Fin N, shiftedWeight ω h (nodes j) x₀) ≠ 0 := hsum_shifted_pos.ne'
      have hωi₀_ne : shiftedWeight ω h (nodes i₀) x₀ ≠ 0 := (hC₀.trans_le hω_i₀).ne'
      field_simp
    have hbase : 0 ≤ c_eps + L₁ * c := by positivity
    have hnum_nn : 0 ≤ (c_eps + L₁ * c) ^ t * h ^ t :=
      mul_nonneg (Real.rpow_nonneg hbase t) (Real.rpow_nonneg hh.le _)
    have hmul := mul_le_mul
      (div_le_div₀ (hω_nonneg 0) (hω_le_zero i) hC₀ hω_i₀)
      (div_le_div₀ hnum_nn hrpow_i₀ (Real.rpow_pos_of_pos hI_min t) hrpow_i)
      (div_nonneg (Real.rpow_nonneg (heps_ind_pos i₀).le t)
        (Real.rpow_nonneg (heps_ind_pos i).le t))
      (div_nonneg (hω_nonneg 0) hC₀.le)
    refine hdiv_sum.trans (hratio_eq ▸ hmul.trans_eq ?_)
    ring
  have herr_eq : |f x₀ - wenoShepardInterp ω h nodes ind eps t f x₀| =
      |∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀ * (f (nodes i) - f x₀)| := by
    rw [abs_sub_comm, wenoShepardInterp_sub_eq_sum ω h nodes ind eps t f x₀ hsum_unnorm_pos]
  rw [herr_eq]
  have habs_sum : |∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀ * (f (nodes i) - f x₀)| ≤
      ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hweno_nonneg i), abs_sub_comm]
  let S_pos : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ 0 ≤ γ (nodes i)
  let S_neg : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ γ (nodes i) < 0
  have hsplit_sum :
      (∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|) =
        (∑ i ∈ S_pos, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|) +
          (∑ i ∈ S_neg, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|) := by
    have hdisj : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by linarith
    have hunion : S_pos ∪ S_neg = Finset.univ := by ext i; simp [S_pos, S_neg, le_or_gt]
    rw [← hunion, Finset.sum_union hdisj]
  have hpos_bound :
      (∑ i ∈ S_pos, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|) ≤ L₁ * c * h := by
    have hterm : ∀ i ∈ S_pos,
        wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)| ≤
          wenoWeight ω h nodes ind eps t i x₀ * (L₁ * c * h) := by
      intro i hi
      have hγi : 0 ≤ γ (nodes i) := (Finset.mem_filter.mp hi).2
      by_cases hiA : i ∈ A
      · have hi_ball : nodes i ∈ Metric.ball x₀ (c * h) :=
          Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (Finset.mem_filter.mp hiA).2)
        have hf_eq : |f x₀ - f (nodes i)| = |f₁ (nodes i) - f₁ x₀| := by
          simp only [f, piecewiseJumpFunc_of_nonneg f₁ f₂ hx₀,
            piecewiseJumpFunc_of_nonneg f₁ f₂ hγi, abs_sub_comm]
        have hlip_i : |f x₀ - f (nodes i)| ≤ L₁ * c * h := by
          rw [hf_eq]
          exact (hf₁_lip (nodes i) hi_ball hγi).trans
            ((mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hiA).2.le hL₁).trans_eq (by ring))
        exact mul_le_mul_of_nonneg_left hlip_i (hweno_nonneg i)
      · simp [wenoWeight_eq_zero_of_shiftedWeight_eq_zero ω h nodes ind eps t i x₀
          (hω_eq_zero_of_notMem i hiA)]
    calc
      (∑ i ∈ S_pos, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|)
          ≤ ∑ i ∈ S_pos, wenoWeight ω h nodes ind eps t i x₀ * (L₁ * c * h) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀ * (L₁ * c * h) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hweno_nonneg i) (by positivity)
      _ = (∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀) * (L₁ * c * h) :=
        (Finset.sum_mul _ _ _).symm
      _ = L₁ * c * h := by
        rw [sum_wenoWeight_eq_one ω h nodes ind eps t x₀ hsum_unnorm_pos, one_mul]
  let K_jump : ℝ :=
    (ω 0 * (c_eps + L₁ * c) ^ t / (C₀ * I_min ^ t)) * M_jump * h ^ t
  have hK_jump_nn : 0 ≤ K_jump := by
    have hω0_nn : 0 ≤ ω 0 := hω_nonneg 0
    have hI_pos : 0 < I_min ^ t := Real.rpow_pos_of_pos hI_min t
    have hbase : 0 ≤ c_eps + L₁ * c := by positivity
    positivity
  have hneg_bound :
      (∑ i ∈ S_neg, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|) ≤
        (1 + c / q₀) ^ (2 * n) * K_jump := by
    have hterm : ∀ i ∈ S_neg,
        wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)| ≤
          if i ∈ A then K_jump else 0 := by
      intro i hi
      have hγi : γ (nodes i) < 0 := (Finset.mem_filter.mp hi).2
      split_ifs with hiA
      · obtain ⟨_, hM_le⟩ := h_jump i (Finset.mem_filter.mp hiA).2.le hγi
        have hf_eq : |f x₀ - f (nodes i)| = |f₁ x₀ - f₂ (nodes i)| := by
          simp only [f, piecewiseJumpFunc_of_nonneg f₁ f₂ hx₀,
            piecewiseJumpFunc_of_neg f₁ f₂ hγi]
        have hmul := mul_le_mul (hweno_jump_le i hiA hγi) (hf_eq ▸ hM_le) (abs_nonneg _) (by
          have hω0_nn : 0 ≤ ω 0 := hω_nonneg 0
          have hI_pos : 0 < I_min ^ t := Real.rpow_pos_of_pos hI_min t
          have hbase : 0 ≤ c_eps + L₁ * c := by positivity
          positivity)
        refine hmul.trans_eq ?_
        simp only [K_jump]; ring
      · simp [wenoWeight_eq_zero_of_shiftedWeight_eq_zero ω h nodes ind eps t i x₀
          (hω_eq_zero_of_notMem i hiA)]
    have hsum_ite : (∑ i ∈ S_neg, (if i ∈ A then K_jump else 0)) ≤ (A.card : ℝ) * K_jump := by
      calc (∑ i ∈ S_neg, (if i ∈ A then K_jump else 0))
          ≤ ∑ i : Fin N, (if i ∈ A then K_jump else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
              split_ifs <;> [exact hK_jump_nn; exact le_rfl]
        _ = (A.card : ℝ) * K_jump := by
            rw [← Finset.sum_filter]; simp [Finset.sum_const, nsmul_eq_mul]
    have h1cq : 1 ≤ 1 + c / q₀ := by linarith [div_nonneg hc.le hq₀.le]
    have hcard_le2 : (A.card : ℝ) ≤ (1 + c / q₀) ^ (2 * n) :=
      hcard_A.trans (pow_le_pow_right₀ h1cq (by omega))
    exact (Finset.sum_le_sum hterm).trans
      (hsum_ite.trans (mul_le_mul_of_nonneg_right hcard_le2 hK_jump_nn))
  have htotal : (∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|) ≤
      L₁ * c * h + (1 + c / q₀) ^ (2 * n) * K_jump := by
    rw [hsplit_sum]; exact add_le_add hpos_bound hneg_bound
  refine habs_sum.trans (htotal.trans_eq ?_)
  simp only [K_jump]; ring

/-- **Discontinuity capture ($C^1$ witness and $O(h) + O(h^t)$ bound)**: near a hypersurface
$\Gamma = \gamma^{-1}(0)$, if `x₀` lies in $\{z \mid 0 \le \gamma(z)\}$ and there is an active
smooth-region node `nodes i₀` within distance `(c - eps₀) * h` whose `c * h`-ball lies in
$\{z \mid 0 \le \gamma(z)\}$ where `f₁` is $C^1$ with gradient norm bounded by `L₁`, while every
active jump-side node has smoothness indicator at least `I_min > 0` and jump amplitude at most
`M_jump`, then `wenoPiecewiseErrorBoundC1` holds whenever `0 < t` and `eps ≤ c_eps * h`. -/
theorem wenoShepardInterp_piecewise_error_c1_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ c_eps eps t I_min M_jump : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 0 ≤ γ x₀)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | 0 ≤ γ z} ∧
      ContDiffOn ℝ 1 f₁ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖fderiv ℝ f₁ y‖ ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h) :
    wenoPiecewiseErrorBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₁ c_eps eps t I_min M_jump x₀ := by
  obtain ⟨i₀, hi₀_dist, hi₀_ball, hf₁_cd, hf₁_df⟩ := h_witness
  obtain ⟨hL₁, hi₀_lip⟩ := abs_sub_le_of_contDiffOn_one_ball (mul_pos hc hh) hf₁_cd hf₁_df
  exact wenoShepardInterp_piecewise_error_lipschitz_of_witness γ f₁ f₂ ω nodes hinj
    hc hh hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀ hx₀
    ⟨i₀, hi₀_dist, hi₀_ball, hi₀_lip⟩ hL₁ hf₁_lip hI_min hM_jump h_jump ht heps heps_le

/-- **Discontinuity capture ($C^1$ witness and linear $O(h)$ bound for $t \ge 1$ and $h \le 1$)**:
under the hypotheses of `wenoShepardInterp_piecewise_error_c1_of_witness`, if `1 ≤ t`, `h ≤ 1`,
and `eps ≤ c_eps * h ^ 2`, then `h ^ t ≤ h` and `wenoPiecewiseErrorLinearBoundC1` holds. -/
theorem wenoShepardInterp_piecewise_error_c1_linear_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ c_eps eps t I_min M_jump : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hh_le : h ≤ 1) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 0 ≤ γ x₀)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | 0 ≤ γ z} ∧
      ContDiffOn ℝ 1 f₁ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖fderiv ℝ f₁ y‖ ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 1 ≤ t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    wenoPiecewiseErrorLinearBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₁ c_eps eps t I_min M_jump x₀ := by
  have hc_eps_nn : 0 ≤ c_eps := nonneg_of_mul_nonneg_left (heps.le.trans heps_le) (sq_pos_of_pos hh)
  have heps_h : eps ≤ c_eps * h :=
    heps_le.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hh, hh_le]) hc_eps_nn)
  have hbase_err := wenoShepardInterp_piecewise_error_c1_of_witness γ f₁ f₂ ω nodes hinj
    hc hh hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀ hx₀ h_witness hf₁_lip
    hI_min hM_jump h_jump (zero_lt_one.trans_le ht) heps heps_h
  obtain ⟨i₀, -, -, -, hf₁_df⟩ := h_witness
  have hL₁_nn : 0 ≤ L₁ :=
    (norm_nonneg _).trans (hf₁_df (nodes i₀) (Metric.mem_ball_self (mul_pos hc hh)))
  have hrpow_le : h ^ t ≤ h :=
    (Real.rpow_le_rpow_of_exponent_ge hh hh_le ht).trans_eq (Real.rpow_one h)
  have hcoef_nn : 0 ≤
      (1 + c / q₀) ^ (2 * n) *
        (ω 0 * (c_eps + L₁ * c) ^ t / (C₀ * I_min ^ t)) * M_jump := by
    have hω0_nn : 0 ≤ ω 0 := hω_nonneg 0
    have hI_pos : 0 < I_min ^ t := Real.rpow_pos_of_pos hI_min t
    have hbase : 0 ≤ c_eps + L₁ * c := by positivity
    positivity
  change _ ≤ _
  refine hbase_err.trans (le_of_le_of_eq
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow_le hcoef_nn)) ?_)
  ring

/-- Symmetric negative-side counterpart to `wenoShepardInterp_piecewise_error_c1_of_witness` for
`γ x₀ < 0`. -/
theorem wenoShepardInterp_piecewise_error_c1_neg_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ c_eps eps t I_min M_jump : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : γ x₀ < 0)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | γ z < 0} ∧
      ContDiffOn ℝ 1 f₂ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖fderiv ℝ f₂ y‖ ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h) :
    wenoPiecewiseErrorBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₂ c_eps eps t I_min M_jump x₀ := by
  classical
  let γ' : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ if γ z = 0 then -1 else -γ z
  have hγ'_iff : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ γ' z ↔ γ z < 0 := fun z ↦ by
    dsimp [γ']
    split_ifs with hz
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h
      · exact lt_of_le_of_ne (neg_nonneg.mp h) hz
      · exact neg_nonneg.mpr h.le
  have hf_eq : piecewiseJumpFunc γ' f₂ f₁ = piecewiseJumpFunc γ f₁ f₂ := by
    ext z
    by_cases hz : γ z < 0
    · rw [piecewiseJumpFunc_of_neg f₁ f₂ hz,
        piecewiseJumpFunc_of_nonneg f₂ f₁ ((hγ'_iff z).mpr hz)]
    · have hz_nn : 0 ≤ γ z := not_lt.mp hz
      have hz'_neg : γ' z < 0 := not_le.mp fun h ↦ hz ((hγ'_iff z).mp h)
      rw [piecewiseJumpFunc_of_nonneg f₁ f₂ hz_nn, piecewiseJumpFunc_of_neg f₂ f₁ hz'_neg]
  have hx₀' : 0 ≤ γ' x₀ := (hγ'_iff x₀).mpr hx₀
  have h_witness' : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | 0 ≤ γ' z} ∧
      ContDiffOn ℝ 1 f₂ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖fderiv ℝ f₂ y‖ ≤ L₂ := by
    obtain ⟨i₀, h1, h2, h3, h4⟩ := h_witness
    exact ⟨i₀, h1, fun z hz ↦ (hγ'_iff z).mpr (h2 hz), h3, h4⟩
  have hf₂_lip' : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ' y → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖ :=
    fun y hy hy' ↦ hf₂_lip y hy ((hγ'_iff y).mp hy')
  have h_jump' : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ' (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ' f₂ f₁) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump := by
    intro i hi hγ'i
    rw [hf_eq]
    exact h_jump i hi (not_lt.mp fun hlt ↦ (not_le.mpr hγ'i) ((hγ'_iff (nodes i)).mpr hlt))
  have hres := wenoShepardInterp_piecewise_error_c1_of_witness γ' f₂ f₁ ω nodes hinj
    hc hh hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hx₀' h_witness' hf₂_lip' hI_min hM_jump h_jump' ht heps heps_le
  simpa only [wenoPiecewiseErrorBoundC1, hf_eq] using hres

/-- Symmetric negative-side linear $O(h)$ counterpart to
`wenoShepardInterp_piecewise_error_c1_linear_of_witness` for `γ x₀ < 0` when `1 ≤ t`, `h ≤ 1`,
and `eps ≤ c_eps * h ^ 2`. -/
theorem wenoShepardInterp_piecewise_error_c1_neg_linear_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ c_eps eps t I_min M_jump : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hh_le : h ≤ 1) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : γ x₀ < 0)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | γ z < 0} ∧
      ContDiffOn ℝ 1 f₂ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖fderiv ℝ f₂ y‖ ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 1 ≤ t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    wenoPiecewiseErrorLinearBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₂ c_eps eps t I_min M_jump x₀ := by
  have hc_eps_nn : 0 ≤ c_eps := nonneg_of_mul_nonneg_left (heps.le.trans heps_le) (sq_pos_of_pos hh)
  have heps_h : eps ≤ c_eps * h :=
    heps_le.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hh, hh_le]) hc_eps_nn)
  have hbase_err := wenoShepardInterp_piecewise_error_c1_neg_of_witness γ f₁ f₂ ω nodes hinj
    hc hh hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀ hx₀ h_witness hf₂_lip
    hI_min hM_jump h_jump (zero_lt_one.trans_le ht) heps heps_h
  obtain ⟨i₀, -, -, -, hf₂_df⟩ := h_witness
  have hL₂_nn : 0 ≤ L₂ :=
    (norm_nonneg _).trans (hf₂_df (nodes i₀) (Metric.mem_ball_self (mul_pos hc hh)))
  have hrpow_le : h ^ t ≤ h :=
    (Real.rpow_le_rpow_of_exponent_ge hh hh_le ht).trans_eq (Real.rpow_one h)
  have hcoef_nn : 0 ≤
      (1 + c / q₀) ^ (2 * n) *
        (ω 0 * (c_eps + L₂ * c) ^ t / (C₀ * I_min ^ t)) * M_jump := by
    have hω0_nn : 0 ≤ ω 0 := hω_nonneg 0
    have hI_pos : 0 < I_min ^ t := Real.rpow_pos_of_pos hI_min t
    have hbase : 0 ≤ c_eps + L₂ * c := by positivity
    positivity
  change _ ≤ _
  refine hbase_err.trans (le_of_le_of_eq
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow_le hcoef_nn)) ?_)
  ring

/-! ### 3. Sharp $> 2h$ $C^2$-Level-Set and Unisolvent-Jump $C^1$ Theorems -/

private lemma exists_smooth_c1_witness_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h eps₀ L₁ m₁ M_γ : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₁_cd : ContDiffOn ℝ 1 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_df : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖fderivWithin ℝ f₁ {z ∈ Ω | 0 ≤ γ z} y‖ ≤ L₁) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | 0 ≤ γ z} ∧
      ContDiffOn ℝ 1 f₁ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖fderiv ℝ f₁ y‖ ≤ L₁ := by
  obtain ⟨hu_norm, hball_γ⟩ := exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h hγ hz₀_mem
    hz₀_min hx₀ hc hh_pos hε₀_pos hε₀_le hx₀_dist hm₁ hm₁_le hM_γ h_curv
  obtain ⟨i₀, hi₀_dist, hi₀_ball⟩ := exists_node_in_smooth_region_of_dist_gt_two_h hΩ_bdd γ nodes
    hc hh hh_pos hε₀_le hu_norm fun z hz ↦ ⟨h_ball_Ω hz, (hball_γ hz).le⟩
  refine ⟨i₀, hi₀_dist, fun z hz ↦ (hi₀_ball hz).2, hf₁_cd.mono hi₀_ball, fun y hy ↦ ?_⟩
  have hnhds : {z ∈ Ω | 0 ≤ γ z} ∈ nhds y :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) hi₀_ball
  rw [← fderivWithin_of_mem_nhds hnhds]
  exact hf₁_df y (hi₀_ball hy)

private lemma exists_neg_c1_witness_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    {c h eps₀ L₂ m₁ M_γ : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : γ x₀ < 0) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₂_cd : ContDiffOn ℝ 1 f₂ {z ∈ Ω | γ z < 0})
    (hf₂_df : ∀ y ∈ {z ∈ Ω | γ z < 0}, ‖fderivWithin ℝ f₂ {z ∈ Ω | γ z < 0} y‖ ≤ L₂) :
    ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | γ z < 0} ∧
      ContDiffOn ℝ 1 f₂ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖fderiv ℝ f₂ y‖ ≤ L₂ := by
  obtain ⟨hu_norm, hball_neg⟩ := exists_normal_ball_neg_of_c2_levelSet_of_dist_gt_two_h hγ
    hz₀_mem hz₀_min hx₀ hc hh_pos hε₀_pos hε₀_le hx₀_dist hm₁ hm₁_le hM_γ h_curv
  obtain ⟨i₀, hi₀_dist, hi₀_ball⟩ := exists_node_in_neg_region_of_dist_gt_two_h hΩ_bdd γ nodes
    hc hh hh_pos hε₀_le hu_norm fun z hz ↦ ⟨h_ball_Ω hz, hball_neg hz⟩
  refine ⟨i₀, hi₀_dist, fun z hz ↦ (hi₀_ball hz).2, hf₂_cd.mono hi₀_ball, fun y hy ↦ ?_⟩
  have hnhds : {z ∈ Ω | γ z < 0} ∈ nhds y :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) hi₀_ball
  rw [← fderivWithin_of_mem_nhds hnhds]
  exact hf₂_df y (hi₀_ball hy)

private lemma unisolvent_jump_reduction_pos_c1 {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h q₀ σ₀ M₁ Δ M_jump : ℝ}
    (hc : 2 ≤ c) (hh_pos : 0 < h) (hσ : 0 < σ₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (h_unisolvent_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      (∃ τ : Finset (EuclideanSpace ℝ (Fin n)),
        τ ⊆ stencil nodes (c * h) i ∧
        τ.card = (n + 1).choose 1 ∧
        σ₀ ≤ (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
          ((n + 1).choose 1 - 1) ∧
        (∀ z ∈ τ, 0 ≤ γ z) ∧
        (∀ z ∈ τ, |f₁ z - f₁ (nodes i)| ≤ M₁ * (c * h))) ∧
      Δ ≤ |f₁ (nodes i) - f₂ (nodes i)| ∧
      |f₁ x₀ - f₂ (nodes i)| ≤ M_jump) :
    ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n) ≤
          smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump := by
  intro i hi hγi
  obtain ⟨⟨τ, hτS, hcard, hmin, hτ_nonneg, hf₁_osc⟩, hΔ_le, hM_le⟩ :=
    h_unisolvent_jump i hi hγi
  have hy₀S : nodes i ∈ stencil nodes (c * h) i :=
    self_mem_stencil nodes (mul_pos (by linarith) hh_pos) i
  have hf_τ : ∀ z ∈ τ, piecewiseJumpFunc γ f₁ f₂ z = f₁ z := fun z hz ↦
    piecewiseJumpFunc_of_nonneg f₁ f₂ (hτ_nonneg z hz)
  have hf_y₀ : piecewiseJumpFunc γ f₁ f₂ (nodes i) = f₂ (nodes i) :=
    piecewiseJumpFunc_of_neg f₁ f₂ hγi
  exact ⟨smoothnessIndicator_ge_of_unisolvent_jump B nodes hinj i hh_pos hσ hq₀ hq₀_sep
    hτS hcard hmin hy₀S hf_τ hf₁_osc hf_y₀ hΔ_le hsmall, hM_le⟩

private lemma unisolvent_jump_reduction_neg_c1 {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h q₀ σ₀ M₁ Δ M_jump : ℝ}
    (hc : 2 ≤ c) (hh_pos : 0 < h) (hσ : 0 < σ₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (h_unisolvent_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      (∃ τ : Finset (EuclideanSpace ℝ (Fin n)),
        τ ⊆ stencil nodes (c * h) i ∧
        τ.card = (n + 1).choose 1 ∧
        σ₀ ≤ (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
          ((n + 1).choose 1 - 1) ∧
        (∀ z ∈ τ, γ z < 0) ∧
        (∀ z ∈ τ, |f₂ z - f₂ (nodes i)| ≤ M₁ * (c * h))) ∧
      Δ ≤ |f₂ (nodes i) - f₁ (nodes i)| ∧
      |f₂ x₀ - f₁ (nodes i)| ≤ M_jump) :
    ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n) ≤
          smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump := by
  intro i hi hγi
  obtain ⟨⟨τ, hτS, hcard, hmin, hτ_neg, hf₂_osc⟩, hΔ_le, hM_le⟩ :=
    h_unisolvent_jump i hi hγi
  have hy₀S : nodes i ∈ stencil nodes (c * h) i :=
    self_mem_stencil nodes (mul_pos (by linarith) hh_pos) i
  have hf_τ : ∀ z ∈ τ, piecewiseJumpFunc γ f₁ f₂ z = f₂ z := fun z hz ↦
    piecewiseJumpFunc_of_neg f₁ f₂ (hτ_neg z hz)
  have hf_y₀ : piecewiseJumpFunc γ f₁ f₂ (nodes i) = f₁ (nodes i) :=
    piecewiseJumpFunc_of_nonneg f₁ f₂ hγi
  exact ⟨smoothnessIndicator_ge_of_unisolvent_jump B nodes hinj i hh_pos hσ hq₀ hq₀_sep
    hτS hcard hmin hy₀S hf_τ hf₂_osc hf_y₀ hΔ_le hsmall, hM_le⟩

private lemma unisolvent_I_min_pos {n : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    {c q₀ σ₀ Δ : ℝ} (hc : 0 < c) (hq₀ : 0 < q₀) (hσ : 0 < σ₀) (hΔ : 0 < Δ) :
    0 < Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n) := by
  have hΛ_nn : 0 ≤ Shepard.lebesgueBound B c σ₀ := Shepard.lebesgueBound_nonneg B c hσ.le
  have h1 : 0 < 1 + Shepard.lebesgueBound B c σ₀ := by linarith
  have h2 : 0 < (1 + c / q₀) ^ n := pow_pos (by positivity) n
  positivity

/-- **Discontinuity capture ($C^1$ branch, $> 2h$ distance, and $O(h) + O(h^t)$ bound)**: near a
$C^2$ hypersurface $\Gamma = \gamma^{-1}(0)$, if `x₀` lies in $\{z \mid 0 < \gamma(z)\}$ at
distance at least `(2 + 2 * eps₀) * h` from a closest point `z₀ ∈ Γ`, `f₁` is $C^1$ on
`{z ∈ Ω | 0 ≤ γ z}` with `‖fderivWithin ℝ f₁ {z ∈ Ω | 0 ≤ γ z} y‖ ≤ L₁`, and active jump-side
nodes have smoothness indicator at least `I_min > 0`, then `wenoPiecewiseErrorBoundC1` holds for
`0 < t` and `eps ≤ c_eps * h`. -/
theorem wenoShepardInterp_piecewise_error_c1_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ m₁ M_γ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₁_cd : ContDiffOn ℝ 1 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_df : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖fderivWithin ℝ f₁ {z ∈ Ω | 0 ≤ γ z} y‖ ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h) :
    wenoPiecewiseErrorBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₁ c_eps eps t I_min M_jump x₀ := by
  have h_witness := exists_smooth_c1_witness_of_dist_gt_two_h hΩ_bdd γ f₁ hγ nodes hc hh hh_pos
    hε₀_pos hε₀_le hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₁_cd hf₁_df
  exact wenoShepardInterp_piecewise_error_c1_of_witness γ f₁ f₂ ω nodes hinj
    (by linarith) hh_pos (hε₀_le.trans (by linarith)) hC₀ hq₀ hq₀_sep
    hω_nonneg hω_anti hω_supp hω_C₀ hx₀.le h_witness hf₁_lip hI_min hM_jump h_jump ht heps heps_le

/-- **Discontinuity capture ($C^1$ branch, $> 2h$ distance, and linear $O(h)$ accuracy for
$t \ge 1$ and $h \le 1$)**: under the hypotheses of
`wenoShepardInterp_piecewise_error_c1_of_dist_gt_two_h`, if `1 ≤ t`, `h ≤ 1`, and
`eps ≤ c_eps * h ^ 2`, then `wenoPiecewiseErrorLinearBoundC1` holds. -/
theorem wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ m₁ M_γ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hh_le : h ≤ 1) (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₁_cd : ContDiffOn ℝ 1 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_df : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖fderivWithin ℝ f₁ {z ∈ Ω | 0 ≤ γ z} y‖ ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 1 ≤ t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    wenoPiecewiseErrorLinearBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₁ c_eps eps t I_min M_jump x₀ := by
  have h_witness := exists_smooth_c1_witness_of_dist_gt_two_h hΩ_bdd γ f₁ hγ nodes hc hh hh_pos
    hε₀_pos hε₀_le hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₁_cd hf₁_df
  exact wenoShepardInterp_piecewise_error_c1_linear_of_witness γ f₁ f₂ ω nodes hinj
    (by linarith) hh_pos hh_le (hε₀_le.trans (by linarith)) hC₀ hq₀ hq₀_sep
    hω_nonneg hω_anti hω_supp hω_C₀ hx₀.le h_witness hf₁_lip hI_min hM_jump h_jump ht heps heps_le

/-- **Discontinuity capture ($C^1$ branch, unisolvent jump-stencil formulation, $O(h) + O(h^t)$
bound)**: when `x₀ ∈ {z | 0 < γ z}` lies at distance at least `(2 + 2 * eps₀) * h` from
$\Gamma = \gamma^{-1}(0)$, `f₁` is $C^1$ on `{z ∈ Ω | 0 ≤ γ z}`, and every active jump-side node
admits a $\Pi_1(\mathbb{R}^n)$-unisolvent smooth sub-stencil `τ` inside `stencil nodes (c * h) i`,
the jump-stencil indicator lower bound yields `wenoPiecewiseErrorBoundC1` non-vacuously. -/
theorem wenoShepardInterp_piecewise_error_c1_of_unisolvent_jump {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ m₁ M_γ σ₀ M₁ Δ M_jump c_eps eps t : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₁_cd : ContDiffOn ℝ 1 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_df : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖fderivWithin ℝ f₁ {z ∈ Ω | 0 ≤ γ z} y‖ ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hσ : 0 < σ₀) (hΔ_pos : 0 < Δ) (hM_jump : 0 ≤ M_jump)
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2)
    (h_unisolvent_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      (∃ τ : Finset (EuclideanSpace ℝ (Fin n)),
        τ ⊆ stencil nodes (c * h) i ∧
        τ.card = (n + 1).choose 1 ∧
        σ₀ ≤ (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
          ((n + 1).choose 1 - 1) ∧
        (∀ z ∈ τ, 0 ≤ γ z) ∧
        (∀ z ∈ τ, |f₁ z - f₁ (nodes i)| ≤ M₁ * (c * h))) ∧
      Δ ≤ |f₁ (nodes i) - f₂ (nodes i)| ∧
      |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h) :
    let I_min := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
    wenoPiecewiseErrorBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₁ c_eps eps t I_min M_jump x₀ := by
  exact wenoShepardInterp_piecewise_error_c1_of_dist_gt_two_h hΩ_bdd γ f₁ f₂ hγ ω nodes hinj
    hc hh hh_pos hε₀_pos hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₁_cd hf₁_df
    hf₁_lip (unisolvent_I_min_pos B (by linarith) hq₀ hσ hΔ_pos) hM_jump
    (unisolvent_jump_reduction_pos_c1 B γ f₁ f₂ nodes hinj hc hh_pos hσ hq₀ hq₀_sep hsmall
      h_unisolvent_jump)
    ht heps heps_le

/-- **Discontinuity capture ($C^1$ branch, unisolvent jump-stencil formulation, linear $O(h)$ bound
for $t \ge 1$ and $h \le 1$)**: under the hypotheses of
`wenoShepardInterp_piecewise_error_c1_of_unisolvent_jump`, if `1 ≤ t`, `h ≤ 1`, and
`eps ≤ c_eps * h ^ 2`, then `wenoPiecewiseErrorLinearBoundC1` holds. -/
theorem wenoShepardInterp_piecewise_error_c1_linear_of_unisolvent_jump {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ m₁ M_γ σ₀ M₁ Δ M_jump c_eps eps t : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hh_le : h ≤ 1) (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : 0 < γ x₀) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₁_cd : ContDiffOn ℝ 1 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_df : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖fderivWithin ℝ f₁ {z ∈ Ω | 0 ≤ γ z} y‖ ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hσ : 0 < σ₀) (hΔ_pos : 0 < Δ) (hM_jump : 0 ≤ M_jump)
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2)
    (h_unisolvent_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      (∃ τ : Finset (EuclideanSpace ℝ (Fin n)),
        τ ⊆ stencil nodes (c * h) i ∧
        τ.card = (n + 1).choose 1 ∧
        σ₀ ≤ (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
          ((n + 1).choose 1 - 1) ∧
        (∀ z ∈ τ, 0 ≤ γ z) ∧
        (∀ z ∈ τ, |f₁ z - f₁ (nodes i)| ≤ M₁ * (c * h))) ∧
      Δ ≤ |f₁ (nodes i) - f₂ (nodes i)| ∧
      |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 1 ≤ t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    let I_min := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
    wenoPiecewiseErrorLinearBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₁ c_eps eps t I_min M_jump x₀ := by
  exact wenoShepardInterp_piecewise_error_c1_linear_of_dist_gt_two_h hΩ_bdd γ f₁ f₂ hγ ω nodes
    hinj hc hh hh_pos hh_le hε₀_pos hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₁_cd hf₁_df
    hf₁_lip (unisolvent_I_min_pos B (by linarith) hq₀ hσ hΔ_pos) hM_jump
    (unisolvent_jump_reduction_pos_c1 B γ f₁ f₂ nodes hinj hc hh_pos hσ hq₀ hq₀_sep hsmall
      h_unisolvent_jump)
    ht heps heps_le

/-- **Discontinuity capture (symmetric negative-side $C^1$ branch, $> 2h$ distance, and
$O(h) + O(h^t)$ bound)**: when `γ x₀ < 0` at distance at least `(2 + 2 * eps₀) * h` from
`z₀ ∈ Γ`, `f₂` is $C^1$ on `{z ∈ Ω | γ z < 0}` with derivative norm bounded by `L₂`, and active
jump-side nodes have indicator at least `I_min > 0`, `wenoPiecewiseErrorBoundC1` holds. -/
theorem wenoShepardInterp_piecewise_error_c1_neg_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ m₁ M_γ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : γ x₀ < 0) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₂_cd : ContDiffOn ℝ 1 f₂ {z ∈ Ω | γ z < 0})
    (hf₂_df : ∀ y ∈ {z ∈ Ω | γ z < 0}, ‖fderivWithin ℝ f₂ {z ∈ Ω | γ z < 0} y‖ ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h) :
    wenoPiecewiseErrorBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₂ c_eps eps t I_min M_jump x₀ := by
  have h_witness := exists_neg_c1_witness_of_dist_gt_two_h hΩ_bdd γ f₂ hγ nodes hc hh hh_pos
    hε₀_pos hε₀_le hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₂_cd hf₂_df
  exact wenoShepardInterp_piecewise_error_c1_neg_of_witness γ f₁ f₂ ω nodes hinj
    (by linarith) hh_pos (hε₀_le.trans (by linarith)) hC₀ hq₀ hq₀_sep
    hω_nonneg hω_anti hω_supp hω_C₀ hx₀ h_witness hf₂_lip hI_min hM_jump h_jump ht heps heps_le

/-- **Discontinuity capture (symmetric negative-side $C^1$ branch, $> 2h$ distance, and linear
$O(h)$ accuracy for $t \ge 1$ and $h \le 1$)**: under the hypotheses of
`wenoShepardInterp_piecewise_error_c1_neg_of_dist_gt_two_h`, if `1 ≤ t`, `h ≤ 1`, and
`eps ≤ c_eps * h ^ 2`, then `wenoPiecewiseErrorLinearBoundC1` holds. -/
theorem wenoShepardInterp_piecewise_error_c1_neg_linear_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ m₁ M_γ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hh_le : h ≤ 1) (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : γ x₀ < 0) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₂_cd : ContDiffOn ℝ 1 f₂ {z ∈ Ω | γ z < 0})
    (hf₂_df : ∀ y ∈ {z ∈ Ω | γ z < 0}, ‖fderivWithin ℝ f₂ {z ∈ Ω | γ z < 0} y‖ ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 1 ≤ t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    wenoPiecewiseErrorLinearBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₂ c_eps eps t I_min M_jump x₀ := by
  have h_witness := exists_neg_c1_witness_of_dist_gt_two_h hΩ_bdd γ f₂ hγ nodes hc hh hh_pos
    hε₀_pos hε₀_le hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₂_cd hf₂_df
  exact wenoShepardInterp_piecewise_error_c1_neg_linear_of_witness γ f₁ f₂ ω nodes hinj
    (by linarith) hh_pos hh_le (hε₀_le.trans (by linarith)) hC₀ hq₀ hq₀_sep
    hω_nonneg hω_anti hω_supp hω_C₀ hx₀ h_witness hf₂_lip hI_min hM_jump h_jump ht heps heps_le

/-- **Discontinuity capture (symmetric negative-side $C^1$ branch, unisolvent jump-stencil
formulation, $O(h) + O(h^t)$ bound)**: when `γ x₀ < 0` at distance at least `(2 + 2 * eps₀) * h`
from `Γ = γ⁻¹(0)` and every active jump-side node (`0 ≤ γ (nodes i)`) admits a
$\Pi_1(\mathbb{R}^n)$-unisolvent smooth sub-stencil `τ` inside `stencil nodes (c * h) i` with
`γ < 0`, `wenoPiecewiseErrorBoundC1` holds with explicit `I_min`. -/
theorem wenoShepardInterp_piecewise_error_c1_neg_of_unisolvent_jump {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ m₁ M_γ σ₀ M₁ Δ M_jump c_eps eps t : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : γ x₀ < 0) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₂_cd : ContDiffOn ℝ 1 f₂ {z ∈ Ω | γ z < 0})
    (hf₂_df : ∀ y ∈ {z ∈ Ω | γ z < 0}, ‖fderivWithin ℝ f₂ {z ∈ Ω | γ z < 0} y‖ ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hσ : 0 < σ₀) (hΔ_pos : 0 < Δ) (hM_jump : 0 ≤ M_jump)
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2)
    (h_unisolvent_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      (∃ τ : Finset (EuclideanSpace ℝ (Fin n)),
        τ ⊆ stencil nodes (c * h) i ∧
        τ.card = (n + 1).choose 1 ∧
        σ₀ ≤ (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
          ((n + 1).choose 1 - 1) ∧
        (∀ z ∈ τ, γ z < 0) ∧
        (∀ z ∈ τ, |f₂ z - f₂ (nodes i)| ≤ M₁ * (c * h))) ∧
      Δ ≤ |f₂ (nodes i) - f₁ (nodes i)| ∧
      |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h) :
    let I_min := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
    wenoPiecewiseErrorBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₂ c_eps eps t I_min M_jump x₀ := by
  exact wenoShepardInterp_piecewise_error_c1_neg_of_dist_gt_two_h hΩ_bdd γ f₁ f₂ hγ ω nodes hinj
    hc hh hh_pos hε₀_pos hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₂_cd hf₂_df
    hf₂_lip (unisolvent_I_min_pos B (by linarith) hq₀ hσ hΔ_pos) hM_jump
    (unisolvent_jump_reduction_neg_c1 B γ f₁ f₂ nodes hinj hc hh_pos hσ hq₀ hq₀_sep hsmall
      h_unisolvent_jump)
    ht heps heps_le

/-- **Discontinuity capture (symmetric negative-side $C^1$ branch, unisolvent jump-stencil
formulation, linear $O(h)$ bound for $t \ge 1$ and $h \le 1$)**: under the hypotheses of
`wenoShepardInterp_piecewise_error_c1_neg_of_unisolvent_jump`, if `1 ≤ t`, `h ≤ 1`, and
`eps ≤ c_eps * h ^ 2`, then `wenoPiecewiseErrorLinearBoundC1` holds. -/
theorem wenoShepardInterp_piecewise_error_c1_neg_linear_of_unisolvent_jump {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ m₁ M_γ σ₀ M₁ Δ M_jump c_eps eps t : ℝ}
    (hc : 2 ≤ c) (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hh_le : h ≤ 1) (hε₀_pos : 0 < eps₀) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_mem : γ z₀ = 0)
    (hz₀_min : ∀ z : EuclideanSpace ℝ (Fin n), γ z = 0 → ‖x₀ - z₀‖ ≤ ‖x₀ - z‖)
    (hx₀ : γ x₀ < 0) (hx₀_dist : (2 + 2 * eps₀) * h ≤ ‖x₀ - z₀‖)
    (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ ‖fderiv ℝ γ z₀‖)
    (hM_γ : ∀ z : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ 2 γ z‖ ≤ M_γ)
    (h_curv : (1 / 2 : ℝ) * M_γ * (2 * (2 * c - eps₀)) ^ 2 * h < m₁ * eps₀)
    (h_ball_Ω : Metric.closedBall
      (x₀ + ((c - 1 - eps₀) * h) • ((1 / ‖x₀ - z₀‖) • (x₀ - z₀))) ((c + 1) * h) ⊆ Ω)
    (hf₂_cd : ContDiffOn ℝ 1 f₂ {z ∈ Ω | γ z < 0})
    (hf₂_df : ∀ y ∈ {z ∈ Ω | γ z < 0}, ‖fderivWithin ℝ f₂ {z ∈ Ω | γ z < 0} y‖ ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hσ : 0 < σ₀) (hΔ_pos : 0 < Δ) (hM_jump : 0 ≤ M_jump)
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2)
    (h_unisolvent_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      (∃ τ : Finset (EuclideanSpace ℝ (Fin n)),
        τ ⊆ stencil nodes (c * h) i ∧
        τ.card = (n + 1).choose 1 ∧
        σ₀ ≤ (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
          ((n + 1).choose 1 - 1) ∧
        (∀ z ∈ τ, γ z < 0) ∧
        (∀ z ∈ τ, |f₂ z - f₂ (nodes i)| ≤ M₁ * (c * h))) ∧
      Δ ≤ |f₂ (nodes i) - f₁ (nodes i)| ∧
      |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 1 ≤ t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    let I_min := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
    wenoPiecewiseErrorLinearBoundC1 γ f₁ f₂ ω nodes c h C₀ q₀ L₂ c_eps eps t I_min M_jump x₀ := by
  exact wenoShepardInterp_piecewise_error_c1_neg_linear_of_dist_gt_two_h hΩ_bdd γ f₁ f₂ hγ ω
    nodes hinj hc hh hh_pos hh_le hε₀_pos hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp
    hω_C₀ hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₂_cd hf₂_df
    hf₂_lip (unisolvent_I_min_pos B (by linarith) hq₀ hσ hΔ_pos) hM_jump
    (unisolvent_jump_reduction_neg_c1 B γ f₁ f₂ nodes hinj hc hh_pos hσ hq₀ hq₀_sep hsmall
      h_unisolvent_jump)
    ht heps heps_le

end DiscontinuityCaptureC1

end Papers.arxiv_2412_02286

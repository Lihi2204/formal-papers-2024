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

public import Papers.arxiv_2412_02286.LevelSetGeometry
public import Papers.arxiv_2412_02286.SmoothnessIndicators
public import Papers.arxiv_2412_02286.Weights

/-!
# Discontinuity Capture Near Codimension-One Hypersurfaces

Formalization under standard Lean axioms of the discontinuity-capture error estimates for the
WENO-Shepard operator near a codimension-one hypersurface $\Gamma = \gamma^{-1}(0)$, together with
the contrasting $O(1)$ diffusion lower bound for the linear Shepard method:

1. **WENO-Shepard discontinuity capture**: near $\Gamma = \gamma^{-1}(0)$, on either side
   $\Omega^+ = \{\gamma > 0\}$ or $\Omega^- = \{\gamma < 0\}$, if $x_0$ lies at distance strictly
   greater than $2h$ from $\Gamma$ (specifically $\ge (2 + 2\varepsilon_0)h$, allowing opposite-side
   nodes inside $B(x_0, c h)$ non-vacuously) with normal-ball and curvature hypotheses on the $C^2$
   level-set function $\gamma$, there exists a smooth-region node $x_{i_0} \in B(x_0, c h)$ whose
   $c h$-ball stays away from $\Gamma$, yielding $I_{i_0} = O(h^2)$ while active jump-side nodes
   with a $\Pi_1(\mathbb{R}^n)$-unisolvent sub-stencil have $I_i \ge I_{\min} > 0$, so
   $|\tilde{f}(x_0) - \mathcal{I}_{\mathrm{WENO-S}}(x_0)| \le L_1 c h + C_{\mathrm{jump}} h^{2t}$
   (which is $O(h)$ for $t \ge 1/2$ and $h \le 1$).
2. **Linear Shepard diffusion near $\Gamma$**: for the linear Shepard weights $W_i(x_0)$ with
   $c \ge 2$, any jump-side node within $(c - \varepsilon_0)h$ of $x_0$ retains an $h$-independent
   weight lower bound $W_i(x_0) \ge C_0 / ((1 + c / q_0)^n \omega(0))$, causing $O(1)$ diffusion
   across $\Gamma$ at distance up to $c h$.

## Main declarations

* **WENO-Shepard discontinuity capture**: `wenoPiecewiseErrorBound`,
  `wenoShepardInterp_piecewise_error_of_witness`,
  `wenoShepardInterp_piecewise_error_linear_of_witness`,
  `wenoShepardInterp_piecewise_error_neg_of_witness`,
  `wenoShepardInterp_piecewise_error_of_dist_gt_two_h`,
  `wenoShepardInterp_piecewise_error_of_unisolvent_jump`,
  `wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h`,
  `wenoShepardInterp_piecewise_error_neg_of_unisolvent_jump` (together with `piecewiseJumpFunc`,
  `exists_node_in_smooth_region_of_dist_gt_two_h`, `exists_node_in_neg_region_of_dist_gt_two_h`,
  `exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h`, and
  `exists_normal_ball_neg_of_c2_levelSet_of_dist_gt_two_h` from
  `Papers.arxiv_2412_02286.LevelSetGeometry`).
* **Linear Shepard diffusion comparison**: `linearShepardWeight_ge_of_near_jump`,
  `linearShepardInterp_piecewise_const_error_ge`.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v3`):
* Section 3, Remark 3.1 (Diffusion in Shepard's method): `linearShepardWeight_ge_of_near_jump`,
  `linearShepardInterp_piecewise_const_error_ge`.
* Section 3, Theorem 3.3 (`\label{teo3new}`, both $\Omega^+$ and $\Omega^-$):
  `wenoShepardInterp_piecewise_error_of_witness`,
  `wenoShepardInterp_piecewise_error_linear_of_witness`,
  `wenoShepardInterp_piecewise_error_neg_of_witness`,
  `wenoShepardInterp_piecewise_error_of_dist_gt_two_h`,
  `wenoShepardInterp_piecewise_error_of_unisolvent_jump`,
  `wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h`, and
  `wenoShepardInterp_piecewise_error_neg_of_unisolvent_jump`.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v3` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. In particular, the
discontinuity-capture estimate requires the distance from $x_0$ to $\Gamma$
to be strictly greater than $2h$ (specifically $\ge (2 + 2\varepsilon_0)h$)
with a second-derivative curvature bound on $\gamma$ and $\varepsilon = O(h^2)$ scaling (whereas a
ball of diameter $h(1 + \varepsilon_0)$ or fixed $\varepsilon > 0$ allows $O(1)$ error).
-/

@[expose] public section

namespace Papers.arxiv_2412_02286

/-! ### 1. Discontinuity Capture Near a Codimension-One Hypersurface -/

section DiscontinuityCapture

private lemma card_filter_norm_sub_lt_le {N n : ℕ}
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

/-- Explicit $O(h) + O(h^{2t})$ error-bound statement for `wenoShepardInterp` on a piecewise
smooth jump function `piecewiseJumpFunc γ f₁ f₂` at a point `x₀`. -/
abbrev wenoPiecewiseErrorBound {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (c h C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  let f := piecewiseJumpFunc γ f₁ f₂
  let ind := smoothnessIndicator nodes (c * h) f
  |f x₀ - wenoShepardInterp ω h nodes ind eps t f x₀| ≤
    L₁ * c * h +
      (1 + c / q₀) ^ (2 * n) *
        (ω 0 * (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t / (C₀ * I_min ^ t)) *
        M_jump * h ^ (2 * t)

/-- **Discontinuity capture (witness and all-$h$ bound)**: near a hypersurface
$\Gamma = \gamma^{-1}(0)$, if `x₀` lies in $\{z \mid 0 \le \gamma(z)\}$ and there is an active
smooth-region node `nodes i₀` within distance `(c - eps₀) * h` whose `c * h`-ball lies in
$\{z \mid 0 \le \gamma(z)\}$ where `f₁` is $C^2$ with Hessian bound `M₂`, while every active
jump-side node has smoothness indicator at least `I_min > 0` and jump amplitude at most `M_jump`,
then $|\tilde{f}(x_0) - \mathcal{I}_{\mathrm{WENO-S}}(x_0)| \le L_1 c h +
C_{\mathrm{jump}} h^{2t}$. -/
theorem wenoShepardInterp_piecewise_error_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 0 ≤ γ x₀)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | 0 ≤ γ z} ∧
      ContDiffOn ℝ 2 f₁ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖iteratedFDeriv ℝ 2 f₁ y‖ ≤ M₂)
    (hL₁ : 0 ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    let f := piecewiseJumpFunc γ f₁ f₂
    let ind := smoothnessIndicator nodes (c * h) f
    |f x₀ - wenoShepardInterp ω h nodes ind eps t f x₀| ≤
      L₁ * c * h +
        (1 + c / q₀) ^ (2 * n) *
          (ω 0 * (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t / (C₀ * I_min ^ t)) *
          M_jump * h ^ (2 * t) := by
  change wenoPiecewiseErrorBound γ f₁ f₂ ω nodes c h C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump x₀
  unfold wenoPiecewiseErrorBound
  classical
  dsimp only
  set f : EuclideanSpace ℝ (Fin n) → ℝ := piecewiseJumpFunc γ f₁ f₂
  set ind : Fin N → ℝ := smoothnessIndicator nodes (c * h) f
  obtain ⟨i₀, hi₀_dist, hi₀_ball, hf₁_cd, hf₁_M₂⟩ := h_witness
  have hc_pos : 0 < c := by linarith
  have hch_pos : 0 < c * h := mul_pos hc_pos hh
  have hM₂_nn : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hf₁_M₂ (nodes i₀) (Metric.mem_ball_self hch_pos))
  have hc_eps_nn : 0 ≤ c_eps :=
    nonneg_of_mul_nonneg_left (heps.le.trans heps_le) (sq_pos_of_pos hh)
  have hind_i₀_le : ind i₀ ≤ (1 / 2 : ℝ) * M₂ * c ^ 2 * h ^ 2 := by
    have hcongr : ind i₀ = smoothnessIndicator nodes (c * h) f₁ i₀ :=
      smoothnessIndicator_congr_ball nodes (c * h) i₀
        fun y hy ↦ piecewiseJumpFunc_of_nonneg f₁ f₂ (hi₀_ball hy)
    rw [hcongr]
    exact smoothnessIndicator_le_of_contDiffOn nodes i₀ hc_pos hh hf₁_cd hf₁_M₂
  have hind_nn : ∀ j : Fin N, 0 ≤ ind j := fun j ↦ smoothnessIndicator_nonneg nodes (c * h) f j
  have heps_ind_pos : ∀ j : Fin N, 0 < eps + ind j := fun j ↦ by linarith [hind_nn j]
  have hrpow_i₀ : (eps + ind i₀) ^ t ≤
      (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t * h ^ (2 * t) := by
    have hbase : 0 ≤ c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2 := by positivity
    have h1 : (eps + ind i₀) ^ t ≤ ((c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) * h ^ 2) ^ t :=
      Real.rpow_le_rpow (heps_ind_pos i₀).le (by linarith) ht.le
    rw [Real.mul_rpow hbase (sq_nonneg h), ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le] at h1
    simpa [Nat.cast_ofNat, mul_comm (2 : ℝ) t] using h1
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
    have hle := card_filter_norm_sub_lt_le nodes hinj x₀ hch_pos.le (mul_pos hq₀ hh) hq₀_sep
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
        (ω 0 * (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t / (C₀ * I_min ^ t)) * h ^ (2 * t) := by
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
    have hbase : 0 ≤ c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2 := by positivity
    have hnum_nn : 0 ≤ (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t * h ^ (2 * t) :=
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
    (ω 0 * (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t / (C₀ * I_min ^ t)) * M_jump * h ^ (2 * t)
  have hK_jump_nn : 0 ≤ K_jump := by
    have hω0_nn : 0 ≤ ω 0 := hω_nonneg 0
    have hI_pos : 0 < I_min ^ t := Real.rpow_pos_of_pos hI_min t
    have hbase : 0 ≤ c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2 := by positivity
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
          have hbase : 0 ≤ c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2 := by positivity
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
    have h1cq : 1 ≤ 1 + c / q₀ := by linarith [div_nonneg hc_pos.le hq₀.le]
    have hcard_le2 : (A.card : ℝ) ≤ (1 + c / q₀) ^ (2 * n) :=
      hcard_A.trans (pow_le_pow_right₀ h1cq (by omega))
    exact (Finset.sum_le_sum hterm).trans
      (hsum_ite.trans (mul_le_mul_of_nonneg_right hcard_le2 hK_jump_nn))
  have htotal : (∑ i : Fin N, wenoWeight ω h nodes ind eps t i x₀ * |f x₀ - f (nodes i)|) ≤
      L₁ * c * h + (1 + c / q₀) ^ (2 * n) * K_jump := by
    rw [hsplit_sum]; exact add_le_add hpos_bound hneg_bound
  refine habs_sum.trans (htotal.trans_eq ?_)
  simp only [K_jump]; ring

/-- **Discontinuity capture (linear $O(h)$ accuracy regime for $t \ge 1/2$ and $h \le 1$)**: under
the hypotheses of `wenoShepardInterp_piecewise_error_of_witness`, if `1 / 2 ≤ t` and `h ≤ 1`, then
$h^{2t} \le h$ and $|\tilde{f}(x_0) - \mathcal{I}_{\mathrm{WENO-S}}(x_0)| \le C h$. -/
theorem wenoShepardInterp_piecewise_error_linear_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh : 0 < h) (hh_le : h ≤ 1) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 0 ≤ γ x₀)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | 0 ≤ γ z} ∧
      ContDiffOn ℝ 2 f₁ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖iteratedFDeriv ℝ 2 f₁ y‖ ≤ M₂)
    (hL₁ : 0 ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 1 / 2 ≤ t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    let f := piecewiseJumpFunc γ f₁ f₂
    let ind := smoothnessIndicator nodes (c * h) f
    |f x₀ - wenoShepardInterp ω h nodes ind eps t f x₀| ≤
      (L₁ * c +
        (1 + c / q₀) ^ (2 * n) *
          (ω 0 * (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t / (C₀ * I_min ^ t)) *
          M_jump) * h := by
  have ht_pos : 0 < t := by linarith
  have hbase_err := wenoShepardInterp_piecewise_error_of_witness γ f₁ f₂ ω nodes hinj
    hc hh hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hx₀ h_witness hL₁ hf₁_lip hI_min hM_jump h_jump ht_pos heps heps_le
  obtain ⟨i₀, -, -, -, hf₁_M₂⟩ := h_witness
  have hc_pos : 0 < c := by linarith
  have hM₂_nn : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hf₁_M₂ (nodes i₀) (Metric.mem_ball_self (mul_pos hc_pos hh)))
  have hc_eps_nn : 0 ≤ c_eps :=
    nonneg_of_mul_nonneg_left (heps.le.trans heps_le) (sq_pos_of_pos hh)
  have hrpow_le : h ^ (2 * t) ≤ h :=
    (Real.rpow_le_rpow_of_exponent_ge hh hh_le (by linarith)).trans_eq (Real.rpow_one h)
  have hcoef_nn : 0 ≤
      (1 + c / q₀) ^ (2 * n) *
        (ω 0 * (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t / (C₀ * I_min ^ t)) * M_jump := by
    have hω0_nn : 0 ≤ ω 0 := hω_nonneg 0
    have hI_pos : 0 < I_min ^ t := Real.rpow_pos_of_pos hI_min t
    have hbase : 0 ≤ c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2 := by positivity
    positivity
  refine hbase_err.trans (le_of_le_of_eq
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow_le hcoef_nn)) ?_)
  ring

/-- Symmetric negative-side counterpart to `wenoShepardInterp_piecewise_error_of_witness` for
`γ x₀ < 0`. -/
theorem wenoShepardInterp_piecewise_error_neg_of_witness {n N : ℕ}
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (ω : ℝ → ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ M₂ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : γ x₀ < 0)
    (h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | γ z < 0} ∧
      ContDiffOn ℝ 2 f₂ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖iteratedFDeriv ℝ 2 f₂ y‖ ≤ M₂)
    (hL₂ : 0 ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    let f := piecewiseJumpFunc γ f₁ f₂
    let ind := smoothnessIndicator nodes (c * h) f
    |f x₀ - wenoShepardInterp ω h nodes ind eps t f x₀| ≤
      L₂ * c * h +
        (1 + c / q₀) ^ (2 * n) *
          (ω 0 * (c_eps + (1 / 2 : ℝ) * M₂ * c ^ 2) ^ t / (C₀ * I_min ^ t)) *
          M_jump * h ^ (2 * t) := by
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
      ContDiffOn ℝ 2 f₂ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖iteratedFDeriv ℝ 2 f₂ y‖ ≤ M₂ := by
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
  have hres := wenoShepardInterp_piecewise_error_of_witness γ' f₂ f₁ ω nodes hinj
    hc hh hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hx₀' h_witness' hL₂ hf₂_lip' hI_min hM_jump h_jump' ht heps heps_le
  simpa only [hf_eq] using hres

private lemma wenoShepardInterp_piecewise_error_of_smoothNode {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump : ℝ}
    (hc : 2 ≤ c) (hh_pos : 0 < h) (hε₀_le : eps₀ ≤ 1)
    (hC₀ : 0 < C₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 0 < γ x₀)
    (i₀ : Fin N) (hi₀_dist : ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h)
    (hi₀_ball : Metric.ball (nodes i₀) (c * h) ⊆ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_cd : ContDiffOn ℝ 2 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_M₂ : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖iteratedFDeriv ℝ 2 f₁ y‖ ≤ M₂)
    (hL₁ : 0 ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    wenoPiecewiseErrorBound γ f₁ f₂ ω nodes c h C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump x₀ :=
  wenoShepardInterp_piecewise_error_of_witness γ f₁ f₂ ω nodes hinj
    hc hh_pos (hε₀_le.trans (by linarith)) hC₀ hq₀ hq₀_sep
    hω_nonneg hω_anti hω_supp hω_C₀ hx₀.le
    ⟨i₀, hi₀_dist, fun z hz ↦ (hi₀_ball hz).2, hf₁_cd.mono hi₀_ball,
      fun y hy ↦ hf₁_M₂ y (hi₀_ball hy)⟩
    hL₁ hf₁_lip hI_min hM_jump h_jump ht heps heps_le

private lemma unisolvent_jump_reduction {n N : ℕ} {ιB : Type*}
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

/-- **Discontinuity capture (sharp $> 2h$ distance and $C^2$ level-set formulation)**: near a $C^2$
hypersurface $\Gamma = \gamma^{-1}(0)$, if `x₀` lies in $\{z \mid 0 < \gamma(z)\}$ at distance at
least `(2 + 2 * eps₀) * h` (strictly greater than $2h$, non-vacuously allowing opposite-side nodes
in `Metric.ball x₀ (c * h)`) from a closest point `z₀ ∈ Γ`, with shifted normal ball inside `Ω` and
active jump-side indicator lower bound `I_min > 0`, then `wenoShepardInterp` satisfies the
$O(h) + O(h^{2t})$ error bound. -/
theorem wenoShepardInterp_piecewise_error_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ M₂ m₁ M_γ c_eps eps t I_min M_jump : ℝ}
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
    (hf₁_cd : ContDiffOn ℝ 2 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_M₂ : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖iteratedFDeriv ℝ 2 f₁ y‖ ≤ M₂)
    (hL₁ : 0 ≤ L₁)
    (hf₁_lip : ∀ y ∈ Metric.ball x₀ (c * h), 0 ≤ γ y → |f₁ y - f₁ x₀| ≤ L₁ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → γ (nodes i) < 0 →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₁ x₀ - f₂ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    wenoPiecewiseErrorBound γ f₁ f₂ ω nodes c h C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump x₀ := by
  obtain ⟨hu_norm, hball_γ⟩ := exists_normal_ball_of_c2_levelSet_of_dist_gt_two_h hγ hz₀_mem
    hz₀_min hx₀ hc hh_pos hε₀_pos hε₀_le hx₀_dist hm₁ hm₁_le hM_γ h_curv
  obtain ⟨i₀, hi₀_dist, hi₀_ball⟩ := exists_node_in_smooth_region_of_dist_gt_two_h hΩ_bdd γ nodes
    hc hh hh_pos hε₀_le hu_norm fun z hz ↦ ⟨h_ball_Ω hz, (hball_γ hz).le⟩
  exact wenoShepardInterp_piecewise_error_of_smoothNode γ f₁ f₂ ω nodes hinj
    hc hh_pos hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀ hx₀
    i₀ hi₀_dist hi₀_ball hf₁_cd hf₁_M₂ hL₁ hf₁_lip hI_min hM_jump h_jump ht heps heps_le

/-- **Discontinuity capture (unisolvent jump-stencil formulation inside the diffusion zone)**:
when `x₀ ∈ {z | 0 < γ z}` lies at distance at least `(2 + 2 * eps₀) * h` from `Γ = γ⁻¹(0)` and
every active jump-side node `nodes i` inside `closedBall x₀ (c * h)` admits a
$\Pi_1(\mathbb{R}^n)$-unisolvent smooth sub-stencil `τ` inside `stencil nodes (c * h) i`, the
jump-stencil indicator lower bound supplies
`I_min = Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)` non-vacuously. -/
theorem wenoShepardInterp_piecewise_error_of_unisolvent_jump {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₁ M₂ m₁ M_γ σ₀ M₁ Δ M_jump c_eps eps t : ℝ}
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
    (hf₁_cd : ContDiffOn ℝ 2 f₁ {z ∈ Ω | 0 ≤ γ z})
    (hf₁_M₂ : ∀ y ∈ {z ∈ Ω | 0 ≤ γ z}, ‖iteratedFDeriv ℝ 2 f₁ y‖ ≤ M₂)
    (hL₁ : 0 ≤ L₁)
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
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    let I_min := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
    wenoPiecewiseErrorBound γ f₁ f₂ ω nodes c h C₀ q₀ L₁ M₂ c_eps eps t I_min M_jump x₀ := by
  dsimp only
  let I_min : ℝ := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
  have hΛ_nn : 0 ≤ Shepard.lebesgueBound B c σ₀ := Shepard.lebesgueBound_nonneg B c hσ.le
  have hI_min_pos : 0 < I_min := by
    have h1 : 0 < 1 + Shepard.lebesgueBound B c σ₀ := by linarith
    have h2 : 0 < (1 + c / q₀) ^ n := pow_pos (by positivity) n
    positivity
  exact wenoShepardInterp_piecewise_error_of_dist_gt_two_h hΩ_bdd γ f₁ f₂ hγ ω nodes hinj
    hc hh hh_pos hε₀_pos hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₁_cd hf₁_M₂
    hL₁ hf₁_lip hI_min_pos hM_jump
    (unisolvent_jump_reduction B γ f₁ f₂ nodes hinj hc hh_pos hσ hq₀ hq₀_sep hsmall
      h_unisolvent_jump)
    ht heps heps_le

/-- **Discontinuity capture (symmetric negative-side $> 2h$ distance and $C^2$ level-set
formulation)**: when `γ x₀ < 0` at distance at least `(2 + 2 * eps₀) * h` from `z₀ ∈ Γ`,
`wenoShepardInterp` satisfies the symmetric $O(h) + O(h^{2t})$ error estimate. -/
theorem wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h {n N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ M₂ m₁ M_γ c_eps eps t I_min M_jump : ℝ}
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
    (hf₂_cd : ContDiffOn ℝ 2 f₂ {z ∈ Ω | γ z < 0})
    (hf₂_M₂ : ∀ y ∈ {z ∈ Ω | γ z < 0}, ‖iteratedFDeriv ℝ 2 f₂ y‖ ≤ M₂)
    (hL₂ : 0 ≤ L₂)
    (hf₂_lip : ∀ y ∈ Metric.ball x₀ (c * h), γ y < 0 → |f₂ y - f₂ x₀| ≤ L₂ * ‖y - x₀‖)
    (hI_min : 0 < I_min) (hM_jump : 0 ≤ M_jump)
    (h_jump : ∀ i : Fin N, ‖nodes i - x₀‖ ≤ c * h → 0 ≤ γ (nodes i) →
      I_min ≤ smoothnessIndicator nodes (c * h) (piecewiseJumpFunc γ f₁ f₂) i ∧
        |f₂ x₀ - f₁ (nodes i)| ≤ M_jump)
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    wenoPiecewiseErrorBound γ f₁ f₂ ω nodes c h C₀ q₀ L₂ M₂ c_eps eps t I_min M_jump x₀ := by
  obtain ⟨hu_norm, hball_neg⟩ := exists_normal_ball_neg_of_c2_levelSet_of_dist_gt_two_h hγ
    hz₀_mem hz₀_min hx₀ hc hh_pos hε₀_pos hε₀_le hx₀_dist hm₁ hm₁_le hM_γ h_curv
  obtain ⟨i₀, hi₀_dist, hi₀_ball⟩ := exists_node_in_neg_region_of_dist_gt_two_h hΩ_bdd γ nodes
    hc hh hh_pos hε₀_le hu_norm fun z hz ↦ ⟨h_ball_Ω hz, hball_neg hz⟩
  have h_witness : ∃ i₀ : Fin N,
      ‖nodes i₀ - x₀‖ ≤ (c - eps₀) * h ∧
      Metric.ball (nodes i₀) (c * h) ⊆ {z | γ z < 0} ∧
      ContDiffOn ℝ 2 f₂ (Metric.ball (nodes i₀) (c * h)) ∧
      ∀ y ∈ Metric.ball (nodes i₀) (c * h), ‖iteratedFDeriv ℝ 2 f₂ y‖ ≤ M₂ :=
    ⟨i₀, hi₀_dist, fun z hz ↦ (hi₀_ball hz).2, hf₂_cd.mono hi₀_ball,
      fun y hy ↦ hf₂_M₂ y (hi₀_ball hy)⟩
  exact wenoShepardInterp_piecewise_error_neg_of_witness γ f₁ f₂ ω nodes hinj
    hc hh_pos (hε₀_le.trans (by linarith)) hC₀ hq₀ hq₀_sep
    hω_nonneg hω_anti hω_supp hω_C₀ hx₀ h_witness hL₂ hf₂_lip
    hI_min hM_jump h_jump ht heps heps_le

/-- **Discontinuity capture (symmetric negative-side unisolvent jump-stencil formulation)**: when
`γ x₀ < 0` at distance at least `(2 + 2 * eps₀) * h` from `Γ = γ⁻¹(0)` and every active jump-side
node `nodes i` (`0 ≤ γ (nodes i)`) admits a $\Pi_1(\mathbb{R}^n)$-unisolvent smooth sub-stencil
`τ` inside `stencil nodes (c * h) i` with `γ < 0`, the jump-stencil indicator lower bound supplies
`I_min = Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)` non-vacuously. -/
theorem wenoShepardInterp_piecewise_error_neg_of_unisolvent_jump {n N : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (γ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (hγ : ContDiff ℝ 2 γ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ L₂ M₂ m₁ M_γ σ₀ M₁ Δ M_jump c_eps eps t : ℝ}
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
    (hf₂_cd : ContDiffOn ℝ 2 f₂ {z ∈ Ω | γ z < 0})
    (hf₂_M₂ : ∀ y ∈ {z ∈ Ω | γ z < 0}, ‖iteratedFDeriv ℝ 2 f₂ y‖ ≤ M₂)
    (hL₂ : 0 ≤ L₂)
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
    (ht : 0 < t) (heps : 0 < eps) (heps_le : eps ≤ c_eps * h ^ 2) :
    let I_min := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
    wenoPiecewiseErrorBound γ f₁ f₂ ω nodes c h C₀ q₀ L₂ M₂ c_eps eps t I_min M_jump x₀ := by
  dsimp only
  let I_min : ℝ := Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)
  have hΛ_nn : 0 ≤ Shepard.lebesgueBound B c σ₀ := Shepard.lebesgueBound_nonneg B c hσ.le
  have hI_min_pos : 0 < I_min := by
    have h1 : 0 < 1 + Shepard.lebesgueBound B c σ₀ := by linarith
    have h2 : 0 < (1 + c / q₀) ^ n := pow_pos (by positivity) n
    positivity
  refine wenoShepardInterp_piecewise_error_neg_of_dist_gt_two_h hΩ_bdd γ f₁ f₂ hγ ω nodes hinj
    hc hh hh_pos hε₀_pos hε₀_le hC₀ hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀
    hz₀_mem hz₀_min hx₀ hx₀_dist hm₁ hm₁_le hM_γ h_curv h_ball_Ω hf₂_cd hf₂_M₂
    hL₂ hf₂_lip hI_min_pos hM_jump ?_ ht heps heps_le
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

private lemma shiftedWeight_ge_and_sum_le {n N : ℕ}
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ : ℝ} (hc : 0 < c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hω0 : 0 < ω 0) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (i₁ : Fin N)
    (hi₁_dist : ‖nodes i₁ - x₀‖ ≤ (c - eps₀) * h) :
    C₀ ≤ shiftedWeight ω h (nodes i₁) x₀ ∧
      0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x₀ ∧
      ∑ j : Fin N, shiftedWeight ω h (nodes j) x₀ ≤ (1 + c / q₀) ^ n * ω 0 := by
  have hω_i₁ : C₀ ≤ shiftedWeight ω h (nodes i₁) x₀ := by
    rw [shiftedWeight_def]
    exact hω_C₀.trans (hω_anti (div_nonneg (norm_nonneg _) hh.le) (sub_nonneg.mpr hε₀_le)
      ((div_le_iff₀ hh).mpr hi₁_dist))
  have hω_le_zero : ∀ j : Fin N, shiftedWeight ω h (nodes j) x₀ ≤ ω 0 := fun j ↦ by
    rw [shiftedWeight_def]
    exact hω_anti le_rfl (div_nonneg (norm_nonneg _) hh.le) (div_nonneg (norm_nonneg _) hh.le)
  let A : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ ‖nodes j - x₀‖ < c * h
  have hω_eq_zero : ∀ j : Fin N, j ∉ A → shiftedWeight ω h (nodes j) x₀ = 0 := by
    intro j hj
    rw [Finset.mem_filter, not_and, not_lt] at hj
    rw [shiftedWeight_def]
    exact hω_supp _ ((le_div_iff₀ hh).mpr (hj (Finset.mem_univ j)))
  have hcard_A : (A.card : ℝ) ≤ (1 + c / q₀) ^ n := by
    have hle := card_filter_norm_sub_lt_le nodes hinj x₀ (mul_pos hc hh).le (mul_pos hq₀ hh) hq₀_sep
    rwa [mul_div_mul_right c q₀ hh.ne'] at hle
  have hsum_eq : ∑ j : Fin N, shiftedWeight ω h (nodes j) x₀ =
      ∑ j ∈ A, shiftedWeight ω h (nodes j) x₀ := by
    symm
    exact Finset.sum_filter_of_ne fun j _ hne ↦
      by_contra fun hnot ↦ hne (hω_eq_zero j fun hjA ↦ hnot (Finset.mem_filter.mp hjA).2)
  have hsum_le : ∑ j : Fin N, shiftedWeight ω h (nodes j) x₀ ≤ (1 + c / q₀) ^ n * ω 0 := by
    rw [hsum_eq]
    calc ∑ j ∈ A, shiftedWeight ω h (nodes j) x₀
        ≤ ∑ _j ∈ A, ω 0 := Finset.sum_le_sum fun j _ ↦ hω_le_zero j
      _ = (A.card : ℝ) * ω 0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + c / q₀) ^ n * ω 0 := mul_le_mul_of_nonneg_right hcard_A hω0.le
  have hsum_pos : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x₀ :=
    lt_of_lt_of_le (hC₀.trans_le hω_i₁) (Finset.single_le_sum
      (fun j _ ↦ shiftedWeight_nonneg hω_nonneg h (nodes j) x₀) (Finset.mem_univ i₁))
  exact ⟨hω_i₁, hsum_pos, hsum_le⟩

/-- **Linear Shepard diffusion near a discontinuity**: if $\omega \ge 0$ is antitone on
$[0, \infty)$, supported in $[0, c]$, and satisfies $C_0 \le \omega(c - \varepsilon_0)$ with
$0 < C_0$ and $0 < \omega(0)$, then any node `nodes i₁` within distance $(c - \varepsilon_0) h$
of `x₀` has linear Shepard weight bounded below by the $h$-independent constant
$C_0 / ((1 + c / q_0)^n \omega(0))$. -/
theorem linearShepardWeight_ge_of_near_jump {n N : ℕ}
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ : ℝ} (hc : 0 < c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hω0 : 0 < ω 0) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (i₁ : Fin N)
    (hi₁_dist : ‖nodes i₁ - x₀‖ ≤ (c - eps₀) * h) :
    C₀ / ((1 + c / q₀) ^ n * ω 0) ≤ linearShepardWeight ω h nodes i₁ x₀ := by
  obtain ⟨hω_i₁, hsum_pos, hsum_le⟩ := shiftedWeight_ge_and_sum_le ω nodes hinj
    hc hh hε₀_le hC₀ hω0 hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀ i₁ hi₁_dist
  rw [linearShepardWeight_def]
  exact div_le_div₀ (hC₀.le.trans hω_i₁) hω_i₁ hsum_pos hsum_le

/-- **Linear Shepard $O(1)$ diffusion error near a jump discontinuity**: for a piecewise constant
function `piecewiseJumpFunc γ (fun _ ↦ u₁) (fun _ ↦ u₂)` with jump `|u₁ - u₂|`, if `0 ≤ γ x₀`
and there is a jump-side node `nodes i₁` (`γ (nodes i₁) < 0`) within `(c - eps₀) * h` of `x₀`,
then the linear Shepard interpolant incurs $h$-independent error at least
`C₀ * |u₁ - u₂| / ((1 + c / q₀) ^ n * ω 0)`. -/
theorem linearShepardInterp_piecewise_const_error_ge {n N : ℕ}
    (γ : EuclideanSpace ℝ (Fin n) → ℝ) (u₁ u₂ : ℝ)
    (ω : ℝ → ℝ) (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes)
    {c h eps₀ C₀ q₀ : ℝ} (hc : 0 < c) (hh : 0 < h) (hε₀_le : eps₀ ≤ c)
    (hC₀ : 0 < C₀) (hω0 : 0 < ω 0) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_anti : AntitoneOn ω (Set.Ici 0))
    (hω_supp : ∀ r, c ≤ r → ω r = 0) (hω_C₀ : C₀ ≤ ω (c - eps₀))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 0 ≤ γ x₀)
    (i₁ : Fin N) (hi₁_neg : γ (nodes i₁) < 0) (hi₁_dist : ‖nodes i₁ - x₀‖ ≤ (c - eps₀) * h) :
    let f := piecewiseJumpFunc γ (fun _ ↦ u₁) (fun _ ↦ u₂)
    C₀ * |u₁ - u₂| / ((1 + c / q₀) ^ n * ω 0) ≤
      |f x₀ - linearShepardInterp ω h nodes f x₀| := by
  classical
  dsimp only
  set f : EuclideanSpace ℝ (Fin n) → ℝ := piecewiseJumpFunc γ (fun _ ↦ u₁) (fun _ ↦ u₂)
  obtain ⟨_, hsum_pos, _⟩ := shiftedWeight_ge_and_sum_le ω nodes hinj
    hc hh hε₀_le hC₀ hω0 hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀ i₁ hi₁_dist
  have hw_i₁ := linearShepardWeight_ge_of_near_jump ω nodes hinj
    hc hh hε₀_le hC₀ hω0 hq₀ hq₀_sep hω_nonneg hω_anti hω_supp hω_C₀ i₁ hi₁_dist
  have hsum_one : ∑ j : Fin N, linearShepardWeight ω h nodes j x₀ = 1 :=
    sum_linearShepardWeight_eq_one ω h nodes x₀ hsum_pos
  have hfx₀ : f x₀ = u₁ := piecewiseJumpFunc_of_nonneg (fun _ ↦ u₁) (fun _ ↦ u₂) hx₀
  let S_neg : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ γ (nodes j) < 0
  have hdiff_eq : f x₀ - linearShepardInterp ω h nodes f x₀ =
      (∑ j ∈ S_neg, linearShepardWeight ω h nodes j x₀) * (u₁ - u₂) := by
    calc f x₀ - linearShepardInterp ω h nodes f x₀
        = (∑ j : Fin N, linearShepardWeight ω h nodes j x₀) * u₁ -
            ∑ j : Fin N, linearShepardWeight ω h nodes j x₀ * f (nodes j) := by
          rw [hfx₀, hsum_one, one_mul, linearShepardInterp_def]
      _ = ∑ j : Fin N, linearShepardWeight ω h nodes j x₀ * (u₁ - f (nodes j)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ j : Fin N,
            (if γ (nodes j) < 0 then linearShepardWeight ω h nodes j x₀ else 0) * (u₁ - u₂) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · rw [show f (nodes j) = u₂ from piecewiseJumpFunc_of_neg _ _ hj]
          · rw [show f (nodes j) = u₁ from piecewiseJumpFunc_of_nonneg _ _ (not_lt.mp hj),
              sub_self, mul_zero, zero_mul]
      _ = (∑ j ∈ S_neg, linearShepardWeight ω h nodes j x₀) * (u₁ - u₂) := by
          rw [← Finset.sum_mul, ← Finset.sum_filter]
  have hS_neg_nn : 0 ≤ ∑ j ∈ S_neg, linearShepardWeight ω h nodes j x₀ :=
    Finset.sum_nonneg fun j _ ↦ linearShepardWeight_nonneg hω_nonneg h nodes j x₀
  have hi₁_mem : i₁ ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_neg⟩
  have hw_le_sum : linearShepardWeight ω h nodes i₁ x₀ ≤
      ∑ j ∈ S_neg, linearShepardWeight ω h nodes j x₀ :=
    Finset.single_le_sum (fun j _ ↦ linearShepardWeight_nonneg hω_nonneg h nodes j x₀) hi₁_mem
  rw [hdiff_eq, abs_mul, abs_of_nonneg hS_neg_nn]
  calc C₀ * |u₁ - u₂| / ((1 + c / q₀) ^ n * ω 0)
      = (C₀ / ((1 + c / q₀) ^ n * ω 0)) * |u₁ - u₂| := by ring
    _ ≤ linearShepardWeight ω h nodes i₁ x₀ * |u₁ - u₂| :=
        mul_le_mul_of_nonneg_right hw_i₁ (abs_nonneg _)
    _ ≤ (∑ j ∈ S_neg, linearShepardWeight ω h nodes j x₀) * |u₁ - u₂| :=
        mul_le_mul_of_nonneg_right hw_le_sum (abs_nonneg _)

end DiscontinuityCapture

end Papers.arxiv_2412_02286

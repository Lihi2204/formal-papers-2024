module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   "Certain subclass of harmonic functions associated with univalent functions",
   arXiv:2406.13311, https://arxiv.org/abs/2406.13311. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13311.Defs

import PaperLib.Analysis.Prestarlike.HadamardFunctional
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Analytic Properties of $\Omega(\lambda)$ (Lemmas 1.2–1.6)

This module formalizes Lemmas 1.2–1.6 (`\label{l3}`–`\label{l7}`, `main.tex:98-125`) for the
analytic class $\Omega(\lambda)$ of Dash and Prajapat (`arXiv:2406.13311v1`), including both
upper- and lower-bound equality characterizations in Lemma 1.2 and explicit counterexamples showing
that the convexity radius $1 / (4 \lambda)$ in Lemma 1.3 requires $\lambda \ge 1 / 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_13311

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Interval NNReal

/-! ### Structural dslope and maximum-modulus estimates for $F \in \Omega(\lambda)$ -/

theorem InOmegaAnalytic.lam_pos {lam : ℝ} {F : ℂ → ℂ} (hF : InOmegaAnalytic lam F) : 0 < lam :=
  (inOmegaAnalytic_iff.mp hF).1

theorem InOmegaAnalytic.isNormalizedAnalytic {lam : ℝ} {F : ℂ → ℂ} (hF : InOmegaAnalytic lam F) :
    IsNormalizedAnalytic F := (inOmegaAnalytic_iff.mp hF).2.1

theorem InOmegaAnalytic.norm_sub_mul_deriv_lt {lam : ℝ} {F : ℂ → ℂ} (hF : InOmegaAnalytic lam F)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖F z - z * deriv F z‖ < lam :=
  (inOmegaAnalytic_iff.mp hF).2.2 z hz

/-- If a holomorphic function $\psi$ on `Metric.ball (0 : ℂ) 1` satisfies $\|z^2 \psi(z)\| \le M$
on the unit disc, then $\|\psi(z)\| \le M$ throughout `Metric.ball (0 : ℂ) 1`. -/
private lemma norm_le_of_norm_sq_mul_le_on_ball {ψ : ℂ → ℂ} {M : ℝ}
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ 2 * ψ z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖ψ z‖ ≤ M := by
  have h_r : ∀ r ∈ Ioo (max ‖z‖ (1 / 2)) 1, ‖ψ z‖ ≤ M / r ^ 2 := by
    rintro r ⟨hr_lo, hr_hi⟩
    have hr0 : 0 < r := (lt_of_lt_of_le (by norm_num) (le_max_right ‖z‖ (1 / 2))).trans hr_lo
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr_hi
    have hd : DiffContOnCl ℂ ψ (ball (0 : ℂ) r) :=
      ⟨hψ.mono (ball_subset_closedBall.trans hsub),
        hψ.continuousOn.mono ((closure_ball (0 : ℂ) hr0.ne').subset.trans hsub)⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw ↦ ?_) ?_
    · rw [frontier_ball (0 : ℂ) hr0.ne'] at hw
      have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hbw := hbound w (mem_ball_zero_iff.mpr (hw_norm.symm ▸ hr_hi))
      rw [norm_mul, norm_pow, hw_norm] at hbw
      exact (le_div_iff₀' (sq_pos_of_pos hr0)).mpr hbw
    · rw [closure_ball (0 : ℂ) hr0.ne', mem_closedBall_zero_iff]
      exact (le_max_left ‖z‖ (1 / 2)).trans hr_lo.le
  have hmax_lt : max ‖z‖ (1 / 2) < 1 := max_lt (mem_ball_zero_iff.mp hz) (by norm_num)
  have hne : (𝓝[Ioo (max ‖z‖ (1 / 2)) 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hmax_lt.ne]
    exact right_mem_Icc.mpr hmax_lt.le
  have hlim : Tendsto (fun r : ℝ ↦ M / r ^ 2) (𝓝[Ioo (max ‖z‖ (1 / 2)) 1] 1) (𝓝 (M / 1 ^ 2)) :=
    (tendsto_const_nhds.div (tendsto_id.pow 2) (by norm_num)).mono_left inf_le_left
  simpa using ge_of_tendsto hlim (eventually_nhdsWithin_of_forall h_r)

/-- For $H$ holomorphic on `Metric.ball (0 : ℂ) 1` with $H(0) = 0$, $H$ has derivative
`dslope H 0 z + z * deriv (dslope H 0) z` at every $z \in \mathbb{D}$. -/
private lemma hasDerivAt_dslope_mul_of_map_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hH0 : H 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt H (dslope H 0 z + z * deriv (dslope H 0) z) z := by
  have hd_on : DifferentiableOn ℂ (dslope H 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hH
  have hds := (hd_on.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hmul : (fun w ↦ w * dslope H 0 w) = H := funext fun w ↦ by
    simpa [hH0, smul_eq_mul] using sub_smul_dslope H 0 w
  simpa only [hmul, one_mul] using (hasDerivAt_id' z).fun_mul hds

private lemma mul_deriv_sub_eq_sq_mul_deriv_dslope {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball 0 1)) (hH0 : H 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z * deriv H z - H z = z ^ 2 * deriv (dslope H 0) z := by
  have hmul : z * dslope H 0 z = H z := by simpa [hH0, smul_eq_mul] using sub_smul_dslope H 0 z
  rw [(hasDerivAt_dslope_mul_of_map_zero hH hH0 hz).deriv, ← hmul]; ring

/-- For $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$,
$\|(F(z)/z)'\| = \|\mathrm{deriv}(\mathrm{dslope}\, F\, 0)(z)\| \le \lambda$. -/
theorem norm_deriv_dslope_le_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (dslope F 0) z‖ ≤ lam := by
  have hFA := hF.isNormalizedAnalytic
  refine norm_le_of_norm_sq_mul_le_on_ball (hFA.differentiableOn_dslope.deriv isOpen_ball)
    (fun w hw ↦ ?_) hz
  rw [← mul_deriv_sub_eq_sq_mul_deriv_dslope hFA.differentiableOn hFA.map_zero hw, norm_sub_rev]
  exact (hF.norm_sub_mul_deriv_lt hw).le

/-- Schwarz-type sharpening for $F \in \Omega(\lambda)$:
$\|F(z) - z F'(z)\| \le \lambda \|z\|^2$ for all $z \in \mathbb{D}$. -/
theorem norm_sub_mul_deriv_le_mul_sq_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z - z * deriv F z‖ ≤ lam * ‖z‖ ^ 2 := by
  have hFA := hF.isNormalizedAnalytic
  rw [norm_sub_rev, mul_deriv_sub_eq_sq_mul_deriv_dslope hFA.differentiableOn hFA.map_zero hz,
    norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_deriv_dslope_le_of_inOmegaAnalytic hF hz) (sq_nonneg ‖z‖)

/-- For $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$,
$\|\mathrm{dslope}\, F\, 0(z) - 1\| \le \lambda \|z\|$. -/
theorem norm_dslope_sub_one_le_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖dslope F 0 z - 1‖ ≤ lam * ‖z‖ := by
  have hFA := hF.isNormalizedAnalytic
  simpa [hFA.deriv_zero] using (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ hFA.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hw))
    (fun w hw ↦ norm_deriv_dslope_le_of_inOmegaAnalytic hF hw) (mem_ball_self one_pos) hz

/-- For $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$, $\|F(z) - z\| \le \lambda \|z\|^2$. -/
theorem norm_sub_self_le_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z - z‖ ≤ lam * ‖z‖ ^ 2 := by
  rw [show F z - z = z * (dslope F 0 z - 1) by rw [hF.isNormalizedAnalytic.eq_mul_dslope z]; ring,
    norm_mul]
  nlinarith [norm_dslope_sub_one_le_of_inOmegaAnalytic hF hz, norm_nonneg z]

/-- For $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$, $\|F'(z) - 1\| \le 2 \lambda \|z\|$. -/
theorem norm_deriv_sub_one_le_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv F z - 1‖ ≤ 2 * lam * ‖z‖ := by
  have hFA := hF.isNormalizedAnalytic
  rw [(hasDerivAt_dslope_mul_of_map_zero hFA.differentiableOn hFA.map_zero hz).deriv,
    show dslope F 0 z + z * deriv (dslope F 0) z - 1 =
      (dslope F 0 z - 1) + z * deriv (dslope F 0) z by ring]
  have htri := norm_add_le (dslope F 0 z - 1) (z * deriv (dslope F 0) z)
  rw [norm_mul] at htri
  linarith [norm_dslope_sub_one_le_of_inOmegaAnalytic hF hz,
    mul_le_mul_of_nonneg_left (norm_deriv_dslope_le_of_inOmegaAnalytic hF hz) (norm_nonneg z)]

/-! ### Lemma 1.2 (`\label{l3}`, `main.tex:98-105`): Growth, distortion, extremal witness,
and radius of starlikeness -/

/-- Lower growth bound (1.4) in **Lemma 1.2 (`\label{l3}`, `main.tex:101`)**:
for $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$, $\|z\| - \lambda \|z\|^2 \le \|F(z)\|$. -/
theorem norm_sub_mul_sq_le_norm_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ - lam * ‖z‖ ^ 2 ≤ ‖F z‖ := by
  have h1 := norm_sub_norm_le z (F z); rw [norm_sub_rev] at h1
  linarith [norm_sub_self_le_of_inOmegaAnalytic hF hz]

/-- Upper growth bound (1.4) in **Lemma 1.2 (`\label{l3}`, `main.tex:101`)**:
for $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$, $\|F(z)\| \le \|z\| + \lambda \|z\|^2$. -/
theorem norm_le_norm_add_mul_sq_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z‖ ≤ ‖z‖ + lam * ‖z‖ ^ 2 := by
  linarith [norm_sub_norm_le (F z) z, norm_sub_self_le_of_inOmegaAnalytic hF hz]

/-- Combined growth bounds (1.4) in **Lemma 1.2 (`\label{l3}`, `main.tex:101`)**. -/
theorem inOmegaAnalytic_growth_bounds {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ - lam * ‖z‖ ^ 2 ≤ ‖F z‖ ∧ ‖F z‖ ≤ ‖z‖ + lam * ‖z‖ ^ 2 :=
  ⟨norm_sub_mul_sq_le_norm_of_inOmegaAnalytic hF hz,
    norm_le_norm_add_mul_sq_of_inOmegaAnalytic hF hz⟩

/-- Lower derivative bound (1.5) in **Lemma 1.2 (`\label{l3}`, `main.tex:102`)**:
for $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$, $1 - 2 \lambda \|z\| \le \|F'(z)\|$. -/
theorem one_sub_two_mul_le_norm_deriv_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - 2 * lam * ‖z‖ ≤ ‖deriv F z‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (deriv F z); rw [norm_one, norm_sub_rev] at h1
  linarith [norm_deriv_sub_one_le_of_inOmegaAnalytic hF hz]

/-- Upper derivative bound (1.5) in **Lemma 1.2 (`\label{l3}`, `main.tex:102`)**:
for $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$, $\|F'(z)\| \le 1 + 2 \lambda \|z\|$. -/
theorem norm_deriv_le_one_add_two_mul_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv F z‖ ≤ 1 + 2 * lam * ‖z‖ := by
  have h1 := norm_sub_norm_le (deriv F z) (1 : ℂ); rw [norm_one] at h1
  linarith [norm_deriv_sub_one_le_of_inOmegaAnalytic hF hz]

/-- Combined distortion bounds (1.5) in **Lemma 1.2 (`\label{l3}`, `main.tex:102`)**. -/
theorem inOmegaAnalytic_deriv_bounds {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - 2 * lam * ‖z‖ ≤ ‖deriv F z‖ ∧ ‖deriv F z‖ ≤ 1 + 2 * lam * ‖z‖ :=
  ⟨one_sub_two_mul_le_norm_deriv_of_inOmegaAnalytic hF hz,
    norm_deriv_le_one_add_two_mul_of_inOmegaAnalytic hF hz⟩

/-- The extremal quadratic polynomial $F(z) = z + \lambda \eta z^2$ for $\Omega(\lambda)$
(`main.tex:104`). -/
def quadraticOmegaWitness (lam : ℝ) (η z : ℂ) : ℂ := z + (lam : ℂ) * η * z ^ 2

theorem quadraticOmegaWitness_def (lam : ℝ) (η : ℂ) :
    quadraticOmegaWitness lam η = fun z ↦ z + (lam : ℂ) * η * z ^ 2 := by rfl

@[simp, grind =] theorem quadraticOmegaWitness_apply (lam : ℝ) (η z : ℂ) :
    quadraticOmegaWitness lam η z = z + (lam : ℂ) * η * z ^ 2 := by rfl

theorem hasDerivAt_quadraticOmegaWitness (lam : ℝ) (η z : ℂ) :
    HasDerivAt (quadraticOmegaWitness lam η) (1 + 2 * (lam : ℂ) * η * z) z := by
  unfold quadraticOmegaWitness
  exact ((hasDerivAt_id z).add (((hasDerivAt_pow 2 z).const_mul ((lam : ℂ) * η)))).congr_deriv
    (by push_cast; ring)

@[simp] theorem deriv_quadraticOmegaWitness (lam : ℝ) (η z : ℂ) :
    deriv (quadraticOmegaWitness lam η) z = 1 + 2 * (lam : ℂ) * η * z :=
  (hasDerivAt_quadraticOmegaWitness lam η z).deriv

/-- For $\lambda > 0$ and $\|\eta\| = 1$, $F(z) = z + \lambda \eta z^2$ belongs to
$\Omega(\lambda)$ (`main.tex:104`). -/
theorem inOmegaAnalytic_quadraticOmegaWitness {lam : ℝ} {η : ℂ}
    (hlam : 0 < lam) (hη : ‖η‖ = 1) :
    InOmegaAnalytic lam (quadraticOmegaWitness lam η) := by
  rw [inOmegaAnalytic_iff]
  refine ⟨hlam, isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hasDerivAt_quadraticOmegaWitness lam η z).differentiableAt.differentiableWithinAt,
      by simp, by simp⟩, fun z hz ↦ ?_⟩
  rw [quadraticOmegaWitness_apply, deriv_quadraticOmegaWitness,
    show z + (lam : ℂ) * η * z ^ 2 - z * (1 + 2 * (lam : ℂ) * η * z) =
      -((lam : ℂ) * η * z ^ 2) by ring,
    norm_neg, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hlam.le, hη, mul_one, norm_pow]
  exact mul_lt_of_lt_one_right hlam (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])

private lemma eqOn_quadraticOmegaWitness_of_norm_dslope_sub_one_eq {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖dslope F 0 z - 1‖ = lam * ‖z‖) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ EqOn F (quadraticOmegaWitness lam η) (ball 0 1) := by
  have hFA := hF.isNormalizedAnalytic; have hlam := hF.lam_pos
  set g : ℂ → ℂ := dslope F 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hFA.differentiableOn_dslope
  have hdg_diff : DifferentiableOn ℂ (deriv g) (ball 0 1) := hg_diff.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdg0_norm : ‖deriv g 0‖ = lam := by
    refine le_antisymm (norm_deriv_dslope_le_of_inOmegaAnalytic hF h0) ?_
    by_contra! hlt
    set c : ℝ := (lam + ‖deriv g 0‖) / 2
    have hc_lt : c < lam := by dsimp [c]; linarith
    have hc_gt : ‖deriv g 0‖ < c := by dsimp [c]; linarith
    have hcont : ContinuousAt (fun w ↦ ‖deriv g w‖) 0 :=
      (hdg_diff.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.norm
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (gt_mem_nhds hc_gt))
    have hnorm_z : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set δ' : ℝ := min δ (1 / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
    have hδ'_le1 : δ' ≤ 1 := (min_le_right δ (1 / 2)).trans (by norm_num)
    set t : ℝ := min (1 / 2) (δ' / (2 * ‖z‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set w₀ : ℂ := (t : ℂ) * z
    have hw₀_norm : ‖w₀‖ = t * ‖z‖ := by simp [w₀, norm_real, Real.norm_of_nonneg ht_pos.le]
    have hw₀_δ' : w₀ ∈ ball (0 : ℂ) δ' := by
      rw [mem_ball_zero_iff, hw₀_norm]
      have h1 : t * ‖z‖ ≤ (δ' / (2 * ‖z‖)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ' / (2 * ‖z‖))) hnorm_z.le
      have h2 : (δ' / (2 * ‖z‖)) * ‖z‖ = δ' / 2 := by field_simp [hnorm_z.ne']
      linarith
    have h_seg1 : ‖g w₀ - g 0‖ ≤ c * ‖w₀ - 0‖ :=
      (convex_ball (0 : ℂ) δ').norm_image_sub_le_of_norm_deriv_le
        (fun w hw ↦ hg_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hδ'_le1 hw)))
        (fun w hw ↦ (hδ_spec (ball_subset_ball (min_le_left δ (1 / 2)) hw)).le)
        (mem_ball_self hδ'_pos) hw₀_δ'
    have h_seg2 : ‖g z - g w₀‖ ≤ lam * ‖z - w₀‖ :=
      (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun w hw ↦ hg_diff.differentiableAt (isOpen_ball.mem_nhds hw))
        (fun w hw ↦ norm_deriv_dslope_le_of_inOmegaAnalytic hF hw)
        (ball_subset_ball hδ'_le1 hw₀_δ') hz
    have hzw₀_norm : ‖z - w₀‖ = (1 - t) * ‖z‖ := by
      rw [show z - w₀ = ((1 - t : ℝ) : ℂ) * z by dsimp [w₀]; push_cast; ring,
        norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    have htri : ‖g z - 1‖ ≤ ‖g z - g w₀‖ + ‖g w₀ - g 0‖ := by
      rw [← hFA.dslope_zero]; exact norm_sub_le_norm_sub_add_norm_sub (g z) (g w₀) (g 0)
    rw [sub_zero, hw₀_norm] at h_seg1; rw [hzw₀_norm] at h_seg2
    linarith [mul_lt_mul_of_pos_right hc_lt (mul_pos ht_pos hnorm_z)]
  have hmax : IsMaxOn (norm ∘ deriv g) (ball 0 1) 0 := fun w hw ↦ by
    change ‖deriv g w‖ ≤ ‖deriv g 0‖; rw [hdg0_norm]
    exact norm_deriv_dslope_le_of_inOmegaAnalytic hF hw
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hdg_diff h0 hmax
  set η : ℂ := deriv g 0 / (lam : ℂ)
  have hη_norm : ‖η‖ = 1 := by simp [η, hdg0_norm, Real.norm_of_nonneg hlam.le, div_self hlam.ne']
  have hdg_eq : ∀ w ∈ ball (0 : ℂ) 1, deriv g w = (lam : ℂ) * η := fun w hw ↦ by
    rw [hconst hw, Function.const_apply]
    exact (mul_div_cancel₀ _ (ofReal_ne_zero.mpr hlam.ne')).symm
  refine ⟨η, hη_norm, fun w hw ↦ ?_⟩
  let L : ℂ → ℂ := fun v ↦ g v - (1 + (lam : ℂ) * η * v)
  have hL_d : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt L 0 u := fun u hu ↦ by
    have hd1 := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have hd2 : HasDerivAt (fun v ↦ 1 + (lam : ℂ) * η * v) ((lam : ℂ) * η) u := by
      simpa using ((hasDerivAt_id' u).const_mul ((lam : ℂ) * η)).const_add 1
    exact (hd1.fun_sub hd2).congr_deriv (by rw [hdg_eq u hu, sub_self])
  have hg_eq : ‖L w - L 0‖ ≤ 0 * ‖w - 0‖ :=
    (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ (hL_d u hu).differentiableAt)
      (fun u hu ↦ by rw [(hL_d u hu).deriv, norm_zero]) h0 hw
  dsimp only [L] at hg_eq
  rw [show g 0 = 1 from hFA.dslope_zero, mul_zero, add_zero, sub_self, sub_zero, zero_mul,
    norm_le_zero_iff, sub_eq_zero] at hg_eq
  rw [hFA.eq_mul_dslope w]; change w * g w = quadraticOmegaWitness lam η w
  rw [hg_eq, quadraticOmegaWitness_apply]; ring

/-- Equality characterization in the upper growth bound (1.4) of **Lemma 1.2 (`\label{l3}`,
`main.tex:104`)**: if $F \in \Omega(\lambda)$ attains $\|F(z)\| = \|z\| + \lambda \|z\|^2$ at some
$z \in \mathbb{D} \setminus \{0\}$, then $F(w) = w + \lambda \eta w^2$ on $\mathbb{D}$ for some
$\|\eta\| = 1$. -/
theorem exists_eqOn_quadraticOmegaWitness_of_norm_eq {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖F z‖ = ‖z‖ + lam * ‖z‖ ^ 2) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ EqOn F (quadraticOmegaWitness lam η) (ball 0 1) := by
  have hsub_eq : ‖F z - z‖ = lam * ‖z‖ ^ 2 := by
    linarith [norm_sub_norm_le (F z) z, norm_sub_self_le_of_inOmegaAnalytic hF hz]
  rw [show F z - z = z * (dslope F 0 z - 1) by rw [hF.isNormalizedAnalytic.eq_mul_dslope z]; ring,
    norm_mul] at hsub_eq
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  exact eqOn_quadraticOmegaWitness_of_norm_dslope_sub_one_eq hF hz hz0 (by nlinarith)

/-- Equality characterization in the upper derivative bound (1.5) of **Lemma 1.2 (`\label{l3}`,
`main.tex:104`)**: if $F \in \Omega(\lambda)$ attains $\|F'(z)\| = 1 + 2 \lambda \|z\|$ at some
$z \in \mathbb{D} \setminus \{0\}$, then $F(w) = w + \lambda \eta w^2$ on $\mathbb{D}$ for some
$\|\eta\| = 1$. -/
theorem exists_eqOn_quadraticOmegaWitness_of_norm_deriv_eq {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖deriv F z‖ = 1 + 2 * lam * ‖z‖) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ EqOn F (quadraticOmegaWitness lam η) (ball 0 1) := by
  have hFA := hF.isNormalizedAnalytic; have h1 := norm_sub_norm_le (deriv F z) (1 : ℂ)
  rw [norm_one] at h1
  have hsub_eq : ‖deriv F z - 1‖ = 2 * lam * ‖z‖ := by
    linarith [norm_deriv_sub_one_le_of_inOmegaAnalytic hF hz]
  have hrew : deriv F z - 1 = (dslope F 0 z - 1) + z * deriv (dslope F 0) z := by
    rw [(hasDerivAt_dslope_mul_of_map_zero hFA.differentiableOn hFA.map_zero hz).deriv]; ring
  have htri := norm_add_le (dslope F 0 z - 1) (z * deriv (dslope F 0) z)
  rw [← hrew, hsub_eq, norm_mul] at htri
  have hb1 := norm_dslope_sub_one_le_of_inOmegaAnalytic hF hz
  have hb2 := mul_le_mul_of_nonneg_left (norm_deriv_dslope_le_of_inOmegaAnalytic hF hz)
    (norm_nonneg z)
  exact eqOn_quadraticOmegaWitness_of_norm_dslope_sub_one_eq hF hz hz0 (by linarith)

/-- At any $z \in \mathbb{D} \setminus \{0\}$, $F(w) = w + \lambda \eta w^2$ with
$\eta = \overline{z} / \|z\|$ attains both upper bounds in (1.4) and (1.5) (`main.tex:104`). -/
theorem norm_quadraticOmegaWitness_eq_at_conj_div_norm {lam : ℝ} (hlam : 0 < lam)
    {z : ℂ} (hz0 : z ≠ 0) :
    let η : ℂ := conj z / (‖z‖ : ℂ)
    ‖η‖ = 1 ∧ ‖quadraticOmegaWitness lam η z‖ = ‖z‖ + lam * ‖z‖ ^ 2 ∧
      ‖deriv (quadraticOmegaWitness lam η) z‖ = 1 + 2 * lam * ‖z‖ := by
  intro η
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnorm_pos.ne'
  have hη : ‖η‖ = 1 := by simp [η, norm_real, div_self hnorm_pos.ne']
  have hηz : η * z = (‖z‖ : ℂ) := by
    dsimp [η]; rw [div_mul_eq_mul_div, mul_comm (conj z), mul_conj, normSq_eq_norm_sq, ofReal_pow,
      sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hval : quadraticOmegaWitness lam η z = ((1 + lam * ‖z‖ : ℝ) : ℂ) * z := by
    rw [quadraticOmegaWitness_apply, sq, ← mul_assoc ((lam : ℂ) * η), mul_assoc (lam : ℂ) η z, hηz]
    push_cast; ring
  have hderiv : deriv (quadraticOmegaWitness lam η) z = ((1 + 2 * lam * ‖z‖ : ℝ) : ℂ) := by
    rw [deriv_quadraticOmegaWitness, mul_assoc (2 * (lam : ℂ)) η z, hηz]; push_cast; ring
  refine ⟨hη, ?_, ?_⟩
  · rw [hval, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; ring
  · rw [hderiv, norm_real, Real.norm_of_nonneg (by positivity)]

/-- Equality characterization in the lower growth bound (1.4) of **Lemma 1.2 (`\label{l3}`,
`main.tex:104`)**: if $F \in \Omega(\lambda)$ attains $\|F(z)\| = \|z\| - \lambda \|z\|^2$ at some
$z \in \mathbb{D} \setminus \{0\}$, then $F(w) = w + \lambda \eta w^2$ on $\mathbb{D}$ for some
$\|\eta\| = 1$. -/
theorem exists_eqOn_quadraticOmegaWitness_of_norm_eq_sub {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖F z‖ = ‖z‖ - lam * ‖z‖ ^ 2) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ EqOn F (quadraticOmegaWitness lam η) (ball 0 1) := by
  have hrev := norm_sub_norm_le z (F z)
  rw [norm_sub_rev] at hrev
  have hsub_eq : ‖F z - z‖ = lam * ‖z‖ ^ 2 := by
    linarith [norm_sub_self_le_of_inOmegaAnalytic hF hz]
  rw [show F z - z = z * (dslope F 0 z - 1) by rw [hF.isNormalizedAnalytic.eq_mul_dslope z]; ring,
    norm_mul] at hsub_eq
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  exact eqOn_quadraticOmegaWitness_of_norm_dslope_sub_one_eq hF hz hz0 (by nlinarith)

/-- Equality characterization in the lower derivative bound (1.5) of **Lemma 1.2 (`\label{l3}`,
`main.tex:104`)**: if $F \in \Omega(\lambda)$ attains $\|F'(z)\| = 1 - 2 \lambda \|z\|$ at some
$z \in \mathbb{D} \setminus \{0\}$, then $F(w) = w + \lambda \eta w^2$ on $\mathbb{D}$ for some
$\|\eta\| = 1$. -/
theorem exists_eqOn_quadraticOmegaWitness_of_norm_deriv_eq_sub {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖deriv F z‖ = 1 - 2 * lam * ‖z‖) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ EqOn F (quadraticOmegaWitness lam η) (ball 0 1) := by
  have hFA := hF.isNormalizedAnalytic
  have hrev := norm_sub_norm_le (1 : ℂ) (deriv F z)
  rw [norm_one, norm_sub_rev] at hrev
  have hsub_eq : ‖deriv F z - 1‖ = 2 * lam * ‖z‖ := by
    linarith [norm_deriv_sub_one_le_of_inOmegaAnalytic hF hz]
  have hrew : deriv F z - 1 = (dslope F 0 z - 1) + z * deriv (dslope F 0) z := by
    rw [(hasDerivAt_dslope_mul_of_map_zero hFA.differentiableOn hFA.map_zero hz).deriv]; ring
  have htri := norm_add_le (dslope F 0 z - 1) (z * deriv (dslope F 0) z)
  rw [← hrew, hsub_eq, norm_mul] at htri
  have hb1 := norm_dslope_sub_one_le_of_inOmegaAnalytic hF hz
  have hb2 := mul_le_mul_of_nonneg_left (norm_deriv_dslope_le_of_inOmegaAnalytic hF hz)
    (norm_nonneg z)
  exact eqOn_quadraticOmegaWitness_of_norm_dslope_sub_one_eq hF hz hz0 (by linarith)

/-- At any $z \in \mathbb{D} \setminus \{0\}$, $F(w) = w + \lambda \eta w^2$ with
$\eta = -\overline{z} / \|z\|$ attains the lower growth bound (1.4) when $\lambda \|z\| \le 1$ and
the lower derivative bound (1.5) when $2 \lambda \|z\| \le 1$ (`main.tex:104`). -/
theorem norm_quadraticOmegaWitness_eq_sub_at_neg_conj_div_norm {lam : ℝ} {z : ℂ} (hz0 : z ≠ 0) :
    let η : ℂ := -(conj z / (‖z‖ : ℂ))
    ‖η‖ = 1 ∧
      (lam * ‖z‖ ≤ 1 → ‖quadraticOmegaWitness lam η z‖ = ‖z‖ - lam * ‖z‖ ^ 2) ∧
      (2 * lam * ‖z‖ ≤ 1 → ‖deriv (quadraticOmegaWitness lam η) z‖ = 1 - 2 * lam * ‖z‖) := by
  intro η
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnorm_pos.ne'
  have hη : ‖η‖ = 1 := by simp [η, norm_real, div_self hnorm_pos.ne']
  have hηz : η * z = -((‖z‖ : ℂ)) := by
    dsimp [η]
    rw [neg_mul, div_mul_eq_mul_div, mul_comm (conj z), mul_conj, normSq_eq_norm_sq, ofReal_pow,
      sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hval : quadraticOmegaWitness lam η z = ((1 - lam * ‖z‖ : ℝ) : ℂ) * z := by
    rw [quadraticOmegaWitness_apply, sq, ← mul_assoc ((lam : ℂ) * η), mul_assoc (lam : ℂ) η z, hηz]
    push_cast; ring
  have hderiv : deriv (quadraticOmegaWitness lam η) z = ((1 - 2 * lam * ‖z‖ : ℝ) : ℂ) := by
    rw [deriv_quadraticOmegaWitness, mul_assoc (2 * (lam : ℂ)) η z, hηz]; push_cast; ring
  refine ⟨hη, fun hle1 ↦ ?_, fun hle2 ↦ ?_⟩
  · rw [hval, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]; ring
  · rw [hderiv, norm_real, Real.norm_of_nonneg (by linarith)]

/-- For $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$ with $\|z\| < 1 / (2 \lambda)$,
$\mathrm{dslope}\, F\, 0(z) \ne 0$ and $1 - \lambda \|z\| \le \|\mathrm{dslope}\, F\, 0(z)\|$. -/
theorem dslope_ne_zero_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_rad : ‖z‖ < 1 / (2 * lam)) :
    dslope F 0 z ≠ 0 ∧ 1 - lam * ‖z‖ ≤ ‖dslope F 0 z‖ := by
  have hlam := hF.lam_pos
  have hlt : lam * ‖z‖ < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mp hz_rad; linarith
  have h1 := norm_sub_norm_le (1 : ℂ) (dslope F 0 z); rw [norm_one, norm_sub_rev] at h1
  have hle : 1 - lam * ‖z‖ ≤ ‖dslope F 0 z‖ := by
    linarith [norm_dslope_sub_one_le_of_inOmegaAnalytic hF hz]
  exact ⟨fun hzero ↦ by rw [hzero, norm_zero] at hle; linarith, hle⟩

/-- For $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$ with $\|z\| < 1 / (2 \lambda)$,
$\mathrm{Re}(z F'(z) / F(z)) = \mathrm{Re}(\mathrm{logDerivNormalized}\, F(z)) > 0$
(**Lemma 1.2**, `\label{l3}`, `main.tex:99`). -/
theorem re_logDerivNormalized_pos_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_rad : ‖z‖ < 1 / (2 * lam)) : 0 < (logDerivNormalized F z).re := by
  have hlam := hF.lam_pos; obtain ⟨_, hd_le⟩ := dslope_ne_zero_of_inOmegaAnalytic hF hz hz_rad
  have h2lam : 2 * lam * ‖z‖ < 1 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mp hz_rad; linarith
  have hpos_denom : 0 < 1 - lam * ‖z‖ := by linarith [mul_nonneg hlam.le (norm_nonneg z)]
  refine re_pos_of_norm_sub_one_lt_one ?_
  rw [logDerivNormalized_def, add_sub_cancel_left, norm_div, norm_mul]
  have hnum : ‖z‖ * ‖deriv (dslope F 0) z‖ ≤ lam * ‖z‖ := by
    nlinarith [norm_deriv_dslope_le_of_inOmegaAnalytic hF hz, norm_nonneg z]
  exact (div_le_div₀ (mul_nonneg hlam.le (norm_nonneg z)) hnum hpos_denom hd_le).trans_lt
    ((div_lt_one hpos_denom).mpr (by linarith))

/-- **Lemma 1.3 (`\label{l4}`, part 1: positive derivative real part, `main.tex:107-109`):**
For $F \in \Omega(\lambda)$ and $z \in \mathbb{D}$ with $\|z\| < 1 / (2 \lambda)$,
$\mathrm{Re}(F'(z)) > 0$. -/
theorem re_deriv_pos_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_rad : ‖z‖ < 1 / (2 * lam)) : 0 < (deriv F z).re := by
  have hlam := hF.lam_pos
  have h2lam : 2 * lam * ‖z‖ < 1 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mp hz_rad; linarith
  exact re_pos_of_norm_sub_one_lt_one
    ((norm_deriv_sub_one_le_of_inOmegaAnalytic hF hz).trans_lt h2lam)

/-- **Lemma 1.3 (`\label{l4}`, part 1: univalence in $|z| < 1 / (2 \lambda)$, `main.tex:107-109`):**
Every $F \in \Omega(\lambda)$ is injective on `Metric.ball (0 : ℂ) r` whenever
$r \le \min(1, 1 / (2 \lambda))$. -/
theorem injOn_ball_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {r : ℝ} (hr1 : r ≤ 1) (hr_rad : r ≤ 1 / (2 * lam)) :
    InjOn F (ball (0 : ℂ) r) := by
  intro z₁ hz₁ z₂ hz₂ hfeq; by_contra hne
  have hre := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) r)
    (fun z hz ↦ re_deriv_pos_of_inOmegaAnalytic hF (ball_subset_ball hr1 hz)
      ((mem_ball_zero_iff.mp hz).trans_le hr_rad)) hz₁ hz₂ hne
  rw [hfeq, sub_self, zero_div, zero_re] at hre; exact lt_irrefl 0 hre

/-- Every $F \in \Omega(\lambda)$ is univalent on `Metric.ball (0 : ℂ) (min 1 (1 / (2 * lam)))`
(**Lemma 1.3**, `\label{l4}`). -/
theorem injOn_ball_min_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ} (hF : InOmegaAnalytic lam F) :
    InjOn F (ball (0 : ℂ) (min 1 (1 / (2 * lam)))) :=
  injOn_ball_of_inOmegaAnalytic hF (min_le_left _ _) (min_le_right _ _)

/-- When $\lambda \ge 1 / 2$, every $F \in \Omega(\lambda)$ is univalent on
`Metric.ball (0 : ℂ) (1 / (2 * lam))` (**Lemma 1.3**, `\label{l4}`, `main.tex:107-109`). -/
theorem injOn_ball_inv_two_mul_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) (hlam : 1 / 2 ≤ lam) :
    InjOn F (ball (0 : ℂ) (1 / (2 * lam))) :=
  injOn_ball_of_inOmegaAnalytic hF (div_le_one_of_le₀ (by linarith) (by positivity)) le_rfl

/-- If $f : \mathbb{C} \to \mathbb{C}$ is holomorphic and injective on `Metric.ball (0 : ℂ) r`
($r > 0$) with $f(0) = 0$ and $\mathrm{Re}(z f'(z) / f(z)) > 0$ on $B(0, r) \setminus \{0\}$,
then $f(B(0, r))$ is starlike with respect to the origin. -/
private lemma starConvex_zero_image_ball_of_re_mul_deriv_div_pos {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r)) (hinj : InjOn f (ball 0 r))
    (hf0 : f 0 = 0) (hstar : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → 0 < (z * deriv f z / f z).re) :
    StarConvex ℝ 0 (f '' ball (0 : ℂ) r) := by
  have hU := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hinj
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  rw [starConvex_zero_iff]; rintro _ ⟨z₀, hz₀, rfl⟩ t ht0 ht1
  by_cases ht_zero : t = 0
  · subst ht_zero; rw [zero_smul]; exact ⟨0, h0_ball, hf0⟩
  by_cases hz₀_zero : z₀ = 0
  · subst hz₀_zero; rw [hf0, smul_zero]; exact ⟨0, h0_ball, hf0⟩
  by_cases ht_one : t = 1
  · subst ht_one; rw [one_smul]; exact mem_image_of_mem f hz₀
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_one
  set w : ℂ := f z₀; have hz₀_r : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  have hw_ne : w ≠ 0 := fun hw0 ↦ hz₀_zero (hinj hz₀ h0_ball (hw0.trans hf0.symm))
  set K : Set ℂ := f '' closedBall (0 : ℂ) ‖z₀‖
  have hK_sub : K ⊆ f '' ball (0 : ℂ) r := image_mono (closedBall_subset_ball hz₀_r)
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖z₀‖).image_of_continuousOn
    (hf.continuousOn.mono (closedBall_subset_ball hz₀_r))
  set g : ℂ → ℂ := Function.invFunOn f (ball 0 r)
  have hg_diff : DifferentiableOn ℂ g (f '' ball 0 r) :=
    DifferentiableOn.invFunOn hf isOpen_ball hinj
  have h_mono : ∀ a ∈ Icc t 1, (∀ s ∈ Icc a 1, (s : ℝ) • w ∈ f '' ball 0 r) →
      ∀ s ∈ Icc a 1, (s : ℝ) • w ∈ K := by
    intro a ha hseg
    set u : ℝ → ℂ := fun s ↦ g ((s : ℝ) • w); set u' : ℝ → ℂ := fun s ↦ w * deriv g ((s : ℝ) • w)
    set ψ : ℝ → ℝ := fun s ↦ normSq (u s)
    have hγ_d : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ (x : ℝ) • w) w s := fun s ↦ by
      simpa only [Complex.real_smul] using (show HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w s by
        simpa using (hasDerivAt_id s).ofReal_comp.mul_const w)
    have hu_d : ∀ s ∈ Icc a 1, HasDerivAt u (u' s) s := fun s hs ↦ by
      simpa [u, u', Function.comp_def, smul_eq_mul] using
        (hg_diff.differentiableAt (hU.mem_nhds (hseg s hs))).hasDerivAt.scomp s (hγ_d s)
    have hψ_d : ∀ s ∈ Icc a 1, HasDerivAt ψ (2 * (conj (u s) * u' s).re) s := fun s hs ↦ by
      have hre := reCLM.hasFDerivAt.comp_hasDerivAt s (hu_d s hs)
      have him := imCLM.hasFDerivAt.comp_hasDerivAt s (hu_d s hs)
      refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by
          simp [ψ, normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
      simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
        sub_neg_eq_add]; ring
    have hψ'_nonneg : ∀ s ∈ Icc a 1, 0 ≤ 2 * (conj (u s) * u' s).re := fun s hs ↦ by
      have hs_pos : 0 < s := ht_pos.trans_le (ha.1.trans hs.1)
      obtain ⟨z', hz'B, hfz'⟩ := hseg s hs
      have hu_eq : u s = z' := by dsimp only [u]; rw [← hfz']; exact hinj.leftInvOn_invFunOn hz'B
      have hu_mem : u s ∈ ball (0 : ℂ) r := hu_eq ▸ hz'B
      have hfu : f (u s) = (s : ℂ) * w := by
        rw [← Complex.real_smul]; exact Function.invFunOn_eq (hseg s hs)
      have hu_ne : u s ≠ 0 := fun hu0 ↦
        mul_ne_zero (ofReal_ne_zero.mpr hs_pos.ne') hw_ne (by rw [← hfu, hu0, hf0])
      have hdfu : deriv f (u s) ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hu_mem
      have hdg : deriv g ((s : ℝ) • w) = (deriv f (u s))⁻¹ := by
        have h1 := (TauCeti.hasDerivAt_invFunOn hf isOpen_ball hinj hu_mem).deriv
        rwa [hfu, ← Complex.real_smul] at h1
      have hfu_ne : f (u s) ≠ 0 := hfu ▸ mul_ne_zero (ofReal_ne_zero.mpr hs_pos.ne') hw_ne
      have hq_ne : u s * deriv f (u s) / f (u s) ≠ 0 := div_ne_zero (mul_ne_zero hu_ne hdfu) hfu_ne
      have hprod : conj (u s) * u' s =
          ((s⁻¹ * normSq (u s) : ℝ) : ℂ) * (u s * deriv f (u s) / f (u s))⁻¹ := by
        dsimp only [u']
        rw [hdg, show w = (s : ℂ)⁻¹ * f (u s) by
          rw [hfu, inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hs_pos.ne')],
          ofReal_mul, ofReal_inv, ← mul_conj (u s)]
        field_simp [hu_ne, hdfu, hfu_ne, ofReal_ne_zero.mpr hs_pos.ne']
      rw [hprod, re_ofReal_mul, inv_re]
      have := hstar (u s) hu_mem hu_ne; have := normSq_pos.mpr hq_ne; have := normSq_nonneg (u s)
      positivity
    have hmono_ψ : MonotoneOn ψ (Icc a 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a 1)
        (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hψ_d s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs ↦ hψ'_nonneg s (interior_subset hs))
    intro s hs
    have hle : ψ s ≤ ψ 1 := hmono_ψ hs ⟨ha.2, le_rfl⟩ hs.2
    have hu1 : u 1 = z₀ := by simpa [u, g, w] using hinj.leftInvOn_invFunOn hz₀
    rw [show ψ 1 = normSq z₀ by simp [ψ, hu1] ] at hle
    have hnorm_le : ‖u s‖ ≤ ‖z₀‖ := by
      dsimp only [ψ] at hle; rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hle
      nlinarith [norm_nonneg (u s), norm_nonneg z₀]
    exact ⟨u s, mem_closedBall_zero_iff.mpr hnorm_le, Function.invFunOn_eq (hseg s hs)⟩
  set Φ : Icc t 1 × Icc (0 : ℝ) 1 → ℂ := fun p ↦ ((1 - (p.2 : ℝ)) * (p.1 : ℝ) + (p.2 : ℝ)) • w
  have hΦ_cont : Continuous Φ := by
    change Continuous fun p : Icc t 1 × Icc (0 : ℝ) 1 ↦
      ((1 - (p.2 : ℝ)) * (p.1 : ℝ) + (p.2 : ℝ)) • w; fun_prop
  set S : Set (Icc t 1) := {a : Icc t 1 | ∀ u : Icc (0 : ℝ) 1, Φ (a, u) ∈ K}
  have hS_eq : S = {a : Icc t 1 | ∀ u : Icc (0 : ℝ) 1, Φ (a, u) ∈ f '' ball 0 r} := by
    ext a; refine ⟨fun ha u ↦ hK_sub (ha u), fun ha u ↦ ?_⟩
    have hseg : ∀ s ∈ Icc (a : ℝ) 1, (s : ℝ) • w ∈ f '' ball 0 r := fun s hs ↦ by
      by_cases ha1 : (a : ℝ) = 1
      · obtain rfl : s = 1 := by linarith [hs.1, hs.2]
        rw [one_smul]; exact mem_image_of_mem f hz₀
      · have hpos : 0 < 1 - (a : ℝ) := sub_pos.mpr (lt_of_le_of_ne a.2.2 ha1)
        let u₀ : Icc (0 : ℝ) 1 := ⟨(s - (a : ℝ)) / (1 - (a : ℝ)),
          ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos.le,
            (div_le_one hpos).mpr (by linarith [hs.2])⟩⟩
        have hΦ_eq : Φ (a, u₀) = (s : ℝ) • w := by
          dsimp only [Φ, u₀]; refine congrArg (· • w) ?_; field_simp [hpos.ne']; ring
        exact hΦ_eq ▸ ha u₀
    exact h_mono a.1 a.2 hseg _ ⟨by nlinarith [u.2.1, u.2.2, a.2.2],
      by nlinarith [u.2.1, u.2.2, a.2.2]⟩
  have h1_mem : (⟨1, right_mem_Icc.mpr ht_lt.le⟩ : Icc t 1) ∈ S := fun u ↦ by
    rw [show Φ (⟨1, right_mem_Icc.mpr ht_lt.le⟩, u) = w by simp [Φ] ]
    exact ⟨z₀, mem_closedBall_zero_iff.mpr le_rfl, rfl⟩
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ u : Icc (0 : ℝ) 1, (fun a : Icc t 1 ↦ Φ (a, u)) ⁻¹' K by ext a; simp [S] ]
    exact isClosed_iInter fun u ↦ hK_comp.isClosed.preimage
      (hΦ_cont.comp (continuous_id.prodMk continuous_const))
  have hS_open : IsOpen S := by
    rw [hS_eq, isOpen_iff_mem_nhds]; intro a ha
    obtain ⟨V, W, hV_open, _, haV, hW_univ, hVsub⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (hU.preimage hΦ_cont) (show {a} ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ⊆
        Φ ⁻¹' (f '' ball 0 r) by
          rintro ⟨a', u'⟩ ⟨ha', _⟩; simp only [mem_singleton_iff] at ha'; subst ha'; exact ha u')
    exact mem_of_superset (hV_open.mem_nhds (haV rfl)) fun a' ha' u' ↦
      hVsub ⟨ha', hW_univ (mem_univ u')⟩
  have hconn := Subtype.connectedSpace (isConnected_Icc ht_lt.le)
  have hS_univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨1, right_mem_Icc.mpr ht_lt.le⟩, h1_mem⟩
  have ht_mem : (⟨t, left_mem_Icc.mpr ht_lt.le⟩ : Icc t 1) ∈ S := hS_univ ▸ mem_univ _
  simpa [Φ] using hK_sub (ht_mem ⟨0, left_mem_Icc.mpr zero_le_one⟩)

/-- **Lemma 1.2 (`\label{l3}`, radius of starlikeness $1 / (2 \lambda)$, `main.tex:98-99`):**
For every $F \in \Omega(\lambda)$ and $0 < r \le \min(1, 1 / (2 \lambda))$, $F$ maps
`Metric.ball (0 : ℂ) r` univalently onto a domain starlike with respect to the origin. -/
theorem starConvex_zero_image_ball_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr_rad : r ≤ 1 / (2 * lam)) : StarConvex ℝ 0 (F '' ball (0 : ℂ) r) := by
  have hFA := hF.isNormalizedAnalytic; have hinj := injOn_ball_of_inOmegaAnalytic hF hr1 hr_rad
  refine starConvex_zero_image_ball_of_re_mul_deriv_div_pos hr0
    (hFA.differentiableOn.mono (ball_subset_ball hr1)) hinj hFA.map_zero (fun z hz hz0 ↦ ?_)
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1 hz
  have hFz_ne : F z ≠ 0 := fun h0 ↦ hz0 (hinj hz (mem_ball_self hr0) (h0.trans hFA.map_zero.symm))
  rw [← logDerivNormalized_eq_mul_deriv_div
    (hFA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz1)) hFA.map_zero hz0 hFz_ne]
  exact re_logDerivNormalized_pos_of_inOmegaAnalytic hF hz1
    ((mem_ball_zero_iff.mp hz).trans_le hr_rad)

/-- For $F \in \Omega(\lambda)$ and $0 < r \le \min(1, 1 / (2 \lambda))$, the rescaled function
$w \mapsto r^{-1} F(r w)$ belongs to `Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_rescaled_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr_rad : r ≤ 1 / (2 * lam)) :
    IsStarlikeOfOrder 0 (fun w ↦ (r : ℂ)⁻¹ * F ((r : ℂ) * w)) := by
  have hFA := hF.isNormalizedAnalytic; have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  set Fr : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * F ((r : ℂ) * w)
  have hrw_ball : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) r := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hw)
  have hrw_unit : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw ↦
    ball_subset_ball hr1 (hrw_ball w hw)
  have hFr_d : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt Fr (deriv F ((r : ℂ) * w)) w := fun w hw ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (r : ℂ)
    have h2 :=
      (hFA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hrw_unit w hw))).hasDerivAt
    exact ((h2.comp w h1).const_mul (r : ℂ)⁻¹).congr_deriv
      (by rw [mul_comm (deriv F _), ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul])
  have hFr_norm : IsNormalizedAnalytic Fr := isNormalizedAnalytic_iff.mpr
    ⟨fun w hw ↦ (hFr_d w hw).differentiableAt.differentiableWithinAt, by simp [Fr, hFA.map_zero],
      by simpa [hFA.deriv_zero] using (hFr_d 0 (mem_ball_self one_pos)).deriv⟩
  have hdslope : ∀ w : ℂ, dslope Fr 0 w = dslope F 0 ((r : ℂ) * w) := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [hFr_norm.dslope_zero, mul_zero, hFA.dslope_zero]
    · rw [hFr_norm.dslope_eq_div hw0, hFA.dslope_eq_div (mul_ne_zero hr_ne hw0)]
      dsimp [Fr]; field_simp [hr_ne, hw0]
  have hd_ne : ∀ w ∈ ball (0 : ℂ) 1, dslope Fr 0 w ≠ 0 := fun w hw ↦ by
    rw [hdslope w]
    exact (dslope_ne_zero_of_inOmegaAnalytic hF (hrw_unit w hw)
      ((mem_ball_zero_iff.mp (hrw_ball w hw)).trans_le hr_rad)).1
  rw [isStarlikeOfOrder_zero_iff]; refine ⟨hFr_norm, hd_ne, fun w hw ↦ ?_⟩
  rw [hFr_norm.logDerivNormalized_eq_deriv_div_dslope hw (hd_ne w hw), (hFr_d w hw).deriv,
    hdslope w, ← hFA.logDerivNormalized_eq_deriv_div_dslope (hrw_unit w hw)
      (hdslope w ▸ hd_ne w hw)]
  exact re_logDerivNormalized_pos_of_inOmegaAnalytic hF (hrw_unit w hw)
    ((mem_ball_zero_iff.mp (hrw_ball w hw)).trans_le hr_rad)

/-- Sharpness of the radius $1 / (2 \lambda)$ in **Lemmas 1.2 and 1.3 (`\label{l3}`,
`\label{l4}`)**: for $\lambda > 1 / 2$, $F(z) = z - \lambda z^2 \in \Omega(\lambda)$ has
$F'(1 / (2 \lambda)) = 0$ inside `Metric.ball (0 : ℂ) 1`, so $F$ is not injective on any open
disc `Metric.ball (0 : ℂ) R` with $1 / (2 \lambda) < R \le 1$. -/
theorem deriv_quadraticOmegaWitness_neg_one_at_inv_two_mul {lam : ℝ} (hlam : 1 / 2 < lam) :
    InOmegaAnalytic lam (quadraticOmegaWitness lam (-1)) ∧
      ((1 / (2 * lam) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 ∧
      deriv (quadraticOmegaWitness lam (-1)) ((1 / (2 * lam) : ℝ) : ℂ) = 0 ∧
      ∀ R : ℝ, 1 / (2 * lam) < R → ¬ InjOn (quadraticOmegaWitness lam (-1)) (ball (0 : ℂ) R) := by
  have hlam_pos : 0 < lam := by linarith
  have hmem : ((1 / (2 * lam) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hderiv : deriv (quadraticOmegaWitness lam (-1)) ((1 / (2 * lam) : ℝ) : ℂ) = 0 := by
    rw [deriv_quadraticOmegaWitness]; push_cast; field_simp [hlam_pos.ne']; ring
  refine ⟨inOmegaAnalytic_quadraticOmegaWitness hlam_pos (by simp), hmem, hderiv,
    fun R hR hinj ↦ ?_⟩
  have hmem_R : ((1 / (2 * lam) : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; exact hR
  exact TauCeti.deriv_ne_zero_of_injOn
    (fun z _ ↦
      (hasDerivAt_quadraticOmegaWitness lam (-1) z).differentiableAt.differentiableWithinAt)
    isOpen_ball hinj hmem_R hderiv

/-! ### Lemma 1.3 (`\label{l4}`, `main.tex:107-109`): Radius of convexity $1 / (4 \lambda)$ -/

private lemma deriv_deriv_eq_two_mul_deriv_dslope_add_mul {F : ℂ → ℂ}
    (hFA : IsNormalizedAnalytic F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv F) z = 2 * deriv (dslope F 0) z + z * deriv (deriv (dslope F 0)) z := by
  set g : ℂ → ℂ := dslope F 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hFA.differentiableOn_dslope
  have hdg_diff : DifferentiableOn ℂ (deriv g) (ball 0 1) := hg_diff.deriv isOpen_ball
  have hg_at := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hdg_at := (hdg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hev : deriv F =ᶠ[𝓝 z] fun w ↦ g w + w * deriv g w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      (hasDerivAt_dslope_mul_of_map_zero hFA.differentiableOn hFA.map_zero hw).deriv
  rw [((hg_at.add ((hasDerivAt_id' z).fun_mul hdg_at)).congr_of_eventuallyEq hev).deriv]; ring

/-- Schwarz–Pick second-derivative bound for $F \in \Omega(\lambda)$: on the disc
$\|z\| \le 1 / 2$, $\|F''(z)\| \le 2 \lambda$. -/
theorem norm_deriv_deriv_le_two_mul_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz_half : ‖z‖ ≤ 1 / 2) :
    ‖deriv (deriv F) z‖ ≤ 2 * lam := by
  have hFA := hF.isNormalizedAnalytic; have hlam := hF.lam_pos; set g : ℂ → ℂ := dslope F 0
  have hdg_diff : DifferentiableOn ℂ (deriv g) (ball 0 1) :=
    hFA.differentiableOn_dslope.deriv isOpen_ball
  rw [deriv_deriv_eq_two_mul_deriv_dslope_add_mul hFA hz]
  have htri := norm_add_le (2 * deriv (dslope F 0) z) (z * deriv (deriv (dslope F 0)) z)
  simp only [norm_mul, Complex.norm_ofNat] at htri
  have hdg_le : ‖deriv (dslope F 0) z‖ ≤ lam := norm_deriv_dslope_le_of_inOmegaAnalytic hF hz
  by_cases hex : ∃ c ∈ ball (0 : ℂ) 1, ‖deriv g c‖ = lam
  · obtain ⟨c, hc, hce⟩ := hex
    have hmax : IsMaxOn (norm ∘ deriv g) (ball 0 1) c := fun w hw ↦ by
      change ‖deriv g w‖ ≤ ‖deriv g c‖; rw [hce]
      exact norm_deriv_dslope_le_of_inOmegaAnalytic hF hw
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hdg_diff hc hmax
    have hddg0 : deriv (deriv (dslope F 0)) z = 0 := by
      have hev : deriv (dslope F 0) =ᶠ[𝓝 z] fun _ ↦ deriv g c :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hconst hw
      rw [hev.deriv_eq, deriv_const]
    rw [hddg0, mul_zero, add_zero, norm_mul, Complex.norm_ofNat]; linarith
  · push Not at hex
    set φ : ℂ → ℂ := fun w ↦ (lam : ℂ)⁻¹ * deriv g w
    have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := hdg_diff.const_mul (lam : ℂ)⁻¹
    have hφ_maps : MapsTo φ (ball 0 1) (ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hlam.le,
        inv_mul_lt_iff₀ hlam, mul_one]
      exact lt_of_le_of_ne (norm_deriv_dslope_le_of_inOmegaAnalytic hF hw) (hex w hw)
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff hφ_maps hz
    have hdφ : deriv φ z = (lam : ℂ)⁻¹ * deriv (deriv g) z :=
      (((hdg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul
        (lam : ℂ)⁻¹).deriv
    have hnorm_φ : ‖φ z‖ = ‖deriv g z‖ / lam := by
      simp [φ, norm_real, Real.norm_of_nonneg hlam.le, div_eq_inv_mul]
    have hnorm_dφ : ‖deriv φ z‖ = ‖deriv (deriv g) z‖ / lam := by
      simp [hdφ, norm_real, Real.norm_of_nonneg hlam.le, div_eq_inv_mul]
    rw [hnorm_φ, hnorm_dφ] at hsp
    have h1_sub_z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1_sub_φ : 0 < 1 - (‖deriv g z‖ / lam) ^ 2 := by
      have : ‖deriv g z‖ / lam < 1 := (div_lt_one hlam).mpr (lt_of_le_of_ne hdg_le (hex z hz))
      nlinarith [div_nonneg (norm_nonneg (deriv g z)) hlam.le]
    have hddg_le : ‖deriv (deriv g) z‖ * (1 - ‖z‖ ^ 2) ≤ lam * (1 - (‖deriv g z‖ / lam) ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ h1_sub_φ h1_sub_z).mp hsp) hlam.le
      rw [← mul_assoc, mul_div_cancel₀ _ hlam.ne'] at h2; linarith
    have hquad : lam * (1 - (‖deriv g z‖ / lam) ^ 2) ≤ 2 * (lam - ‖deriv g z‖) := by
      rw [show lam * (1 - (‖deriv g z‖ / lam) ^ 2) =
          (lam - ‖deriv g z‖) * (1 + ‖deriv g z‖ / lam) by field_simp [hlam.ne']; ring]
      have : 1 + ‖deriv g z‖ / lam ≤ 2 := by have := (div_le_one hlam).mpr hdg_le; linarith
      nlinarith
    have hz_le_sub : ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hprod_le : ‖z‖ * ‖deriv (deriv g) z‖ * (1 - ‖z‖ ^ 2) ≤
        2 * (lam - ‖deriv g z‖) * (1 - ‖z‖ ^ 2) := by
      calc ‖z‖ * ‖deriv (deriv g) z‖ * (1 - ‖z‖ ^ 2)
          = ‖z‖ * (‖deriv (deriv g) z‖ * (1 - ‖z‖ ^ 2)) := by ring
        _ ≤ ‖z‖ * (2 * (lam - ‖deriv g z‖)) :=
            mul_le_mul_of_nonneg_left (hddg_le.trans hquad) (norm_nonneg z)
        _ ≤ (1 - ‖z‖ ^ 2) * (2 * (lam - ‖deriv g z‖)) :=
            mul_le_mul_of_nonneg_right hz_le_sub (by linarith)
        _ = 2 * (lam - ‖deriv g z‖) * (1 - ‖z‖ ^ 2) := by ring
    linarith [le_of_mul_le_mul_right hprod_le h1_sub_z]

/-- For $F \in \Omega(\lambda)$ and $\|z\| < \min(1 / 2, 1 / (4 \lambda))$,
$\mathrm{Re}(1 + z F''(z) / F'(z)) > 0$ (**Lemma 1.3**, `\label{l4}`, `main.tex:107-109`). -/
theorem re_one_add_mul_deriv_div_pos_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {z : ℂ} (hz_half : ‖z‖ < 1 / 2)
    (hz_rad : ‖z‖ < 1 / (4 * lam)) : 0 < (1 + z * deriv (deriv F) z / deriv F z).re := by
  have hlam := hF.lam_pos
  have hz : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_half.trans (by norm_num))
  have h4lam : 4 * lam * ‖z‖ < 1 := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * lam)).mp hz_rad; linarith
  have hdenom_pos : 0 < 1 - 2 * lam * ‖z‖ := by linarith
  have hdf_ge := one_sub_two_mul_le_norm_deriv_of_inOmegaAnalytic hF hz
  have hdd_le : ‖z * deriv (deriv F) z‖ ≤ 2 * lam * ‖z‖ := by
    rw [norm_mul, mul_comm ‖z‖]
    exact mul_le_mul_of_nonneg_right
      (norm_deriv_deriv_le_two_mul_of_inOmegaAnalytic hF hz hz_half.le) (norm_nonneg z)
  refine re_pos_of_norm_sub_one_lt_one ?_; rw [add_sub_cancel_left, norm_div]
  exact (div_le_div₀ (by positivity) hdd_le hdenom_pos hdf_ge).trans_lt
    ((div_lt_one hdenom_pos).mpr (by linarith))

/-- **Lemma 1.3 (`\label{l4}`, part 2: convexity in $|z| < 1 / (4 \lambda)$, `main.tex:107-109`):**
For every $F \in \Omega(\lambda)$ and $0 < r \le \min(1 / 2, 1 / (4 \lambda))$, $F$ maps
`Metric.ball (0 : ℂ) r` univalently onto a convex domain. -/
theorem convex_image_ball_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) {r : ℝ} (hr0 : 0 < r) (hr_half : r ≤ 1 / 2)
    (hr_rad : r ≤ 1 / (4 * lam)) : Convex ℝ (F '' ball (0 : ℂ) r) := by
  have hFA := hF.isNormalizedAnalytic; have hlam := hF.lam_pos
  have hr1 : r ≤ 1 := hr_half.trans (by norm_num)
  have hr_2lam : r ≤ 1 / (2 * lam) :=
    hr_rad.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hinj_r : InjOn F (ball 0 r) := injOn_ball_of_inOmegaAnalytic hF hr1 hr_2lam
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  set Fr : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * F ((r : ℂ) * w)
  have hrw_ball : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) r := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hw)
  have hrw_unit : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw ↦
    ball_subset_ball hr1 (hrw_ball w hw)
  have hFr_d : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt Fr (deriv F ((r : ℂ) * w)) w := fun w hw ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (r : ℂ)
    have h2 :=
      (hFA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hrw_unit w hw))).hasDerivAt
    exact ((h2.comp w h1).const_mul (r : ℂ)⁻¹).congr_deriv
      (by rw [mul_comm (deriv F _), ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul])
  have hFr_dd : ∀ w ∈ ball (0 : ℂ) 1,
      deriv (deriv Fr) w = (r : ℂ) * deriv (deriv F) ((r : ℂ) * w) := fun w hw ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (r : ℂ)
    have h2 := ((hFA.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (hrw_unit w hw))).hasDerivAt
    have hev : deriv Fr =ᶠ[𝓝 w] (deriv F ∘ fun u ↦ (r : ℂ) * u) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ (hFr_d u hu).deriv
    exact (((h2.comp w h1).congr_of_eventuallyEq hev).deriv).trans (mul_comm _ _)
  have hFr_diff : DifferentiableOn ℂ Fr (ball 0 1) :=
    fun w hw ↦ (hFr_d w hw).differentiableAt.differentiableWithinAt
  have hFr_inj : InjOn Fr (ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq ↦
    mul_left_cancel₀ hr_ne (hinj_r (hrw_ball w₁ hw₁) (hrw_ball w₂ hw₂)
      (mul_left_cancel₀ (inv_ne_zero hr_ne) heq))
  have hFr_conv : Convex ℝ (Fr '' ball (0 : ℂ) 1) :=
    convex_image_ball_of_re_one_add_mul_deriv_div_pos hFr_diff hFr_inj fun w hw ↦ by
      rw [(hFr_d w hw).deriv, hFr_dd w hw, ← mul_assoc, mul_comm w (r : ℂ)]
      have hnorm_rw : ‖(r : ℂ) * w‖ < r := mem_ball_zero_iff.mp (hrw_ball w hw)
      exact re_one_add_mul_deriv_div_pos_of_inOmegaAnalytic hF
        (hnorm_rw.trans_le hr_half) (hnorm_rw.trans_le hr_rad)
  have himg : F '' ball (0 : ℂ) r = (r • ·) '' (Fr '' ball (0 : ℂ) 1) := by
    ext u; simp only [mem_image, Complex.real_smul, Fr]; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(r : ℂ)⁻¹ * F z, ⟨(r : ℂ)⁻¹ * z, ?_, by rw [mul_inv_cancel_left₀ hr_ne]⟩,
        mul_inv_cancel_left₀ hr_ne (F z)⟩
      rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le,
        inv_mul_lt_iff₀ hr0, mul_one]
      exact mem_ball_zero_iff.mp hz
    · rintro ⟨v, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨(r : ℂ) * w, hrw_ball w hw, (mul_inv_cancel_left₀ hr_ne _).symm⟩
  rw [himg]; exact hFr_conv.smul r

/-- When $\lambda \ge 1 / 2$, every $F \in \Omega(\lambda)$ maps
`Metric.ball (0 : ℂ) (1 / (4 * lam))` onto a convex domain (**Lemma 1.3**, `\label{l4}`). -/
theorem convex_image_ball_inv_four_mul_of_inOmegaAnalytic {lam : ℝ} {F : ℂ → ℂ}
    (hF : InOmegaAnalytic lam F) (hlam : 1 / 2 ≤ lam) :
    Convex ℝ (F '' ball (0 : ℂ) (1 / (4 * lam))) :=
  convex_image_ball_of_inOmegaAnalytic hF (by have := hF.lam_pos; positivity)
    (by rw [div_le_div_iff₀ (by have := hF.lam_pos; positivity) (by norm_num)]; linarith) le_rfl

/-- Cubic polynomial $F(z) = z + \frac{\lambda}{2} z^3$, witnessing that the convexity radius
$1 / (4 \lambda)$ claimed in **Lemma 1.3 (`\label{l4}`)** fails for $\lambda \in [1/4, 1/2)$. -/
def cubicNonConvexWitness (lam : ℝ) (z : ℂ) : ℂ := z + ((lam / 2 : ℝ) : ℂ) * z ^ 3

theorem cubicNonConvexWitness_def (lam : ℝ) :
    cubicNonConvexWitness lam = fun z ↦ z + ((lam / 2 : ℝ) : ℂ) * z ^ 3 := by rfl

@[simp, grind =] theorem cubicNonConvexWitness_apply (lam : ℝ) (z : ℂ) :
    cubicNonConvexWitness lam z = z + ((lam / 2 : ℝ) : ℂ) * z ^ 3 := by rfl

/-- For every $\lambda > 0$, $F(z) = z + \frac{\lambda}{2} z^3 \in \Omega(\lambda)$. -/
theorem inOmegaAnalytic_cubicNonConvexWitness {lam : ℝ} (hlam : 0 < lam) :
    InOmegaAnalytic lam (cubicNonConvexWitness lam) := by
  have hd (z : ℂ) : HasDerivAt (cubicNonConvexWitness lam)
      (1 + ((3 * lam / 2 : ℝ) : ℂ) * z ^ 2) z := by
    rw [cubicNonConvexWitness_def]
    refine ((hasDerivAt_id' z).add ((hasDerivAt_pow 3 z).const_mul _)).congr_deriv ?_
    push_cast; ring
  rw [inOmegaAnalytic_iff]
  refine ⟨hlam, isNormalizedAnalytic_iff.mpr
      ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt,
        by simp, by rw [(hd 0).deriv]; simp⟩, fun z hz ↦ ?_⟩
  rw [cubicNonConvexWitness_apply, (hd z).deriv]
  have heq : z + ((lam / 2 : ℝ) : ℂ) * z ^ 3 - z * (1 + ((3 * lam / 2 : ℝ) : ℂ) * z ^ 2) =
      -((lam : ℂ) * z ^ 3) := by push_cast; ring
  rw [heq, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hlam.le, norm_pow]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpow : ‖z‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by decide)
  nlinarith

private lemma not_convex_image_ball_cubicNonConvexWitness_of_params {lam r x t : ℝ}
    (hlam0 : 0 < lam) (hlam_lt : 3 * lam / 2 < 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hxt : x ^ 2 + t ^ 2 < r ^ 2)
    (hmid : r - (lam / 2) * r ^ 3 < t + (lam / 2) * (3 * x ^ 2 * t - t ^ 3)) :
    ¬ Convex ℝ (cubicNonConvexWitness lam '' ball (0 : ℂ) r) := by
  have hre (z : ℂ) : (cubicNonConvexWitness lam z).re =
      z.re * (1 + (lam / 2) * (z.re ^ 2 - 3 * z.im ^ 2)) := by
    simp only [cubicNonConvexWitness_apply, add_re, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, pow_succ, pow_zero, one_mul, mul_im]
    ring
  have him (z : ℂ) : (cubicNonConvexWitness lam z).im =
      z.im + (lam / 2) * (3 * z.re ^ 2 * z.im - z.im ^ 3) := by
    simp only [cubicNonConvexWitness_apply, add_im, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero, pow_succ, pow_zero, one_mul, mul_re]
    ring
  intro hconv
  let z₁ : ℂ := ⟨x, t⟩; let z₂ : ℂ := ⟨-x, t⟩
  have hz₁ : z₁ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z₁) hr0.le, ← normSq_eq_norm_sq,
      Complex.normSq_apply]
    simpa [z₁, sq] using hxt
  have hz₂ : z₂ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg z₂) hr0.le, ← normSq_eq_norm_sq,
      Complex.normSq_apply]
    simpa [z₂, sq] using hxt
  have hm_mem : (1 / 2 : ℝ) • cubicNonConvexWitness lam z₁ +
      (1 / 2 : ℝ) • cubicNonConvexWitness lam z₂ ∈ cubicNonConvexWitness lam '' ball (0 : ℂ) r :=
    hconv ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  rcases hm_mem with ⟨w, hw, hwm⟩
  have hw_sq : w.re ^ 2 + w.im ^ 2 < r ^ 2 := by
    have hwn := mem_ball_zero_iff.mp hw
    have := (sq_lt_sq₀ (norm_nonneg w) hr0.le).mpr hwn
    rwa [← normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
  have hre0 : (cubicNonConvexWitness lam w).re = 0 := by
    rw [hwm]; simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      hre, z₁, z₂]; ring
  rw [hre] at hre0
  have hfac_pos : 0 < 1 + (lam / 2) * (w.re ^ 2 - 3 * w.im ^ 2) := by
    have h1 : w.im ^ 2 < 1 := by nlinarith [sq_nonneg w.re, sq_nonneg (r - 1)]
    nlinarith [sq_nonneg w.re]
  have hwre0 : w.re = 0 := (mul_eq_zero.mp hre0).resolve_right hfac_pos.ne'
  have hwim_lt : w.im < r := by
    have : w.im ^ 2 < r ^ 2 := by rw [hwre0] at hw_sq; linarith
    nlinarith [sq_nonneg (w.im - r)]
  have hwim_sq : w.im ^ 2 < 1 := by nlinarith [sq_nonneg (r - 1)]
  have him_lt : (cubicNonConvexWitness lam w).im < r - (lam / 2) * r ^ 3 := by
    rw [him, hwre0]
    have hdiff : (r - (lam / 2) * r ^ 3) - (w.im + (lam / 2) * (3 * 0 ^ 2 * w.im - w.im ^ 3)) =
        (r - w.im) * (1 - (lam / 2) * (r ^ 2 + r * w.im + w.im ^ 2)) := by ring
    have hquad : r ^ 2 + r * w.im + w.im ^ 2 < 3 := by
      have : r * w.im ≤ (r ^ 2 + w.im ^ 2) / 2 := by nlinarith [sq_nonneg (r - w.im)]
      nlinarith [sq_nonneg (r - 1)]
    have hpos2 : 0 < 1 - (lam / 2) * (r ^ 2 + r * w.im + w.im ^ 2) := by nlinarith
    have hpos1 : 0 < r - w.im := by linarith
    nlinarith [mul_pos hpos1 hpos2]
  have him_eq : (cubicNonConvexWitness lam w).im = t + (lam / 2) * (3 * x ^ 2 * t - t ^ 3) := by
    rw [hwm]; simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      him, z₁, z₂]; ring
  linarith

/-- **Erratum counterexample for Lemma 1.3 (`\label{l4}`, convexity radius at $\lambda = 1/4$):**
At $\lambda = 1/4$, the cubic polynomial $F(z) = z + \frac{1}{8} z^3$ belongs to $\Omega(1/4)$,
yet its image of $|z| < 1 / (4 \lambda) = 1$ is not convex. -/
theorem not_convex_image_ball_cubicNonConvexWitness_quarter :
    InOmegaAnalytic (1 / 4) (cubicNonConvexWitness (1 / 4)) ∧
      ¬ Convex ℝ (cubicNonConvexWitness (1 / 4) '' ball (0 : ℂ) (1 / (4 * (1 / 4 : ℝ)))) := by
  refine ⟨inOmegaAnalytic_cubicNonConvexWitness (by norm_num), ?_⟩
  rw [show (1 : ℝ) / (4 * (1 / 4 : ℝ)) = 1 by norm_num]
  exact not_convex_image_ball_cubicNonConvexWitness_of_params
    (lam := 1 / 4) (r := 1) (x := 3 / 10) (t := 952 / 1000)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- **Erratum counterexample for Lemma 1.3 (`\label{l4}`, strict interior radius at
$\lambda = 13/50$):**
At $\lambda = 13/50 < 1/2$, we have $1 / (4 \lambda) = 25 / 26 < 1$ (strictly inside $\mathbb{D}$),
$F(z) = z + \frac{13}{100} z^3 \in \Omega(13/50)$, yet $F(\{z : |z| < 1 / (4\lambda)\})$ is not
convex. -/
theorem not_convex_image_ball_cubicNonConvexWitness_strict :
    InOmegaAnalytic (13 / 50) (cubicNonConvexWitness (13 / 50)) ∧
      (1 : ℝ) / (4 * (13 / 50 : ℝ)) < 1 ∧
      ¬ Convex ℝ (cubicNonConvexWitness (13 / 50) '' ball (0 : ℂ) (1 / (4 * (13 / 50 : ℝ)))) := by
  refine ⟨inOmegaAnalytic_cubicNonConvexWitness (by norm_num), by norm_num, ?_⟩
  rw [show (1 : ℝ) / (4 * (13 / 50 : ℝ)) = 25 / 26 by norm_num]
  exact not_convex_image_ball_cubicNonConvexWitness_of_params
    (lam := 13 / 50) (r := 25 / 26) (x := 3 / 10) (t := 913 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Lemmas 1.4 (`\label{l5}`), 1.5 (`\label{l6}`), and 1.6 (`\label{l7}`, `main.tex:111-125`) -/

private lemma hasDerivAt_mul_deriv_sub {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ w * deriv F w - F w) (z * deriv (deriv F) z) z := by
  have hf_at := (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hdf_at := ((hF.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  exact (((hasDerivAt_id' z).fun_mul hdf_at).fun_sub hf_at).congr_deriv (by ring)

private lemma norm_le_mul_pow_of_norm_deriv_le {Φ : ℂ → ℂ} {C : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hΦ : DifferentiableOn ℂ Φ (ball 0 1)) (hΦ0 : Φ 0 = 0)
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv Φ w‖ ≤ (k : ℝ) * C * ‖w‖ ^ (k - 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖Φ z‖ ≤ C * ‖z‖ ^ k := by
  let f : ℝ → ℂ := fun t ↦ Φ ((t : ℂ) * z); let f' : ℝ → ℂ := fun t ↦ z * deriv Φ ((t : ℂ) * z)
  let B : ℝ → ℝ := fun t ↦ C * ‖z‖ ^ k * t ^ k
  let B' : ℝ → ℝ := fun t ↦ C * ‖z‖ ^ k * ((k : ℝ) * t ^ (k - 1))
  have htz : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    simpa [f, f', Function.comp_def, smul_eq_mul, mul_comm] using
      (hΦ.differentiableAt (isOpen_ball.mem_nhds (htz t ht))).hasDerivAt.scomp t h1
  have hB_d : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    simpa [B, B'] using ((hasDerivAt_pow k t).const_mul (C * ‖z‖ ^ k))
  have h0 : ‖f 0‖ ≤ B 0 := by simp [f, B, hΦ0, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf_d t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    h0 hB_d (fun t ht ↦ ?_) (right_mem_Icc.mpr zero_le_one)
  · simpa [f, B] using hle
  · dsimp only [f', B']; rw [norm_mul]
    have hb := hbound ((t : ℂ) * z) (htz t (Ico_subset_Icc_self ht))
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1, mul_pow] at hb
    have hpow : ‖z‖ * (t ^ (k - 1) * ‖z‖ ^ (k - 1)) = ‖z‖ ^ k * t ^ (k - 1) := by
      rw [mul_comm (t ^ (k - 1)), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    calc ‖z‖ * ‖deriv Φ ((t : ℂ) * z)‖
        ≤ ‖z‖ * ((k : ℝ) * C * (t ^ (k - 1) * ‖z‖ ^ (k - 1))) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg z)
      _ = (k : ℝ) * C * (‖z‖ * (t ^ (k - 1) * ‖z‖ ^ (k - 1))) := by ring
      _ = C * ‖z‖ ^ k * ((k : ℝ) * t ^ (k - 1)) := by rw [hpow]; ring

/-- **Lemma 1.4 (`\label{l5}`, `main.tex:111-113`):**
If $F \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic F`), $\lambda > 0$, and
$\|F''(z)\| \le 2 \lambda$ for all $z \in \mathbb{D}$, then $F \in \Omega(\lambda)$. -/
theorem inOmegaAnalytic_of_norm_deriv_deriv_le {lam : ℝ} {F : ℂ → ℂ}
    (hlam : 0 < lam) (hFA : IsNormalizedAnalytic F)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (deriv F) z‖ ≤ 2 * lam) :
    InOmegaAnalytic lam F := by
  rw [inOmegaAnalytic_iff]; refine ⟨hlam, hFA, fun z hz ↦ ?_⟩
  let Φ : ℂ → ℂ := fun w ↦ w * deriv F w - F w
  have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) :=
    fun w hw ↦ (hasDerivAt_mul_deriv_sub hFA.differentiableOn hw).differentiableAt
      |>.differentiableWithinAt
  have hle := norm_le_mul_pow_of_norm_deriv_le (k := 2) (C := lam) (by omega) hΦ_diff
    (by simp [Φ, hFA.map_zero])
    (fun w hw ↦ by
      rw [(hasDerivAt_mul_deriv_sub hFA.differentiableOn hw).deriv, norm_mul]
      push_cast; nlinarith [hbound w hw, norm_nonneg w]) hz
  rw [norm_sub_rev]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  exact hle.trans_lt (by nlinarith)

/-- Sharpness of $2 \lambda$ in **Lemma 1.4 (`\label{l5}`, `main.tex:112-113`)**:
for any $M > 2 \lambda > 0$, $F(z) = z + (M / 2) z^2 \in \mathcal{A}$ satisfies
$\|F''(z)\| = M \le M$ on $\mathbb{D}$ yet does not belong to $\Omega(\lambda)$. -/
theorem exists_not_inOmegaAnalytic_of_gt_two_mul {lam M : ℝ}
    (hlam : 0 < lam) (hM : 2 * lam < M) :
    let F := quadraticOmegaWitness (M / 2) 1
    IsNormalizedAnalytic F ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖deriv (deriv F) z‖ ≤ M) ∧
      ¬ InOmegaAnalytic lam F := by
  intro F; have hM_pos : 0 < M := by linarith
  have hFA : IsNormalizedAnalytic F :=
    (inOmegaAnalytic_quadraticOmegaWitness (lam := M / 2) (η := 1) (by linarith) norm_one)
      |>.isNormalizedAnalytic
  have hdd : ∀ z : ℂ, deriv (deriv F) z = (M : ℂ) := fun z ↦ by
    rw [show deriv F = fun w ↦ 1 + (M : ℂ) * w from funext fun w ↦ by
      dsimp [F]; rw [deriv_quadraticOmegaWitness]; push_cast; ring]
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (M : ℂ)).const_add 1).deriv
  refine ⟨hFA, fun z _ ↦ by rw [hdd z, norm_real, Real.norm_of_nonneg hM_pos.le], fun hF ↦ ?_⟩
  have hle := norm_deriv_deriv_le_two_mul_of_inOmegaAnalytic hF (mem_ball_self one_pos) (by simp)
  rw [hdd 0, norm_real, Real.norm_of_nonneg hM_pos.le] at hle; linarith

/-- **Lemma 1.5 (`\label{l6}`, `main.tex:115-121`):**
If $F \in \mathcal{A}$ (`Complex.IsNormalizedAnalytic F`), $\lambda > 0$, and
$\|z^2 F''(z) + z F'(z) - F(z)\| \le 3 \lambda$ on $\mathbb{D}$, then $F \in \Omega(\lambda)$. -/
theorem inOmegaAnalytic_of_norm_sq_mul_deriv_deriv_le {lam : ℝ} {F : ℂ → ℂ}
    (hlam : 0 < lam) (hFA : IsNormalizedAnalytic F)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1,
      ‖z ^ 2 * deriv (deriv F) z + z * deriv F z - F z‖ ≤ 3 * lam) :
    InOmegaAnalytic lam F := by
  rw [inOmegaAnalytic_iff]; refine ⟨hlam, hFA, fun z hz ↦ ?_⟩
  set g : ℂ → ℂ := dslope F 0
  have hdg_diff : DifferentiableOn ℂ (deriv g) (ball 0 1) :=
    hFA.differentiableOn_dslope.deriv isOpen_ball
  let ψ : ℂ → ℂ := fun w ↦ 3 * deriv g w + w * deriv (deriv g) w
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (hdg_diff.const_mul 3).add (differentiableOn_id.mul (hdg_diff.deriv isOpen_ball))
  have hψ_id : ∀ w ∈ ball (0 : ℂ) 1,
      w ^ 2 * deriv (deriv F) w + w * deriv F w - F w = w ^ 2 * ψ w := fun w hw ↦ by
    have h1 := mul_deriv_sub_eq_sq_mul_deriv_dslope hFA.differentiableOn hFA.map_zero hw
    have h2 := deriv_deriv_eq_two_mul_deriv_dslope_add_mul hFA hw
    dsimp only [ψ, g]; linear_combination w ^ 2 * h2 + h1
  have hψ_le : ∀ w ∈ ball (0 : ℂ) 1, ‖ψ w‖ ≤ 3 * lam := fun w hw ↦
    norm_le_of_norm_sq_mul_le_on_ball hψ_diff
      (fun u hu ↦ by rw [← hψ_id u hu]; exact hbound u hu) hw
  let Φ : ℂ → ℂ := fun w ↦ w * (w * deriv F w - F w)
  have hΦ_d : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt Φ (w ^ 2 * ψ w) w := fun w hw ↦
    ((hasDerivAt_id' w).fun_mul (hasDerivAt_mul_deriv_sub hFA.differentiableOn hw)).congr_deriv
      (by rw [← hψ_id w hw]; ring)
  have hle := norm_le_mul_pow_of_norm_deriv_le (k := 3) (C := lam) (by omega)
    (fun w hw ↦ (hΦ_d w hw).differentiableAt.differentiableWithinAt) (by simp [Φ])
    (fun w hw ↦ by
      rw [(hΦ_d w hw).deriv, norm_mul, norm_pow]
      push_cast; nlinarith [hψ_le w hw, sq_nonneg ‖w‖]) hz
  by_cases hz0 : z = 0
  · subst hz0; simp [hFA.map_zero, hlam]
  · dsimp only [Φ] at hle
    rw [norm_mul, pow_succ' ‖z‖ 2, ← mul_assoc, mul_comm lam ‖z‖, mul_assoc] at hle
    have hle2 : ‖z * deriv F z - F z‖ ≤ lam * ‖z‖ ^ 2 :=
      le_of_mul_le_mul_left hle (norm_pos_iff.mpr hz0)
    rw [norm_sub_rev]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    exact hle2.trans_lt (by nlinarith)

/-- Sharpness of $3 \lambda$ in **Lemma 1.5 (`\label{l6}`, `main.tex:120`)**:
for any $M > 3 \lambda > 0$, $F(z) = z + (M / 3) z^2 \in \mathcal{A}$ satisfies
$\|z^2 F''(z) + z F'(z) - F(z)\| \le M$ on $\mathbb{D}$ yet does not belong to
$\Omega(\lambda)$. -/
theorem exists_not_inOmegaAnalytic_of_gt_three_mul {lam M : ℝ}
    (hlam : 0 < lam) (hM : 3 * lam < M) :
    let F := quadraticOmegaWitness (M / 3) 1
    IsNormalizedAnalytic F ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖z ^ 2 * deriv (deriv F) z + z * deriv F z - F z‖ ≤ M) ∧
      ¬ InOmegaAnalytic lam F := by
  intro F; have hM_pos : 0 < M := by linarith
  have hFA : IsNormalizedAnalytic F :=
    (inOmegaAnalytic_quadraticOmegaWitness (lam := M / 3) (η := 1) (by linarith) norm_one)
      |>.isNormalizedAnalytic
  have hdd : ∀ z : ℂ, deriv (deriv F) z = ((2 * M / 3 : ℝ) : ℂ) := fun z ↦ by
    rw [show deriv F = fun w ↦ 1 + ((2 * M / 3 : ℝ) : ℂ) * w from funext fun w ↦ by
      dsimp [F]; rw [deriv_quadraticOmegaWitness]; push_cast; ring]
    simpa only [mul_one] using
      (((hasDerivAt_id' z).const_mul ((2 * M / 3 : ℝ) : ℂ)).const_add 1).deriv
  refine ⟨hFA, fun z hz ↦ ?_, fun hF ↦ ?_⟩
  · dsimp [F]; rw [hdd z, deriv_quadraticOmegaWitness, quadraticOmegaWitness_apply,
      show z ^ 2 * ((2 * M / 3 : ℝ) : ℂ) +
        z * (1 + 2 * ((M / 3 : ℝ) : ℂ) * 1 * z) - (z + ((M / 3 : ℝ) : ℂ) * 1 * z ^ 2) =
        (M : ℂ) * z ^ 2 by push_cast; ring,
      norm_mul, norm_real, Real.norm_of_nonneg hM_pos.le, norm_pow]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    nlinarith
  · have hle := norm_deriv_deriv_le_two_mul_of_inOmegaAnalytic hF (mem_ball_self one_pos) (by simp)
    rw [hdd 0, norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith

private lemma taylorCoeffZero_eq_coeff_cauchyPowerSeries {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (n : ℕ) :
    taylorCoeffZero f n = (cauchyPowerSeries f 0 R).coeff n := by
  let R' : ℝ≥0 := ⟨R, hR0.le⟩; have hR'_pos : 0 < R' := hR0
  have h1 := (hasFPowerSeriesOnBall_taylorCoeffZero hf).hasFPowerSeriesAt
  have h2 :=
    ((hf.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR'_pos).hasFPowerSeriesAt
  have heq := congrArg (fun p ↦ p.coeff n) (h1.eq_formalMultilinearSeries h2)
  rwa [FormalMultilinearSeries.coeff_ofScalars] at heq

private lemma norm_hadamardProd_le_of_norm_le {G₁ G₂ : ℂ → ℂ} {M₁ M₂ : ℝ}
    (hG₁ : DifferentiableOn ℂ G₁ (ball 0 1)) (hG₂ : DifferentiableOn ℂ G₂ (ball 0 1))
    (hM₁0 : 0 ≤ M₁) (hB₁ : ∀ w ∈ ball (0 : ℂ) 1, ‖G₁ w‖ ≤ M₁)
    (hB₂ : ∀ w ∈ ball (0 : ℂ) 1, ‖G₂ w‖ ≤ M₂)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖hadamardProd G₁ G₂ z‖ ≤ M₁ * M₂ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; let R : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hzr
  have hw_ball : ∀ θ : ℝ, circleMap 0 R θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hR0]; exact hR1
  have hzw_norm : ∀ θ : ℝ, ‖z * (circleMap 0 R θ)⁻¹‖ = ‖z‖ / R := fun θ ↦ by
    rw [norm_mul, norm_inv, norm_circleMap_zero, abs_of_pos hR0, div_eq_mul_inv]
  have hzw_ball : ∀ θ : ℝ, z * (circleMap 0 R θ)⁻¹ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, hzw_norm θ, div_lt_one hR0]; exact hzr
  have hterm : ∀ n : ℕ, taylorCoeffZero G₁ n * taylorCoeffZero G₂ n * z ^ n =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in 0..2 * Real.pi,
        taylorCoeffZero G₁ n * (z * (circleMap 0 R θ)⁻¹) ^ n * G₂ (circleMap 0 R θ) := fun n ↦ by
    rw [taylorCoeffZero_eq_coeff_cauchyPowerSeries hG₂ hR0 hR1 n,
      TauCeti.coeff_cauchyPowerSeries G₂ 0 hR0.ne' n, smul_eq_mul]
    have hmul : taylorCoeffZero G₁ n *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in 0..2 * Real.pi,
          circleMap 0 R θ ^ (-(n : ℤ)) • G₂ (circleMap 0 R θ)) * z ^ n =
        (2 * Real.pi : ℂ)⁻¹ * ((taylorCoeffZero G₁ n * z ^ n) *
          ∫ θ in 0..2 * Real.pi, circleMap 0 R θ ^ (-(n : ℤ)) • G₂ (circleMap 0 R θ)) := by ring
    rw [hmul, ← intervalIntegral.integral_const_mul]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow, smul_eq_mul, mul_pow]; ring
  let r' : ℝ≥0 := ⟨‖z‖ / R, div_nonneg (norm_nonneg z) hR0.le⟩
  have hr'_lt : (r' : ℝ≥0∞) < 1 := ENNReal.coe_lt_one_iff.mpr ((div_lt_one hR0).mpr hzr)
  have hsum_G₁ : Summable (fun n : ℕ ↦ ‖taylorCoeffZero G₁ n‖ * (‖z‖ / R) ^ n) := by
    have hs := (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero G₁)).summable_norm_mul_pow
      (hr'_lt.trans_le (hasFPowerSeriesOnBall_taylorCoeffZero hG₁).r_le)
    exact hs.congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_norm]; rfl
  have hcont_c : Continuous (fun θ : ℝ ↦ (circleMap 0 R θ)⁻¹) :=
    (continuous_circleMap 0 R).inv₀ fun θ ↦ circleMap_ne_center hR0.ne'
  have hcont_G₂ : Continuous (fun θ : ℝ ↦ G₂ (circleMap 0 R θ)) :=
    hG₂.continuousOn.comp_continuous (continuous_circleMap 0 R) hw_ball
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 2 * Real.pi)
    (F := fun n θ ↦ taylorCoeffZero G₁ n * (z * (circleMap 0 R θ)⁻¹) ^ n * G₂ (circleMap 0 R θ))
    (f := fun θ ↦ G₁ (z * (circleMap 0 R θ)⁻¹) * G₂ (circleMap 0 R θ))
    (bound := fun n _ ↦ ‖taylorCoeffZero G₁ n‖ * (‖z‖ / R) ^ n * M₂)
    (fun n ↦ (((continuous_const.mul ((continuous_const.mul hcont_c).pow n)).mul
      hcont_G₂).aestronglyMeasurable))
    (fun n ↦ Eventually.of_forall fun θ _ ↦ by
      rw [norm_mul, norm_mul, norm_pow, hzw_norm θ]
      exact mul_le_mul_of_nonneg_left (hB₂ _ (hw_ball θ)) (by positivity))
    (Eventually.of_forall fun _ _ ↦ hsum_G₁.mul_right M₂) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦
      (hasSum_taylorCoeffZero_mul_pow hG₁ (hzw_ball θ)).mul_right (G₂ (circleMap 0 R θ)))
  have hprod_eq : hadamardProd G₁ G₂ z =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in 0..2 * Real.pi,
        G₁ (z * (circleMap 0 R θ)⁻¹) * G₂ (circleMap 0 R θ) :=
    (hasSum_hadamardProd hG₁ hG₂ hz).unique
      ((hswap.mul_left (2 * Real.pi : ℂ)⁻¹).congr_fun fun n ↦ hterm n)
  rw [hprod_eq, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hint_le : ‖∫ θ in 0..2 * Real.pi,
      G₁ (z * (circleMap 0 R θ)⁻¹) * G₂ (circleMap 0 R θ)‖ ≤ (M₁ * M₂) * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ by
      rw [norm_mul]; exact mul_le_mul (hB₁ _ (hzw_ball θ)) (hB₂ _ (hw_ball θ)) (norm_nonneg _) hM₁0
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in 0..2 * Real.pi,
        G₁ (z * (circleMap 0 R θ)⁻¹) * G₂ (circleMap 0 R θ)‖
      ≤ (2 * Real.pi)⁻¹ * ((M₁ * M₂) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M₁ * M₂ := by field_simp [Real.pi_ne_zero]

private lemma taylorCoeffZero_mul_deriv_sub {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) :
    taylorCoeffZero (fun w ↦ w * deriv F w - F w) 0 = 0 ∧
      ∀ n : ℕ, taylorCoeffZero (fun w ↦ w * deriv F w - F w) (n + 1) =
        (n : ℂ) * taylorCoeffZero F (n + 1) := by
  let a : ℕ → ℂ := fun m ↦ match m with | 0 => 0 | n + 1 => (n : ℂ) * taylorCoeffZero F (n + 1)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ a m * z ^ m) (z * deriv F z - F z) := fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, a, zero_mul, sub_zero]
    have h1 := (hasSum_deriv_taylorCoeffZero hF hz).mul_left z
    have h2 := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hF hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hF0, zero_mul, sub_zero] at h2
    exact (h1.sub h2).congr_fun fun n ↦ by rw [pow_succ]; push_cast; ring
  exact ⟨taylorCoeffZero_eq_of_hasSum_on_ball hsum 0,
    fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)⟩

/-- **Lemma 1.6 (`\label{l7}`, `main.tex:123-125`):**
If $F_1, F_2 \in \Omega(\lambda)$ and $\lambda \le 1$, then their Hadamard product
$F_1 * F_2$ (`Complex.hadamardProd F₁ F₂`) belongs to $\Omega(\lambda)$. -/
theorem inOmegaAnalytic_hadamardProd {lam : ℝ} {F₁ F₂ : ℂ → ℂ}
    (hF₁ : InOmegaAnalytic lam F₁) (hF₂ : InOmegaAnalytic lam F₂) (hlam1 : lam ≤ 1) :
    InOmegaAnalytic lam (hadamardProd F₁ F₂) := by
  have hlam := hF₁.lam_pos; have hFA₁ := hF₁.isNormalizedAnalytic
  have hFA₂ := hF₂.isNormalizedAnalytic
  have hFA_prod : IsNormalizedAnalytic (hadamardProd F₁ F₂) :=
    isNormalizedHolomorphicOn_ball_iff.mp
      ((isNormalizedHolomorphicOn_ball_iff.mpr hFA₁).hadamardProd
        (isNormalizedHolomorphicOn_ball_iff.mpr hFA₂))
  let D : (ℂ → ℂ) → ℂ → ℂ := fun F w ↦ w * deriv F w - F w
  have hD_diff : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (ball 0 1) →
      DifferentiableOn ℂ (D F) (ball 0 1) := fun hF w hw ↦
    (hasDerivAt_mul_deriv_sub hF hw).differentiableAt.differentiableWithinAt
  have hD_zero : ∀ {F : ℂ → ℂ}, F 0 = 0 → D F 0 = 0 := fun hF0 ↦ by simp [D, hF0]
  set H : ℂ → ℂ := D (hadamardProd F₁ F₂)
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) := hD_diff hFA_prod.differentiableOn
  have hH0 : H 0 = 0 := hD_zero hFA_prod.map_zero
  have hDH_eq : EqOn (D H) (hadamardProd (D F₁) (D F₂)) (ball 0 1) := fun z hz ↦ by
    have hc_DH : ∀ m : ℕ, taylorCoeffZero (D H) m =
        taylorCoeffZero (hadamardProd (D F₁) (D F₂)) m := by
      rintro (_ | n)
      · rw [(taylorCoeffZero_mul_deriv_sub hH_diff hH0).1,
          taylorCoeffZero_hadamardProd (hD_diff hFA₁.differentiableOn)
            (hD_diff hFA₂.differentiableOn) 0,
          (taylorCoeffZero_mul_deriv_sub hFA₁.differentiableOn hFA₁.map_zero).1, zero_mul]
      · rw [(taylorCoeffZero_mul_deriv_sub hH_diff hH0).2 n,
          (taylorCoeffZero_mul_deriv_sub hFA_prod.differentiableOn hFA_prod.map_zero).2 n,
          taylorCoeffZero_hadamardProd hFA₁.differentiableOn hFA₂.differentiableOn (n + 1),
          taylorCoeffZero_hadamardProd (hD_diff hFA₁.differentiableOn)
            (hD_diff hFA₂.differentiableOn) (n + 1),
          (taylorCoeffZero_mul_deriv_sub hFA₁.differentiableOn hFA₁.map_zero).2 n,
          (taylorCoeffZero_mul_deriv_sub hFA₂.differentiableOn hFA₂.map_zero).2 n]; ring
    exact (hasSum_taylorCoeffZero_mul_pow (hD_diff hH_diff) hz).unique
      ((hasSum_taylorCoeffZero_mul_pow
        (differentiableOn_hadamardProd (hD_diff hFA₁.differentiableOn)
          (hD_diff hFA₂.differentiableOn)) hz).congr_fun fun m ↦ by rw [hc_DH m])
  have hDH_le : ∀ w ∈ ball (0 : ℂ) 1, ‖D H w‖ ≤ lam ^ 2 := fun w hw ↦ by
    rw [hDH_eq hw, sq]
    exact norm_hadamardProd_le_of_norm_le
      (hD_diff hFA₁.differentiableOn) (hD_diff hFA₂.differentiableOn) hlam.le
      (fun u hu ↦ by dsimp [D]; rw [norm_sub_rev]; exact (hF₁.norm_sub_mul_deriv_lt hu).le)
      (fun u hu ↦ by dsimp [D]; rw [norm_sub_rev]; exact (hF₂.norm_sub_mul_deriv_lt hu).le) hw
  have hdslope_H_diff : DifferentiableOn ℂ (dslope H 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hH_diff
  have hderiv_dslope_H_le : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (dslope H 0) w‖ ≤ lam ^ 2 := fun w hw ↦
    norm_le_of_norm_sq_mul_le_on_ball (hdslope_H_diff.deriv isOpen_ball)
      (fun u hu ↦ by
        rw [← mul_deriv_sub_eq_sq_mul_deriv_dslope hH_diff hH0 hu]; exact hDH_le u hu) hw
  have hdslope_H0 : dslope H 0 0 = 0 := by
    rw [dslope_same, (hasDerivAt_mul_deriv_sub hFA_prod.differentiableOn
      (mem_ball_self one_pos)).deriv, zero_mul]
  rw [inOmegaAnalytic_iff]; refine ⟨hlam, hFA_prod, fun z hz ↦ ?_⟩
  have hd_le : ‖dslope H 0 z - dslope H 0 0‖ ≤ lam ^ 2 * ‖z - 0‖ :=
    (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hdslope_H_diff.differentiableAt (isOpen_ball.mem_nhds hw))
      (fun w hw ↦ hderiv_dslope_H_le w hw) (mem_ball_self one_pos) hz
  rw [hdslope_H0, sub_zero, sub_zero] at hd_le
  have hHz_eq : z * dslope H 0 z = H z := by simpa [hH0, smul_eq_mul] using sub_smul_dslope H 0 z
  have hHz_le : ‖H z‖ ≤ lam ^ 2 * ‖z‖ ^ 2 := by rw [← hHz_eq, norm_mul]; nlinarith [norm_nonneg z]
  dsimp only [H, D] at hHz_le; rw [norm_sub_rev]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hlam_sq : lam ^ 2 ≤ lam := by nlinarith
  nlinarith


end Papers.arxiv_2406_13311

end

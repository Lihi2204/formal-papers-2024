module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Feng, Nuoya Xiong, Zhijie Zhang, Wei
   Chen, "A Correction of Pseudo Log-Likelihood Method", arXiv:2403.18127 (v1),
   https://arxiv.org/abs/2403.18127. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18127.Conversion
public import Papers.arxiv_2403_18127.Counterexamples
public import Papers.arxiv_2403_18127.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Maximizer Existence and Main Corrected MLE Theorem

This module proves global maximizer existence for coercive monotone link functions (Lemma 3 of
`arXiv:2403.18127v1`), combines the two-stage link conversion with global maximizer existence into
the Main Theorem of `arXiv:2403.18127v1`, and verifies joint intended-domain non-vacuity on a
concrete multi-dimensional generalized linear model instance.

## Main declarations

- `Papers.«arxiv-2403.18127».lemma3_exists_isMaxOn_pseudoLogLikelihood`: for any monotone link
  `h : ℝ → ℝ` diverging to `+∞` at `+∞` and `-∞` at `-∞`, the pseudo log-likelihood objective
  `pseudoLogLikelihood h x y` attains a global maximum on `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2403.18127».lemma3_exists_isMaxOn_and_grad_eq_zero`: when `h` is also
  continuous, `pseudoLogLikelihood h x y` attains a global maximum `θHat` satisfying the estimating
  equation `∑ i, (y i - h ⟪x i, θHat⟫_ℝ) • x i = 0`.
- `Papers.«arxiv-2403.18127».mainTheorem_correctedPseudoMLE`: given any monotone twice
  differentiable link `μ` satisfying the local slope infimum and derivative upper-bound conditions,
  `h := correctedLink d μ θStar` is monotone, twice differentiable, agrees with `μ` on
  `[-∑ i, max 0 (-θStar i), ∑ i, max 0 (θStar i)]` (and on all `⟪u, θStar⟫_ℝ` for
  `u ∈ unitCube d`), preserves the local slope infimum and derivative upper bounds, diverges to
  `±∞` at `±∞`, and admits a global maximizer `θHat` of `pseudoLogLikelihood h x y` solving the
  estimating equation.
- `Papers.«arxiv-2403.18127».mainTheorem_correctedPseudoMLE_strictMono`,
  `Papers.«arxiv-2403.18127».mainTheorem_correctedPseudoMLE_twoSided`: variants preserving strict
  monotonicity and two-sided derivative bounds.
- `Papers.«arxiv-2403.18127».intendedDomain_joint_witness`: concrete non-degenerate 2D witness
  showing all hypotheses of `mainTheorem_correctedPseudoMLE` hold simultaneously on a sample where
  the uncorrected pseudo log-likelihood fails to attain a maximum while the corrected estimator
  exists and preserves the data-generating mean on `[0, 1]^2`.

## Source correspondence

- `\label{lemma.solution}`: `lemma3_exists_isMaxOn_pseudoLogLikelihood`,
  `lemma3_exists_isMaxOn_and_grad_eq_zero`.
- Main Theorem (`Theorem [Main Theorem]`): `mainTheorem_correctedPseudoMLE`,
  `mainTheorem_correctedPseudoMLE_strictMono`, `mainTheorem_correctedPseudoMLE_twoSided`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_18127

/-! ### One-dimensional superlinear coercivity of `y * z - pseudoCumulant h z` -/

private lemma continuous_pseudoCumulant_of_monotone {h : ℝ → ℝ} (hh : Monotone h) :
    Continuous (pseudoCumulant h) := by
  have heq : pseudoCumulant h = fun z ↦ ∫ t in (0 : ℝ)..z, h t :=
    funext (pseudoCumulant_eq_intervalIntegral h)
  rw [heq]
  exact intervalIntegral.continuous_primitive (fun _ _ ↦ hh.intervalIntegrable) 0

private lemma oneDim_term_bddAbove_and_coercive {h : ℝ → ℝ} (hh : Monotone h)
    (htop : Tendsto h atTop atTop) (hbot : Tendsto h atBot atBot) (y : ℝ) :
    (∃ C : ℝ, ∀ z : ℝ, y * z - pseudoCumulant h z ≤ C) ∧
      (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ, R ≤ |z| → y * z - pseudoCumulant h z ≤ M) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦ hh.intervalIntegrable
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (|y| + 1))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp (hbot.eventually_le_atBot (-(|y| + 1)))
  set A₁ : ℝ := ∫ t in (0 : ℝ)..max T₁ 1, h t
  set A₂ : ℝ := ∫ t in min T₂ (-1)..(0 : ℝ), h t
  set U₁ : ℝ := max T₁ 1
  set U₂ : ℝ := min T₂ (-1)
  have hU₁_pos : 0 < U₁ := lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1)
  have hU₂_neg : U₂ < 0 := lt_of_le_of_lt (min_le_right T₂ (-1)) (by norm_num)
  have hright : ∀ z : ℝ, U₁ ≤ z →
      y * z - pseudoCumulant h z ≤ -z + (|y| + 1) * U₁ - A₁ := by
    intro z hz
    rw [pseudoCumulant_eq_intervalIntegral,
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 U₁) (hint U₁ z)]
    have himono : ∫ _t in U₁..z, (|y| + 1) ≤ ∫ t in U₁..z, h t :=
      intervalIntegral.integral_mono_on hz intervalIntegrable_const (hint U₁ z)
        fun t ht ↦ hT₁ t ((le_max_left T₁ 1).trans ht.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at himono
    have hyz : y * z ≤ |y| * z := by
      have hz_nn : 0 ≤ z := hU₁_pos.le.trans hz
      exact mul_le_mul_of_nonneg_right (le_abs_self y) hz_nn
    change y * z - (A₁ + ∫ t in U₁..z, h t) ≤ -z + (|y| + 1) * U₁ - A₁
    linarith
  have hleft : ∀ z : ℝ, z ≤ U₂ →
      y * z - pseudoCumulant h z ≤ z + A₂ - (|y| + 1) * U₂ := by
    intro z hz
    rw [pseudoCumulant_eq_intervalIntegral, intervalIntegral.integral_symm,
      ← intervalIntegral.integral_add_adjacent_intervals (hint z U₂) (hint U₂ 0)]
    have himono : ∫ t in z..U₂, h t ≤ ∫ _t in z..U₂, -(|y| + 1) :=
      intervalIntegral.integral_mono_on hz (hint z U₂) intervalIntegrable_const
        fun t ht ↦ hT₂ t (ht.2.trans (min_le_left T₂ (-1)))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at himono
    have hyz : y * z ≤ |y| * (-z) := by
      have hnz_nn : 0 ≤ -z := neg_nonneg.mpr (hz.trans hU₂_neg.le)
      calc
        y * z = (-y) * (-z) := by ring
        _ ≤ |y| * (-z) := mul_le_mul_of_nonneg_right (neg_le_abs y) hnz_nn
    change y * z - -((∫ t in z..U₂, h t) + A₂) ≤ z + A₂ - (|y| + 1) * U₂
    linarith
  set R₀ : ℝ := max U₁ (-U₂)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hU₁_pos (le_max_left U₁ (-U₂))
  have hcont : Continuous (fun z : ℝ ↦ y * z - pseudoCumulant h z) :=
    (continuous_const.mul continuous_id).sub (continuous_pseudoCumulant_of_monotone hh)
  obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -R₀ ≤ R₀)) hcont.continuousOn
  set C₀ : ℝ := max (y * z₀ - pseudoCumulant h z₀)
    (max (-R₀ + (|y| + 1) * U₁ - A₁) (-R₀ + A₂ - (|y| + 1) * U₂))
  refine ⟨⟨C₀, fun z ↦ ?_⟩, fun M ↦ ?_⟩
  · rcases le_total z (-R₀) with hzL | hzL
    · have hzU₂ : z ≤ U₂ := hzL.trans (neg_le.mp (le_max_right U₁ (-U₂)))
      have h1 := hleft z hzU₂
      have h2 : z + A₂ - (|y| + 1) * U₂ ≤ -R₀ + A₂ - (|y| + 1) * U₂ := by linarith
      exact h1.trans (h2.trans ((le_max_right _ _).trans (le_max_right _ _)))
    · rcases le_total z R₀ with hzM | hzR
      · exact (hz₀ ⟨hzL, hzM⟩).trans (le_max_left _ _)
      · have hzU₁ : U₁ ≤ z := (le_max_left U₁ (-U₂)).trans hzR
        have h1 := hright z hzU₁
        have h2 : -z + (|y| + 1) * U₁ - A₁ ≤ -R₀ + (|y| + 1) * U₁ - A₁ := by linarith
        exact h1.trans (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · set R : ℝ := max R₀ (max ((|y| + 1) * U₁ - A₁ - M) (A₂ - (|y| + 1) * U₂ - M))
    refine ⟨R, lt_of_lt_of_le hR₀_pos (le_max_left _ _), fun z hz ↦ ?_⟩
    rcases le_abs.mp hz with hz_pos | hz_neg
    · have hzU₁ : U₁ ≤ z := (le_max_left U₁ (-U₂)).trans ((le_max_left _ _).trans hz_pos)
      have hR1 : (|y| + 1) * U₁ - A₁ - M ≤ z :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hz_pos
      exact (hright z hzU₁).trans (by linarith)
    · have hzU₂ : z ≤ U₂ := by
        have h1 : R₀ ≤ -z := (le_max_left _ _).trans hz_neg
        have h2 : -U₂ ≤ R₀ := le_max_right U₁ (-U₂)
        linarith
      have hR2 : A₂ - (|y| + 1) * U₂ - M ≤ -z :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hz_neg
      exact (hleft z hzU₂).trans (by linarith)

/-! ### Subspace projection and global maximizer existence (Lemma 3) -/

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {t : ℕ}
    (f : Fin t → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : Fin t, f i a) := by
  induction t with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact continuous_const
  | succ n ih =>
      simp only [Fin.sum_univ_succ]
      exact (hf 0).add (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)

private lemma pseudoLogLikelihood_starProjection_eq {h : ℝ → ℝ} {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    pseudoLogLikelihood h x y
        ((Submodule.span ℝ (Set.range x)).starProjection θ : EuclideanSpace ℝ (Fin d)) =
      pseudoLogLikelihood h x y θ := by
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range x)
  simp only [pseudoLogLikelihood_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi : x i ∈ V := Submodule.subset_span ⟨i, rfl⟩
  have horth : θ - (V.starProjection θ : EuclideanSpace ℝ (Fin d)) ∈ Vᗮ :=
    Submodule.sub_starProjection_mem_orthogonal θ
  have hzero : inner ℝ (x i) (θ - (V.starProjection θ : EuclideanSpace ℝ (Fin d))) = 0 :=
    horth (x i) hxi
  rw [inner_sub_right, sub_eq_zero] at hzero
  rw [hzero]

private lemma exists_isMaxOn_of_continuous_coercive {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : V → ℝ} (hcont : Continuous F)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ v : V, R ≤ ‖v‖ → F v ≤ M) :
    ∃ vMax : V, IsMaxOn F Set.univ vMax := by
  obtain ⟨R, hR⟩ := hcoerc (F 0)
  set R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  obtain ⟨vMax, _, hvMax⟩ := (isCompact_closedBall (0 : V) R').exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hR'_nn) hcont.continuousOn
  refine ⟨vMax, fun v _ ↦ ?_⟩
  rcases le_or_gt (‖v‖) R' with hv | hv
  · exact hvMax (by simpa [Metric.mem_closedBall, dist_zero_right] using hv)
  · have hvR : R ≤ ‖v‖ := (le_max_left R 0).trans hv.le
    have h0_mem : (0 : V) ∈ Metric.closedBall (0 : V) R' :=
      Metric.mem_closedBall_self hR'_nn
    exact (hR v hvR).trans (hvMax h0_mem)

/-- Global maximizer existence for pseudo log-likelihood estimation with a coercive monotone link
function: if `h : ℝ → ℝ` is monotone non-decreasing with `Tendsto h atTop atTop` and
`Tendsto h atBot atBot`, then for any `d, t : ℕ`, covariates `x : Fin t → EuclideanSpace ℝ (Fin d)`,
and responses `y : Fin t → ℝ`, `pseudoLogLikelihood h x y` attains a global maximum on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lemma3_exists_isMaxOn_pseudoLogLikelihood {h : ℝ → ℝ} (hh : Monotone h)
    (htop : Tendsto h atTop atTop) (hbot : Tendsto h atBot atBot) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ) :
    ∃ θHat : EuclideanSpace ℝ (Fin d), IsMaxOn (pseudoLogLikelihood h x y) Set.univ θHat := by
  by_cases hx0 : ∀ i : Fin t, x i = 0
  · refine ⟨0, fun θ _ ↦ ?_⟩
    simp only [pseudoLogLikelihood_def, hx0, inner_zero_left, mul_zero, zero_sub]
    exact le_rfl
  · push Not at hx0
    obtain ⟨i₀, hi₀⟩ := hx0
    have ht_pos : 0 < t := i₀.pos
    have hne_fin : Nonempty (Fin t) := ⟨⟨0, ht_pos⟩⟩
    set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range x)
    let F : V → ℝ := fun v ↦ pseudoLogLikelihood h x y (v : EuclideanSpace ℝ (Fin d))
    have hF_cont : Continuous F := by
      simp only [F, pseudoLogLikelihood_def]
      refine continuous_sum_univ _ fun i ↦ ?_
      have hinn : Continuous (fun v : V ↦ inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d))) :=
        continuous_const.inner continuous_subtype_val
      exact (continuous_const.mul hinn).sub ((continuous_pseudoCumulant_of_monotone hh).comp hinn)
    have hV_nontriv : ∃ v₀ : V, v₀ ≠ 0 := by
      refine ⟨⟨x i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩, fun hzero ↦ hi₀ ?_⟩
      exact congrArg Subtype.val hzero
    obtain ⟨v₀, hv₀⟩ := hV_nontriv
    have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    set u₀ : V := (‖v₀‖⁻¹) • v₀
    have hu₀_mem : u₀ ∈ Metric.sphere (0 : V) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, u₀, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hv₀_norm.ne'
    let supAbsInner : V → ℝ :=
      fun v ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin t ↦
        |inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d))|
    have hsup_cont : Continuous supAbsInner := by
      have heq : supAbsInner = Finset.univ.sup' (Finset.univ_nonempty (α := Fin t))
          (fun (i : Fin t) (v : V) ↦ |inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d))|) := by
        ext v
        simp [supAbsInner]
      rw [heq]
      refine Continuous.finset_sup' (Finset.univ_nonempty (α := Fin t)) fun i _ ↦ ?_
      exact (continuous_const.inner continuous_subtype_val).abs
    obtain ⟨uMin, huMin_mem, huMin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
      ⟨u₀, hu₀_mem⟩ hsup_cont.continuousOn
    set δ : ℝ := supAbsInner uMin
    have hδ_pos : 0 < δ := by
      have hnn : 0 ≤ δ :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun i : Fin t ↦
          |inner ℝ (x i) (uMin : EuclideanSpace ℝ (Fin d))|) (Finset.mem_univ i₀))
      refine lt_of_le_of_ne hnn fun hzero ↦ ?_
      have huMin_norm : ‖(uMin : EuclideanSpace ℝ (Fin d))‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using huMin_mem
      have horth : ∀ i : Fin t, inner ℝ (x i) (uMin : EuclideanSpace ℝ (Fin d)) = 0 := by
        intro i
        have hle : |inner ℝ (x i) (uMin : EuclideanSpace ℝ (Fin d))| ≤ 0 := by
          calc
            |inner ℝ (x i) (uMin : EuclideanSpace ℝ (Fin d))| ≤ δ :=
              Finset.le_sup' (fun j : Fin t ↦
                |inner ℝ (x j) (uMin : EuclideanSpace ℝ (Fin d))|) (Finset.mem_univ i)
            _ = 0 := hzero.symm
        exact abs_nonpos_iff.mp hle
      have hV_orth : (uMin : EuclideanSpace ℝ (Fin d)) ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        induction hw using Submodule.span_induction with
        | mem z hz =>
            rcases hz with ⟨i, rfl⟩
            exact horth i
        | zero => simp
        | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
      have hself : inner ℝ (uMin : EuclideanSpace ℝ (Fin d))
          (uMin : EuclideanSpace ℝ (Fin d)) = 0 :=
        hV_orth (uMin : EuclideanSpace ℝ (Fin d)) uMin.2
      have hzero_vec : (uMin : EuclideanSpace ℝ (Fin d)) = 0 := inner_self_eq_zero.mp hself
      rw [hzero_vec, norm_zero] at huMin_norm
      exact zero_ne_one huMin_norm
    have hdom : ∀ v : V, ∃ i : Fin t,
        δ * ‖v‖ ≤ |inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d))| := by
      intro v
      rcases eq_or_ne v 0 with rfl | hv
      · refine ⟨i₀, ?_⟩
        simp
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        set u : V := (‖v‖⁻¹) • v
        have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hvn.ne'
        have hle : δ ≤ supAbsInner u := huMin hu_mem
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : Fin t ↦ |inner ℝ (x j) (u : EuclideanSpace ℝ (Fin d))|)
        refine ⟨i, ?_⟩
        have hscale : |inner ℝ (x i) (u : EuclideanSpace ℝ (Fin d))| =
            ‖v‖⁻¹ * |inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d))| := by
          have hu_coe : (u : EuclideanSpace ℝ (Fin d)) =
              ‖v‖⁻¹ • (v : EuclideanSpace ℝ (Fin d)) := rfl
          rw [hu_coe, real_inner_smul_right, abs_mul, abs_inv, abs_norm]
        change δ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin t ↦ |inner ℝ (x j) (u : EuclideanSpace ℝ (Fin d))|) at hle
        rw [hi, hscale, le_inv_mul_iff₀ hvn, mul_comm] at hle
        exact hle
    have hbdd : ∀ i : Fin t, ∃ C : ℝ, ∀ z : ℝ, y i * z - pseudoCumulant h z ≤ C :=
      fun i ↦ (oneDim_term_bddAbove_and_coercive hh htop hbot (y i)).1
    choose C hC using hbdd
    set Cpos : ℝ := ∑ i : Fin t, max (C i) 0
    have hCpos_nn : ∀ i : Fin t, 0 ≤ max (C i) 0 := fun i ↦ le_max_right _ _
    have hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ v : V, R ≤ ‖v‖ → F v ≤ M := by
      intro M
      have hrc : ∀ i : Fin t, ∃ R : ℝ, 0 < R ∧
          ∀ z : ℝ, R ≤ |z| → y i * z - pseudoCumulant h z ≤ M - Cpos :=
        fun i ↦ (oneDim_term_bddAbove_and_coercive hh htop hbot (y i)).2 (M - Cpos)
      choose R_i _ hR_i using hrc
      set Rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty R_i
      refine ⟨Rmax / δ, fun v hv ↦ ?_⟩
      obtain ⟨i₁, hi₁⟩ := hdom v
      have hR₁ : R_i i₁ ≤ |inner ℝ (x i₁) (v : EuclideanSpace ℝ (Fin d))| := by
        calc
          R_i i₁ ≤ Rmax := Finset.le_sup' R_i (Finset.mem_univ i₁)
          _ = δ * (Rmax / δ) := (mul_div_cancel₀ Rmax hδ_pos.ne').symm
          _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_left hv hδ_pos.le
          _ ≤ |inner ℝ (x i₁) (v : EuclideanSpace ℝ (Fin d))| := hi₁
      have hterm₁ :
          y i₁ * inner ℝ (x i₁) (v : EuclideanSpace ℝ (Fin d)) -
              pseudoCumulant h (inner ℝ (x i₁) (v : EuclideanSpace ℝ (Fin d))) ≤
            M - Cpos :=
        hR_i i₁ _ hR₁
      have hother :
          ∑ i ∈ Finset.univ.erase i₁,
              (y i * inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d)) -
                pseudoCumulant h (inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d)))) ≤
            Cpos := by
        calc
          ∑ i ∈ Finset.univ.erase i₁,
              (y i * inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d)) -
                pseudoCumulant h (inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d))))
              ≤ ∑ i ∈ Finset.univ.erase i₁, max (C i) 0 :=
                Finset.sum_le_sum fun i _ ↦ (hC i _).trans (le_max_left _ _)
          _ ≤ ∑ i : Fin t, max (C i) 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₁ Finset.univ)
                  fun i _ _ ↦ hCpos_nn i
      simp only [F, pseudoLogLikelihood_def]
      rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ y i * inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d)) -
          pseudoCumulant h (inner ℝ (x i) (v : EuclideanSpace ℝ (Fin d))))
        (Finset.mem_univ i₁)]
      linarith
    obtain ⟨vMax, hvMax⟩ := exists_isMaxOn_of_continuous_coercive hF_cont hcoerc
    refine ⟨(vMax : EuclideanSpace ℝ (Fin d)), fun θ _ ↦ ?_⟩
    change pseudoLogLikelihood h x y θ ≤
      pseudoLogLikelihood h x y (vMax : EuclideanSpace ℝ (Fin d))
    rw [← pseudoLogLikelihood_starProjection_eq x y θ]
    exact hvMax (Set.mem_univ (V.starProjection θ))

/-- When `h : ℝ → ℝ` is continuous and monotone with `Tendsto h atTop atTop` and
`Tendsto h atBot atBot`, `pseudoLogLikelihood h x y` attains a global maximum `θHat` that also
satisfies the estimating equation `∑ i, (y i - h ⟪x i, θHat⟫_ℝ) • x i = 0`. -/
theorem lemma3_exists_isMaxOn_and_grad_eq_zero {h : ℝ → ℝ} (hhc : Continuous h)
    (hhm : Monotone h) (htop : Tendsto h atTop atTop) (hbot : Tendsto h atBot atBot)
    {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ) :
    ∃ θHat : EuclideanSpace ℝ (Fin d),
      IsMaxOn (pseudoLogLikelihood h x y) Set.univ θHat ∧
        ∑ i : Fin t, (y i - h (inner ℝ (x i) θHat)) • x i = 0 := by
  obtain ⟨θHat, hmax⟩ := lemma3_exists_isMaxOn_pseudoLogLikelihood hhm htop hbot x y
  exact ⟨θHat, hmax, (isMaxOn_pseudoLogLikelihood_iff hhc hhm x y θHat).mp hmax⟩

/-! ### Main Theorem (`Theorem [Main Theorem]`) and intended-domain non-vacuity -/

/-- Main Theorem of `arXiv:2403.18127v1`: given any monotone twice-differentiable link `μ`
satisfying the local slope infimum condition `0 < linkBallInfDeriv d μ θStar` and derivative
upper bounds `deriv μ z ≤ Lμ` and `deriv (deriv μ) z ≤ Mμ`, the two-stage converted link
`h := correctedLink d μ θStar` is monotone, twice differentiable, agrees with `μ` on the ReLU
input range `[-∑ i, max 0 (-θStar i), ∑ i, max 0 (θStar i)]` (and on all `⟪u, θStar⟫_ℝ` for
`u ∈ unitCube d`), preserves the local slope infimum and derivative upper bounds, diverges to
`+∞` at `+∞` and `-∞` at `-∞`, and guarantees the existence of a global maximizer `θHat` of
`pseudoLogLikelihood h x y` solving the estimating equation
`∑ i, (y i - h ⟪x i, θHat⟫_ℝ) • x i = 0`. -/
theorem mainTheorem_correctedPseudoMLE {d t : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ) (Lμ Mμ : ℝ) {μ : ℝ → ℝ}
    (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    (hL : ∀ z, deriv μ z ≤ Lμ) (hM : ∀ z, deriv (deriv μ) z ≤ Mμ) :
    let h := correctedLink d μ θStar
    Monotone h ∧
      (Differentiable ℝ h ∧ Differentiable ℝ (deriv h)) ∧
      (∀ z ∈ Set.Icc (- ∑ i : Fin d, max 0 (- θStar i)) (∑ i : Fin d, max 0 (θStar i)),
        h z = μ z) ∧
      (∀ u ∈ unitCube d, h (inner ℝ u θStar) = μ (inner ℝ u θStar)) ∧
      0 < linkBallInfDeriv d h θStar ∧
      ((∀ z, deriv h z ≤ Lμ) ∧ (∀ z, deriv (deriv h) z ≤ Mμ)) ∧
      (Tendsto h atTop atTop ∧ Tendsto h atBot atBot) ∧
      ∃ θHat : EuclideanSpace ℝ (Fin d),
        IsMaxOn (pseudoLogLikelihood h x y) Set.univ θHat ∧
          ∑ i : Fin t, (y i - h (inner ℝ (x i) θHat)) • x i = 0 := by
  obtain ⟨⟨htop, hbot⟩, hh_mono, ⟨hh_diff, hh_diff2⟩, hh_κ_eq, hh_bounds, hh_eq⟩ :=
    lemma2_correctedLink θStar Lμ Mμ hmono hdiff hdiff2 hκ hL hM
  obtain ⟨θHat, hmax, hgrad⟩ :=
    lemma3_exists_isMaxOn_and_grad_eq_zero hh_diff.continuous hh_mono htop hbot x y
  refine ⟨hh_mono, ⟨hh_diff, hh_diff2⟩, hh_eq, ?_, hh_κ_eq ▸ hκ, hh_bounds, ⟨htop, hbot⟩,
    ⟨θHat, hmax, hgrad⟩⟩
  intro u hu
  exact hh_eq _ (inner_mem_Icc_relu hu)

/-- Strict monotonicity refinement of `mainTheorem_correctedPseudoMLE`: when `μ` is strictly
monotone increasing, `correctedLink d μ θStar` is also strictly monotone increasing. -/
theorem mainTheorem_correctedPseudoMLE_strictMono {d t : ℕ}
    (θStar : EuclideanSpace ℝ (Fin d)) (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (Lμ Mμ : ℝ) {μ : ℝ → ℝ} (hstrict : StrictMono μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    (hL : ∀ z, deriv μ z ≤ Lμ) (hM : ∀ z, deriv (deriv μ) z ≤ Mμ) :
    let h := correctedLink d μ θStar
    StrictMono h ∧
      (Differentiable ℝ h ∧ Differentiable ℝ (deriv h)) ∧
      (∀ u ∈ unitCube d, h (inner ℝ u θStar) = μ (inner ℝ u θStar)) ∧
      0 < linkBallInfDeriv d h θStar ∧
      ((∀ z, deriv h z ≤ Lμ) ∧ (∀ z, deriv (deriv h) z ≤ Mμ)) ∧
      ∃ θHat : EuclideanSpace ℝ (Fin d),
        IsMaxOn (pseudoLogLikelihood h x y) Set.univ θHat ∧
          ∑ i : Fin t, (y i - h (inner ℝ (x i) θHat)) • x i = 0 := by
  obtain ⟨_, hh_diff, _, hh_unit, hh_κ, hh_bounds, _, hh_ex⟩ :=
    mainTheorem_correctedPseudoMLE θStar x y Lμ Mμ hstrict.monotone hdiff hdiff2 hκ hL hM
  exact ⟨strictMono_correctedLink θStar hstrict hdiff hdiff2,
    hh_diff, hh_unit, hh_κ, hh_bounds, hh_ex⟩

/-- Two-sided derivative-bound refinement of `mainTheorem_correctedPseudoMLE`: when
`|deriv μ z| ≤ Lμ` and `|deriv (deriv μ) z| ≤ Mμ` globally, `correctedLink d μ θStar` preserves
both two-sided bounds as well as global maximizer existence. -/
theorem mainTheorem_correctedPseudoMLE_twoSided {d t : ℕ}
    (θStar : EuclideanSpace ℝ (Fin d)) (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (Lμ Mμ : ℝ) {μ : ℝ → ℝ} (hmono : Monotone μ) (hdiff : Differentiable ℝ μ)
    (hdiff2 : Differentiable ℝ (deriv μ)) (hκ : 0 < linkBallInfDeriv d μ θStar)
    (habs : ∀ z, |deriv μ z| ≤ Lμ ∧ |deriv (deriv μ) z| ≤ Mμ) :
    let h := correctedLink d μ θStar
    Monotone h ∧
      (Differentiable ℝ h ∧ Differentiable ℝ (deriv h)) ∧
      (∀ u ∈ unitCube d, h (inner ℝ u θStar) = μ (inner ℝ u θStar)) ∧
      0 < linkBallInfDeriv d h θStar ∧
      (∀ z, |deriv h z| ≤ Lμ ∧ |deriv (deriv h) z| ≤ Mμ) ∧
      ∃ θHat : EuclideanSpace ℝ (Fin d),
        IsMaxOn (pseudoLogLikelihood h x y) Set.univ θHat ∧
          ∑ i : Fin t, (y i - h (inner ℝ (x i) θHat)) • x i = 0 := by
  have hL : ∀ z, deriv μ z ≤ Lμ := fun z ↦ (le_abs_self _).trans (habs z).1
  have hM : ∀ z, deriv (deriv μ) z ≤ Mμ := fun z ↦ (le_abs_self _).trans (habs z).2
  obtain ⟨hh_mono, hh_diff, _, hh_unit, hh_κ, _, _, hh_ex⟩ :=
    mainTheorem_correctedPseudoMLE θStar x y Lμ Mμ hmono hdiff hdiff2 hκ hL hM
  exact ⟨hh_mono, hh_diff, hh_unit, hh_κ,
    twoSidedDerivBounds_correctedLink θStar Lμ Mμ hmono hdiff hdiff2 hκ habs, hh_ex⟩

/-- Joint intended-domain non-vacuity and end-to-end witness: on `d = 2, t = 2` with the
continuous logistic-type link `continuousLink`, true parameter `θStar = (1 / 2, -1 / 3)`,
covariates `x₀ = x₁ = (1, 1) ∈ unitCube 2`, and responses `y₀ = y₁ = 3 / 4 ∈ [0, 1]`, all
hypotheses of `mainTheorem_correctedPseudoMLE` hold simultaneously, the uncorrected pseudo
log-likelihood has no global maximizer, and the corrected link `h := correctedLink 2 continuousLink
θStar` preserves `continuousLink ⟪u, θStar⟫_ℝ` on all `u ∈ unitCube 2` while admitting a global
maximizer solving the estimating equation. -/
theorem intendedDomain_joint_witness :
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 3]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let y : Fin 2 → ℝ := fun _ ↦ 3 / 4
    let h := correctedLink 2 continuousLink θStar
    (∀ i, x i ∈ unitCube 2) ∧
      (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ (∃ θHat : EuclideanSpace ℝ (Fin 2),
        IsMaxOn (pseudoLogLikelihood continuousLink x y) Set.univ θHat) ∧
      (∀ u ∈ unitCube 2, h (inner ℝ u θStar) = continuousLink (inner ℝ u θStar)) ∧
      0 < linkBallInfDeriv 2 h θStar ∧
      (∀ z, |deriv h z| ≤ 1 / 8 ∧ |deriv (deriv h) z| ≤ 1 / 8) ∧
      ∃ θHat : EuclideanSpace ℝ (Fin 2),
        IsMaxOn (pseudoLogLikelihood h x y) Set.univ θHat ∧
          ∑ i : Fin 2, (y i - h (inner ℝ (x i) θHat)) • x i = 0 := by
  let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 3]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let y : Fin 2 → ℝ := fun _ ↦ 3 / 4
  have hx_cube : ∀ i, x i ∈ unitCube 2 := by
    intro i j
    fin_cases j <;> simp [x]
  have hy_icc : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    norm_num [y]
  have hno_max :
      ¬ ∃ θHat : EuclideanSpace ℝ (Fin 2),
        IsMaxOn (pseudoLogLikelihood continuousLink x y) Set.univ θHat := by
    refine continuousLink_not_exists_isMaxOn_of_pos (by decide) (by decide) x y ?_ ?_
    · intro i j
      fin_cases j <;> simp [x]
    · intro i
      norm_num [y]
  obtain ⟨_, _, hh_unit, hh_κ, hh_abs, hh_ex⟩ :=
    mainTheorem_correctedPseudoMLE_twoSided θStar x y (1 / 8) (1 / 8)
      monotone_continuousLink differentiable_continuousLink differentiable_deriv_continuousLink
      (continuousLink_linkBallInfDeriv_pos 2 θStar)
      (fun z ↦ ⟨continuousLink_abs_deriv_le z, continuousLink_abs_secondDeriv_le z⟩)
  exact ⟨hx_cube, hy_icc, hno_max, hh_unit, hh_κ, hh_abs, hh_ex⟩

end Papers.arxiv_2403_18127

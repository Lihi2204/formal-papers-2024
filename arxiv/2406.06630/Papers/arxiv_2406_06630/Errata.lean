module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Extension
public import Papers.arxiv_2406_06630.Assumptions
public import Papers.arxiv_2406_06630.Characteristics
public import Papers.arxiv_2406_06630.MaturationDelay
public import Papers.arxiv_2406_06630.MaturationFactor

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formalization Notes, Compiling Counterexamples, and Repaired Statements

This module records compiling counterexamples and sharp repaired formulations for compiled
statement discrepancies in Aigner & Waurick, *A simple way to well-posedness in $H^1$ of a delay
differential equation from cell biology* (`arXiv:2406.06630`):

1. **History shift non-Lipschitzness in $H^1$**: $\Theta : [0, T] \to H^1(-h, 0; \mathbb{R}^n)$,
   $t \mapsto u_t$, is not Lipschitz in general (even for $u \in V_1$), because its difference
   norm includes the weak-derivative $L^2$ seminorm omitted in the source calculation.
2. **Simultaneous global Lipschitz extension across all $V_\alpha$**: an almost uniformly
   Lipschitz map on an open subset of $C([-h, 0]; \mathbb{R}^n)$ need not admit a single globally
   Lipschitz $F : H^1(-h, 0; \mathbb{R}^n) \to \mathbb{R}^m$ agreeing with it on
   $B_{C^0}(\phi_0, \delta) \cap V_\alpha$ simultaneously for all $\alpha > 0$.
3. **Failure of joint Lipschitz continuity of $d - D_1 g$**: under `IsBasicAssumptions` (even
   `IsGlobalBasicAssumptions`), $d$ and $D_1 g$ are only locally Lipschitz in their second
   argument, so $d - D_1 g$ need not be jointly Lipschitz on $[x_1, x_2] \times [-1, 1]$.
4. **Characteristic growth-estimate factor and sign in `\label{yexpbdd}`**: the displayed bound
   omits $L$ on $2\|\varphi\|_{C([-h,0])}$ and writes $x_2$ for $|y(0)| = |x_2|$, failing for
   $0 < x_1 < x_2$ when $L > 1$ and at $t = 0$ when $x_2 < 0$.
5. **Finite-time exit from bounded concentration intervals $I$**: on $I = (-1, 1)$, bounded rates
   drive either $w$ or the mature-cell concentration $v$ to $\partial I$ in finite time, so global
   existence on $[0, \infty)$ requires $I = \mathbb{R}$ (or forward invariance of $I$).

## Main declarations

* `\label{ThetaLip}`: `Papers.arxiv_2406_06630.erratum_thetaLip_not_lipschitz`,
  `Papers.arxiv_2406_06630.erratum_thetaLip_vec_not_lipschitz`,
  `Papers.arxiv_2406_06630.thetaLip_repaired_l2_le_norm_sq`,
  `Papers.arxiv_2406_06630.thetaLip_repaired_c0_lipschitzWith`,
  `Papers.arxiv_2406_06630.thetaLip_repaired_h2_lipschitzWith`.
* `\label{Restriction}`: `Papers.arxiv_2406_06630.stateDelayEvalC0`,
  `Papers.arxiv_2406_06630.continuous_stateDelayEvalC0`,
  `Papers.arxiv_2406_06630.stateDelayEvalC0_comp_intervalH1VecRepL`,
  `Papers.arxiv_2406_06630.erratum_restriction_not_globalLipschitz`,
  `Papers.arxiv_2406_06630.restriction_repaired_almostUniformlyLipschitz`,
  `Papers.arxiv_2406_06630.restriction_repaired_fixedSlice_lipschitzWith`.
* `\label{GLip}`: `Papers.arxiv_2406_06630.isGlobalBasicAssumptions_abs_fst_rpow_half`,
  `Papers.arxiv_2406_06630.not_lipschitzOnWith_abs_fst_rpow_half_diff`,
  `Papers.arxiv_2406_06630.erratum_glip_diff_not_joint_lipschitz`,
  `Papers.arxiv_2406_06630.glip_diff_repaired_secondLipschitz_and_bounded`.
* `\label{yexpbdd}`: `Papers.arxiv_2406_06630.erratum_yexpbdd_literal_bound_false`.
* `\label{globalExistence}`: `Papers.arxiv_2406_06630.isBasicAssumptions_bounded_I_blowup`,
  `Papers.arxiv_2406_06630.isFurtherAssumptions_bounded_I_blowup`,
  `Papers.arxiv_2406_06630.eq_half_mul_exp_of_hasDerivAt_self`,
  `Papers.arxiv_2406_06630.erratum_globalExistence_bounded_I_blowup`,
  `Papers.arxiv_2406_06630.erratum_globalExistence_bounded_I_v_blowup`.

## Source correspondence

* Source: `arXiv:2406.06630` (Aigner & Waurick, `arXiv:2406.06630`).
* `\label{yexpbdd}` (Remark 2.6, lines 301–310): `erratum_yexpbdd_literal_bound_false`.
* `\label{Restriction}` (Proposition 3.4, lines 355–361): `stateDelayEvalC0`,
  `erratum_restriction_not_globalLipschitz`, `restriction_repaired_almostUniformlyLipschitz`,
  `restriction_repaired_fixedSlice_lipschitzWith`.
* `\label{ThetaLip}` (Lemma 3.7, lines 389–409): `erratum_thetaLip_not_lipschitz`,
  `erratum_thetaLip_vec_not_lipschitz`, `thetaLip_repaired_l2_le_norm_sq`,
  `thetaLip_repaired_c0_lipschitzWith`, `thetaLip_repaired_h2_lipschitzWith`.
* `\label{GLip}` (Lemma 3.10, lines 481–485): `isGlobalBasicAssumptions_abs_fst_rpow_half`,
  `not_lipschitzOnWith_abs_fst_rpow_half_diff`, `erratum_glip_diff_not_joint_lipschitz`,
  `glip_diff_repaired_secondLipschitz_and_bounded`.
* `\label{globalExistence}` (Theorem 3.14, lines 639–691): `isBasicAssumptions_bounded_I_blowup`,
  `isFurtherAssumptions_bounded_I_blowup`, `eq_half_mul_exp_of_hasDerivAt_self`,
  `erratum_globalExistence_bounded_I_blowup`, `erratum_globalExistence_bounded_I_v_blowup`.

## Formalization Notes

1. **`\label{ThetaLip}` (Lemma 3.7, lines 389–409)**: Line 401 omits the weak-derivative $L^2$
   seminorm from $\|\Theta(t) - \Theta(s)\|_{H^1}^2$; `erratum_thetaLip_not_lipschitz` and
   `erratum_thetaLip_vec_not_lipschitz` give $u \in V_1(-1, 1)$ with $\|u_t - u_0\|_{H^1} \ge
   \sqrt{t}$ (repaired by `thetaLip_repaired_l2_le_norm_sq`, `thetaLip_repaired_c0_lipschitzWith`,
   and `thetaLip_repaired_h2_lipschitzWith`).
2. **`\label{Restriction}` (Proposition 3.4, lines 355–361)**: Global $L$-Lipschitzness across
   $\bigcup_{\alpha > 0} (B_{C^0}(\phi_0, \delta) \cap V_\alpha)$ fails for `stateDelayEvalC0`
   (`erratum_restriction_not_globalLipschitz`; repaired by
   `restriction_repaired_almostUniformlyLipschitz` and
   `restriction_repaired_fixedSlice_lipschitzWith`).
3. **`\label{GLip}` proof step and statement (Lemma 3.10, lines 458–521)**: Under
   `IsLocallySecondLipschitzOn`, $d(x, z) = |x|^{1/2}$ and $g \equiv 1$ satisfy
   `IsGlobalBasicAssumptions` while $d - D_1 g$ is not jointly Lipschitz on
   $[-1/2, 1/2] \times [-1, 1]$ (`erratum_glip_diff_not_joint_lipschitz`), and the statement of
   Lemma 3.10 on full open $C^0$-balls without `V_α` also fails under `IsGlobalBasicAssumptions`
   (`GLipErrata.erratum_glip_not_lipschitz`; repaired in `MaturationFactor` by
   `lipschitzOnWith_maturationFactor_c0Ball` and `glip_diff_repaired_secondLipschitz_and_bounded`).
4. **`\label{yexpbdd}` growth estimate (Remark 2.6, lines 301–310)**: Line 302 writes
   $|y(0)| = x_2$ and line 305 omits $L$ on $2\|\varphi\|_{C([-h,0])}$; disproved for
   $0 < x_1 < x_2$ (optimal $L = 10$) and for $x_2 < 0$ by `erratum_yexpbdd_literal_bound_false`
   (repaired in `Characteristics` by `abs_charFlow_le` and `charFlow_le_of_nonneg`).
5. **`\label{globalExistence}` on bounded $I$ (Theorem 3.14, lines 639–691)**: On $I = (-1, 1)$,
   bounded rates drive $w(t) = \frac{1}{2} e^t$ at $t = \log 2$
   (`erratum_globalExistence_bounded_I_blowup`) or $v(t) = \frac{1}{2} t$ at $t = 2$
   (`erratum_globalExistence_bounded_I_v_blowup`) out of $I$ (repaired on $I = \mathbb{R}$).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2406_06630

/-! ### 1. History Window Shift Non-Lipschitzness and Repaired Regularity -/

/-- **Counterexample to history-shift $H^1$-Lipschitzness (scalar form)**: there exists
`u : ODE.IntervalH1 (-1) 1` in the bounded weak-derivative slice `ODE.HasBoundedWeakDeriv 1 u`
for which no real constant `C` bounds
`‖ODE.historyH1Segment u ht - ODE.historyH1Segment u h₀‖ ≤ C * |t - 0|` across all
`t ∈ Icc 0 1`. -/
theorem erratum_thetaLip_not_lipschitz :
    ∃ u : ODE.IntervalH1 (-1) 1, ODE.HasBoundedWeakDeriv 1 u ∧
      ¬ ∃ C : ℝ, ∀ (t : ℝ) (ht : t ∈ Icc 0 1),
        ‖ODE.historyH1Segment u ht -
          ODE.historyH1Segment u (left_mem_Icc.2 (zero_le_one' ℝ))‖ ≤ C * |t - 0| := by
  obtain ⟨u, hu_bd, -, hnot_lip⟩ := ODE.exists_not_lipschitz_historyH1Segment
  exact ⟨u, hu_bd, hnot_lip⟩

/-- **Counterexample to history-shift $H^1$-Lipschitzness (vector form)**: for any nonempty finite
coordinate index type `ι` (in particular `Fin 2`), there exists `u : ODE.IntervalH1Vec ι (-1) 1`
satisfying `ODE.HasBoundedWeakDerivVec 1 u` such that
`t ≤ ‖ODE.historyH1VecSegment u ht - ODE.historyH1VecSegment u h₀‖ ^ 2` for every `t ∈ Icc 0 1`,
ruling out both any pointwise Lipschitz bound at `0` and any `LipschitzWith` constant for
`t ↦ ODE.historyH1VecSegment u t.2` on `Icc 0 1`. -/
theorem erratum_thetaLip_vec_not_lipschitz {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∃ u : ODE.IntervalH1Vec ι (-1) 1, ODE.HasBoundedWeakDerivVec 1 u ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 1),
        t ≤ ‖ODE.historyH1VecSegment u ht -
          ODE.historyH1VecSegment u (left_mem_Icc.2 (zero_le_one' ℝ))‖ ^ 2) ∧
      (¬ ∃ C : ℝ, ∀ (t : ℝ) (ht : t ∈ Icc 0 1),
        ‖ODE.historyH1VecSegment u ht -
          ODE.historyH1VecSegment u (left_mem_Icc.2 (zero_le_one' ℝ))‖ ≤ C * |t - 0|) ∧
      ¬ ∃ L : ℝ≥0,
        LipschitzWith L (fun t : Icc (0 : ℝ) 1 ↦ ODE.historyH1VecSegment u t.2) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨u₀, hu₀_bd, hlower, hnotC⟩ := ODE.exists_not_lipschitz_historyH1Segment
  let u : ODE.IntervalH1Vec ι (-1) 1 := WithLp.toLp 2 (fun _ ↦ u₀)
  let h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 (zero_le_one' ℝ)
  have hu_bd : ODE.HasBoundedWeakDerivVec 1 u :=
    ODE.hasBoundedWeakDerivVec_iff.mpr fun _ ↦ hu₀_bd
  have hcoord : ∀ (t : ℝ) (ht : t ∈ Icc 0 1),
      ‖ODE.historyH1Segment u₀ ht - ODE.historyH1Segment u₀ h0‖ ≤
        ‖ODE.historyH1VecSegment u ht - ODE.historyH1VecSegment u h0‖ := fun t ht ↦ by
    simpa only [PiLp.sub_apply, ODE.historyH1VecSegment_apply, u] using
      PiLp.norm_apply_le (ODE.historyH1VecSegment u ht - ODE.historyH1VecSegment u h0) i₀
  have hnot_pt : ¬ ∃ C : ℝ, ∀ (t : ℝ) (ht : t ∈ Icc 0 1),
      ‖ODE.historyH1VecSegment u ht - ODE.historyH1VecSegment u h0‖ ≤ C * |t - 0| := by
    rintro ⟨C, hC⟩
    exact hnotC ⟨C, fun t ht ↦ (hcoord t ht).trans (hC t ht)⟩
  refine ⟨u, hu_bd, fun t ht ↦ (hlower t ht).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hcoord t ht) 2), hnot_pt, ?_⟩
  rintro ⟨L, hL⟩
  refine hnot_pt ⟨L, fun t ht ↦ ?_⟩
  have hdist := hL.dist_le_mul ⟨t, ht⟩ ⟨0, h0⟩
  rwa [dist_eq_norm, Subtype.dist_eq, Real.dist_eq] at hdist

/-- **Repaired $L^2$-Lipschitz bound for the vector history shift**: for every
`u : ODE.IntervalH1Vec ι (-h) T` and `t₁, t₂ ∈ Icc 0 T`, the squared $L^2(-h, 0; \mathbb{R}^\iota)$
value difference between `ODE.historyH1VecSegment u ht₁` and `ODE.historyH1VecSegment u ht₂` is
bounded by `(t₁ - t₂) ^ 2 * ‖u‖ ^ 2`. -/
theorem thetaLip_repaired_l2_le_norm_sq {ι : Type*} [Fintype ι] {h T t₁ t₂ : ℝ}
    (u : ODE.IntervalH1Vec ι (-h) T) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ∑ i, ∫ s in Ioo (-h) 0,
        (TauCeti.W1p.value (ODE.historyH1VecSegment u ht₁ i) s -
          TauCeti.W1p.value (ODE.historyH1VecSegment u ht₂ i) s) ^ 2 ≤
      (t₁ - t₂) ^ 2 * ‖u‖ ^ 2 := by
  refine (ODE.sum_integral_sq_sub_historyH1VecSegment_le u ht₁ ht₂).trans ?_
  rw [ODE.norm_sq_intervalH1Vec]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le (u i)) 2

/-- **Repaired $C^0$-Lipschitz regularity of the history shift on $V_\alpha$**: if `-h < 0`,
`0 ≤ α`, and `u : ODE.IntervalH1Vec ι (-h) T` satisfies `ODE.HasBoundedWeakDerivVec α u`, then
`t ↦ ODE.intervalH1VecRepL hneg (ODE.historyH1VecSegment u t.2)` is `α`-Lipschitz from `Icc 0 T`
into `C(Icc (-h) 0, ι → ℝ)`. -/
theorem thetaLip_repaired_c0_lipschitzWith {ι : Type*} [Fintype ι] {h T α : ℝ}
    (hneg : -h < 0) (hα : 0 ≤ α) {u : ODE.IntervalH1Vec ι (-h) T}
    (hu : ODE.HasBoundedWeakDerivVec α u) :
    LipschitzWith ⟨α, hα⟩
      (fun t : Icc 0 T ↦ ODE.intervalH1VecRepL hneg (ODE.historyH1VecSegment u t.2)) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  have hT' : -h < T := hneg.trans_le ((mem_Icc.mp t₁.2).1.trans (mem_Icc.mp t₁.2).2)
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ (mul_nonneg hα dist_nonneg)).mpr fun s ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hα dist_nonneg)).mpr fun i ↦ ?_
  rw [ContinuousMap.sub_apply, Pi.sub_apply,
    ODE.intervalH1VecRepL_historyH1VecSegment hneg u t₁.2 s,
    ODE.intervalH1VecRepL_historyH1VecSegment hneg u t₂.2 s,
    ODE.intervalH1VecRepL_apply, ODE.intervalH1VecRepL_apply, Real.norm_eq_abs, ← Real.dist_eq]
  have hlip_i :=
    (ODE.hasBoundedWeakDeriv_iff_lipschitzWith hT' hα (u i)).mp
      ((ODE.hasBoundedWeakDerivVec_iff.mp hu) i)
  refine (hlip_i.dist_le_mul _ _).trans_eq ?_
  change α * dist _ _ = α * dist t₁ t₂
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  congr 2
  ring

/-- **Repaired $H^2$-Lipschitz regularity of the history shift into $H^1$**: if every coordinate
weak gradient of `u : ODE.IntervalH1Vec ι (-h) T` agrees almost everywhere on `(-h, T)` with the
value of `du i` for some `du : ODE.IntervalH1Vec ι (-h) T`, then
`t ↦ ODE.historyH1VecSegment u t.2` is Lipschitz from `Icc 0 T` into `ODE.IntervalH1Vec ι (-h) 0`.
-/
theorem thetaLip_repaired_h2_lipschitzWith {ι : Type*} [Fintype ι] {h T : ℝ}
    (u du : ODE.IntervalH1Vec ι (-h) T)
    (hdu : ∀ i, TauCeti.W1p.gradient (u i) =ᵐ[volume.restrict (Ioo (-h) T)]
      TauCeti.W1p.value (du i)) :
    LipschitzWith
      ⟨Real.sqrt (∑ i, (‖TauCeti.W1p.gradient (u i)‖ ^ 2 + ‖TauCeti.W1p.gradient (du i)‖ ^ 2)),
        Real.sqrt_nonneg _⟩
      (fun t : Icc 0 T ↦ ODE.historyH1VecSegment u t.2) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
  change ‖ODE.historyH1VecSegment u t₁.2 - ODE.historyH1VecSegment u t₂.2‖ ≤
    Real.sqrt (∑ i, (‖TauCeti.W1p.gradient (u i)‖ ^ 2 + ‖TauCeti.W1p.gradient (du i)‖ ^ 2)) *
      |t₁.1 - t₂.1|
  rw [mul_comm]
  exact ODE.historyH1VecSegment_lipschitz_of_gradient_h1 u du hdu t₁.2 t₂.2

/-! ### 2. Global Lipschitz Extension Failure Across All $V_\alpha$ and Repaired Extensions -/

/-- Continuous state-dependent delay evaluation functional on $C([-1, 0]; \mathbb{R}^\iota)$:
maps `ψ : C(Icc (-1 : ℝ) 0, ι → ℝ)` to the constant `κ`-tuple with value
`ψ (-min 1 |ψ 0 i₀|) i₀`. -/
def stateDelayEvalC0 {ι κ : Type*} (i₀ : ι) (ψ : C(Icc (-1 : ℝ) 0, ι → ℝ)) : κ → ℝ :=
  fun _ ↦
    let x := ψ ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩ i₀
    ψ ⟨-min 1 |x|, neg_le_neg (min_le_left 1 |x|),
      neg_nonpos.mpr (le_min zero_le_one (abs_nonneg x))⟩ i₀

theorem stateDelayEvalC0_def {ι κ : Type*} (i₀ : ι) (ψ : C(Icc (-1 : ℝ) 0, ι → ℝ)) :
    stateDelayEvalC0 (κ := κ) i₀ ψ =
      fun _ ↦
        let x := ψ ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩ i₀
        ψ ⟨-min 1 |x|, neg_le_neg (min_le_left 1 |x|),
          neg_nonpos.mpr (le_min zero_le_one (abs_nonneg x))⟩ i₀ := by
  rfl

@[simp, grind =]
theorem stateDelayEvalC0_apply {ι κ : Type*} (i₀ : ι) (ψ : C(Icc (-1 : ℝ) 0, ι → ℝ)) (k : κ) :
    stateDelayEvalC0 (κ := κ) i₀ ψ k =
      ψ ⟨-min 1 |ψ ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩ i₀|,
        neg_le_neg (min_le_left 1 |ψ ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩ i₀|),
        neg_nonpos.mpr
          (le_min zero_le_one
            (abs_nonneg (ψ ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩ i₀)))⟩ i₀ := by
  rfl

/-- `stateDelayEvalC0 i₀` is continuous on `C(Icc (-1 : ℝ) 0, ι → ℝ)`. -/
theorem continuous_stateDelayEvalC0 {ι κ : Type*} (i₀ : ι) :
    Continuous (stateDelayEvalC0 (κ := κ) i₀) := by
  let t0 : Icc (-1 : ℝ) 0 := ⟨0, right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)⟩
  have h0 : Continuous (fun ψ : C(Icc (-1 : ℝ) 0, ι → ℝ) ↦ ψ t0 i₀) :=
    (continuous_apply i₀).comp (continuous_eval_const t0)
  have hs : Continuous (fun ψ : C(Icc (-1 : ℝ) 0, ι → ℝ) ↦
      (⟨-min 1 |ψ t0 i₀|, neg_le_neg (min_le_left 1 |ψ t0 i₀|),
        neg_nonpos.mpr (le_min zero_le_one (abs_nonneg (ψ t0 i₀)))⟩ : Icc (-1 : ℝ) 0)) :=
    (Continuous.neg (continuous_const.min h0.abs)).subtype_mk _
  have hev : Continuous (fun q : C(Icc (-1 : ℝ) 0, ι → ℝ) × Icc (-1 : ℝ) 0 ↦ q.1 q.2) :=
    continuous_eval
  have hcoord : Continuous (fun ψ : C(Icc (-1 : ℝ) 0, ι → ℝ) ↦
      ψ ⟨-min 1 |ψ t0 i₀|, neg_le_neg (min_le_left 1 |ψ t0 i₀|),
        neg_nonpos.mpr (le_min zero_le_one (abs_nonneg (ψ t0 i₀)))⟩ i₀) :=
    (continuous_apply i₀).comp (hev.comp (continuous_id.prodMk hs))
  have heq : stateDelayEvalC0 (κ := κ) i₀ = fun ψ _ ↦
      ψ ⟨-min 1 |ψ t0 i₀|, neg_le_neg (min_le_left 1 |ψ t0 i₀|),
        neg_nonpos.mpr (le_min zero_le_one (abs_nonneg (ψ t0 i₀)))⟩ i₀ := by
    ext ψ k; rw [stateDelayEvalC0_apply]
  rw [heq]
  exact continuous_pi fun _ ↦ hcoord

@[simp, grind =]
theorem stateDelayEvalC0_comp_intervalH1VecRepL {ι κ : Type*} [Fintype ι] (i₀ : ι)
    (φ : ODE.IntervalH1Vec ι (-1) 0) :
    stateDelayEvalC0 (κ := κ) i₀
      (ODE.intervalH1VecRepL (by norm_num : (-1 : ℝ) < 0) φ) =
      ODE.stateDelayEvalVec (κ := κ) i₀ φ := by
  ext k
  rw [stateDelayEvalC0_apply, ODE.stateDelayEvalVec_apply, ODE.stateDelayEval_def,
    ODE.intervalH1VecRepL_apply]
  congr 1
  ext
  simp only [ODE.intervalH1VecRepL_apply]

/-- **Counterexample to simultaneous global Lipschitz extension across all $V_\alpha$**: for any
finite coordinate types `ι` and `κ` with `[Nonempty κ]` and `i₀ : ι` (in particular
`ι = Fin 2`, `κ = Fin 2`, `i₀ = 0`), `stateDelayEvalC0 i₀` is defined and continuous on the open
domain `univ : Set C(Icc (-1 : ℝ) 0, ι → ℝ)`, its pullback to `ODE.IntervalH1Vec ι (-1) 0` is
`ODE.IsAlmostUniformlyLipschitzOn 1 univ`, and `0` is a Lipschitz prehistory (`V_0`), yet there
do not exist `F : ODE.IntervalH1Vec ι (-1) 0 → κ → ℝ`, `L : ℝ≥0`, and `δ > 0` such that `F` is
globally `L`-Lipschitz and agrees with `stateDelayEvalC0 i₀ ∘ rep` on
`ODE.c0Ball hneg 0 δ ∩ V_α` for every `α > 0`. -/
theorem erratum_restriction_not_globalLipschitz {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] (i₀ : ι) :
    IsOpen (univ : Set C(Icc (-1 : ℝ) 0, ι → ℝ)) ∧
      Continuous (stateDelayEvalC0 (κ := κ) i₀) ∧
      ODE.IsAlmostUniformlyLipschitzOn 1 univ
        (fun φ : ODE.IntervalH1Vec ι (-1) 0 ↦
          stateDelayEvalC0 (κ := κ) i₀
            (ODE.intervalH1VecRepL (by norm_num : (-1 : ℝ) < 0) φ)) ∧
      ODE.HasBoundedWeakDerivVec 0 (0 : ODE.IntervalH1Vec ι (-1) 0) ∧
      ¬ ∃ (F : ODE.IntervalH1Vec ι (-1) 0 → κ → ℝ) (L : ℝ≥0) (δ : ℝ),
        0 < δ ∧ LipschitzWith L F ∧
          ∀ α : ℝ, 0 < α →
            EqOn F
              (fun φ ↦
                stateDelayEvalC0 (κ := κ) i₀
                  (ODE.intervalH1VecRepL (by norm_num : (-1 : ℝ) < 0) φ))
              (ODE.c0Ball (by norm_num : (-1 : ℝ) < 0) 0 δ ∩
                {u | ODE.HasBoundedWeakDerivVec α u}) := by
  have hcomp : (fun φ : ODE.IntervalH1Vec ι (-1) 0 ↦
      stateDelayEvalC0 (κ := κ) i₀
        (ODE.intervalH1VecRepL (by norm_num : (-1 : ℝ) < 0) φ)) =
      ODE.stateDelayEvalVec (κ := κ) i₀ :=
    funext (stateDelayEvalC0_comp_intervalH1VecRepL i₀)
  refine ⟨isOpen_univ, continuous_stateDelayEvalC0 i₀, ?_,
    ODE.hasBoundedWeakDerivVec_zero le_rfl, ?_⟩
  · rw [hcomp]
    exact ODE.isAlmostUniformlyLipschitzOn_stateDelayEvalVec i₀
  · rintro ⟨F, L, δ, hδ, hLip, hAgree⟩
    refine ODE.not_exists_globalLipschitz_extension_all_boundedDerivVec
      (κ := κ) i₀ hδ ⟨F, L, hLip, fun α hα φ hball hbd ↦ ?_⟩
    simpa only [stateDelayEvalC0_comp_intervalH1VecRepL] using hAgree α hα ⟨hball, hbd⟩

/-- **Repaired global almost uniformly Lipschitz extension from an open $C^0$-domain**: if
`-h < 0`, `U₀ ⊆ C(Icc (-h) 0, ι → ℝ)` is open, `Φ ∈ V_{α₀}` has continuous representative in
`U₀`, and `φ ↦ f (rep φ)` is almost uniformly Lipschitz on `rep ⁻¹' U₀`, then there exist a
globally almost uniformly Lipschitz map `F : ODE.IntervalH1Vec ι (-h) 0 → κ → ℝ` and `δ > 0`
agreeing with `φ ↦ f (rep φ)` on `ODE.c0Ball hneg Φ δ ∩ V_α` simultaneously for all `α : ℝ`. -/
theorem restriction_repaired_almostUniformlyLipschitz {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h α₀ : ℝ} (hneg : -h < 0) {U₀ : Set C(Icc (-h) 0, ι → ℝ)} (hU₀ : IsOpen U₀)
    {Φ : ODE.IntervalH1Vec ι (-h) 0} (hΦ_mem : ODE.intervalH1VecRepL hneg Φ ∈ U₀)
    (hΦ_bd : ODE.HasBoundedWeakDerivVec α₀ Φ) {f : C(Icc (-h) 0, ι → ℝ) → κ → ℝ}
    (hf : ODE.IsAlmostUniformlyLipschitzOn h (ODE.intervalH1VecRepL hneg ⁻¹' U₀)
      (fun φ ↦ f (ODE.intervalH1VecRepL hneg φ))) :
    ∃ (F : ODE.IntervalH1Vec ι (-h) 0 → κ → ℝ) (δ : ℝ),
      0 < δ ∧ ODE.IsAlmostUniformlyLipschitzOn h univ F ∧
        ∀ α : ℝ, EqOn F (fun φ ↦ f (ODE.intervalH1VecRepL hneg φ))
          (ODE.c0Ball hneg Φ δ ∩ {u | ODE.HasBoundedWeakDerivVec α u}) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU₀ _ hΦ_mem
  have hsub : ODE.c0Ball hneg Φ δ₀ ⊆ ODE.intervalH1VecRepL hneg ⁻¹' U₀ :=
    fun _ hψ ↦ hball (Metric.mem_ball.mpr (ODE.mem_c0Ball_iff.mp hψ))
  obtain ⟨F, hF_lip, hF_eq⟩ :=
    ODE.exists_almostUniformlyLipschitz_extension hneg hδ₀ hΦ_bd (hf.mono hsub)
  refine ⟨F, δ₀ / 2, half_pos hδ₀, hF_lip, fun α ψ hψ ↦ hF_eq ?_⟩
  exact ODE.mem_c0ClosedBall_iff.mpr (ODE.mem_c0Ball_iff.mp hψ.1).le

/-- **Repaired fixed-slice global Lipschitz extension from an open $C^0$-domain**: if `-h < 0`,
`U₀ ⊆ C(Icc (-h) 0, ι → ℝ)` is open, `Φ` has continuous representative in `U₀`, and
`φ ↦ f (rep φ)` is almost uniformly Lipschitz on `rep ⁻¹' U₀`, then there exists `δ > 0` such
that for each fixed `α > 0` one can find a globally `L`-Lipschitz map
`F : ODE.IntervalH1Vec ι (-h) 0 → κ → ℝ` agreeing with `φ ↦ f (rep φ)` on
`ODE.c0Ball hneg Φ δ ∩ V_α`. -/
theorem restriction_repaired_fixedSlice_lipschitzWith {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h : ℝ} (hneg : -h < 0) {U₀ : Set C(Icc (-h) 0, ι → ℝ)} (hU₀ : IsOpen U₀)
    {Φ : ODE.IntervalH1Vec ι (-h) 0} (hΦ_mem : ODE.intervalH1VecRepL hneg Φ ∈ U₀)
    {f : C(Icc (-h) 0, ι → ℝ) → κ → ℝ}
    (hf : ODE.IsAlmostUniformlyLipschitzOn h (ODE.intervalH1VecRepL hneg ⁻¹' U₀)
      (fun φ ↦ f (ODE.intervalH1VecRepL hneg φ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α →
      ∃ (F : ODE.IntervalH1Vec ι (-h) 0 → κ → ℝ) (L : ℝ≥0),
        LipschitzWith L F ∧
          EqOn F (fun φ ↦ f (ODE.intervalH1VecRepL hneg φ))
            (ODE.c0Ball hneg Φ δ ∩ {u | ODE.HasBoundedWeakDerivVec α u}) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU₀ _ hΦ_mem
  have hsub : ODE.c0Ball hneg Φ δ₀ ⊆ ODE.intervalH1VecRepL hneg ⁻¹' U₀ :=
    fun _ hψ ↦ hball (Metric.mem_ball.mpr (ODE.mem_c0Ball_iff.mp hψ))
  have hf_ball := hf.mono hsub
  refine ⟨δ₀ / 2, half_pos hδ₀, fun α hα ↦ ?_⟩
  let K : Set (ODE.IntervalH1Vec ι (-h) 0) :=
    ODE.c0ClosedBall hneg Φ (δ₀ / 2) ∩ {u | ODE.HasBoundedWeakDerivVec α u}
  by_cases hKne : K.Nonempty
  · obtain ⟨L, hL⟩ := (ODE.isAlmostUniformlyLipschitzOn_iff _ _ _).mp hf_ball |>.2 α hα
    have hK_sub : K ⊆ ODE.c0Ball hneg Φ δ₀ ∩ {u | ODE.HasBoundedWeakDerivVec α u} :=
      inter_subset_inter_left _ (ODE.c0ClosedBall_subset_c0Ball hneg Φ (half_lt_self hδ₀))
    obtain ⟨F, hF_lip, hF_eq⟩ :=
      ODE.exists_lipschitzWith_fixedBoundedDeriv_extension hneg Φ (δ₀ / 2) α hKne
        (hL.mono hK_sub)
    refine ⟨F, L, hF_lip, fun ψ hψ ↦ hF_eq ⟨?_, hψ.2⟩⟩
    exact ODE.mem_c0ClosedBall_iff.mpr (ODE.mem_c0Ball_iff.mp hψ.1).le
  · refine ⟨0, 0, LipschitzWith.const 0, fun ψ hψ ↦ False.elim (hKne ⟨ψ, ?_, hψ.2⟩)⟩
    exact ODE.mem_c0ClosedBall_iff.mpr (ODE.mem_c0Ball_iff.mp hψ.1).le

/-! ### 3. Failure of Joint Lipschitz Continuity of $d - D_1 g$ and Repaired Slice Bounds -/

/-- Explicit parameter witness: `x₁ = -1 / 2`, `x₂ = 1 / 2`, `b = 2`, `ε = 1`, `K = 1`, `q = 0`,
`β = 0`, `d (x, z) = |x| ^ (1 / 2 : ℝ)`, and `g = 1` satisfy `IsGlobalBasicAssumptions`. -/
theorem isGlobalBasicAssumptions_abs_fst_rpow_half :
    IsGlobalBasicAssumptions (-1 / 2) (1 / 2) 2 1 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ |p.1| ^ (1 / 2 : ℝ)) (fun _ ↦ 1) := by
  have hd_cont : Continuous (fun p : ℝ × ℝ ↦ |p.1| ^ (1 / 2 : ℝ)) :=
    continuous_fst.abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hpart_zero : partialDerivFst (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext ⟨x, z⟩
    simp only [partialDerivFst_apply, deriv_const']
  rw [isGlobalBasicAssumptions_iff]
  refine ⟨(LipschitzWith.const 0).locallyLipschitz,
    (LipschitzWith.const 0).locallyLipschitz,
    hd_cont, isLocallySecondLipschitzOn_abs_fst_rpow_half,
    ⟨0, LipschitzWith.const 1⟩,
    fun _ _ ↦ differentiableAt_const 1,
    hpart_zero ▸ isLocallySecondLipschitzOn_const univ univ 0,
    by norm_num, zero_lt_one,
    fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
  norm_num [maturationHorizon_def]

/-- For `d (x, z) = |x| ^ (1 / 2 : ℝ)` and `g = 1`, the difference `p ↦ d p - partialDerivFst g p`
is not `L`-Lipschitz on the compact rectangle `Icc (-1 / 2) (1 / 2) ×ˢ Icc (-1) 1` for any
`L : ℝ≥0`. -/
theorem not_lipschitzOnWith_abs_fst_rpow_half_diff (L : ℝ≥0) :
    ¬ LipschitzOnWith L
      (fun p : ℝ × ℝ ↦ |p.1| ^ (1 / 2 : ℝ) - partialDerivFst (fun _ ↦ (1 : ℝ)) p)
      (Icc (-1 / 2) (1 / 2) ×ˢ Icc (-1) 1) := by
  intro hLip
  let a : ℝ := min (1 / 2) (1 / ((L : ℝ) + 2))
  have hden_pos : 0 < (L : ℝ) + 2 := by positivity
  have ha_pos : 0 < a := lt_min (by norm_num) (div_pos zero_lt_one hden_pos)
  have ha_le_half : a ≤ 1 / 2 := min_le_left _ _
  have ha_le_inv : a ≤ 1 / ((L : ℝ) + 2) := min_le_right _ _
  have ha_sq_mem : a ^ 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by nlinarith, by nlinarith⟩
  have hp₁ : (a ^ 2, (0 : ℝ)) ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨ha_sq_mem, by norm_num⟩
  have hp₀ : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 : ℝ) 1 := by norm_num
  have hdist := hLip.dist_le_mul (a ^ 2, 0) hp₁ (0, 0) hp₀
  have hval_p : |(a ^ 2 : ℝ)| ^ (1 / 2 : ℝ) = a := by
    rw [← Real.sqrt_eq_rpow, abs_of_nonneg (sq_nonneg a), Real.sqrt_sq ha_pos.le]
  have hval_0 : |(0 : ℝ)| ^ (1 / 2 : ℝ) = 0 := by
    rw [← Real.sqrt_eq_rpow, abs_zero, Real.sqrt_zero]
  simp only [partialDerivFst_apply, deriv_const', sub_zero, dist_prod_same_right,
    Real.dist_eq] at hdist
  rw [hval_p, hval_0, sub_zero, abs_of_pos ha_pos, abs_of_nonneg (sq_nonneg a)] at hdist
  have h1 : 1 ≤ (L : ℝ) * a := by nlinarith
  have hmul : a * ((L : ℝ) + 2) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right ha_le_inv hden_pos.le
    rwa [one_div_mul_cancel hden_pos.ne'] at hm
  linarith

/-- **Counterexample to joint Lipschitz continuity of $d - D_1 g$ under `IsBasicAssumptions`**:
there exist functions `q β : ℝ → ℝ` and `d g : ℝ × ℝ → ℝ` satisfying `IsGlobalBasicAssumptions`
with maturity endpoints `x₁ = -1 / 2` and `x₂ = 1 / 2`, closed-ball radius `b = 2`, and bounds
`ε = 1`, `K = 1` such that `p ↦ d p - partialDerivFst g p` fails to be `LipschitzOnWith L` on
`Icc (-1 / 2) (1 / 2) ×ˢ Icc (-1) 1` for every `L : ℝ≥0`. -/
theorem erratum_glip_diff_not_joint_lipschitz :
    ∃ (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ),
      IsGlobalBasicAssumptions (-1 / 2) (1 / 2) 2 1 1 q β d g ∧
        ¬ ∃ L : ℝ≥0, LipschitzOnWith L (fun p ↦ d p - partialDerivFst g p)
          (Icc (-1 / 2) (1 / 2) ×ˢ Icc (-1) 1) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun p ↦ |p.1| ^ (1 / 2 : ℝ), fun _ ↦ 1,
    isGlobalBasicAssumptions_abs_fst_rpow_half,
    fun ⟨L, hL⟩ ↦ not_lipschitzOnWith_abs_fst_rpow_half_diff L hL⟩

/-- **Repaired compact-rectangle regularity for $d - D_1 g$ under `IsBasicAssumptions`**: for any
compact maturity set `K₁ ⊆ J` and closed concentration interval `Icc c₁ c₂ ⊆ I` (`c₁ ≤ c₂`),
`d - partialDerivFst g` is both uniformly bounded and uniformly Lipschitz in its second argument
across `K₁ ×ˢ Icc c₁ c₂`. -/
theorem glip_diff_repaired_secondLipschitz_and_bounded {I J K₁ : Set ℝ}
    {x₁ x₂ b ε K c₁ c₂ : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (hAssump : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (hK₁ : IsCompact K₁) (hK₁J : K₁ ⊆ J) (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K₁, ∀ z ∈ Icc c₁ c₂, |d (x, z) - partialDerivFst g (x, z)| ≤ M) ∧
      ∃ L : ℝ≥0, ∀ x ∈ K₁, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
        |(d (x, z₁) - partialDerivFst g (x, z₁)) - (d (x, z₂) - partialDerivFst g (x, z₂))| ≤
          L * |z₁ - z₂| := by
  obtain ⟨Lg, hLg⟩ := hAssump.exists_lipschitzOnWith_g
  exact ⟨exists_nonneg_abs_sub_partialDerivFst_le_of_isCompact hAssump.continuousOn_d
      hAssump.isOpen_J hLg hK₁ hK₁J isCompact_Icc hIcc,
    hAssump.isLocallySecondLipschitzOn_diff.exists_lipschitz_in_snd_on_Icc hK₁ hK₁J hc hIcc⟩

/-! ### 4. Characteristic Growth-Estimate Factor and Sign -/

/-- **Counterexample to the literal characteristic growth bound**: (1) there exist `0 < x₁ < x₂`,
`b, ε, K`, and `q, β, d, g` satisfying `IsGlobalBasicAssumptions` with optimal Lipschitz constant
`L = 10` on `univ ×ˢ univ`, a continuous history `φ`, and `t ∈ Icc 0 (maturationHorizon b K)`
violating the literal bound; and (2) for `x₁ = -3 / 2 < x₂ = -1 < 0` with `g = 1`, at `t = 0` the
literal right-hand side is negative while `|charFlow h_basic φ _ 0| = 1 > 0`. -/
theorem erratum_yexpbdd_literal_bound_false :
    (∃ (x₁ x₂ b ε K : ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ)
        (h_basic : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g)
        (φ : C(Icc (-maturationHorizon b K) 0, ℝ)) (t : ℝ),
      0 < x₁ ∧ x₁ < x₂ ∧ LipschitzOnWith 10 g (univ ×ˢ univ) ∧
        (∀ L' : ℝ≥0, LipschitzOnWith L' g (univ ×ˢ univ) → (10 : ℝ≥0) ≤ L') ∧
        t ∈ Icc 0 (maturationHorizon b K) ∧
        (x₂ + (|g (x₂, φ ⟨0, right_mem_Icc.mpr
            (neg_nonpos.mpr h_basic.isBasicAssumptions.pos_horizon.le)⟩)| +
          2 * ‖φ‖ + (10 : ℝ) * x₂) * t) * Real.exp (10 * t) <
          |charFlow h_basic.isBasicAssumptions φ (fun _ ↦ mem_univ _) t|) ∧
    ∃ (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ)
        (h_basic : IsGlobalBasicAssumptions (-3 / 2) (-1) 2 1 2 q β d g),
      ∀ (φ : C(Icc (-maturationHorizon 2 2) 0, ℝ)) (L : ℝ≥0),
        LipschitzOnWith L g (univ ×ˢ univ) ∧
        ((-1 : ℝ) + (|g (-1, φ ⟨0, right_mem_Icc.mpr
            (neg_nonpos.mpr h_basic.isBasicAssumptions.pos_horizon.le)⟩)| +
          2 * ‖φ‖ + (L : ℝ) * (-1)) * 0) * Real.exp ((L : ℝ) * 0) < 0 ∧
        0 < |charFlow h_basic.isBasicAssumptions φ (fun _ ↦ mem_univ _) 0| := by
  constructor
  · let hle : (0 : ℝ) ≤ 1 / 20 := by norm_num
    let g : ℝ × ℝ → ℝ := fun p ↦ 1 / 100 + 10 * (projIcc 0 (1 / 20) hle p.2 : ℝ)
    have hg_lip : LipschitzWith 10 g := LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
      have hp := (LipschitzWith.projIcc hle).dist_le_mul p₁.2 p₂.2
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at hp
      rw [Real.dist_eq, show g p₁ - g p₂ = 10 * ((projIcc 0 (1 / 20) hle p₁.2 : ℝ) -
        (projIcc 0 (1 / 20) hle p₂.2 : ℝ)) by dsimp only [g]; ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have h0_g : partialDerivFst g = fun _ ↦ 0 := by
      ext ⟨x, z⟩; simp only [partialDerivFst_apply, g, deriv_const']
    have h_basic : IsGlobalBasicAssumptions (1 / 20000) (1 / 10000) (1 / 10) (1 / 100) 2
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) g := isGlobalBasicAssumptions_iff.mpr
      ⟨(LipschitzWith.const 0).locallyLipschitz, (LipschitzWith.const 0).locallyLipschitz,
        continuous_const, isLocallySecondLipschitzOn_const _ _ 0, ⟨10, hg_lip⟩,
        fun _ z ↦ differentiableAt_const (g (0, z)),
        h0_g ▸ isLocallySecondLipschitzOn_const _ _ 0, by norm_num, by norm_num, fun _ _ y ↦ by
          have hy := (projIcc 0 (1 / 20) hle y).2; dsimp only [g]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩, by norm_num [maturationHorizon_def]⟩
    have hh : maturationHorizon (1 / 10) 2 = 1 / 20 := by norm_num [maturationHorizon_def]
    let φ : C(Icc (-maturationHorizon (1 / 10) 2) 0, ℝ) :=
      ⟨fun s ↦ -s.1, continuous_subtype_val.neg⟩
    have hnorm_φ : ‖φ‖ ≤ 1 / 20 := (ContinuousMap.norm_le _ hle).mpr fun s ↦ by
      rw [Real.norm_eq_abs]; change |-s.1| ≤ 1 / 20
      exact abs_le.mpr ⟨by linarith [s.2.2], by linarith [s.2.1, hh]⟩
    have hflow : charFlow h_basic.isBasicAssumptions φ (fun _ ↦ mem_univ _) (1 / 20) =
        -129 / 10000 := by
      have heq := eqOn_charFlow_of_hasDerivWithinAt h_basic.isBasicAssumptions φ
        (fun _ ↦ mem_univ _) hle hh.symm.le (y := fun s ↦ 1 / 10000 - (1 / 100) * s - 5 * (s * s))
        (by norm_num) fun s hs ↦ by
          let d_id := hasDerivAt_id s
          have hd := ((d_id.const_mul (1 / 100 : ℝ)).const_sub (1 / 10000 : ℝ)).fun_sub
            ((d_id.fun_mul d_id).const_mul (5 : ℝ))
          have hpr := congrArg Subtype.val (projIcc_of_mem hle hs)
          have hval : -(1 / 100 * (1 : ℝ)) - 5 * (1 * id s + id s * 1) =
              -g (1 / 10000 - (1 / 100) * s - 5 * (s * s),
                φ ⟨-s, ⟨neg_le_neg (hs.2.trans hh.symm.le), neg_nonpos.mpr hs.1⟩⟩) := by
            simp only [id_eq, φ, ContinuousMap.coe_mk, neg_neg, g, hpr]; ring
          exact hval ▸ hd.hasDerivWithinAt
      linarith [heq (right_mem_Icc.mpr hle)]
    have hexp : Real.exp (10 * (1 / 20 : ℝ)) ≤ 2 := by
      have h2 : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      rw [show (10 : ℝ) * (1 / 20) = 1 / 2 by norm_num]
      nlinarith [Real.add_one_le_exp (-1 / 2), Real.exp_pos (1 / 2)]
    refine ⟨1 / 20000, 1 / 10000, 1 / 10, 1 / 100, 2, _, _, _, g, h_basic, φ, 1 / 20,
      by norm_num, by norm_num, hg_lip.lipschitzOnWith, fun L' hL' ↦ ?_, ⟨hle, hh.symm.le⟩, ?_⟩
    · have hd := hL'.dist_le_mul (0, 1 / 20) ⟨trivial, trivial⟩ (0, 0) ⟨trivial, trivial⟩
      simp only [g, projIcc_right, projIcc_left, dist_prod_same_left, Real.dist_eq] at hd
      exact_mod_cast (by norm_num at hd; linarith : (10 : ℝ) ≤ L')
    · have hg0 : |g (1 / 10000, φ ⟨0, right_mem_Icc.mpr
          (neg_nonpos.mpr h_basic.isBasicAssumptions.pos_horizon.le)⟩)| = 1 / 100 := by
        simp only [φ, ContinuousMap.coe_mk, neg_zero, g, projIcc_left]; norm_num
      rw [hflow, hg0]; nlinarith [Real.exp_pos (10 * (1 / 20 : ℝ))]
  · have h0_c : partialDerivFst (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
      ext ⟨x, z⟩; simp only [partialDerivFst_apply, deriv_const']
    have h_basic : IsGlobalBasicAssumptions (-3 / 2) (-1) 2 1 2 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 1) := isGlobalBasicAssumptions_iff.mpr
      ⟨(LipschitzWith.const 0).locallyLipschitz, (LipschitzWith.const 0).locallyLipschitz,
        continuous_const, isLocallySecondLipschitzOn_const _ _ 0, ⟨0, LipschitzWith.const 1⟩,
        fun _ _ ↦ differentiableAt_const 1, h0_c ▸ isLocallySecondLipschitzOn_const _ _ 0,
        by norm_num, zero_lt_one, fun _ _ _ ↦ ⟨le_rfl, by norm_num⟩,
        by norm_num [maturationHorizon_def]⟩
    exact ⟨_, _, _, _, h_basic, fun φ L ↦
      ⟨((LipschitzWith.const 1).weaken bot_le).lipschitzOnWith,
        by simp only [mul_zero, Real.exp_zero]; norm_num, by rw [charFlow_zero]; norm_num⟩⟩

/-! ### 5. Finite-Time Domain Exit on Bounded Concentration Intervals $I$ -/

/-- On the bounded open interval `I = Ioo (-1) 1` with `J = univ`, `x₁ = 0`, `x₂ = 1`, `b = 2`,
`ε = 1`, `K = 1`, `q = 1`, `β = 0`, `d = 0`, and `g = 1`, `IsBasicAssumptions` holds. -/
theorem isBasicAssumptions_bounded_I_blowup :
    IsBasicAssumptions (Ioo (-1) 1) univ 0 1 2 1 1
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := by
  have hpart_zero : partialDerivFst (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext ⟨x, z⟩
    simp only [partialDerivFst_apply, deriv_const']
  rw [isBasicAssumptions_iff]
  refine ⟨⟨isOpen_Ioo, ordConnected_Ioo, ⟨0, by norm_num⟩⟩,
    ⟨isOpen_univ, ordConnected_univ⟩,
    ⟨by norm_num, subset_univ _⟩,
    ⟨(LipschitzWith.const 1).locallyLipschitz.locallyLipschitzOn,
      (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn⟩,
    ⟨continuousOn_const, isLocallySecondLipschitzOn_const _ _ 0⟩,
    ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩,
    fun _ _ _ _ ↦ differentiableAt_const 1,
    hpart_zero ▸ isLocallySecondLipschitzOn_const _ _ 0,
    ⟨zero_lt_one, fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩, ?_⟩
  norm_num [maturationHorizon_def]

/-- On `I = Ioo (-1) 1` and `J = univ`, the bounded rates `q = 1`, `β = 0`, `d = 0`, and `g = 1`
satisfy `IsFurtherAssumptions`. -/
theorem isFurtherAssumptions_bounded_I_blowup :
    IsFurtherAssumptions (Ioo (-1) 1) univ
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine isFurtherAssumptions_of_bounded ⟨1, fun _ _ ↦ by norm_num⟩
    ⟨0, fun x _ z _ ↦ ?_⟩ ⟨0, fun _ _ ↦ by norm_num⟩
  simp only [partialDerivFst_apply, deriv_const', sub_zero, abs_zero, le_rfl]

/-- Uniqueness of classical growth trajectories on `[0, ∞)`: any function `w : ℝ → ℝ` continuous
on `Ici 0` with `w 0 = 1 / 2` and `HasDerivAt w (w t) t` for all `t > 0` equals
`(1 / 2) * Real.exp t` for every `t ≥ 0`. -/
theorem eq_half_mul_exp_of_hasDerivAt_self {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Ici 0))
    (hw0 : w 0 = 1 / 2) (hw_deriv : ∀ t > 0, HasDerivAt w (w t) t) {t : ℝ} (ht : 0 ≤ t) :
    w t = (1 / 2) * Real.exp t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa only [Real.exp_zero, mul_one] using hw0
  · let φ : ℝ → ℝ := fun s ↦ w s * Real.exp (-s)
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      (hw_cont.mono (fun _ hs ↦ (mem_Icc.mp hs).1)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    have hφ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt φ 0 s := fun s hs ↦ by
      have hexp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
        simpa only [Function.comp_def, mul_neg, mul_one] using
          (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      simpa only [φ, mul_neg, add_neg_cancel] using (hw_deriv s (mem_Ioo.mp hs).1).fun_mul hexp
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) ht_pos hφ_cont
      fun s hs ↦ hφ_deriv s hs
    have hslope : φ t = φ 0 := by
      have hsub : φ t - φ 0 = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
      exact sub_eq_zero.mp hsub
    have hφ0 : φ 0 = 1 / 2 := by simp only [φ, hw0, neg_zero, Real.exp_zero, mul_one]
    have hmul : w t * Real.exp (-t) * Real.exp t = (1 / 2) * Real.exp t := by
      rw [show w t * Real.exp (-t) = φ t from rfl, hslope, hφ0]
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-- **Counterexample to global existence on a bounded concentration interval $I$**: for
`I = Ioo (-1) 1`, `J = univ`, `x₁ = 0`, `x₂ = 1`, `b = 2`, `ε = 1`, `K = 1`, `q = 1`, `β = 0`,
`d = 0`, and `g = 1`, both `IsBasicAssumptions` and `IsFurtherAssumptions` hold (even with bounded
`β`), the initial value `(1 / 2, 0)` lies in `I ×ˢ I`, and the classical trajectory
`(t ↦ (1 / 2) * Real.exp t, t ↦ 0)` solves the system for every mortality rate `μ : ℝ` and stays
inside `I ×ˢ I` on `(-∞, Real.log 2)` while reaching `1 ∉ I` at the positive finite time
`Real.log 2`; consequently, neither a global classical trajectory nor a global
variation-of-constants trajectory on `[0, ∞)` can remain in `I`. -/
theorem erratum_globalExistence_bounded_I_blowup :
    IsBasicAssumptions (Ioo (-1) 1) univ 0 1 2 1 1
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      IsFurtherAssumptions (Ioo (-1) 1) univ
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ((1 / 2 : ℝ), (0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      0 < Real.log 2 ∧
      (∀ (μ t : ℝ),
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.exp s)
          ((fun _ : ℝ ↦ (1 : ℝ)) 0 * ((1 / 2 : ℝ) * Real.exp t)) t ∧
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (0 - μ * 0) t) ∧
      (∀ t < Real.log 2,
        ((1 / 2 : ℝ) * Real.exp t, (0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∧
      (1 / 2 : ℝ) * Real.exp (Real.log 2) ∉ Ioo (-1 : ℝ) 1 ∧
      (¬ ∃ w v : ℝ → ℝ, ContinuousOn w (Ici 0) ∧ w 0 = 1 / 2 ∧ v 0 = 0 ∧
        (∀ t > 0, HasDerivAt w ((fun _ : ℝ ↦ (1 : ℝ)) (v t) * w t) t) ∧
        ∀ t ≥ 0, w t ∈ Ioo (-1 : ℝ) 1 ∧ v t ∈ Ioo (-1 : ℝ) 1) ∧
      ¬ ∃ w v : ℝ → ℝ, w 0 = 1 / 2 ∧
        (∀ t ≥ 0, w t = w 0 * Real.exp (∫ s in (0 : ℝ)..t, (fun _ : ℝ ↦ (1 : ℝ)) (v s))) ∧
        ∀ t ≥ 0, w t ∈ Ioo (-1 : ℝ) 1 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_log : (1 / 2 : ℝ) * Real.exp (Real.log 2) = 1 := by
    rw [Real.exp_log two_pos]
    norm_num
  have hnot_mem : (1 / 2 : ℝ) * Real.exp (Real.log 2) ∉ Ioo (-1 : ℝ) 1 := by
    rw [hexp_log]
    simp only [mem_Ioo, lt_self_iff_false, and_false, not_false_eq_true]
  refine ⟨isBasicAssumptions_bounded_I_blowup, isFurtherAssumptions_bounded_I_blowup,
    by norm_num, hlog_pos, ?_, ?_, hnot_mem, ?_, ?_⟩
  · intro μ t
    refine ⟨?_, by simpa only [mul_zero, sub_zero] using hasDerivAt_const t (0 : ℝ)⟩
    simpa only [one_mul] using (Real.hasDerivAt_exp t).const_mul (1 / 2 : ℝ)
  · intro t ht
    refine ⟨⟨by linarith [Real.exp_pos t], ?_⟩, by norm_num⟩
    have hexp_lt : Real.exp t < 2 := by
      simpa only [Real.exp_log two_pos] using Real.exp_lt_exp.mpr ht
    linarith
  · rintro ⟨w, v, hw_cont, hw0, -, hw_deriv, hw_mem⟩
    have hw_log : w (Real.log 2) = (1 / 2 : ℝ) * Real.exp (Real.log 2) :=
      eq_half_mul_exp_of_hasDerivAt_self hw_cont hw0
        (fun t ht ↦ by simpa only [one_mul] using hw_deriv t ht) hlog_pos.le
    exact hnot_mem (hw_log ▸ (hw_mem (Real.log 2) hlog_pos.le).1)
  · rintro ⟨w, v, hw0, hw_voc, hw_mem⟩
    have hw_log := hw_voc (Real.log 2) hlog_pos.le
    rw [hw0, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hw_log
    exact hnot_mem (hw_log ▸ hw_mem (Real.log 2) hlog_pos.le)

private lemma eq_add_mul_of_hasDerivAt_const {f : ℝ → ℝ} {c a : ℝ} (hf : ContinuousOn f (Ici 0))
    (hf0 : f 0 = c) (hd : ∀ t > 0, HasDerivAt f a t) {t : ℝ} (ht : 0 ≤ t) : f t = c + a * t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [hf0, mul_zero, add_zero]
  · obtain ⟨_, -, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ a) ht_pos
      (hf.mono fun _ hs ↦ hs.1) fun s hs ↦ hd s hs.1
    rw [hf0, sub_zero] at hξ; linarith [(div_eq_iff ht_pos.ne').mp hξ.symm]

/-- **Mature-cell exit on a bounded concentration interval $I$**: on `I = Ioo (-1) 1`, `J = univ`,
`x₁ = 0`, `x₂ = 1`, `b = 2`, `ε = 1`, `K = 1`, with bounded rates `q = 0`, `β = 1`, `d = 0`,
`g = 1` and mortality `μ = 0`, both `IsBasicAssumptions` and `IsFurtherAssumptions` hold (with
bounded `β`), `maturationDelay` and `maturationFactorC0` equal `1` on `C([-2, 0], I)`, and from
constant initial history `(1 / 2, 0) ∈ I ×ˢ I` every classical or variation-of-constants
trajectory has `w t = 1 / 2 ∈ I` and `v t = (1 / 2) * t` on `[0, ∞)`, exiting `I` at `t = 2`. -/
theorem erratum_globalExistence_bounded_I_v_blowup :
    ∃ h_basic : IsBasicAssumptions (Ioo (-1) 1) univ 0 1 2 1 1
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1),
      IsFurtherAssumptions (Ioo (-1) 1) univ (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      (∀ z ∈ Ioo (-1 : ℝ) 1, |(fun _ : ℝ ↦ (1 : ℝ)) z| ≤ 1) ∧
      ((1 / 2 : ℝ), (0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      (∀ (ψ : C(Icc (-maturationHorizon 2 1) 0, ℝ)) (hψI : ∀ s, ψ s ∈ Ioo (-1) 1),
        maturationDelay h_basic ψ hψI = 1 ∧ maturationFactorC0 h_basic ψ hψI = 1) ∧
      (∀ w v : ℝ → ℝ, ContinuousOn w (Ici 0) → ContinuousOn v (Ici 0) →
        (∀ s ∈ Icc (-maturationHorizon 2 1) 0, w s = 1 / 2 ∧ v s = 0) →
        (∀ t > 0, HasDerivAt w ((fun _ : ℝ ↦ (0 : ℝ)) (v t) * w t) t ∧
          HasDerivAt v ((fun _ : ℝ ↦ (1 : ℝ)) (v (t - 1)) * w (t - 1) * 1 - (0 : ℝ) * v t) t) →
        (∀ t ≥ 0, w t = 1 / 2 ∧ w t ∈ Ioo (-1 : ℝ) 1 ∧ v t = (1 / 2 : ℝ) * t) ∧
          v 2 = 1 ∧ v 2 ∉ Ioo (-1 : ℝ) 1) ∧
      (∀ w v : ℝ → ℝ, (∀ s ∈ Icc (-maturationHorizon 2 1) 0, w s = 1 / 2 ∧ v s = 0) →
        (∀ t ≥ 0, w t = w 0 * Real.exp (∫ s in (0 : ℝ)..t, (fun _ : ℝ ↦ (0 : ℝ)) (v s)) ∧
          v t = Real.exp (-(0 : ℝ) * t) * (v 0 + ∫ s in (0 : ℝ)..t,
            Real.exp ((0 : ℝ) * s) * (fun _ : ℝ ↦ (1 : ℝ)) (v (s - 1)) * 1 * w (s - 1))) →
        (∀ t ≥ 0, w t = 1 / 2 ∧ w t ∈ Ioo (-1 : ℝ) 1 ∧ v t = (1 / 2 : ℝ) * t) ∧
          v 2 = 1 ∧ v 2 ∉ Ioo (-1 : ℝ) 1) := by
  have h0_d : partialDerivFst (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext ⟨x, z⟩; simp only [partialDerivFst_apply, deriv_const']
  have h_basic : IsBasicAssumptions (Ioo (-1) 1) univ 0 1 2 1 1 (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ ↦ 0) (fun _ ↦ 1) := isBasicAssumptions_iff.mpr
    ⟨⟨isOpen_Ioo, ordConnected_Ioo, ⟨0, by norm_num⟩⟩, ⟨isOpen_univ, ordConnected_univ⟩,
      ⟨by norm_num, subset_univ _⟩, ⟨(LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn,
        (LipschitzWith.const 1).locallyLipschitz.locallyLipschitzOn⟩,
      ⟨continuousOn_const, isLocallySecondLipschitzOn_const _ _ 0⟩,
      ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩, fun _ _ _ _ ↦ differentiableAt_const 1,
      h0_d ▸ isLocallySecondLipschitzOn_const _ _ 0,
      ⟨zero_lt_one, fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩, by norm_num [maturationHorizon_def]⟩
  have hh : maturationHorizon 2 1 = 2 := by norm_num [maturationHorizon_def]
  have h0_mem : (0 : ℝ) ∈ Icc (-maturationHorizon 2 1) 0 := ⟨by linarith, le_rfl⟩
  have h_out {w v : ℝ → ℝ} (hw : ∀ t ≥ 0, w t = 1 / 2) (hv : ∀ t ≥ 0, v t = (1 / 2 : ℝ) * t) :
      (∀ t ≥ 0, w t = 1 / 2 ∧ w t ∈ Ioo (-1 : ℝ) 1 ∧ v t = (1 / 2 : ℝ) * t) ∧
        v 2 = 1 ∧ v 2 ∉ Ioo (-1 : ℝ) 1 :=
    ⟨fun t ht ↦ ⟨hw t ht, by rw [hw t ht]; norm_num, hv t ht⟩,
      by linarith [hv 2 (by norm_num)], by rw [hv 2 (by norm_num)]; norm_num⟩
  refine ⟨h_basic, isFurtherAssumptions_of_bounded ⟨0, fun _ _ ↦ by norm_num⟩ ⟨0, fun _ _ _ _ ↦ by
    simp only [partialDerivFst_apply, deriv_const', sub_zero, abs_zero, le_rfl]⟩
    ⟨1, fun _ _ ↦ by norm_num⟩, fun _ _ ↦ by norm_num, by norm_num, fun ψ hψI ↦ ?_,
    fun w v hw_c hv_c h_hist h_d ↦ ?_, fun w v h_hist h_voc ↦ ?_⟩
  · have hτ := maturationDelay_integral_eq h_basic ψ hψI
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hτ
    exact ⟨by linarith, by simp only [maturationFactorC0_def, maturationExponentC0_def,
      partialDerivFst_apply, deriv_const', sub_zero, intervalIntegral.integral_zero,
      Real.exp_zero, mul_one]⟩
  · have hw : ∀ t ≥ 0, w t = 1 / 2 := fun t ht ↦ by
      linarith [eq_add_mul_of_hasDerivAt_const hw_c (h_hist 0 h0_mem).1
        (fun s hs ↦ by simpa using (h_d s hs).1) ht]
    refine h_out hw fun t ht ↦ ?_
    linarith [eq_add_mul_of_hasDerivAt_const hv_c (h_hist 0 h0_mem).2 (fun s hs ↦ by
      have hws : w (s - 1) = 1 / 2 :=
        if h0 : s - 1 ≤ 0 then (h_hist _ ⟨by linarith, h0⟩).1 else hw _ (le_of_not_ge h0)
      simpa [hws] using (h_d s hs).2) ht]
  · have hw : ∀ t ≥ 0, w t = 1 / 2 := fun t ht ↦ by
      simpa [(h_hist 0 h0_mem).1] using (h_voc t ht).1
    refine h_out hw fun t ht ↦ ?_
    have hv := (h_voc t ht).2
    have hcongr : EqOn (fun s ↦ Real.exp ((0 : ℝ) * s) * 1 * 1 * w (s - 1))
        (fun _ ↦ (1 / 2 : ℝ)) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      have hws : w (s - 1) = 1 / 2 :=
        if h0 : s - 1 ≤ 0 then (h_hist _ ⟨by linarith [hs.1], h0⟩).1 else hw _ (le_of_not_ge h0)
      simp [hws]
    rw [(h_hist 0 h0_mem).2, zero_add, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const] at hv
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, sub_zero, smul_eq_mul] at hv; linarith

end Papers.arxiv_2406_06630

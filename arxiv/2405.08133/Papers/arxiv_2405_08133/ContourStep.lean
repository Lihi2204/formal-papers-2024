module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Coordinate Change, Sign Properties, and Branch-Log Extensions (Step 1)

Formalizes Step 1 of `arXiv:2405.08133` under standard Lean axioms: positivity of `H` on the
non-negative real sub-rectangle, sign properties of `H_x(p, q)`, quadratic coordinate-change
Taylor vanishing and quantitative remainder bounds for `tildeH`, and principal-branch/analytic
extensions of `branchLogH H 0`.

## Main declarations

- `SmoothMinimalCritical.H_pos_of_real_nonneg`: strict positivity and real-valuedness of
  `H x y` on `([0, p] × [0, q]) \ {(p, q)}`.
- `SmoothMinimalCritical.partialX_re_neg`, `SmoothMinimalCritical.neg_p_mul_partialX_pos`,
  `SmoothMinimalCritical.neg_p_mul_partialX_mem_slitPlane`: sign properties of `H_x(p, q)`.
- `SmoothMinimalCritical.analyticAt_tildeH`, `SmoothMinimalCritical.tildeH_crit_zero`,
  `SmoothMinimalCritical.deriv_u_tildeH_self`, `SmoothMinimalCritical.deriv_v_tildeH_self`,
  `SmoothMinimalCritical.deriv2_v_tildeH_self`, `SmoothMinimalCritical.exists_norm_tildeH_sub_le`:
  Step 1 Taylor vanishing (`d_{0,0} = d_{0,1} = d_{0,2} = 0`) and quantitative remainder bound.
- `SmoothMinimalCritical.branchLogH_zero_left_eq_log`,
  `SmoothMinimalCritical.analyticOnNhd_branchLogH_zero_left`: agreement of `branchLogH H 0` with
  `Complex.log` on `[0, q]` and analytic extension past `Metric.closedBall 0 q`.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter Metric Set Topology
open scoped ContDiff

namespace SmoothMinimalCritical

variable {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ}

/-! ### Helper chain rules and second-derivative symmetry -/

private theorem p_abs_lt (h : SmoothMinimalCritical H p q lam R₁ R₂) : |p| < R₁ := by
  simpa [abs_of_pos h.p_pos] using h.p_lt

private theorem q_abs_lt (h : SmoothMinimalCritical H p q lam R₁ R₂) : |q| < R₂ := by
  simpa [abs_of_pos h.q_pos] using h.q_lt

private theorem pq_mem_ball (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ((p : ℂ), (q : ℂ)) ∈ Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ := by
  simp [h.p_abs_lt, h.q_abs_lt]

private theorem hasDerivAt_comp_prod {g : ℂ × ℂ → ℂ} {fx fy : ℂ → ℂ} {t₀ fx' fy' : ℂ}
    (hg : DifferentiableAt ℂ g (fx t₀, fy t₀))
    (hfx : HasDerivAt fx fx' t₀) (hfy : HasDerivAt fy fy' t₀) :
    HasDerivAt (fun t ↦ g (fx t, fy t))
      (fx' * deriv (fun x ↦ g (x, fy t₀)) (fx t₀) +
        fy' * deriv (fun y ↦ g (fx t₀, y)) (fy t₀)) t₀ := by
  have hprod : HasDerivAt (fun t ↦ (fx t, fy t)) (fx', fy') t₀ := by
    simpa using (hfx.hasFDerivAt.prodMk hfy.hasFDerivAt).hasDerivAt
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t₀ hprod
  have hx : deriv (fun x ↦ g (x, fy t₀)) (fx t₀) = fderiv ℂ g (fx t₀, fy t₀) (1, 0) := by
    have hd := (hg.hasFDerivAt.comp (fx t₀)
      ((hasFDerivAt_id (fx t₀)).prodMk (hasFDerivAt_const (fy t₀) (fx t₀)))).hasDerivAt
    simpa [Function.comp_def] using hd.deriv
  have hy : deriv (fun y ↦ g (fx t₀, y)) (fy t₀) = fderiv ℂ g (fx t₀, fy t₀) (0, 1) := by
    have hd := (hg.hasFDerivAt.comp (fy t₀)
      ((hasFDerivAt_const (fx t₀) (fy t₀)).prodMk (hasFDerivAt_id (fy t₀)))).hasDerivAt
    simpa [Function.comp_def] using hd.deriv
  have hsplit : (fx', fy') = fx' • ((1 : ℂ), (0 : ℂ)) + fy' • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have hlin : fderiv ℂ g (fx t₀, fy t₀) (fx', fy') =
      fx' * deriv (fun x ↦ g (x, fy t₀)) (fx t₀) +
        fy' * deriv (fun y ↦ g (fx t₀, y)) (fy t₀) := by
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy]
  exact hlin ▸ hcomp

private theorem deriv_partialY_x_eq_partialXY
    (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    deriv (fun x ↦ partialY H x q) p = partialXY H p q := by
  let F : ℂ × ℂ → ℂ := fun z ↦ H z.1 z.2
  have hF : AnalyticAt ℂ F (p, q) := h.analyticOn _ h.pq_mem_ball
  have hsym : fderiv ℂ (fderiv ℂ F) (p, q) (1, 0) (0, 1) =
      fderiv ℂ (fderiv ℂ F) (p, q) (0, 1) (1, 0) :=
    hF.contDiffAt.isSymmSndFDerivAt_of_omega.eq (1, 0) (0, 1)
  have hU : Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ ∈ 𝓝 ((p : ℂ), (q : ℂ)) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h.pq_mem_ball
  have h1 : deriv (fun x ↦ partialY H x q) p = fderiv ℂ (fderiv ℂ F) (p, q) (1, 0) (0, 1) := by
    have hev : (fun x ↦ partialY H x q) =ᶠ[𝓝 (p : ℂ)]
        fun x ↦ fderiv ℂ F (x, q) (0, 1) := by
      have hmap : ContinuousAt (fun x : ℂ ↦ (x, (q : ℂ))) p :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hmap.preimage_mem_nhds hU] with x hx
      have hFx := (h.analyticOn _ hx).differentiableAt.hasFDerivAt
      have hd := (hFx.comp (q : ℂ) ((hasFDerivAt_const x _).prodMk (hasFDerivAt_id _))).hasDerivAt
      simpa [partialY_apply, F, Function.comp_def] using hd.deriv
    have hfd : HasDerivAt (fun x ↦ fderiv ℂ F (x, q) (0, 1))
        (fderiv ℂ (fderiv ℂ F) (p, q) (1, 0) (0, 1)) p := by
      have hg := (hF.fderiv.differentiableAt.hasFDerivAt.comp (p : ℂ)
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (q : ℂ) _))).hasDerivAt
      simpa [Function.comp_def] using hg.clm_apply (hasDerivAt_const (p : ℂ) ((0 : ℂ), (1 : ℂ)))
    exact (hfd.congr_of_eventuallyEq hev).deriv
  have h2 : partialXY H p q = fderiv ℂ (fderiv ℂ F) (p, q) (0, 1) (1, 0) := by
    have hev : (fun y ↦ partialX H p y) =ᶠ[𝓝 (q : ℂ)]
        fun y ↦ fderiv ℂ F (p, y) (1, 0) := by
      have hmap : ContinuousAt (fun y : ℂ ↦ ((p : ℂ), y)) q :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hmap.preimage_mem_nhds hU] with y hy
      have hFy := (h.analyticOn _ hy).differentiableAt.hasFDerivAt
      have hd := (hFy.comp (p : ℂ) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const y _))).hasDerivAt
      simpa [partialX_apply, F, Function.comp_def] using hd.deriv
    have hfd : HasDerivAt (fun y ↦ fderiv ℂ F (p, y) (1, 0))
        (fderiv ℂ (fderiv ℂ F) (p, q) (0, 1) (1, 0)) q := by
      have hg := (hF.fderiv.differentiableAt.hasFDerivAt.comp (q : ℂ)
        ((hasFDerivAt_const (p : ℂ) _).prodMk (hasFDerivAt_id _))).hasDerivAt
      simpa [Function.comp_def] using hg.clm_apply (hasDerivAt_const (q : ℂ) ((1 : ℂ), (0 : ℂ)))
    simpa [partialXY_apply] using (hfd.congr_of_eventuallyEq hev).deriv
  rw [h1, h2, hsym]

/-! ### Section 1: Sign and positivity facts -/

/-- `H` is strictly positive and real-valued on `([0, p] × [0, q]) \ {(p, q)}`. -/
theorem H_pos_of_real_nonneg (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (hy0 : 0 ≤ y) (hyq : y ≤ q)
    (hne : (x, y) ≠ (p, q)) :
    0 < (H (x : ℂ) (y : ℂ)).re ∧ (H (x : ℂ) (y : ℂ)).im = 0 := by
  have hxR : |x| < R₁ := (abs_of_nonneg hx0 ▸ hxp).trans_lt h.p_lt
  have hyR : |y| < R₂ := (abs_of_nonneg hy0 ▸ hyq).trans_lt h.q_lt
  have him : (H (x : ℂ) (y : ℂ)).im = 0 := h.realOn x y hxR hyR
  refine ⟨?_, him⟩
  let g : ℝ → ℝ := fun t ↦ (H ((t * x : ℝ) : ℂ) ((t * y : ℝ) : ℂ)).re
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((t * x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R₁ ∧
      ((t * y : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R₂ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht.1 hx0)]
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht.1 hy0)]
    exact ⟨((mul_le_of_le_one_left hx0 ht.2).trans hxp).trans_lt h.p_lt,
      ((mul_le_of_le_one_left hy0 ht.2).trans hyq).trans_lt h.q_lt⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦ by
    have hcomp : ContinuousAt (fun s : ℝ ↦ (H ((s * x : ℝ) : ℂ) ((s * y : ℝ) : ℂ)).re) t :=
      Complex.continuous_re.continuousAt.comp
        ((h.analyticOn _ (hmem t ht)).continuousAt.comp
          ((Complex.continuous_ofReal.comp
            (continuous_id.mul continuous_const)).continuousAt.prodMk
            (Complex.continuous_ofReal.comp
              (continuous_id.mul continuous_const)).continuousAt))
    exact hcomp.continuousWithinAt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · have hneC : ((x : ℂ), (y : ℂ)) ≠ ((p : ℂ), (q : ℂ)) := fun he ↦
      hne (Prod.ext (Complex.ofReal_injective (congrArg Prod.fst he))
        (Complex.ofReal_injective (congrArg Prod.snd he)))
    have hnz : H (x : ℂ) (y : ℂ) ≠ 0 := by
      refine h.H_ne_zero_of_mem_closedBall ?_ ?_ hneC
      · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hx0]
        exact hxp
      · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hy0]
        exact hyq
    exact hnz (Complex.ext heq him)
  · have h0 : (0 : ℝ) ≤ g 0 := by simpa [g] using h.H_zero_zero_pos.le
    have hg1 : g 1 < 0 := by simpa [g] using hlt
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Ico' zero_le_one hg_cont ⟨hg1, h0⟩
    have him_c : (H ((c * x : ℝ) : ℂ) ((c * y : ℝ) : ℂ)).im = 0 := by
      refine h.realOn (c * x) (c * y) ?_ ?_
      · rw [abs_of_nonneg (mul_nonneg hc.1 hx0)]
        exact ((mul_le_of_le_one_left hx0 hc.2.le).trans hxp).trans_lt h.p_lt
      · rw [abs_of_nonneg (mul_nonneg hc.1 hy0)]
        exact ((mul_le_of_le_one_left hy0 hc.2.le).trans hyq).trans_lt h.q_lt
    have hnz_c : H ((c * x : ℝ) : ℂ) ((c * y : ℝ) : ℂ) ≠ 0 := by
      refine h.H_ne_zero_of_mem_ball ?_ ?_
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc.1 hx0)]
        exact (mul_le_mul_of_nonneg_left hxp hc.1).trans_lt (mul_lt_of_lt_one_left h.p_pos hc.2)
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc.1 hy0)]
        exact (mul_le_mul_of_nonneg_left hyq hc.1).trans_lt (mul_lt_of_lt_one_left h.q_pos hc.2)
    exact hnz_c (Complex.ext hgc him_c)

/-- The first partial derivative `H_x(p, q)` has strictly negative real part. -/
theorem partialX_re_neg (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    (partialX H p q).re < 0 := by
  let g : ℝ → ℝ := fun t ↦ (H ((t * p : ℝ) : ℂ) ((t * q : ℝ) : ℂ)).re
  have hg_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < g t := fun t ht ↦ by
    refine (h.H_pos_of_real_nonneg (mul_nonneg ht.1 h.p_pos.le)
      (mul_le_of_le_one_left h.p_pos.le ht.2.le) (mul_nonneg ht.1 h.q_pos.le)
      (mul_le_of_le_one_left h.q_pos.le ht.2.le) ?_).1
    intro heq
    have hp_eq : t * p = p := congrArg Prod.fst heq
    exact (mul_lt_of_lt_one_left h.p_pos ht.2).ne hp_eq
  have hg1 : g 1 = 0 := by simp [g, h.H_crit_zero]
  have hc_deriv : HasDerivAt (fun s : ℂ ↦ H (s * p) (s * q))
      ((p : ℂ) * partialX H p q + (q : ℂ) * partialY H p q) 1 := by
    have hdiff : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) ((1 : ℂ) * p, (1 : ℂ) * q) := by
      simpa using (h.analyticOn _ h.pq_mem_ball).differentiableAt
    have hd := hasDerivAt_comp_prod hdiff
      (by simpa using (hasDerivAt_id (1 : ℂ)).mul_const (p : ℂ))
      (by simpa using (hasDerivAt_id (1 : ℂ)).mul_const (q : ℂ))
    simpa [partialX_apply, partialY_apply] using hd
  have hg_deriv : HasDerivAt g ((p : ℂ) * partialX H p q + (q : ℂ) * partialY H p q).re 1 := by
    have hc_real : HasDerivAt (fun t : ℝ ↦ H ((t : ℂ) * p) ((t : ℂ) * q))
        ((p : ℂ) * partialX H p q + (q : ℂ) * partialY H p q) (1 : ℝ) :=
      hc_deriv.comp_ofReal
    have hre : HasDerivAt (fun t : ℝ ↦ (H ((t : ℂ) * p) ((t : ℂ) * q)).re)
        ((p : ℂ) * partialX H p q + (q : ℂ) * partialY H p q).re (1 : ℝ) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hc_real
    convert hre using 1
    ext t
    simp [g, Complex.ofReal_mul]
  have hg_nonpos : ((p : ℂ) * partialX H p q + (q : ℂ) * partialY H p q).re ≤ 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ (t - 1)⁻¹ * (g t - g 1)) (𝓝[<] 1)
        (𝓝 ((p : ℂ) * partialX H p q + (q : ℂ) * partialY H p q).re) :=
      (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
        (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one)] with t ht
    have h1 : t - 1 < 0 := sub_neg.mpr ht.2
    have h2 : 0 < g t - g 1 := by rw [hg1, sub_zero]; exact hg_pos t ht
    exact (mul_neg_of_neg_of_pos (inv_lt_zero.mpr h1) h2).le
  have hsum_eq : (p : ℂ) * partialX H p q + (q : ℂ) * partialY H p q =
      ((p * (1 + 1 / lam) : ℝ) : ℂ) * partialX H p q := by
    have hlam : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.lam_pos.ne'
    have hq_py : (q : ℂ) * partialY H p q = (p : ℂ) * partialX H p q / lam := by
      rw [eq_div_iff hlam, mul_comm _ (lam : ℂ), ← mul_assoc, h.crit_eq]
    rw [hq_py]; push_cast; ring
  rw [hsum_eq, Complex.re_ofReal_mul] at hg_nonpos
  have hfac_pos : 0 < p * (1 + 1 / lam) :=
    mul_pos h.p_pos (add_pos one_pos (div_pos one_pos h.lam_pos))
  have hx_le : (partialX H p q).re ≤ 0 := by nlinarith
  have hx_ne : (partialX H p q).re ≠ 0 := fun hre0 ↦
    h.partialX_ne_zero (Complex.ext hre0 (h.partialX_im h.p_abs_lt h.q_abs_lt))
  exact lt_of_le_of_ne hx_le hx_ne

/-- `-(p : ℂ) * partialX H p q` is strictly positive and real. -/
theorem neg_p_mul_partialX_pos (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0 := by
  have him : (partialX H p q).im = 0 := h.partialX_im h.p_abs_lt h.q_abs_lt
  refine ⟨?_, ?_⟩
  · simpa [Complex.neg_re, Complex.mul_re, him] using
      mul_pos h.p_pos (neg_pos.mpr h.partialX_re_neg)
  · rw [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_im, him]; ring

/-- `-(p : ℂ) * partialX H p q` lies in `Complex.slitPlane`. -/
theorem neg_p_mul_partialX_mem_slitPlane (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    -(p : ℂ) * partialX H p q ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl h.neg_p_mul_partialX_pos.1)

/-! ### Section 2: Step 1 (`tildeH` Taylor vanishing) -/

private theorem analyticAt_changeVarX_pair (H : ℂ → ℂ → ℂ) (p q : ℂ) (w : ℂ × ℂ) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (changeVarX H p q z.1 z.2, z.2)) w := by
  have h1 : AnalyticAt ℂ (fun z : ℂ × ℂ ↦
      z.1 - chi1 H p q * (z.2 - q) - chi2 H p q * (z.2 - q) ^ 2) w :=
    (analyticAt_fst.sub (analyticAt_const.mul (analyticAt_snd.sub analyticAt_const))).sub
      (analyticAt_const.mul ((analyticAt_snd.sub analyticAt_const).pow 2))
  exact (h1.prod analyticAt_snd).congr (.of_forall fun z ↦ by simp [changeVarX_apply])

/-- `tildeH H p q` is jointly complex-analytic at `(p, q)`. -/
theorem analyticAt_tildeH (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ tildeH H p q w.1 w.2) (p, q) := by
  have hsub := analyticAt_changeVarX_pair H p q ((p : ℂ), (q : ℂ))
  have heq : (changeVarX H p q p q, (q : ℂ)) = ((p : ℂ), (q : ℂ)) := by simp
  exact ((h.analyticOn _ h.pq_mem_ball).comp_of_eq hsub heq).congr
    (.of_forall fun w ↦ (tildeH_apply H p q w.1 w.2).symm)

/-- `tildeH H p q` vanishes at `(p, q)` (`d_{0,0} = 0`). -/
theorem tildeH_crit_zero (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    tildeH H p q p q = 0 := by
  rw [tildeH_self, h.H_crit_zero]

/-- The `u`-derivative of `tildeH H p q` at `(p, q)` equals `partialX H p q`. -/
theorem deriv_u_tildeH_self (H : ℂ → ℂ → ℂ) (p q : ℂ) :
    deriv (fun u ↦ tildeH H p q u q) p = partialX H p q := by
  simp [tildeH_apply, changeVarX_apply, partialX_apply]

/-- The first `v`-derivative of `tildeH H p q p` at `q` vanishes (`d_{0,1} = 0`). -/
theorem deriv_v_tildeH_self (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    deriv (fun v ↦ tildeH H p q p v) q = 0 := by
  let x : ℂ → ℂ := fun v ↦ changeVarX H p q p v
  have hx_q : x q = p := changeVarX_self H p q
  have hx : HasDerivAt x (-chi1 H p q) q := by
    have h1 := ((hasDerivAt_id (q : ℂ)).sub_const (q : ℂ)).const_mul (chi1 H p q)
    have h2 := (((hasDerivAt_id (q : ℂ)).sub_const (q : ℂ)).pow 2).const_mul (chi2 H p q)
    have hd := ((hasDerivAt_const (q : ℂ) (p : ℂ)).sub h1).sub h2
    convert hd using 1
    · ext v; simp [x, changeVarX_apply]
    · simp
  have hdiff : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ H z.1 z.2) (x q, (q : ℂ)) := by
    rw [hx_q]; exact (h.analyticOn _ h.pq_mem_ball).differentiableAt
  have hcomp := hasDerivAt_comp_prod hdiff hx (hasDerivAt_id (q : ℂ))
  have hderiv : deriv (fun v ↦ tildeH H p q p v) q =
      -chi1 H p q * partialX H p q + partialY H p q := by
    simpa [tildeH_apply, x, hx_q, partialX_apply, partialY_apply] using hcomp.deriv
  rw [hderiv, chi1_apply]
  have hx_ne : partialX H p q ≠ 0 := h.partialX_ne_zero
  field_simp [hx_ne]; ring

/-- The second `v`-derivative of `tildeH H p q p` at `q` vanishes (`d_{0,2} = 0`). -/
theorem deriv2_v_tildeH_self (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    deriv (fun v ↦ deriv (fun w ↦ tildeH H p q p w) v) q = 0 := by
  let x : ℂ → ℂ := fun v ↦ changeVarX H p q p v
  let x' : ℂ → ℂ := fun v ↦ -chi1 H p q - 2 * chi2 H p q * (v - q)
  have hx_q : x q = p := changeVarX_self H p q
  have hx'_q : x' q = -chi1 H p q := by simp [x']
  have hx : ∀ v, HasDerivAt x (x' v) v := fun v ↦ by
    have h1 := ((hasDerivAt_id v).sub_const (q : ℂ)).const_mul (chi1 H p q)
    have h2 := (((hasDerivAt_id v).sub_const (q : ℂ)).pow 2).const_mul (chi2 H p q)
    have hd := ((hasDerivAt_const v (p : ℂ)).sub h1).sub h2
    convert hd using 1
    · ext w; simp [x, changeVarX_apply]
    · simp [x']; ring
  have hU : Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ ∈ 𝓝 ((p : ℂ), (q : ℂ)) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h.pq_mem_ball
  have hx_cont : ContinuousAt (fun v : ℂ ↦ (x v, v)) q :=
    (continuous_iff_continuousAt.mpr fun v ↦ (hx v).continuousAt).continuousAt.prodMk
      continuousAt_id
  have hev_deriv : (fun v ↦ deriv (fun w ↦ tildeH H p q p w) v) =ᶠ[𝓝 (q : ℂ)]
      fun v ↦ x' v * partialX H (x v) v + partialY H (x v) v := by
    have hmap : ∀ᶠ v in 𝓝 (q : ℂ), (x v, v) ∈ Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂ :=
      hx_cont.preimage_mem_nhds (by rw [hx_q]; exact hU)
    filter_upwards [hmap] with v hv
    have hd := hasDerivAt_comp_prod (h.analyticOn _ hv).differentiableAt
      (hx v) (hasDerivAt_id v)
    simpa [tildeH_apply, x, partialX_apply, partialY_apply] using hd.deriv
  have hx' : HasDerivAt x' (-2 * chi2 H p q) q := by
    have hd := (hasDerivAt_const (q : ℂ) (-chi1 H p q)).sub
      (((hasDerivAt_id (q : ℂ)).sub_const (q : ℂ)).const_mul (2 * chi2 H p q))
    convert hd using 1
    · ext v; simp [x']
    · simp
  have hpX : HasDerivAt (fun v ↦ partialX H (x v) v)
      (-chi1 H p q * partialXX H p q + partialXY H p q) q := by
    have hdiff : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ partialX H z.1 z.2) (x q, (q : ℂ)) := by
      rw [hx_q]; exact (h.analyticOn_partialX _ h.pq_mem_ball).differentiableAt
    have hd := hasDerivAt_comp_prod hdiff (hx q) (hasDerivAt_id (q : ℂ))
    simpa [hx_q, hx'_q, partialXX_apply, partialXY_apply] using hd
  have hpY : HasDerivAt (fun v ↦ partialY H (x v) v)
      (-chi1 H p q * partialXY H p q + partialYY H p q) q := by
    have hdiff : DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ partialY H z.1 z.2) (x q, (q : ℂ)) := by
      rw [hx_q]; exact (h.analyticOn_partialY _ h.pq_mem_ball).differentiableAt
    have hd := hasDerivAt_comp_prod hdiff (hx q) (hasDerivAt_id (q : ℂ))
    dsimp only [id_eq] at hd
    rw [hx_q, hx'_q, h.deriv_partialY_x_eq_partialXY, ← partialYY_apply, one_mul] at hd
    exact hd
  have hsum : HasDerivAt (fun v ↦ x' v * partialX H (x v) v + partialY H (x v) v)
      ((-2 * chi2 H p q) * partialX H p q + (-chi1 H p q) *
        (-chi1 H p q * partialXX H p q + partialXY H p q) +
        (-chi1 H p q * partialXY H p q + partialYY H p q)) q := by
    convert (hx'.mul hpX).add hpY using 1
    rw [hx_q, hx'_q]
  rw [(hsum.congr_of_eventuallyEq hev_deriv).deriv, chi2_apply]
  have hx_ne : partialX H p q ≠ 0 := h.partialX_ne_zero
  field_simp [hx_ne]; ring

/-- Quantitative Taylor bound for `tildeH H p q` near `(p, q)`. -/
theorem exists_norm_tildeH_sub_le (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ δ > 0, ∃ C > 0, ∀ u ∈ Metric.ball (p : ℂ) δ, ∀ v ∈ Metric.ball (q : ℂ) δ,
      ‖tildeH H p q u v - partialX H p q * (u - p)‖ ≤
        C * (‖u - p‖ ^ 2 + ‖u - p‖ * ‖v - q‖ + ‖v - q‖ ^ 3) := by
  have hφ : ContinuousAt (fun w : ℂ × ℂ ↦ (changeVarX H p q w.1 w.2, w.2)) (p, q) :=
    (analyticAt_changeVarX_pair H p q (p, q)).continuousAt
  have hU : Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ ∈
      𝓝 ((changeVarX H p q p q, (q : ℂ))) := by
    simpa [changeVarX_self] using
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h.pq_mem_ball
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (hφ.preimage_mem_nhds hU)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hmem_cb : ∀ u ∈ Metric.closedBall (p : ℂ) δ, ∀ v ∈ Metric.closedBall (q : ℂ) δ,
      (changeVarX H p q u v, v) ∈ Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂ := fun u hu v hv ↦ by
    have hw : (u, v) ∈ Metric.ball ((p : ℂ), (q : ℂ)) δ₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_closedBall.mp hu).trans_lt (half_lt_self hδ₀_pos),
        (Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hδ₀_pos)⟩
    exact hδ₀_sub hw
  let K : Set (ℂ × ℂ) := Metric.closedBall (p : ℂ) δ ×ˢ Metric.closedBall (q : ℂ) δ
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall (p : ℂ) δ).prod (isCompact_closedBall (q : ℂ) δ)
  have hK_ne : K.Nonempty := ⟨(p, q), mem_closedBall_self hδ_pos.le, mem_closedBall_self hδ_pos.le⟩
  have hK_conv : Convex ℝ K := (convex_closedBall (p : ℂ) δ).prod (convex_closedBall (q : ℂ) δ)
  let G : ℂ × ℂ → ℂ := fun w ↦ partialX H (changeVarX H p q w.1 w.2) w.2
  have hG_an : ∀ w ∈ Metric.ball ((p : ℂ), (q : ℂ)) δ₀, AnalyticAt ℂ G w := fun w hw ↦
    (h.analyticOn_partialX _ (hδ₀_sub hw)).comp_of_eq (analyticAt_changeVarX_pair H p q w) rfl
  have hK_sub : K ⊆ Metric.ball ((p : ℂ), (q : ℂ)) δ₀ := fun w hw ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_closedBall.mp hw.1).trans_lt (half_lt_self hδ₀_pos),
      (Metric.mem_closedBall.mp hw.2).trans_lt (half_lt_self hδ₀_pos)⟩
  obtain ⟨m₁, _, hM1_max⟩ := hK_cpct.exists_isMaxOn hK_ne
    (ContinuousOn.norm fun w hw ↦ (hG_an w (hK_sub hw)).fderiv.continuousAt.continuousWithinAt)
  let M₁ : ℝ := ‖fderiv ℂ G m₁‖
  have hG_bound : ∀ w ∈ K, ‖fderiv ℂ G w‖ ≤ M₁ := fun w hw ↦ hM1_max hw
  let ψ : ℂ → ℂ := fun v ↦ tildeH H p q p v
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball (q : ℂ) δ₀) := fun v hv ↦ by
    have hw : ((p : ℂ), v) ∈ Metric.ball ((p : ℂ), (q : ℂ)) δ₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ₀_pos, hv⟩
    have hsub : AnalyticAt ℂ (fun z : ℂ ↦ (changeVarX H p q p z, z)) v :=
      (analyticAt_changeVarX_pair H p q ((p : ℂ), v)).comp₂ analyticAt_const analyticAt_id
    exact ((h.analyticOn _ (hδ₀_sub hw)).comp_of_eq hsub rfl).congr
      (.of_forall fun z ↦ (tildeH_apply H p q p z).symm)
  obtain ⟨w₀, _, hM2_max⟩ := (isCompact_closedBall (q : ℂ) δ).exists_isMaxOn
    ⟨q, mem_closedBall_self hδ_pos.le⟩
    (hψ_an.deriv.deriv.deriv.continuousOn.mono
      (Metric.closedBall_subset_ball (half_lt_self hδ₀_pos))).norm
  let M₂ : ℝ := ‖deriv (deriv (deriv ψ)) w₀‖
  let C : ℝ := max (max M₁ M₂) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ, hδ_pos, C, hC_pos, fun u hu v hv ↦ ?_⟩
  have hv_cb : v ∈ Metric.closedBall (q : ℂ) δ := Metric.ball_subset_closedBall hv
  have hM1_le : M₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hM2_le : M₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  let r_u : ℝ := ‖u - p‖
  have hu_lt : r_u < δ := by simpa [r_u, dist_eq_norm] using Metric.mem_ball.mp hu
  let s_u : Set ℂ := Metric.closedBall (p : ℂ) r_u
  have hs_u_sub : s_u ⊆ Metric.closedBall (p : ℂ) δ := Metric.closedBall_subset_closedBall hu_lt.le
  let g_v : ℂ → ℂ := fun z ↦ tildeH H p q z v - partialX H p q * (z - p)
  have hg_deriv : ∀ z ∈ s_u, HasDerivAt g_v (G (z, v) - partialX H p q) z := fun z hz ↦ by
    have hmem : (changeVarX H p q z v, v) ∈ Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂ :=
      hmem_cb z (hs_u_sub hz) v hv_cb
    have hcx : HasDerivAt (fun w : ℂ ↦ changeVarX H p q w v) 1 z := by
      have hd := ((hasDerivAt_id z).sub_const (chi1 H p q * (v - q))).sub_const
        (chi2 H p q * (v - q) ^ 2)
      simpa [changeVarX_apply] using hd
    have hH : HasDerivAt (fun w : ℂ ↦ tildeH H p q w v) (G (z, v)) z := by
      have hd := hasDerivAt_comp_prod (h.analyticOn _ hmem).differentiableAt hcx
        (hasDerivAt_const z v)
      simpa [G, tildeH_apply, partialX_apply] using hd
    have hsub : HasDerivAt (fun w : ℂ ↦ partialX H p q * (w - p)) (partialX H p q) z := by
      simpa using ((hasDerivAt_id z).sub_const (p : ℂ)).const_mul (partialX H p q)
    exact hH.sub hsub
  have hg_bound : ∀ z ∈ s_u, ‖deriv g_v z‖ ≤ M₁ * (‖u - p‖ + ‖v - q‖) := fun z hz ↦ by
    rw [(hg_deriv z hz).deriv]
    have hzw : (z, v) ∈ K := ⟨hs_u_sub hz, hv_cb⟩
    have hpq : ((p : ℂ), (q : ℂ)) ∈ K :=
      ⟨mem_closedBall_self hδ_pos.le, mem_closedBall_self hδ_pos.le⟩
    have hm := hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hG_an w (hK_sub hw)).differentiableAt) hG_bound hpq hzw
    have hGp : G (p, q) = partialX H p q := by simp [G]
    have hnorm : ‖((z, v) : ℂ × ℂ) - ((p : ℂ), (q : ℂ))‖ ≤ ‖u - p‖ + ‖v - q‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ (le_add_of_nonneg_left (norm_nonneg _))
      have hz' : ‖z - p‖ ≤ ‖u - p‖ := by simpa [r_u, dist_eq_norm] using Metric.mem_closedBall.mp hz
      exact hz'.trans (le_add_of_nonneg_right (norm_nonneg _))
    rw [hGp] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have hg_diff : ‖g_v u - g_v p‖ ≤ M₁ * (‖u - p‖ ^ 2 + ‖u - p‖ * ‖v - q‖) := by
    have hu_mem : u ∈ Metric.closedBall (p : ℂ) r_u := by
      rw [Metric.mem_closedBall, dist_eq_norm]
    have hm := (convex_closedBall (p : ℂ) r_u).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hg_deriv z hz).differentiableAt) hg_bound
      (mem_closedBall_self (norm_nonneg _)) hu_mem
    calc ‖g_v u - g_v p‖ ≤ M₁ * (‖u - p‖ + ‖v - q‖) * ‖u - p‖ := by simpa [r_u] using hm
      _ = M₁ * (‖u - p‖ ^ 2 + ‖u - p‖ * ‖v - q‖) := by ring
  let r_v : ℝ := ‖v - q‖
  have hv_lt : r_v < δ := by simpa [r_v, dist_eq_norm] using Metric.mem_ball.mp hv
  let s_v : Set ℂ := Metric.closedBall (q : ℂ) r_v
  have hs_v_sub : s_v ⊆ Metric.closedBall (q : ℂ) δ := Metric.closedBall_subset_closedBall hv_lt.le
  have hs_v_ball : ∀ z ∈ s_v, z ∈ Metric.ball (q : ℂ) δ₀ := fun z hz ↦
    Metric.closedBall_subset_ball (half_lt_self hδ₀_pos) (hs_v_sub hz)
  have hψ2 : ∀ z ∈ s_v, ‖deriv (deriv ψ) z‖ ≤ M₂ * r_v := fun z hz ↦ by
    have hm := (convex_closedBall (q : ℂ) r_v).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hψ_an.deriv.deriv w (hs_v_ball w hw)).differentiableAt)
      (fun w hw ↦ hM2_max (hs_v_sub hw)) (mem_closedBall_self (norm_nonneg _)) hz
    rw [h.deriv2_v_tildeH_self, sub_zero] at hm
    have hz' : ‖z - q‖ ≤ r_v := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    exact hm.trans (mul_le_mul_of_nonneg_left hz' (norm_nonneg _))
  have hψ1 : ∀ z ∈ s_v, ‖deriv ψ z‖ ≤ M₂ * r_v ^ 2 := fun z hz ↦ by
    have hm := (convex_closedBall (q : ℂ) r_v).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hψ_an.deriv w (hs_v_ball w hw)).differentiableAt) hψ2
      (mem_closedBall_self (norm_nonneg _)) hz
    rw [h.deriv_v_tildeH_self, sub_zero] at hm
    have hz' : ‖z - q‖ ≤ r_v := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    calc ‖deriv ψ z‖ ≤ M₂ * r_v * ‖z - q‖ := hm
      _ ≤ M₂ * r_v * r_v :=
        mul_le_mul_of_nonneg_left hz' (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M₂ * r_v ^ 2 := by ring
  have hψ0 : ‖ψ v‖ ≤ M₂ * ‖v - q‖ ^ 3 := by
    have hv_mem : v ∈ Metric.closedBall (q : ℂ) r_v := by
      rw [Metric.mem_closedBall, dist_eq_norm]
    have hm := (convex_closedBall (q : ℂ) r_v).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hψ_an w (hs_v_ball w hw)).differentiableAt) hψ1
      (mem_closedBall_self (norm_nonneg _)) hv_mem
    have hψq : ψ q = 0 := h.tildeH_crit_zero
    rw [hψq, sub_zero] at hm
    calc ‖ψ v‖ ≤ M₂ * r_v ^ 2 * ‖v - q‖ := hm
      _ = M₂ * ‖v - q‖ ^ 3 := by simp [r_v]; ring
  have hid : tildeH H p q u v - partialX H p q * (u - p) = (g_v u - g_v p) + ψ v := by
    simp [g_v, ψ]
  rw [hid]
  calc ‖(g_v u - g_v p) + ψ v‖
      ≤ ‖g_v u - g_v p‖ + ‖ψ v‖ := norm_add_le _ _
    _ ≤ M₁ * (‖u - p‖ ^ 2 + ‖u - p‖ * ‖v - q‖) + M₂ * ‖v - q‖ ^ 3 := add_le_add hg_diff hψ0
    _ ≤ C * (‖u - p‖ ^ 2 + ‖u - p‖ * ‖v - q‖) + C * ‖v - q‖ ^ 3 := by
        gcongr
    _ = C * (‖u - p‖ ^ 2 + ‖u - p‖ * ‖v - q‖ + ‖v - q‖ ^ 3) := by ring

/-! ### Section 3: Principal-branch agreement and analytic extension on `x = 0` -/

/-- On `[0, q]`, the radial branch logarithm `branchLogH H 0 y` agrees with the principal
logarithm `Complex.log (H 0 y)`. -/
theorem branchLogH_zero_left_eq_log (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {y : ℝ} (hy0 : 0 ≤ y) (hyq : y ≤ q) :
    branchLogH H 0 (y : ℂ) = Complex.log (H 0 (y : ℂ)) := by
  let Q : ℂ → ℂ := fun w ↦ H (w * 0) (w * (y : ℂ))
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((0 : ℂ), ((t * y : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ :=
    fun t ht ↦ by
      refine ⟨Metric.mem_ball_self h.R₁_pos, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ht.1 hy0)]
      exact ((mul_le_of_le_one_left hy0 ht.2).trans hyq).trans_lt h.q_lt
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (Q (t : ℂ)).re := fun t ht ↦ by
    have hty : (0 : ℝ) ≤ t * y := mul_nonneg ht.1 hy0
    have htyq : t * y ≤ q := (mul_le_of_le_one_left hy0 ht.2).trans hyq
    have hne : ((0 : ℝ), t * y) ≠ (p, q) := fun heq ↦ h.p_pos.ne (congrArg Prod.fst heq)
    simpa [Q, Complex.ofReal_mul] using
      (h.H_pos_of_real_nonneg le_rfl h.p_pos.le hty htyq hne).1
  have hQ_an : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ Q (t : ℂ) := fun t ht ↦ by
    have hsub : AnalyticAt ℂ (fun w : ℂ ↦ (w * 0, w * (y : ℂ))) (t : ℂ) :=
      (analyticAt_id.mul analyticAt_const).prod (analyticAt_id.mul analyticAt_const)
    have hpt : ((t : ℂ) * 0, (t : ℂ) * (y : ℂ)) = ((0 : ℂ), ((t * y : ℝ) : ℂ)) := by
      simp [Complex.ofReal_mul]
    exact (h.analyticOn _ (hmem t ht)).comp_of_eq hsub hpt
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log (Q (s : ℂ))) (deriv Q (t : ℂ) / Q (t : ℂ)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hQt : HasDerivAt (fun s : ℝ ↦ Q (s : ℂ)) (deriv Q (t : ℂ)) t := by
      simpa using (hQ_an t ht).differentiableAt.hasDerivAt.comp_ofReal
    have hslit : Q (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hpos t ht))
    simpa [Function.comp_def, div_eq_inv_mul] using (Complex.hasDerivAt_log hslit).comp t hQt
  have hint : IntervalIntegrable (fun t : ℝ ↦ deriv Q (t : ℂ) / Q (t : ℂ)) MeasureTheory.volume
      0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hnum : ContinuousAt (fun s : ℝ ↦ deriv Q (s : ℂ)) t :=
      (hQ_an t ht).deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hden : ContinuousAt (fun s : ℝ ↦ Q (s : ℂ)) t :=
      (hQ_an t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hnz : Q (t : ℂ) ≠ 0 := fun h0 ↦ absurd (by simp [h0]) (hpos t ht).ne'
    exact (hnum.div hden hnz).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [branchLogH_apply, Complex.holomorphicLogOnBall_def]
  have hint_eq : (∫ t in (0 : ℝ)..1, (1 : ℂ) * deriv (fun z : ℂ ↦ H (z * 0) (z * (y : ℂ)))
      ((t : ℂ) * 1) / H (((t : ℂ) * 1) * 0) (((t : ℂ) * 1) * (y : ℂ))) =
      ∫ t in (0 : ℝ)..1, deriv Q (t : ℂ) / Q (t : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Q]
  rw [hint_eq, hftc]
  simp [Q]

/-- `y ↦ branchLogH H 0 y` extends analytically past `Metric.closedBall 0 q`. -/
theorem analyticOnNhd_branchLogH_zero_left (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ η > 0, q + η < R₂ ∧
      (∀ y ∈ Metric.ball (0 : ℂ) (q + η), H 0 y ≠ 0) ∧
      (∀ y ∈ Metric.ball (0 : ℂ) (q + η), Complex.exp (branchLogH H 0 y) = H 0 y) ∧
      AnalyticOnNhd ℂ (fun y : ℂ ↦ branchLogH H 0 y) (Metric.ball (0 : ℂ) (q + η)) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) R₂ ∩ {y : ℂ | H 0 y ≠ 0}
  have hH0_an : AnalyticOnNhd ℂ (fun y : ℂ ↦ H 0 y) (Metric.ball (0 : ℂ) R₂) := fun y hy ↦
    (h.analyticOn ((0 : ℂ), y) ⟨Metric.mem_ball_self h.R₁_pos, hy⟩).comp₂
      analyticAt_const analyticAt_id
  have hU_open : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
    have hcont : ContinuousAt (fun z : ℂ ↦ H 0 z) y := (hH0_an y hy.1).continuousAt
    have hne_nhds : {z : ℂ | H 0 z ≠ 0} ∈ 𝓝 y :=
      hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hy.2)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy.1) hne_nhds
  have hcb_sub : Metric.closedBall (0 : ℂ) q ⊆ U := fun y hy ↦ by
    refine ⟨Metric.closedBall_subset_ball h.q_lt hy, ?_⟩
    refine h.H_ne_zero_of_mem_closedBall (Metric.mem_closedBall_self h.p_pos.le) hy ?_
    intro heq
    exact h.p_pos.ne (Complex.ofReal_injective (by simpa using congrArg Prod.fst heq))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) q).exists_thickening_subset_open hU_open hcb_sub
  let η : ℝ := min (δ / 2) ((R₂ - q) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr h.q_lt))
  have hη_lt : q + η < R₂ := by
    have : η ≤ (R₂ - q) / 2 := min_le_right _ _
    linarith [h.q_lt]
  have hball_sub : Metric.ball (0 : ℂ) (q + η) ⊆ U := fun y hy ↦ by
    refine hδ_sub ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_thickening_iff]
    by_cases hyq : ‖y‖ ≤ q
    · exact ⟨y, Metric.mem_closedBall.mpr (by simpa using hyq), by simpa using hδ_pos⟩
    · push Not at hyq
      have hy_pos : 0 < ‖y‖ := h.q_pos.trans hyq
      let w : ℂ := ((q / ‖y‖ : ℝ) : ℂ) * y
      have hw_norm : ‖w‖ = q := by
        simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos h.q_pos hy_pos)]
        exact div_mul_cancel₀ q hy_pos.ne'
      have hdist : dist y w < δ := by
        rw [dist_eq_norm]
        have hsub : y - w = (((1 - q / ‖y‖ : ℝ) : ℂ)) * y := by
          simp only [w]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ((div_le_one hy_pos).mpr hyq.le))]
        have heq : (1 - q / ‖y‖) * ‖y‖ = ‖y‖ - q := by field_simp [hy_pos.ne']
        rw [heq]
        have hη_le : η ≤ δ / 2 := min_le_left _ _
        linarith
      exact ⟨w, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hw_norm.le), hdist⟩
  have hH0_diff : DifferentiableOn ℂ (fun y : ℂ ↦ H 0 y) (Metric.ball (0 : ℂ) (q + η)) :=
    fun y hy ↦ (hH0_an y (hball_sub hy).1).differentiableAt.differentiableWithinAt
  have hH0_ne : ∀ y ∈ Metric.ball (0 : ℂ) (q + η), H 0 y ≠ 0 := fun y hy ↦ (hball_sub hy).2
  have hL0 : Complex.exp (Complex.log (H 0 0)) = H 0 0 := Complex.exp_log h.H_zero_zero_ne_zero
  have heq_log : ∀ y ∈ Metric.ball (0 : ℂ) (q + η),
      branchLogH H 0 y =
        Complex.holomorphicLogOnBall (fun u : ℂ ↦ H 0 u) (Complex.log (H 0 0)) y := fun y hy ↦ by
    rw [branchLogH_apply, Complex.holomorphicLogOnBall_def, Complex.holomorphicLogOnBall_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hty_ball : (t : ℂ) * y ∈ Metric.ball (0 : ℂ) (q + η) := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy
    have hH_d : HasDerivAt (fun u : ℂ ↦ H 0 u) (deriv (fun u : ℂ ↦ H 0 u) ((t : ℂ) * y))
        ((t : ℂ) * y) :=
      (hH0_an _ (hball_sub hty_ball).1).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun w : ℂ ↦ H 0 (w * y))
        (deriv (fun u : ℂ ↦ H 0 u) ((t : ℂ) * y) * y) (t : ℂ) :=
      hH_d.comp (t : ℂ) (by simpa using (hasDerivAt_id (t : ℂ)).mul_const y)
    have hfun : (fun z : ℂ ↦ H (z * 0) (z * y)) = fun w : ℂ ↦ H 0 (w * y) := by
      funext w; simp
    rw [hfun, one_mul, mul_one, mul_zero, hcomp.deriv, mul_comm y]
  refine ⟨η, hη_pos, hη_lt, hH0_ne, ?_, ?_⟩
  · intro y hy
    rw [heq_log y hy]
    exact Complex.exp_holomorphicLogOnBall hH0_diff hH0_ne hL0 hy
  · intro y hy
    refine (Complex.analyticOnNhd_holomorphicLogOnBall hH0_diff hH0_ne hL0 y hy).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact (heq_log z hz).symm

end SmoothMinimalCritical

end Papers.arxiv_2405_08133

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

public import PaperLib.Analysis.ODE.SobolevDelay.Basic
public import Papers.arxiv_2406_06630.Assumptions

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import TauCeti.Analysis.ODE.Gronwall

/-!
# Backward Maturation Characteristic Flow and Growth Bounds

For a continuous history $\varphi \in C([-h, 0], I)$ over the backward time horizon
$h = b / K$, this module constructs and analyzes the backward characteristic flow
$y_\varphi : [0, h] \to \mathbb{R}$ solving
$$
  y_\varphi'(s) = -g(y_\varphi(s), \varphi(-s)), \qquad y_\varphi(0) = x_2,
$$
establishes its existence, uniqueness, strict monotonicity, enclosure in
$\overline{\mathcal{B}(x_2, b)} \subseteq J$, exponential growth and continuous-dependence
bounds, and verifies explicit trajectories on the Hill-type biological maturation speed
`bioMaturationSpeed`.

## Main declarations

* `Papers.arxiv_2406_06630.backTime`, `Papers.arxiv_2406_06630.backTime_def`,
  `Papers.arxiv_2406_06630.continuous_backTime`,
  `Papers.arxiv_2406_06630.backTime_of_mem`: clamped backward time coordinate `s ↦ -s`.
* `Papers.arxiv_2406_06630.charFlow`, `Papers.arxiv_2406_06630.charFlow_zero`,
  `Papers.arxiv_2406_06630.continuousOn_charFlow`, `Papers.arxiv_2406_06630.charFlow_bounds`,
  `Papers.arxiv_2406_06630.charFlow_mem_closedBall`,
  `Papers.arxiv_2406_06630.charFlow_mem_J`,
  `Papers.arxiv_2406_06630.hasDerivWithinAt_charFlow`,
  `Papers.arxiv_2406_06630.hasDerivAt_charFlow`,
  `Papers.arxiv_2406_06630.intervalIntegrable_g_charFlow`,
  `Papers.arxiv_2406_06630.charFlow_integral_sub_eq`,
  `Papers.arxiv_2406_06630.charFlow_integral_eq`,
  `Papers.arxiv_2406_06630.eps_mul_sub_le_charFlow_sub`,
  `Papers.arxiv_2406_06630.charFlow_sub_le_K_mul_sub`,
  `Papers.arxiv_2406_06630.eps_mul_abs_sub_le_abs_charFlow_sub`,
  `Papers.arxiv_2406_06630.strictAntiOn_charFlow`,
  `Papers.arxiv_2406_06630.charFlow_at_horizon_lt`,
  `Papers.arxiv_2406_06630.eqOn_charFlow_of_hasDerivWithinAt`: backward characteristic ODE flow
  and well-posedness on `[0, h]`.
* `Papers.arxiv_2406_06630.abs_charFlow_le`,
  `Papers.arxiv_2406_06630.charFlow_le_of_nonneg`,
  `Papers.arxiv_2406_06630.charFlow_le_of_nonneg_of_le_one`,
  `Papers.arxiv_2406_06630.abs_charFlow_sub_le`: Grönwall growth and continuous dependence.
* `Papers.arxiv_2406_06630.charFlow_bio_zero`,
  `Papers.arxiv_2406_06630.charFlow_bio_one`: explicit Hill-type biological characteristic flows.

## Source correspondence

* Source: Bernhard Aigner and Marcus Waurick, *A simple way to well-posedness in $H^1$ of a delay
  differential equation from cell biology*, `arXiv:2406.06630`.
* `\label{ODEy}` (lines 150–157), `\label{ywelldefined}` (Remark 2.5, lines 287–295): `charFlow`
  and its well-posedness API.
* `\label{yexpbdd}` (Remark 2.6, lines 297–322): `abs_charFlow_le`, `charFlow_le_of_nonneg`,
  `charFlow_le_of_nonneg_of_le_one`, `abs_charFlow_sub_le`.

## Formalization Notes

* In `\label{yexpbdd}` (lines 302–309), the source sets `|y(0)| = x₂` (which requires `0 ≤ x₂`;
  general `x₂ ∈ ℝ` requires `|x₂|`), and line 305 omits the Lipschitz factor `L` from `2 L ‖φ‖`,
  writing `2 ‖φ‖` instead (`charFlow_le_of_nonneg` proves the corrected bound with `2 * L_g * ‖φ‖`
  and `charFlow_le_of_nonneg_of_le_one` recovers the literal inequality when `L_g ≤ 1`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

/-! ### 1. Backward Characteristic ODE `\label{ODEy}` and Well-Definedness `\label{ywelldefined}` -/

section CharacteristicFlow

/-- Clamped backward time map `s ↦ projIcc (-h) 0 (-s)` mapping `[0, h]` into `[-h, 0]`. -/
def backTime {b K : ℝ} (hh : 0 ≤ maturationHorizon b K) (s : ℝ) :
    Icc (-maturationHorizon b K) 0 :=
  projIcc (-maturationHorizon b K) 0 (neg_nonpos.mpr hh) (-s)

/-- Definitional unfolding lemma for `backTime`. -/
theorem backTime_def {b K : ℝ} (hh : 0 ≤ maturationHorizon b K) (s : ℝ) :
    backTime hh s = projIcc (-maturationHorizon b K) 0 (neg_nonpos.mpr hh) (-s) := by rfl

/-- Continuity of `backTime`. -/
theorem continuous_backTime {b K : ℝ} (hh : 0 ≤ maturationHorizon b K) :
    Continuous (backTime hh) :=
  continuous_projIcc.comp continuous_neg

/-- Evaluation of `backTime` when `-s ∈ Icc (-h) 0`. -/
@[simp, grind =]
theorem backTime_of_mem {b K s : ℝ} (hh : 0 ≤ maturationHorizon b K)
    (hs : -s ∈ Icc (-maturationHorizon b K) 0) :
    backTime hh s = ⟨-s, hs⟩ :=
  projIcc_of_mem (neg_nonpos.mpr hh) hs

private def clampState (x₂ b : ℝ) (hb : 0 < b) (y : ℝ) : ℝ :=
  projIcc (x₂ - b) (x₂ + b) (by linarith) y

private lemma clampState_mem_closedBall {x₂ b : ℝ} (hb : 0 < b) (y : ℝ) :
    clampState x₂ b hb y ∈ Metric.closedBall x₂ b := by
  have hy := (projIcc (x₂ - b) (x₂ + b) (by linarith) y).2
  change (projIcc (x₂ - b) (x₂ + b) (by linarith) y : ℝ) ∈ Metric.closedBall x₂ b
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma clampState_of_mem_closedBall {x₂ b y : ℝ} (hb : 0 < b)
    (hy : y ∈ Metric.closedBall x₂ b) : clampState x₂ b hb y = y := by
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
  exact congrArg Subtype.val
    (projIcc_of_mem (by linarith) ⟨by linarith [hy.1], by linarith [hy.2]⟩)

private lemma neg_mem_Icc_horizon {b K T s : ℝ} (hTh : T ≤ maturationHorizon b K)
    (hs : s ∈ Icc 0 T) : -s ∈ Icc (-maturationHorizon b K) 0 :=
  ⟨neg_le_neg (hs.2.trans hTh), neg_nonpos.mpr hs.1⟩

private def charClampedRHS {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ)) (s y : ℝ) : ℝ :=
  -g (clampState x₂ b h_basic.pos_b y, φ (backTime h_basic.pos_horizon.le s))

private lemma continuous_charClampedRHS {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) (y : ℝ) :
    Continuous (fun s ↦ charClampedRHS h_basic φ s y) := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  have hy_mem : clampState x₂ b h_basic.pos_b y ∈ J :=
    h_basic.closedBall_subset_J (clampState_mem_closedBall h_basic.pos_b y)
  have hpair : Continuous (fun s ↦
      (clampState x₂ b h_basic.pos_b y, φ (backTime h_basic.pos_horizon.le s))) :=
    continuous_const.prodMk (φ.continuous.comp (continuous_backTime h_basic.pos_horizon.le))
  exact (hg_lip.continuousOn.comp_continuous hpair fun _ ↦ ⟨hy_mem, hφI _⟩).neg

private lemma isPicardLindelof_charClampedRHS {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) :
    IsPicardLindelof (charClampedRHS h_basic φ)
      (tmin := 0) (tmax := maturationHorizon b K)
      ⟨0, left_mem_Icc.mpr h_basic.pos_horizon.le⟩
      x₂ (⟨b, h_basic.pos_b.le⟩ : ℝ≥0) 0 (⟨K, h_basic.pos_K.le⟩ : ℝ≥0) L_g := by
  refine
    { lipschitzOnWith := fun s _ ↦ LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ ?_
      continuousOn := fun y _ ↦ (continuous_charClampedRHS h_basic φ hφI y).continuousOn
      norm_le := fun s _ y _ ↦ ?_
      mul_max_le := ?_ }
  · have h1 : clampState x₂ b h_basic.pos_b y₁ ∈ J :=
      h_basic.closedBall_subset_J (clampState_mem_closedBall h_basic.pos_b y₁)
    have h2 : clampState x₂ b h_basic.pos_b y₂ ∈ J :=
      h_basic.closedBall_subset_J (clampState_mem_closedBall h_basic.pos_b y₂)
    let z := backTime h_basic.pos_horizon.le s
    have hg := hg_lip.dist_le_mul (clampState x₂ b h_basic.pos_b y₁, φ z) ⟨h1, hφI z⟩
      (clampState x₂ b h_basic.pos_b y₂, φ z) ⟨h2, hφI z⟩
    rw [dist_prod_same_right] at hg
    have hp := (LipschitzWith.projIcc (by linarith [h_basic.pos_b] : x₂ - b ≤ x₂ + b)).dist_le_mul
      y₁ y₂
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq] at hp
    simpa only [charClampedRHS, z, dist_neg_neg] using
      hg.trans (mul_le_mul_of_nonneg_left hp L_g.coe_nonneg)
  · let y_p := clampState x₂ b h_basic.pos_b y
    let z := backTime h_basic.pos_horizon.le s
    have hgb := h_basic.g_bounds y_p (clampState_mem_closedBall h_basic.pos_b y) (φ z) (hφI z)
    rw [charClampedRHS, Real.norm_eq_abs, abs_neg]
    change |g (y_p, φ z)| ≤ K
    rw [abs_of_nonneg (h_basic.pos_eps.le.trans hgb.1)]
    exact hgb.2
  · simp only [NNReal.coe_zero, sub_zero]
    rw [max_eq_left h_basic.pos_horizon.le]
    exact le_of_eq (mul_maturationHorizon h_basic.pos_K.ne')

private lemma exists_charFlow_clamped {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    ∃ α : ℝ → ℝ, α 0 = x₂ ∧ ∀ s ∈ Icc 0 (maturationHorizon b K),
      HasDerivWithinAt α (charClampedRHS h_basic φ s (α s)) (Icc 0 (maturationHorizon b K)) s := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  exact (isPicardLindelof_charClampedRHS h_basic φ hφI hg_lip)
    |>.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Backward maturation characteristic $y_\varphi : \mathbb{R} \to \mathbb{R}$ solving
$y_\varphi'(s) = -g(y_\varphi(s), \varphi(-s))$ on $[0, h]$ with $y_\varphi(0) = x_2$, where
$h = \mathrm{maturationHorizon}\ b\ K$. -/
def charFlow {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) : ℝ → ℝ :=
  (exists_charFlow_clamped h_basic φ hφI).choose

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
  (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
  (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
  (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)

/-- Initial condition $y_\varphi(0) = x_2$ for `charFlow`. -/
@[simp, grind =]
theorem charFlow_zero : charFlow h_basic φ hφI 0 = x₂ :=
  (exists_charFlow_clamped h_basic φ hφI).choose_spec.1

private lemma hasDerivWithinAt_charFlow_clamped {s : ℝ}
    (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    HasDerivWithinAt (charFlow h_basic φ hφI)
      (charClampedRHS h_basic φ s (charFlow h_basic φ hφI s))
      (Icc 0 (maturationHorizon b K)) s :=
  (exists_charFlow_clamped h_basic φ hφI).choose_spec.2 s hs

/-- Continuity of `charFlow` on `[0, h]`. -/
theorem continuousOn_charFlow :
    ContinuousOn (charFlow h_basic φ hφI) (Icc 0 (maturationHorizon b K)) :=
  HasDerivWithinAt.continuousOn (fun _ hs ↦ hasDerivWithinAt_charFlow_clamped h_basic φ hφI hs)

private lemma continuousOn_charClampedRHS_along {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 (maturationHorizon b K)) (hs₂ : s₂ ∈ Icc 0 (maturationHorizon b K)) :
    ContinuousOn (fun r ↦ charClampedRHS h_basic φ r (charFlow h_basic φ hφI r))
      (Icc s₁ s₂) := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  have hcont_y := (continuousOn_charFlow h_basic φ hφI).mono (Icc_subset_Icc hs₁.1 hs₂.2)
  have hcont_proj : ContinuousOn (fun r : ℝ ↦
      clampState x₂ b h_basic.pos_b (charFlow h_basic φ hφI r)) (Icc s₁ s₂) :=
    (continuous_subtype_val.comp continuous_projIcc).comp_continuousOn hcont_y
  have hcont_phi : ContinuousOn (fun r : ℝ ↦ φ (backTime h_basic.pos_horizon.le r)) (Icc s₁ s₂) :=
    (φ.continuous.comp (continuous_backTime h_basic.pos_horizon.le)).continuousOn
  refine (hg_lip.continuousOn.comp (hcont_proj.prodMk hcont_phi) fun _ _ ↦ ?_).neg
  exact ⟨h_basic.closedBall_subset_J (clampState_mem_closedBall h_basic.pos_b _), hφI _⟩

private lemma charFlow_clamped_integral_eq {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 (maturationHorizon b K)) (hs₂ : s₂ ∈ Icc 0 (maturationHorizon b K))
    (hs : s₁ ≤ s₂) :
    charFlow h_basic φ hφI s₂ - charFlow h_basic φ hφI s₁ =
      ∫ r in s₁..s₂, charClampedRHS h_basic φ r (charFlow h_basic φ hφI r) := by
  have hcont_y := (continuousOn_charFlow h_basic φ hφI).mono (Icc_subset_Icc hs₁.1 hs₂.2)
  have hderiv : ∀ r ∈ Ioo s₁ s₂, HasDerivAt (charFlow h_basic φ hφI)
      (charClampedRHS h_basic φ r (charFlow h_basic φ hφI r)) r := fun r hr ↦ by
    have hr_mem : r ∈ Ioo 0 (maturationHorizon b K) :=
      ⟨lt_of_le_of_lt hs₁.1 hr.1, lt_of_lt_of_le hr.2 hs₂.2⟩
    exact (hasDerivWithinAt_charFlow_clamped h_basic φ hφI
      (Ioo_subset_Icc_self hr_mem)).hasDerivAt (Icc_mem_nhds hr_mem.1 hr_mem.2)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont_y hderiv
    ((continuousOn_charClampedRHS_along h_basic φ hφI hs₁ hs₂).intervalIntegrable_of_Icc hs)).symm

/-- Lower and upper linear maturation bounds $x_2 - K s \le y_\varphi(s) \le x_2 - \varepsilon s$
for $s \in [0, h]$. -/
theorem charFlow_bounds {s : ℝ} (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    x₂ - K * s ≤ charFlow h_basic φ hφI s ∧ charFlow h_basic φ hφI s ≤ x₂ - ε * s := by
  have h0 : (0 : ℝ) ∈ Icc 0 (maturationHorizon b K) := left_mem_Icc.mpr h_basic.pos_horizon.le
  have heq := charFlow_clamped_integral_eq h_basic φ hφI h0 hs hs.1
  rw [charFlow_zero] at heq
  have hint := (continuousOn_charClampedRHS_along h_basic φ hφI h0 hs).intervalIntegrable_of_Icc
    (μ := volume) hs.1
  have hlow : -K * s ≤ ∫ r in (0 : ℝ)..s,
      charClampedRHS h_basic φ r (charFlow h_basic φ hφI r) := by
    have hle := intervalIntegral.integral_mono_on (f := fun _ ↦ -K)
      (g := fun r ↦ charClampedRHS h_basic φ r (charFlow h_basic φ hφI r))
      hs.1 (intervalIntegrable_const (μ := (volume : Measure ℝ))) hint fun r _ ↦ by
        let y_r := clampState x₂ b h_basic.pos_b (charFlow h_basic φ hφI r)
        let z_r := backTime h_basic.pos_horizon.le r
        have hgb :=
          h_basic.g_bounds y_r (clampState_mem_closedBall h_basic.pos_b _) (φ z_r) (hφI z_r)
        change -K ≤ -g (y_r, φ z_r); linarith [hgb.2]
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s (-K)] using hle
  have hhigh : ∫ r in (0 : ℝ)..s,
      charClampedRHS h_basic φ r (charFlow h_basic φ hφI r) ≤ -ε * s := by
    have hle := intervalIntegral.integral_mono_on
      (f := fun r ↦ charClampedRHS h_basic φ r (charFlow h_basic φ hφI r)) (g := fun _ ↦ -ε) hs.1
      hint (intervalIntegrable_const (μ := (volume : Measure ℝ))) fun r _ ↦ by
        let y_r := clampState x₂ b h_basic.pos_b (charFlow h_basic φ hφI r)
        let z_r := backTime h_basic.pos_horizon.le r
        have hgb :=
          h_basic.g_bounds y_r (clampState_mem_closedBall h_basic.pos_b _) (φ z_r) (hφI z_r)
        change -g (y_r, φ z_r) ≤ -ε; linarith [hgb.1]
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s (-ε)] using hle
  exact ⟨by linarith, by linarith⟩

/-- For all $s \in [0, h]$, `charFlow` stays inside $\overline{\mathcal{B}(x_2, b)}$. -/
theorem charFlow_mem_closedBall {s : ℝ} (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    charFlow h_basic φ hφI s ∈ Metric.closedBall x₂ b := by
  have hb := charFlow_bounds h_basic φ hφI hs
  have hKs : K * s ≤ b :=
    (mul_le_mul_of_nonneg_left hs.2 h_basic.pos_K.le).trans_eq
      (mul_maturationHorizon h_basic.pos_K.ne')
  have hεs : 0 ≤ ε * s := mul_nonneg h_basic.pos_eps.le hs.1
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith [hb.1], by linarith [hb.2, h_basic.pos_b]⟩

/-- For all $s \in [0, h]$, `charFlow` stays inside the open maturity interval `J`. -/
theorem charFlow_mem_J {s : ℝ} (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    charFlow h_basic φ hφI s ∈ J :=
  h_basic.closedBall_subset_J (charFlow_mem_closedBall h_basic φ hφI hs)

/-- Differential equation `\label{ODEy}` on `[0, h]`. -/
theorem hasDerivWithinAt_charFlow {s : ℝ} (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    HasDerivWithinAt (charFlow h_basic φ hφI)
      (-g (charFlow h_basic φ hφI s, φ ⟨-s, ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩⟩))
      (Icc 0 (maturationHorizon b K)) s := by
  have hd := hasDerivWithinAt_charFlow_clamped h_basic φ hφI hs
  have hy_eq :=
    clampState_of_mem_closedBall h_basic.pos_b (charFlow_mem_closedBall h_basic φ hφI hs)
  have hs_eq := backTime_of_mem h_basic.pos_horizon.le ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
  simpa only [charClampedRHS, hy_eq, hs_eq] using hd

/-- Interior ODE derivative `\label{ODEy}` on `(0, h)`. -/
theorem hasDerivAt_charFlow {s : ℝ} (hs : s ∈ Ioo 0 (maturationHorizon b K)) :
    HasDerivAt (charFlow h_basic φ hφI) (-g (charFlow h_basic φ hφI s,
      φ ⟨-s, ⟨neg_le_neg hs.2.le, neg_nonpos.mpr hs.1.le⟩⟩)) s :=
  (hasDerivWithinAt_charFlow h_basic φ hφI (Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

/-- Integral difference along the backward characteristic flow: for `0 ≤ s₁ ≤ s₂ ≤ h`,
`y_φ(s₁) - y_φ(s₂) = ∫ r in s₁..s₂, g (y_φ(r), φ (backTime h r))`. -/
theorem charFlow_integral_sub_eq {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 (maturationHorizon b K)) (hs₂ : s₂ ∈ Icc 0 (maturationHorizon b K))
    (hs : s₁ ≤ s₂) :
    charFlow h_basic φ hφI s₁ - charFlow h_basic φ hφI s₂ =
      ∫ r in s₁..s₂, g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r)) := by
  have heq := charFlow_clamped_integral_eq h_basic φ hφI hs₁ hs₂ hs
  have hcongr : EqOn (fun r ↦ charClampedRHS h_basic φ r (charFlow h_basic φ hφI r))
      (fun r ↦ -g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r)))
      (uIcc s₁ s₂) := fun r hr ↦ by
    rw [uIcc_of_le hs] at hr
    have hr_mem : r ∈ Icc 0 (maturationHorizon b K) := Icc_subset_Icc hs₁.1 hs₂.2 hr
    simp only [charClampedRHS,
      clampState_of_mem_closedBall h_basic.pos_b (charFlow_mem_closedBall h_basic φ hφI hr_mem)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg] at heq
  linarith

/-- Integral form of the backward characteristic ODE on `[0, s]` for `s ∈ [0, h]`. -/
theorem charFlow_integral_eq {s : ℝ} (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    charFlow h_basic φ hφI s = x₂ -
      ∫ r in (0 : ℝ)..s, g (charFlow h_basic φ hφI r,
        φ (backTime h_basic.pos_horizon.le r)) := by
  have heq := charFlow_integral_sub_eq h_basic φ hφI
    (left_mem_Icc.mpr h_basic.pos_horizon.le) hs hs.1
  rw [charFlow_zero] at heq
  linarith

/-- Interval integrability of `r ↦ g (y_φ(r), φ (backTime h r))` on `[s₁, s₂] ⊆ [0, h]`. -/
theorem intervalIntegrable_g_charFlow {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 (maturationHorizon b K)) (hs₂ : s₂ ∈ Icc 0 (maturationHorizon b K))
    (hs : s₁ ≤ s₂) :
    IntervalIntegrable (fun r ↦ g (charFlow h_basic φ hφI r,
      φ (backTime h_basic.pos_horizon.le r))) volume s₁ s₂ := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  have hsub := Icc_subset_Icc hs₁.1 hs₂.2
  have hpair := ((continuousOn_charFlow h_basic φ hφI).mono hsub).prodMk
    (φ.continuous.comp (continuous_backTime h_basic.pos_horizon.le)).continuousOn
  exact (hg_lip.continuousOn.comp hpair fun r hr ↦
    ⟨charFlow_mem_J h_basic φ hφI (hsub hr), hφI _⟩).intervalIntegrable_of_Icc hs

/-- Lower slope bound $\varepsilon (s_2 - s_1) \le y_\varphi(s_1) - y_\varphi(s_2)$ for
$0 \le s_1 \le s_2 \le h$. -/
theorem eps_mul_sub_le_charFlow_sub {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 (maturationHorizon b K)) (hs₂ : s₂ ∈ Icc 0 (maturationHorizon b K))
    (hs : s₁ ≤ s₂) :
    ε * (s₂ - s₁) ≤ charFlow h_basic φ hφI s₁ - charFlow h_basic φ hφI s₂ := by
  rw [charFlow_integral_sub_eq h_basic φ hφI hs₁ hs₂ hs]
  have hle := intervalIntegral.integral_mono_on (f := fun _ ↦ ε) hs intervalIntegrable_const
    (intervalIntegrable_g_charFlow h_basic φ hφI hs₁ hs₂ hs) fun r hr ↦
      h_basic.eps_le_g (charFlow_mem_closedBall h_basic φ hφI (Icc_subset_Icc hs₁.1 hs₂.2 hr))
        (hφI _)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s₂ - s₁) ε] using hle

/-- Upper slope bound $y_\varphi(s_1) - y_\varphi(s_2) \le K (s_2 - s_1)$ for
$0 \le s_1 \le s_2 \le h$. -/
theorem charFlow_sub_le_K_mul_sub {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 (maturationHorizon b K)) (hs₂ : s₂ ∈ Icc 0 (maturationHorizon b K))
    (hs : s₁ ≤ s₂) :
    charFlow h_basic φ hφI s₁ - charFlow h_basic φ hφI s₂ ≤ K * (s₂ - s₁) := by
  rw [charFlow_integral_sub_eq h_basic φ hφI hs₁ hs₂ hs]
  have hle := intervalIntegral.integral_mono_on (g := fun _ ↦ K) hs
    (intervalIntegrable_g_charFlow h_basic φ hφI hs₁ hs₂ hs) intervalIntegrable_const fun r hr ↦
      h_basic.g_le_K (charFlow_mem_closedBall h_basic φ hφI (Icc_subset_Icc hs₁.1 hs₂.2 hr))
        (hφI _)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s₂ - s₁) K] using hle

/-- Two-sided coercivity $\varepsilon |s_1 - s_2| \le |y_\varphi(s_1) - y_\varphi(s_2)|$ for
$s_1, s_2 \in [0, h]$. -/
theorem eps_mul_abs_sub_le_abs_charFlow_sub {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 (maturationHorizon b K)) (hs₂ : s₂ ∈ Icc 0 (maturationHorizon b K)) :
    ε * |s₁ - s₂| ≤ |charFlow h_basic φ hφI s₁ - charFlow h_basic φ hφI s₂| := by
  rcases le_total s₁ s₂ with h12 | h21
  · have hbound := eps_mul_sub_le_charFlow_sub h_basic φ hφI hs₁ hs₂ h12
    rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub,
      abs_of_nonneg ((mul_nonneg h_basic.pos_eps.le (sub_nonneg.mpr h12)).trans hbound)]
    exact hbound
  · have hbound := eps_mul_sub_le_charFlow_sub h_basic φ hφI hs₂ hs₁ h21
    rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_sub_comm,
      abs_of_nonneg ((mul_nonneg h_basic.pos_eps.le (sub_nonneg.mpr h21)).trans hbound)]
    exact hbound

/-- `charFlow` is strictly decreasing on `[0, h]`. -/
theorem strictAntiOn_charFlow :
    StrictAntiOn (charFlow h_basic φ hφI) (Icc 0 (maturationHorizon b K)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hpos : 0 < ε * (s₂ - s₁) := mul_pos h_basic.pos_eps (sub_pos.mpr hlt)
  linarith [eps_mul_sub_le_charFlow_sub h_basic φ hφI hs₁ hs₂ hlt.le]

/-- At the backward horizon $h = b / K$, `charFlow` drops strictly below $x_1$. -/
theorem charFlow_at_horizon_lt :
    charFlow h_basic φ hφI (maturationHorizon b K) < x₁ := by
  have hb := (charFlow_bounds h_basic φ hφI (right_mem_Icc.mpr h_basic.pos_horizon.le)).2
  linarith [h_basic.sub_lt_horizon_mul_eps]

private lemma mem_closedBall_of_hasDerivWithinAt
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) {T : ℝ}
    (hTh : T ≤ maturationHorizon b K) {y : ℝ → ℝ} (hy0 : y 0 = x₂)
    (hy_deriv : ∀ ⦃s : ℝ⦄ (hs : s ∈ Icc 0 T),
      HasDerivWithinAt y (-g (y s, φ ⟨-s, neg_mem_Icc_horizon hTh hs⟩)) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, y s ∈ Metric.closedBall x₂ b := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁_mem, ht₁_out⟩ := hnot
  rw [Metric.mem_closedBall, Real.dist_eq, not_le] at ht₁_out
  let S : Set ℝ := {t ∈ Icc 0 T | b ≤ |y t - x₂|}
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    HasDerivWithinAt.continuousOn
      (f' := fun s ↦ -g (y s, φ (backTime h_basic.pos_horizon.le s))) fun s hs ↦ by
        simpa only [backTime_of_mem h_basic.pos_horizon.le (neg_mem_Icc_horizon hTh hs)] using
          hy_deriv hs
  have hS_closed : IsClosed S :=
    ((hy_cont.sub continuousOn_const).abs).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Ici (a := b))
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨t₁, ht₁_mem, ht₁_out.le⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun hzero ↦ by
    have hb_le : b ≤ |y 0 - x₂| := hzero ▸ ht₀_mem.2
    rw [hy0, sub_self, abs_zero] at hb_le; linarith [h_basic.pos_b]
  have hy_Ico : ∀ s ∈ Ico 0 t₀, |y s - x₂| < b := fun s hs ↦ by
    by_contra hge
    exact absurd (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, not_lt.mp hge⟩)
      (not_le_of_gt hs.2)
  have hy_Icc_cb : ∀ s ∈ Icc 0 t₀, y s ∈ Metric.closedBall x₂ b := fun s hs ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq]
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hcont_abs : ContinuousOn (fun r ↦ |y r - x₂|) (Icc 0 t₀) :=
        ((hy_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2)).sub continuousOn_const).abs
      have ht₀_cl : t₀ ∈ closure (Ico 0 t₀) := by
        rw [closure_Ico ht₀_pos.ne]
        exact right_mem_Icc.mpr ht₀_pos.le
      have hclosed : IsClosed {r ∈ Icc 0 t₀ | |y r - x₂| ≤ b} :=
        hcont_abs.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := b))
      exact (hclosed.closure_subset_iff.mpr
        (fun r hr ↦ ⟨Ico_subset_Icc_self hr, (hy_Ico r hr).le⟩) ht₀_cl).2
    · exact (hy_Ico s ⟨hs.1, hlt⟩).le
  have ht₀_eq_b : |y t₀ - x₂| = b := le_antisymm (by
    simpa only [Metric.mem_closedBall, Real.dist_eq] using
      hy_Icc_cb t₀ (right_mem_Icc.mpr ht₀_pos.le)) ht₀_mem.2
  have hsub_t₀ : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀_mem.1.2
  have hmvt : ‖y t₀ - y 0‖ ≤ K * (t₀ - 0) := by
    refine norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := y) (f' := fun s ↦ -g (y s, φ (backTime h_basic.pos_horizon.le s)))
      (hy_cont.mono hsub_t₀) (fun s hs ↦ ?_) (fun s hs ↦ ?_) t₀ (right_mem_Icc.mpr ht₀_pos.le)
    · have hs_T : s ∈ Icc 0 T := hsub_t₀ (Ico_subset_Icc_self hs)
      have hd_s := ((hy_deriv hs_T).mono hsub_t₀).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
      simpa only [backTime_of_mem h_basic.pos_horizon.le (neg_mem_Icc_horizon hTh hs_T)] using hd_s
    · let z_s := backTime h_basic.pos_horizon.le s
      have hgb := h_basic.g_bounds (y s) (hy_Icc_cb s (Ico_subset_Icc_self hs)) (φ z_s) (hφI z_s)
      rw [Real.norm_eq_abs, abs_neg]
      change |g (y s, φ z_s)| ≤ K
      rw [abs_of_nonneg (h_basic.pos_eps.le.trans hgb.1)]
      exact hgb.2
  rw [hy0, Real.norm_eq_abs, sub_zero, ht₀_eq_b] at hmvt
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne (csInf_le hS_bdd ⟨ht₁_mem, ht₁_out.le⟩)
    fun h ↦ by rw [← h, ht₀_eq_b] at ht₁_out; exact lt_irrefl b ht₁_out
  have hlt := mul_lt_mul_of_pos_left (ht₀_lt_t₁.trans_le (ht₁_mem.2.trans hTh)) h_basic.pos_K
  rw [mul_maturationHorizon h_basic.pos_K.ne'] at hlt
  linarith

/-- Uniqueness of solutions to the backward characteristic ODE on `[0, T]` for `0 ≤ T ≤ h`. -/
theorem eqOn_charFlow_of_hasDerivWithinAt {T : ℝ} (hT₀ : 0 ≤ T)
    (hTh : T ≤ maturationHorizon b K) {y : ℝ → ℝ} (hy0 : y 0 = x₂)
    (hy_deriv : ∀ ⦃s : ℝ⦄ (hs : s ∈ Icc 0 T),
      HasDerivWithinAt y
        (-g (y s, φ ⟨-s, ⟨neg_le_neg (hs.2.trans hTh), neg_nonpos.mpr hs.1⟩⟩)) (Icc 0 T) s) :
    EqOn y (charFlow h_basic φ hφI) (Icc 0 T) := by
  rcases hT₀.eq_or_lt with rfl | _
  · intro s hs; rw [le_antisymm hs.2 hs.1, hy0, charFlow_zero]
  have hy_cb := mem_closedBall_of_hasDerivWithinAt h_basic φ hφI hTh hy0 hy_deriv
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun s u ↦ -g (u, φ (backTime h_basic.pos_horizon.le s)))
    (s := fun _ ↦ Metric.closedBall x₂ b) (K := L_g)
    (fun s _ ↦ LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_)
    (HasDerivWithinAt.continuousOn
      (f' := fun s ↦ -g (y s, φ (backTime h_basic.pos_horizon.le s))) fun s hs ↦ by
        simpa only [backTime_of_mem h_basic.pos_horizon.le (neg_mem_Icc_horizon hTh hs)] using
          hy_deriv hs)
    (fun s hs ↦ ?_) (fun s hs ↦ hy_cb s (Ico_subset_Icc_self hs))
    ((continuousOn_charFlow h_basic φ hφI).mono (Icc_subset_Icc_right hTh))
    (fun s hs ↦ ?_)
    (fun s hs ↦ charFlow_mem_closedBall h_basic φ hφI ⟨hs.1, hs.2.le.trans hTh⟩)
    (by rw [hy0, charFlow_zero])
  · let z_s := backTime h_basic.pos_horizon.le s
    have hg := hg_lip.dist_le_mul (u₁, φ z_s) ⟨h_basic.closedBall_subset_J hu₁, hφI z_s⟩
      (u₂, φ z_s) ⟨h_basic.closedBall_subset_J hu₂, hφI z_s⟩
    rw [dist_prod_same_right] at hg
    simpa only [z_s, dist_neg_neg] using hg
  · have hs_Icc := Ico_subset_Icc_self hs
    have hd := (hy_deriv hs_Icc).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    simpa only [backTime_of_mem h_basic.pos_horizon.le (neg_mem_Icc_horizon hTh hs_Icc)] using hd
  · have hs_Icc : s ∈ Icc 0 (maturationHorizon b K) := ⟨hs.1, hs.2.le.trans hTh⟩
    have hd := ((hasDerivWithinAt_charFlow h_basic φ hφI hs_Icc).mono
      (Icc_subset_Icc_right hTh)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    simpa only [backTime_of_mem h_basic.pos_horizon.le (neg_mem_Icc_horizon le_rfl hs_Icc)] using hd

end CharacteristicFlow

/-! ### 2. Characteristic Growth and Continuous-Dependence Bounds `\label{yexpbdd}` -/

section CharacteristicBounds

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
  (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)

private lemma abs_g_charFlow_sub_le {φ : C(Icc (-maturationHorizon b K) 0, ℝ)}
    {hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I} {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) {r : ℝ}
    (hr : r ∈ Icc 0 (maturationHorizon b K)) :
    |g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r)) -
      g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩)| ≤
      2 * (L_g : ℝ) * ‖φ‖ + (L_g : ℝ) * |x₂| + (L_g : ℝ) * |charFlow h_basic φ hφI r| := by
  have hx₂_J : x₂ ∈ J := h_basic.closedBall_subset_J (Metric.mem_closedBall_self h_basic.pos_b.le)
  have hdist := hg_lip.dist_le_mul
    (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))
    ⟨charFlow_mem_J h_basic φ hφI hr, hφI _⟩
    (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩)
    ⟨hx₂_J, hφI _⟩
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  have hmax : max |charFlow h_basic φ hφI r - x₂|
      |φ (backTime h_basic.pos_horizon.le r) -
        φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩| ≤
      (|charFlow h_basic φ hφI r| + |x₂|) + 2 * ‖φ‖ := by
    refine max_le (by linarith [abs_sub (charFlow h_basic φ hφI r) x₂, norm_nonneg φ]) ?_
    have h1 := φ.norm_coe_le_norm (backTime h_basic.pos_horizon.le r)
    have h2 := φ.norm_coe_le_norm ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩
    simp only [Real.norm_eq_abs] at h1 h2
    have habs := (abs_sub _ _).trans (add_le_add h1 h2)
    linarith [abs_nonneg (charFlow h_basic φ hφI r), abs_nonneg x₂]
  have hmul := hdist.trans (mul_le_mul_of_nonneg_left hmax L_g.coe_nonneg)
  linarith

/-- Exponential growth bound `\label{yexpbdd}` (general `x₂ ∈ ℝ`, corrected `2 * L_g * ‖φ‖`). -/
theorem abs_charFlow_le (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) {s : ℝ}
    (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    |charFlow h_basic φ hφI s| ≤
      (|x₂| + (|g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩)| +
        2 * (L_g : ℝ) * ‖φ‖ + (L_g : ℝ) * |x₂|) * s) * Real.exp ((L_g : ℝ) * s) := by
  let M : ℝ :=
    |g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩)| +
      2 * (L_g : ℝ) * ‖φ‖ + (L_g : ℝ) * |x₂|
  have hM_nn : 0 ≤ M := by positivity
  have hcont_abs : ContinuousOn (fun t ↦ |charFlow h_basic φ hφI t|) (Icc 0 s) :=
    ((continuousOn_charFlow h_basic φ hφI).mono (Icc_subset_Icc_right hs.2)).abs
  have hgron : ∀ t ∈ Icc 0 s, |charFlow h_basic φ hφI t| ≤
      (|x₂| + M * s) + (L_g : ℝ) * ∫ r in (0 : ℝ)..t, |charFlow h_basic φ hφI r| := by
    intro t ht
    have ht_h : t ∈ Icc 0 (maturationHorizon b K) := Icc_subset_Icc_right hs.2 ht
    have h0_h : (0 : ℝ) ∈ Icc 0 (maturationHorizon b K) := left_mem_Icc.mpr h_basic.pos_horizon.le
    have hint_g := intervalIntegrable_g_charFlow h_basic φ hφI h0_h ht_h ht.1
    have hint_y : IntervalIntegrable (fun r ↦ |charFlow h_basic φ hφI r|) volume 0 t :=
      (hcont_abs.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h1 : |charFlow h_basic φ hφI t| ≤ |x₂| + ∫ r in (0 : ℝ)..t,
        |g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))| := by
      have heq := charFlow_integral_eq h_basic φ hφI ht_h
      rw [heq]
      have htri := abs_sub x₂ (∫ r in (0 : ℝ)..t,
        g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r)))
      have hnorm := intervalIntegral.norm_integral_le_integral_norm
        (a := (0 : ℝ)) (b := t) (μ := volume)
        (f := fun r ↦ g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))) ht.1
      simp only [Real.norm_eq_abs] at hnorm; linarith
    have h2 : ∫ r in (0 : ℝ)..t,
        |g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))| ≤
        ∫ r in (0 : ℝ)..t, (M + (L_g : ℝ) * |charFlow h_basic φ hφI r|) := by
      refine intervalIntegral.integral_mono_on ht.1 hint_g.abs
        (intervalIntegrable_const.add (hint_y.const_mul (L_g : ℝ))) fun r hr ↦ ?_
      have hsub := abs_g_charFlow_sub_le h_basic (φ := φ) (hφI := hφI) hg_lip
        (Icc_subset_Icc_right ht_h.2 hr)
      have htri := abs_add_le
        (g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩))
        (g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r)) -
          g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩))
      rw [add_sub_cancel] at htri
      dsimp only [M]; linarith
    have h3 : ∫ r in (0 : ℝ)..t, (M + (L_g : ℝ) * |charFlow h_basic φ hφI r|) =
        M * t + (L_g : ℝ) * ∫ r in (0 : ℝ)..t, |charFlow h_basic φ hφI r| := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint_y.const_mul (L_g : ℝ)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t M,
        intervalIntegral.integral_const_mul]
    have hMt := mul_le_mul_of_nonneg_left ht.2 hM_nn
    linarith
  simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hcont_abs L_g.coe_nonneg
    hgron s (right_mem_Icc.mpr hs.1)

/-- Nonnegative-`x₂` exponential growth bound `\label{yexpbdd}` with corrected `2 * L_g * ‖φ‖`. -/
theorem charFlow_le_of_nonneg (hx₂ : 0 ≤ x₂) (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) {s : ℝ}
    (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    |charFlow h_basic φ hφI s| ≤
      (x₂ + (|g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩)| +
        2 * (L_g : ℝ) * ‖φ‖ + (L_g : ℝ) * x₂) * s) * Real.exp ((L_g : ℝ) * s) := by
  simpa only [abs_of_nonneg hx₂] using abs_charFlow_le h_basic φ hφI hg_lip hs

/-- Verbatim statement of `\label{yexpbdd}` (line 309) when `0 ≤ x₂` and `L_g ≤ 1`. -/
theorem charFlow_le_of_nonneg_of_le_one (hx₂ : 0 ≤ x₂)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) {L_g : ℝ≥0} (hL₁ : (L_g : ℝ) ≤ 1)
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) {s : ℝ}
    (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    |charFlow h_basic φ hφI s| ≤
      (x₂ + (|g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩)| +
        2 * ‖φ‖ + (L_g : ℝ) * x₂) * s) * Real.exp ((L_g : ℝ) * s) := by
  refine (charFlow_le_of_nonneg h_basic hx₂ φ hφI hg_lip hs).trans ?_
  have h2 : 2 * (L_g : ℝ) * ‖φ‖ ≤ 2 * ‖φ‖ := by
    calc 2 * (L_g : ℝ) * ‖φ‖ = (L_g : ℝ) * (2 * ‖φ‖) := by ring
      _ ≤ 1 * (2 * ‖φ‖) := mul_le_mul_of_nonneg_right hL₁ (by positivity)
      _ = 2 * ‖φ‖ := one_mul _
  gcongr
  exact hs.1

/-- Continuous dependence `\label{yexpbdd}` (line 320): for `φ, ψ ∈ C([-h, 0], I)` and
`s ∈ [0, h]`,
`|charFlow h_basic φ hφI s - charFlow h_basic ψ hψI s| ≤ L_g * ‖φ - ψ‖ * s * Real.exp (L_g * s)`.
-/
theorem abs_charFlow_sub_le (φ ψ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)
    (hψI : ∀ s : Icc (-maturationHorizon b K) 0, ψ s ∈ I) {L_g : ℝ≥0}
    (hg_lip : LipschitzOnWith L_g g (J ×ˢ I)) {s : ℝ}
    (hs : s ∈ Icc 0 (maturationHorizon b K)) :
    |charFlow h_basic φ hφI s - charFlow h_basic ψ hψI s| ≤
      (L_g : ℝ) * ‖φ - ψ‖ * s * Real.exp ((L_g : ℝ) * s) := by
  have hcont_diff : ContinuousOn (fun t ↦ |charFlow h_basic φ hφI t - charFlow h_basic ψ hψI t|)
      (Icc 0 s) :=
    (((continuousOn_charFlow h_basic φ hφI).sub
      (continuousOn_charFlow h_basic ψ hψI)).mono (Icc_subset_Icc_right hs.2)).abs
  have hgron : ∀ t ∈ Icc 0 s, |charFlow h_basic φ hφI t - charFlow h_basic ψ hψI t| ≤
      (L_g : ℝ) * ‖φ - ψ‖ * s +
        (L_g : ℝ) * ∫ r in (0 : ℝ)..t, |charFlow h_basic φ hφI r - charFlow h_basic ψ hψI r| := by
    intro t ht
    have ht_h : t ∈ Icc 0 (maturationHorizon b K) := Icc_subset_Icc_right hs.2 ht
    have h0_h : (0 : ℝ) ∈ Icc 0 (maturationHorizon b K) := left_mem_Icc.mpr h_basic.pos_horizon.le
    have hint_φ := intervalIntegrable_g_charFlow h_basic φ hφI h0_h ht_h ht.1
    have hint_ψ := intervalIntegrable_g_charFlow h_basic ψ hψI h0_h ht_h ht.1
    have hint_abs : IntervalIntegrable
        (fun r ↦ |charFlow h_basic φ hφI r - charFlow h_basic ψ hψI r|) volume 0 t :=
      (hcont_diff.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hdiff_eq : charFlow h_basic φ hφI t - charFlow h_basic ψ hψI t =
        ∫ r in (0 : ℝ)..t,
          (g (charFlow h_basic ψ hψI r, ψ (backTime h_basic.pos_horizon.le r)) -
            g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))) := by
      have heq₁ := charFlow_integral_eq h_basic φ hφI ht_h
      have heq₂ := charFlow_integral_eq h_basic ψ hψI ht_h
      rw [heq₁, heq₂, sub_sub_sub_cancel_left, intervalIntegral.integral_sub hint_ψ hint_φ]
    have h1 : |charFlow h_basic φ hφI t - charFlow h_basic ψ hψI t| ≤ ∫ r in (0 : ℝ)..t,
        |g (charFlow h_basic ψ hψI r, ψ (backTime h_basic.pos_horizon.le r)) -
          g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))| := by
      rw [hdiff_eq]
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (a := (0 : ℝ)) (b := t) (μ := volume) (f := fun r ↦
          g (charFlow h_basic ψ hψI r, ψ (backTime h_basic.pos_horizon.le r)) -
            g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))) ht.1
    have h2 : ∫ r in (0 : ℝ)..t,
        |g (charFlow h_basic ψ hψI r, ψ (backTime h_basic.pos_horizon.le r)) -
          g (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))| ≤
        ∫ r in (0 : ℝ)..t, ((L_g : ℝ) * ‖φ - ψ‖ +
          (L_g : ℝ) * |charFlow h_basic φ hφI r - charFlow h_basic ψ hψI r|) := by
      refine intervalIntegral.integral_mono_on ht.1 (hint_ψ.sub hint_φ).abs
        (intervalIntegrable_const.add (hint_abs.const_mul (L_g : ℝ))) fun r hr ↦ ?_
      have hr_h : r ∈ Icc 0 (maturationHorizon b K) := Icc_subset_Icc_right ht_h.2 hr
      have hdist := hg_lip.dist_le_mul
        (charFlow h_basic ψ hψI r, ψ (backTime h_basic.pos_horizon.le r))
        ⟨charFlow_mem_J h_basic ψ hψI hr_h, hψI _⟩
        (charFlow h_basic φ hφI r, φ (backTime h_basic.pos_horizon.le r))
        ⟨charFlow_mem_J h_basic φ hφI hr_h, hφI _⟩
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
      have hmax : max |charFlow h_basic ψ hψI r - charFlow h_basic φ hφI r|
          |ψ (backTime h_basic.pos_horizon.le r) - φ (backTime h_basic.pos_horizon.le r)| ≤
          ‖φ - ψ‖ + |charFlow h_basic φ hφI r - charFlow h_basic ψ hψI r| := by
        refine max_le (by rw [abs_sub_comm]; linarith [norm_nonneg (φ - ψ)]) ?_
        have hpt : |φ (backTime h_basic.pos_horizon.le r) -
            ψ (backTime h_basic.pos_horizon.le r)| ≤ ‖φ - ψ‖ := by
          simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
            (φ - ψ).norm_coe_le_norm (backTime h_basic.pos_horizon.le r)
        rw [abs_sub_comm]
        linarith [abs_nonneg (charFlow h_basic φ hφI r - charFlow h_basic ψ hψI r)]
      have hmul := hdist.trans (mul_le_mul_of_nonneg_left hmax L_g.coe_nonneg)
      linarith
    have h3 : ∫ r in (0 : ℝ)..t, ((L_g : ℝ) * ‖φ - ψ‖ +
        (L_g : ℝ) * |charFlow h_basic φ hφI r - charFlow h_basic ψ hψI r|) =
        (L_g : ℝ) * ‖φ - ψ‖ * t +
          (L_g : ℝ) * ∫ r in (0 : ℝ)..t,
            |charFlow h_basic φ hφI r - charFlow h_basic ψ hψI r| := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint_abs.const_mul (L_g : ℝ)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t ((L_g : ℝ) * ‖φ - ψ‖),
        intervalIntegral.integral_const_mul]
    have hmt :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ (L_g : ℝ) * ‖φ - ψ‖)
    linarith
  have h_gron_res :=
    TauCeti.le_mul_exp_of_le_add_mul_integral hcont_diff L_g.coe_nonneg hgron s
      (right_mem_Icc.mpr hs.1)
  simpa only [sub_zero] using h_gron_res

end CharacteristicBounds

/-! ### 3. Concrete Hill-Type Biological Characteristic Flows (`bioMaturationSpeed`) -/

section BiologicalWitness

/-- Explicit characteristic flow `y_0(s) = 1 - 2 s` on `[0, 2]` for `bioMaturationSpeed` with
constant zero history `φ = 0`. -/
theorem charFlow_bio_zero {s : ℝ} (hs : s ∈ Icc 0 2) :
    charFlow isGlobalBasicAssumptions_bio.isBasicAssumptions
      (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _) s = 1 - 2 * s := by
  have heq := eqOn_charFlow_of_hasDerivWithinAt isGlobalBasicAssumptions_bio.isBasicAssumptions
    (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (fun _ ↦ mem_univ _)
    (by norm_num : (0 : ℝ) ≤ 2) (by rw [maturationHorizon_bio])
    (y := fun t ↦ 1 - 2 * t) (by norm_num) fun t ht ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-(2 * 1)) t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
      norm_num at hd
      have hg : -bioMaturationSpeed (1 - 2 * t, (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ))
          ⟨-t, ⟨neg_le_neg (ht.2.trans (le_of_eq maturationHorizon_bio.symm)),
            neg_nonpos.mpr ht.1⟩⟩) = -2 := by
        simp only [ContinuousMap.zero_apply, bioMaturationSpeed_apply]; norm_num
      exact hg ▸ hd.hasDerivWithinAt
  exact (heq hs).symm

/-- Explicit characteristic flow `y_1(s) = 1 - (3 / 2) s` on `[0, 2]` for `φ = 1`. -/
theorem charFlow_bio_one {s : ℝ} (hs : s ∈ Icc 0 2) :
    charFlow isGlobalBasicAssumptions_bio.isBasicAssumptions
      (ContinuousMap.const (Icc (-maturationHorizon 4 2) 0) 1) (fun _ ↦ mem_univ _) s =
      1 - (3 / 2 : ℝ) * s := by
  have heq := eqOn_charFlow_of_hasDerivWithinAt isGlobalBasicAssumptions_bio.isBasicAssumptions
    (ContinuousMap.const (Icc (-maturationHorizon 4 2) 0) 1) (fun _ ↦ mem_univ _)
    (by norm_num : (0 : ℝ) ≤ 2) (by rw [maturationHorizon_bio])
    (y := fun t ↦ 1 - (3 / 2 : ℝ) * t) (by norm_num) fun t ht ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t) (-(3 / 2 * 1)) t :=
        ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_sub (1 : ℝ)
      norm_num at hd
      have hg : -bioMaturationSpeed (1 - (3 / 2 : ℝ) * t,
          (ContinuousMap.const (Icc (-maturationHorizon 4 2) 0) 1)
            ⟨-t, ⟨neg_le_neg (ht.2.trans (le_of_eq maturationHorizon_bio.symm)),
              neg_nonpos.mpr ht.1⟩⟩) = -(3 / 2 : ℝ) := by
        simp only [ContinuousMap.const_apply, bioMaturationSpeed_apply]; norm_num
      exact hg ▸ hd.hasDerivWithinAt
  exact (heq hs).symm

end BiologicalWitness

end Papers.arxiv_2406_06630

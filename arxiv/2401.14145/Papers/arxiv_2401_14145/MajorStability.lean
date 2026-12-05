module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Patel, Henri Huijberts, Kaspar
   Althoefer, Ketao Zhang, "Mathematical Tri-State Model for Bee Shimmering Propagation
   Dynamics", arXiv:2401.14145 (v1), https://arxiv.org/abs/2401.14145. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14145.Defs
public import Papers.arxiv_2401_14145.Invariance
public import Papers.arxiv_2401_14145.MajorEquilibriumAndLinearization
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Asymptotic Stability of the Major Shimmering Equilibrium (Proposition 3)

Formalization of global asymptotic stability of the unique interior major shimmering steady
state on the punctured unit square `𝒮* = [0, 1] × (0, 1]` for Proposition 3 of
`arXiv:2401.14145v1` (*Mathematical Tri-State Model for Bee Shimmering Propagation Dynamics*).

## Main declarations

* `tendsto_majorShimmeringEquilibrium_of_mem_unitSquareStar`:
  global convergence to a steady state `x* ∈ unitSquareStar` for every global forward ODE
  solution of `iarVectorField r₂ r₃ γ δ` starting in `unitSquareStar`, proved via an explicit
  integral Lyapunov function and LaSalle's invariance principle.
* `isGloballyAsymptoticallyStableIn_unitSquareStar_majorShimmeringEquilibrium`:
  global asymptotic stability of a given interior steady state `x* ∈ unitSquareStar` in
  `unitSquareStar` under `0 ≤ r₂`, `1 - exp (-δ) ≤ r₂ < δ`, `0 < r₃`, `0 ≤ γ`.
* `existsUnique_isGloballyAsymptoticallyStableIn_unitSquareStar`:
  existence and uniqueness of the globally asymptotically stable steady state on
  `unitSquareStar = [0, 1] × (0, 1]` (**Proposition 3**).

## Source correspondence

- `Manuscript.tex` Section 2.5 (`\label{Prp3}`, line 312) & Appendix (`\label{proof3}`,
  lines 611–648): existence and uniqueness of the steady state `x* ∈ 𝒮*` (reused from
  `MajorEquilibriumAndLinearization`), positive invariance of `𝒮*` (reused from `Invariance`),
  and global asymptotic stability on `𝒮* = [0, 1] × (0, 1]`.

## Formalization notes

Proposition 3 explicitly assumes `0 ≤ r₂`, `0 < r₃`, and `0 ≤ γ`, and establishes global
asymptotic stability on `unitSquareStar` via an explicit integral Lyapunov function and
LaSalle's invariance principle rather than local Hopf-exclusion alone (see
`Papers/arxiv_2401_14145/README.md`).
-/

public section

namespace Papers.arxiv_2401_14145

open Filter Metric Set Topology

/-! ### 1. Integral Lyapunov Function and Boundary Blow-Up -/

section LyapunovHelpers

private lemma one_sub_exp_neg_mul_pos {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < 1 - Real.exp (-c * x) := by
  have hneg : -c * x < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hx
  linarith [Real.exp_lt_one_iff.mpr hneg]

private lemma one_sub_exp_neg_mul_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-c * x) := by
  have hle : -c * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hx
  linarith [Real.exp_le_one_iff.mpr hle]

private noncomputable def lyapPhiOne (γ δ s : ℝ) : ℝ :=
  s * (1 - Real.exp (-γ * s)) + (1 - Real.exp (-δ * s))

private lemma lyapPhiOne_nonneg {γ δ u : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    0 ≤ lyapPhiOne γ δ u := by
  dsimp [lyapPhiOne]
  nlinarith [one_sub_exp_neg_mul_nonneg hγ hu, one_sub_exp_neg_mul_nonneg hδ hu]

private lemma lyapPhiOne_strictMonoOn {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    StrictMonoOn (lyapPhiOne γ δ) (Ici 0) := by
  intro x hx y hy hxy
  dsimp [lyapPhiOne]
  have h1 : x * (1 - Real.exp (-γ * x)) ≤ y * (1 - Real.exp (-γ * y)) := by
    refine mul_le_mul hxy.le ?_ (one_sub_exp_neg_mul_nonneg hγ hx) hy
    linarith [Real.exp_le_exp.mpr (show -γ * y ≤ -γ * x by nlinarith)]
  have h2 : 1 - Real.exp (-δ * x) < 1 - Real.exp (-δ * y) := by
    linarith [Real.exp_lt_exp.mpr (show -δ * y < -δ * x by nlinarith)]
  linarith

private noncomputable def lyapPhi (r₃ γ δ x₁Star x₂Star s : ℝ) : ℝ :=
  r₃ * (s - x₂Star) + x₁Star * (lyapPhiOne γ δ s - lyapPhiOne γ δ x₂Star)

private lemma lyapPhi_strictMonoOn {r₃ γ δ x₁Star x₂Star : ℝ}
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hx₁ : 0 < x₁Star) :
    StrictMonoOn (lyapPhi r₃ γ δ x₁Star x₂Star) (Ici 0) := by
  intro x hx y hy hxy
  dsimp [lyapPhi]
  have h1 : r₃ * (x - x₂Star) < r₃ * (y - x₂Star) := mul_lt_mul_of_pos_left (by linarith) hr₃
  have h2 : x₁Star * (lyapPhiOne γ δ x - lyapPhiOne γ δ x₂Star) <
      x₁Star * (lyapPhiOne γ δ y - lyapPhiOne γ δ x₂Star) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right (lyapPhiOne_strictMonoOn hγ hδ hx hy hxy) _) hx₁
  linarith

private lemma lyapPhi_self (r₃ γ δ x₁Star x₂Star : ℝ) :
    lyapPhi r₃ γ δ x₁Star x₂Star x₂Star = 0 := by
  simp [lyapPhi]

private noncomputable def lyapIntegrand (r₃ γ δ x₁Star x₂Star s : ℝ) : ℝ :=
  lyapPhi r₃ γ δ x₁Star x₂Star s / (1 - Real.exp (-δ * s))

private noncomputable def lyapTermTwo (r₃ γ δ x₁Star x₂Star y₂ : ℝ) : ℝ :=
  ∫ s in x₂Star..y₂, lyapIntegrand r₃ γ δ x₁Star x₂Star s

private lemma continuous_lyapPhi (r₃ γ δ x₁Star x₂Star : ℝ) :
    Continuous (lyapPhi r₃ γ δ x₁Star x₂Star) := by
  have h : lyapPhi r₃ γ δ x₁Star x₂Star = fun s ↦
      r₃ * (s - x₂Star) + x₁Star *
        ((s * (1 - Real.exp (-γ * s)) + (1 - Real.exp (-δ * s))) -
          lyapPhiOne γ δ x₂Star) := by
    ext s; simp [lyapPhi, lyapPhiOne]
  rw [h]; fun_prop

private lemma continuousOn_lyapIntegrand (r₃ γ δ x₁Star x₂Star : ℝ) {hδ : 0 < δ} :
    ContinuousOn (lyapIntegrand r₃ γ δ x₁Star x₂Star) (Ioi 0) := by
  rw [show lyapIntegrand r₃ γ δ x₁Star x₂Star = fun s ↦
      lyapPhi r₃ γ δ x₁Star x₂Star s / (1 - Real.exp (-δ * s)) from rfl]
  refine (continuous_lyapPhi r₃ γ δ x₁Star x₂Star).continuousOn.div ?_ fun s hs ↦
    (one_sub_exp_neg_mul_pos hδ hs).ne'
  exact continuousOn_const.sub
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma intervalIntegrable_lyapIntegrand {r₃ γ δ x₁Star x₂Star a b : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (lyapIntegrand r₃ γ δ x₁Star x₂Star) MeasureTheory.volume a b := by
  refine ((continuousOn_lyapIntegrand r₃ γ δ x₁Star x₂Star (hδ := hδ)).mono
    fun s hs ↦ ?_).intervalIntegrable
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hs; exact ha.trans_le hs.1
  · rw [uIcc_of_ge hba] at hs; exact hb.trans_le hs.1

private lemma lyapTermTwo_nonneg {r₃ γ δ x₁Star x₂Star y₂ : ℝ}
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hx₁ : 0 < x₁Star) (hx₂ : 0 < x₂Star)
    (hy₂ : 0 < y₂) :
    0 ≤ lyapTermTwo r₃ γ δ x₁Star x₂Star y₂ := by
  have hmono := lyapPhi_strictMonoOn (x₂Star := x₂Star) hr₃ hγ hδ hx₁
  rcases le_total x₂Star y₂ with hle | hge
  · refine intervalIntegral.integral_nonneg hle fun s hs ↦ ?_
    have hphi : 0 ≤ lyapPhi r₃ γ δ x₁Star x₂Star s := by
      rcases hs.1.eq_or_lt with rfl | hlt
      · rw [lyapPhi_self]
      · exact (lyapPhi_self r₃ γ δ x₁Star x₂Star).symm.trans_lt
          (hmono hx₂.le (hx₂.le.trans hs.1) hlt) |>.le
    exact div_nonneg hphi (one_sub_exp_neg_mul_pos hδ (hx₂.trans_le hs.1)).le
  · rw [lyapTermTwo, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hge fun s hs ↦ ?_
    have hphi : lyapPhi r₃ γ δ x₁Star x₂Star s ≤ 0 := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · rw [lyapPhi_self]
      · exact (hmono (hy₂.le.trans hs.1) hx₂.le hlt).trans_eq
          (lyapPhi_self r₃ γ δ x₁Star x₂Star) |>.le
    rw [show -lyapIntegrand r₃ γ δ x₁Star x₂Star s =
        (-lyapPhi r₃ γ δ x₁Star x₂Star s) / (1 - Real.exp (-δ * s)) by
      rw [lyapIntegrand, neg_div]]
    exact div_nonneg (neg_nonneg.mpr hphi) (one_sub_exp_neg_mul_pos hδ (hy₂.trans_le hs.1)).le

private lemma tendsto_lyapTermTwo_nhdsGT_zero {r₃ γ δ x₁Star x₂Star : ℝ}
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hx₁ : 0 < x₁Star) (hx₂ : 0 < x₂Star) :
    Tendsto (lyapTermTwo r₃ γ δ x₁Star x₂Star) (𝓝[>] 0) atTop := by
  have hphi0 : lyapPhi r₃ γ δ x₁Star x₂Star 0 < 0 :=
    (lyapPhi_strictMonoOn (x₂Star := x₂Star) hr₃ hγ hδ hx₁ le_rfl hx₂.le hx₂).trans_eq
      (lyapPhi_self r₃ γ δ x₁Star x₂Star)
  have hcont0 : Tendsto (lyapPhi r₃ γ δ x₁Star x₂Star) (𝓝[>] 0)
      (𝓝 (lyapPhi r₃ γ δ x₁Star x₂Star 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_lyapPhi r₃ γ δ x₁Star x₂Star).continuousAt.tendsto
  obtain ⟨s₀, hs₀_lt, hs₀_mem⟩ :=
    ((hcont0.eventually (Iio_mem_nhds (by linarith : lyapPhi r₃ γ δ x₁Star x₂Star 0 <
      lyapPhi r₃ γ δ x₁Star x₂Star 0 / 2))).and (Ioo_mem_nhdsGT hx₂)).exists
  obtain ⟨hs₀_pos, hs₀_x₂⟩ := mem_Ioo.mp hs₀_mem
  let c : ℝ := (-lyapPhi r₃ γ δ x₁Star x₂Star 0) / (2 * δ)
  have hc : 0 < c := div_pos (neg_pos.mpr hphi0) (by positivity)
  let B : ℝ := ∫ s in s₀..x₂Star, (-lyapIntegrand r₃ γ δ x₁Star x₂Star s)
  have hlow : ∀ y₂ ∈ Ioo 0 s₀, c * (Real.log s₀ - Real.log y₂) + B ≤
      lyapTermTwo r₃ γ δ x₁Star x₂Star y₂ := by
    intro y₂ hy₂
    have hsplit : lyapTermTwo r₃ γ δ x₁Star x₂Star y₂ =
        (∫ s in y₂..s₀, (-lyapIntegrand r₃ γ δ x₁Star x₂Star s)) + B := by
      rw [lyapTermTwo, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_lyapIntegrand hδ hy₂.1 hs₀_pos).neg
        (intervalIntegrable_lyapIntegrand hδ hs₀_pos hx₂).neg).symm
    rw [hsplit]
    gcongr
    have hint_inv : (∫ s in y₂..s₀, c * s⁻¹) = c * (Real.log s₀ - Real.log y₂) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy₂.1 hs₀_pos,
        Real.log_div hs₀_pos.ne' hy₂.1.ne']
    rw [← hint_inv]
    refine intervalIntegral.integral_mono_on hy₂.2.le
      ((continuousOn_const.mul (continuousOn_id.inv₀ fun s hs ↦ by
        rw [uIcc_of_le hy₂.2.le] at hs; exact (hy₂.1.trans_le hs.1).ne')).intervalIntegrable)
      (intervalIntegrable_lyapIntegrand hδ hy₂.1 hs₀_pos).neg fun s hs ↦ ?_
    have hs_pos : 0 < s := hy₂.1.trans_le hs.1
    have hphi_s : (-lyapPhi r₃ γ δ x₁Star x₂Star 0) / 2 ≤ -lyapPhi r₃ γ δ x₁Star x₂Star s := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · linarith
      · have hmono := lyapPhi_strictMonoOn (x₂Star := x₂Star) hr₃ hγ hδ hx₁
        have hlt_s₀ := hmono (hy₂.1.le.trans hs.1) hs₀_pos.le hlt
        linarith
    have hden_le : 1 - Real.exp (-δ * s) ≤ δ * s := by
      linarith [Real.add_one_le_exp (-δ * s)]
    have hden_pos : 0 < 1 - Real.exp (-δ * s) := one_sub_exp_neg_mul_pos hδ hs_pos
    rw [show -lyapIntegrand r₃ γ δ x₁Star x₂Star s =
        (-lyapPhi r₃ γ δ x₁Star x₂Star s) / (1 - Real.exp (-δ * s)) by
      rw [lyapIntegrand, neg_div]]
    calc c * s⁻¹ = ((-lyapPhi r₃ γ δ x₁Star x₂Star 0) / 2) / (δ * s) := by
          dsimp [c]; field_simp [hδ.ne', hs_pos.ne']
      _ ≤ (-lyapPhi r₃ γ δ x₁Star x₂Star s) / (δ * s) :=
          div_le_div_of_nonneg_right hphi_s (mul_pos hδ hs_pos).le
      _ ≤ (-lyapPhi r₃ γ δ x₁Star x₂Star s) / (1 - Real.exp (-δ * s)) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  have hlim : Tendsto (fun y₂ : ℝ ↦ c * (Real.log s₀ - Real.log y₂) + B) (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun y₂ : ℝ ↦ Real.log s₀ - Real.log y₂) (𝓝[>] 0) atTop := by
      have hadd : Tendsto (fun y₂ : ℝ ↦ -Real.log y₂ + Real.log s₀) (𝓝[>] 0) atTop :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_add
          (tendsto_const_nhds (x := Real.log s₀))
      simpa only [sub_eq_add_neg, add_comm] using hadd
    exact ((tendsto_id.const_mul_atTop hc).comp hlog).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' (𝓝[>] 0) (Filter.mem_of_superset (Ioo_mem_nhdsGT hs₀_pos) hlow) hlim

private noncomputable def scaledGenQuot (δ s : ℝ) : ℝ :=
  (1 - Real.exp (-δ * s)) / s

private lemma scaledGenQuot_pos {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    0 < scaledGenQuot δ s :=
  div_pos (one_sub_exp_neg_mul_pos hδ hs) hs

private lemma scaledGenQuot_eq_inv_x₂Nullcline (δ s : ℝ) :
    scaledGenQuot δ s = (x₂Nullcline 1 δ s)⁻¹ := by
  rw [scaledGenQuot, x₂Nullcline_def, one_mul, inv_div]

private lemma scaledGenQuot_strictAntiOn {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (scaledGenQuot δ) (Ioi 0) := by
  intro x hx y hy hxy
  have h1 : 0 < x₂Nullcline 1 δ x := by
    rw [x₂Nullcline_def, one_mul]
    exact div_pos hx (one_sub_exp_neg_mul_pos hδ hx)
  have h2 := x₂Nullcline_strictMonoOn zero_lt_one hδ hx hy hxy
  rw [scaledGenQuot_eq_inv_x₂Nullcline, scaledGenQuot_eq_inv_x₂Nullcline]
  exact inv_strictAnti₀ h1 h2

private lemma lyapPhi_mul_scaledGenQuot_sub_nonpos {r₃ γ δ x₁Star x₂Star u : ℝ}
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hx₁ : 0 < x₁Star) (hx₂ : 0 < x₂Star)
    (hu : 0 < u) :
    lyapPhi r₃ γ δ x₁Star x₂Star u * (scaledGenQuot δ u - scaledGenQuot δ x₂Star) ≤ 0 := by
  rcases lt_trichotomy u x₂Star with hlt | rfl | hgt
  · have hp : lyapPhi r₃ γ δ x₁Star x₂Star u < 0 :=
      (lyapPhi_strictMonoOn (x₂Star := x₂Star) hr₃ hγ hδ hx₁ hu.le hx₂.le hlt).trans_eq
        (lyapPhi_self r₃ γ δ x₁Star x₂Star)
    have hq : scaledGenQuot δ x₂Star < scaledGenQuot δ u :=
      scaledGenQuot_strictAntiOn hδ hu hx₂ hlt
    exact mul_nonpos_of_nonpos_of_nonneg hp.le (by linarith)
  · simp [lyapPhi_self]
  · have hp : 0 < lyapPhi r₃ γ δ x₁Star x₂Star u :=
      (lyapPhi_self r₃ γ δ x₁Star x₂Star).symm.trans_lt
        (lyapPhi_strictMonoOn (x₂Star := x₂Star) hr₃ hγ hδ hx₁ hx₂.le hu.le hgt)
    have hq : scaledGenQuot δ u < scaledGenQuot δ x₂Star :=
      scaledGenQuot_strictAntiOn hδ hx₂ hu hgt
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)

private lemma lyap_deriv_identity {r₂ r₃ γ δ : ℝ} {xStar y : ℝ × ℝ}
    (hδ : 0 < δ) (hx₂ : 0 < xStar.2) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0)
    (hy₂ : 0 < y.2) :
    (iarVectorField r₂ r₃ γ δ y).1 * (y.1 - xStar.1) +
      lyapIntegrand r₃ γ δ xStar.1 xStar.2 y.2 * (iarVectorField r₂ r₃ γ δ y).2 =
    -(r₃ + lyapPhiOne γ δ y.2) * (y.1 - xStar.1) ^ 2 +
      xStar.1 * (lyapPhi r₃ γ δ xStar.1 xStar.2 y.2 *
        (scaledGenQuot δ y.2 - scaledGenQuot δ xStar.2)) / scaledGenQuot δ y.2 := by
  rcases xStar with ⟨x₁Star, x₂Star⟩
  rcases y with ⟨y₁, y₂⟩
  have hfst0 : r₃ * (1 - x₂Star) = x₁Star * (r₃ + lyapPhiOne γ δ x₂Star) := by
    have h := congrArg Prod.fst hzero
    simp only [iarVectorField_fst, Prod.fst_zero] at h
    dsimp [lyapPhiOne]; linarith
  have hsnd0 : r₂ * x₂Star = x₁Star * (1 - Real.exp (-δ * x₂Star)) := by
    have h := congrArg Prod.snd hzero
    simp only [iarVectorField_snd, Prod.snd_zero] at h
    linarith
  have hf1_eq : (iarVectorField r₂ r₃ γ δ (y₁, y₂)).1 =
      -(r₃ + lyapPhiOne γ δ y₂) * (y₁ - x₁Star) - lyapPhi r₃ γ δ x₁Star x₂Star y₂ := by
    have h : (iarVectorField r₂ r₃ γ δ (y₁, y₂)).1 =
        r₃ * (1 - y₂) - y₁ * (r₃ + lyapPhiOne γ δ y₂) := by
      simp only [iarVectorField_fst]; dsimp [lyapPhiOne]; ring
    rw [h]
    dsimp [lyapPhi]; linarith
  have hr₂_eq : r₂ = x₁Star * scaledGenQuot δ x₂Star := by
    rw [scaledGenQuot, mul_div_assoc', eq_div_iff hx₂.ne']
    linarith [hsnd0]
  have hy₂_exp : 1 - Real.exp (-δ * y₂) = y₂ * scaledGenQuot δ y₂ := by
    rw [scaledGenQuot, mul_div_cancel₀ _ hy₂.ne']
  have hf2_eq : (iarVectorField r₂ r₃ γ δ (y₁, y₂)).2 =
      (1 - Real.exp (-δ * y₂)) * (y₁ - x₁Star) +
        x₁Star * y₂ * (scaledGenQuot δ y₂ - scaledGenQuot δ x₂Star) := by
    rw [iarVectorField_snd, hr₂_eq, hy₂_exp]
    ring
  have hq_ne : scaledGenQuot δ y₂ ≠ 0 := (scaledGenQuot_pos hδ hy₂).ne'
  rw [hf1_eq, hf2_eq, lyapIntegrand, hy₂_exp]
  field_simp [hq_ne, hy₂.ne']
  ring

end LyapunovHelpers

/-! ### 2. Global Asymptotic Stability on `𝒮*` (Proposition 3) -/

section GlobalStability

/-- **Global convergence to the major shimmering equilibrium (Proposition 3)**:
for `0 ≤ r₂`, `1 - exp (-δ) ≤ r₂ < δ`, `0 < r₃`, `0 ≤ γ`, every global forward ODE solution
`x` starting in `unitSquareStar = [0, 1] × (0, 1]` converges to the unique steady state
`x* ∈ unitSquareStar` as `t → +∞`. -/
theorem tendsto_majorShimmeringEquilibrium_of_mem_unitSquareStar {r₂ r₃ γ δ : ℝ}
    {xStar : ℝ × ℝ} (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    (hmem : xStar ∈ unitSquareStar) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol (iarVectorField r₂ r₃ γ δ) univ (x 0) x)
    (hx0 : x 0 ∈ unitSquareStar) :
    Tendsto x atTop (𝓝 xStar) := by
  have hδ : 0 < δ := delta_pos_of_one_sub_exp_lt hr₂ hr₂_high
  obtain ⟨hx₁_ioo, hx₂_ioo⟩ :=
    majorShimmeringEquilibrium_coords_mem_Ioo hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero
  have hx_snd_pos : ∀ t ≥ 0, 0 < (x t).2 := fun t ht ↦
    (mem_unitSquareStar_iff.mp
      (mem_unitSquareStar_of_mem_unitSquareStar hr₃.le hγ hδ.le hr₂_low hx hx0 t ht)).2.1
  let V₀ : ℝ × ℝ → ℝ := fun y ↦
    (1 / 2) * (y.1 - xStar.1) ^ 2 + lyapTermTwo r₃ γ δ xStar.1 xStar.2 y.2
  let V₀' : ℝ × ℝ → ℝ := fun y ↦
    (iarVectorField r₂ r₃ γ δ y).1 * (y.1 - xStar.1) +
      lyapIntegrand r₃ γ δ xStar.1 xStar.2 y.2 * (iarVectorField r₂ r₃ γ δ y).2
  have hlyapTerm_deriv : ∀ y₂ > 0,
      HasDerivAt (lyapTermTwo r₃ γ δ xStar.1 xStar.2)
        (lyapIntegrand r₃ γ δ xStar.1 xStar.2 y₂) y₂ := fun y₂ hy₂ ↦
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_lyapIntegrand hδ hx₂_ioo.1 hy₂)
      ((continuousOn_lyapIntegrand r₃ γ δ xStar.1 xStar.2 (hδ := hδ)).stronglyMeasurableAtFilter
        isOpen_Ioi y₂ hy₂)
      ((continuousOn_lyapIntegrand r₃ γ δ xStar.1 xStar.2 (hδ := hδ)).continuousAt
        (isOpen_Ioi.mem_nhds hy₂))
  have hlyapTerm_contOn : ContinuousOn (lyapTermTwo r₃ γ δ xStar.1 xStar.2) (Ioi 0) :=
    fun u hu ↦ (hlyapTerm_deriv u hu).continuousAt.continuousWithinAt
  have hV₀_deriv : ∀ t ≥ 0, HasDerivWithinAt (V₀ ∘ x) (V₀' (x t)) (Ici t) t := by
    intro t ht
    have hxt := hx.hasDerivWithinAt_Ici ht
    have hx1 : HasDerivWithinAt (fun s ↦ (x s).1) (iarVectorField r₂ r₃ γ δ (x t)).1 (Ici t) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hxt
    have hx2 : HasDerivWithinAt (fun s ↦ (x s).2) (iarVectorField r₂ r₃ γ δ (x t)).2 (Ici t) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hxt
    have hd1 : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ((x s).1 - xStar.1) ^ 2)
        ((iarVectorField r₂ r₃ γ δ (x t)).1 * ((x t).1 - xStar.1)) (Ici t) t :=
      (((hx1.sub_const xStar.1).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivWithinAt (fun s ↦ lyapTermTwo r₃ γ δ xStar.1 xStar.2 (x s).2)
        (lyapIntegrand r₃ γ δ xStar.1 xStar.2 (x t).2 * (iarVectorField r₂ r₃ γ δ (x t)).2)
        (Ici t) t := by
      have hc := (hlyapTerm_deriv (x t).2 (hx_snd_pos t ht)).comp_hasDerivWithinAt t hx2
      exact hc.congr_deriv (by ring)
    exact hd1.add hd2
  have hV₀'_nonpos : ∀ y : ℝ × ℝ, 0 < y.2 → V₀' y ≤ 0 := by
    intro y hy₂
    dsimp [V₀']
    rw [lyap_deriv_identity hδ hx₂_ioo.1 hzero hy₂]
    have h1 : 0 ≤ (r₃ + lyapPhiOne γ δ y.2) * (y.1 - xStar.1) ^ 2 :=
      mul_nonneg (add_nonneg hr₃.le (lyapPhiOne_nonneg hγ hδ.le hy₂.le)) (sq_nonneg _)
    have h2 := lyapPhi_mul_scaledGenQuot_sub_nonpos hr₃ hγ hδ hx₁_ioo.1 hx₂_ioo.1 hy₂
    have h3 : xStar.1 * (lyapPhi r₃ γ δ xStar.1 xStar.2 y.2 *
        (scaledGenQuot δ y.2 - scaledGenQuot δ xStar.2)) / scaledGenQuot δ y.2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx₁_ioo.1.le h2)
        (scaledGenQuot_pos hδ hy₂).le
    linarith
  have hV₀_le : ∀ t ≥ 0, V₀ (x t) ≤ V₀ (x 0) := by
    intro t ht
    have hcont : ContinuousOn (V₀ ∘ x) (Ici 0) :=
      (continuousOn_const.mul
        (((continuous_fst.comp_continuousOn hx.continuousOn).sub continuousOn_const).pow 2)).add
        (hlyapTerm_contOn.comp (continuous_snd.comp_continuousOn hx.continuousOn)
          fun s hs ↦ hx_snd_pos s hs)
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont hV₀_deriv
      (fun s hs ↦ by simpa using hV₀'_nonpos (x s) (hx_snd_pos s hs)) ht
    simpa using h
  have htend_inf := tendsto_lyapTermTwo_nhdsGT_zero hr₃ hγ hδ hx₁_ioo.1 hx₂_ioo.1
  obtain ⟨u, hu_pos, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (htend_inf.eventually (Ioi_mem_atTop (V₀ (x 0))))
  let ε₀ : ℝ := min (u / 2) (min ((x 0).2 / 2) (xStar.2 / 2))
  have hx0_snd_pos : 0 < (x 0).2 := (mem_unitSquareStar_iff.mp hx0).2.1
  have hε₀_pos : 0 < ε₀ :=
    lt_min (half_pos hu_pos) (lt_min (half_pos hx0_snd_pos) (half_pos hx₂_ioo.1))
  have hε₀_lt_u : ε₀ < u := (min_le_left _ _).trans_lt (half_lt_self hu_pos)
  have hε₀_lt_xStar : ε₀ < xStar.2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hx₂_ioo.1)
  have hx_snd_ge : ∀ t ≥ 0, ε₀ ≤ (x t).2 := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hbig : V₀ (x 0) < lyapTermTwo r₃ γ δ xStar.1 xStar.2 (x t).2 :=
      hu_sub ⟨hx_snd_pos t ht, hlt.trans hε₀_lt_u⟩
    have hle := hV₀_le t ht
    dsimp [V₀] at hbig hle
    nlinarith [sq_nonneg ((x t).1 - xStar.1)]
  let clamp : ℝ → ℝ := fun s ↦ max (ε₀ / 2) s
  have hclamp_pos : ∀ s : ℝ, 0 < clamp s := fun s ↦
    (half_pos hε₀_pos).trans_le (le_max_left _ _)
  have hclamp_cont : Continuous clamp := continuous_const.max continuous_id
  have hlyapTerm_clamp_cont :
      Continuous (fun s : ℝ ↦ lyapTermTwo r₃ γ δ xStar.1 xStar.2 (clamp s)) :=
    hlyapTerm_contOn.comp_continuous hclamp_cont hclamp_pos
  let V : ℝ × ℝ → ℝ := fun y ↦
    (1 / 2) * (y.1 - xStar.1) ^ 2 + lyapTermTwo r₃ γ δ xStar.1 xStar.2 (clamp y.2) +
      max 0 (ε₀ / 2 - y.2)
  let W : ℝ × ℝ → ℝ := fun y ↦
    (r₃ + lyapPhiOne γ δ (clamp y.2)) * (y.1 - xStar.1) ^ 2 +
      xStar.1 * (-lyapPhi r₃ γ δ xStar.1 xStar.2 (clamp y.2) *
        (scaledGenQuot δ (clamp y.2) - scaledGenQuot δ xStar.2)) / scaledGenQuot δ (clamp y.2)
  have hV_cont : Continuous V :=
    ((continuous_const.mul ((continuous_fst.sub continuous_const).pow 2)).add
      (hlyapTerm_clamp_cont.comp continuous_snd)).add
      (continuous_const.max (continuous_const.sub continuous_snd))
  have hW_cont : Continuous W := by
    have hphi1_c : Continuous (fun s : ℝ ↦ lyapPhiOne γ δ s) := by
      dsimp [lyapPhiOne]; fun_prop
    have hq_c : Continuous (fun y : ℝ × ℝ ↦ scaledGenQuot δ (clamp y.2)) :=
      ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (hclamp_cont.comp continuous_snd)))).div
        (hclamp_cont.comp continuous_snd) fun y ↦ (hclamp_pos y.2).ne')
    refine ((continuous_const.add (hphi1_c.comp (hclamp_cont.comp continuous_snd))).mul
      ((continuous_fst.sub continuous_const).pow 2)).add ?_
    refine (continuous_const.mul (((continuous_lyapPhi r₃ γ δ xStar.1 xStar.2).comp
      (hclamp_cont.comp continuous_snd)).neg.mul (hq_c.sub continuous_const))).div
      hq_c fun y ↦ (scaledGenQuot_pos hδ (hclamp_pos y.2)).ne'
  have hW_nonneg : ∀ y : ℝ × ℝ, 0 ≤ W y := by
    intro y
    have hcu := hclamp_pos y.2
    have h1 : 0 ≤ (r₃ + lyapPhiOne γ δ (clamp y.2)) * (y.1 - xStar.1) ^ 2 :=
      mul_nonneg (add_nonneg hr₃.le (lyapPhiOne_nonneg hγ hδ.le hcu.le)) (sq_nonneg _)
    have h2 : 0 ≤ -lyapPhi r₃ γ δ xStar.1 xStar.2 (clamp y.2) *
        (scaledGenQuot δ (clamp y.2) - scaledGenQuot δ xStar.2) := by
      have hnp := lyapPhi_mul_scaledGenQuot_sub_nonpos hr₃ hγ hδ hx₁_ioo.1 hx₂_ioo.1 hcu
      linarith
    have h3 : 0 ≤ xStar.1 * (-lyapPhi r₃ γ δ xStar.1 xStar.2 (clamp y.2) *
        (scaledGenQuot δ (clamp y.2) - scaledGenQuot δ xStar.2)) / scaledGenQuot δ (clamp y.2) :=
      div_nonneg (mul_nonneg hx₁_ioo.1.le h2) (scaledGenQuot_pos hδ hcu).le
    linarith
  have hVx_eq : ∀ t ≥ 0, (V ∘ x) t = (V₀ ∘ x) t := by
    intro t ht
    have hge : ε₀ / 2 ≤ (x t).2 := (half_le_self hε₀_pos.le).trans (hx_snd_ge t ht)
    dsimp [V, V₀, clamp]
    rw [max_eq_right hge, max_eq_left (by linarith), add_zero]
  have hVd_eq : ∀ t ≥ 0, V₀' (x t) = -W (x t) := by
    intro t ht
    have hge : ε₀ / 2 ≤ (x t).2 := (half_le_self hε₀_pos.le).trans (hx_snd_ge t ht)
    have hcl : clamp (x t).2 = (x t).2 := max_eq_right hge
    dsimp [V₀', W]
    rw [lyap_deriv_identity hδ hx₂_ioo.1 hzero (hx_snd_pos t ht), hcl]
    ring
  have hK_bdd : Bornology.IsBounded {z : ℝ × ℝ | V z ≤ V (x 0)} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    let a₁ : ℝ := xStar.2 + 1
    have ha₁_gt : xStar.2 < a₁ := lt_add_one _
    have hphi_a₁ : 0 < lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ :=
      (lyapPhi_self r₃ γ δ xStar.1 xStar.2).symm.trans_lt
        (lyapPhi_strictMonoOn (x₂Star := xStar.2) hr₃ hγ hδ hx₁_ioo.1 hx₂_ioo.1.le
          (hx₂_ioo.1.le.trans ha₁_gt.le) ha₁_gt)
    let C₀ : ℝ := max (V (x 0)) 0
    let R : ℝ := |xStar.1| + Real.sqrt (2 * C₀) + |ε₀ / 2| + C₀ + a₁ +
      C₀ / lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ + 1
    refine ⟨R, fun z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    have hV_z : V z ≤ C₀ := hz.trans (le_max_left _ _)
    have hterm2_nn : 0 ≤ lyapTermTwo r₃ γ δ xStar.1 xStar.2 (clamp z.2) :=
      lyapTermTwo_nonneg hr₃ hγ hδ hx₁_ioo.1 hx₂_ioo.1 (hclamp_pos z.2)
    have h1_sq : (z.1 - xStar.1) ^ 2 ≤ 2 * C₀ := by
      dsimp [V] at hV_z
      nlinarith [le_max_left (0 : ℝ) (ε₀ / 2 - z.2)]
    have h1_abs : |z.1| ≤ |xStar.1| + Real.sqrt (2 * C₀) := by
      have hsub : |z.1 - xStar.1| ≤ Real.sqrt (2 * C₀) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt h1_sq
      calc |z.1| = |(z.1 - xStar.1) + xStar.1| := by ring_nf
        _ ≤ |z.1 - xStar.1| + |xStar.1| := abs_add_le _ _
        _ ≤ |xStar.1| + Real.sqrt (2 * C₀) := by linarith
    have hz2_low : ε₀ / 2 - C₀ ≤ z.2 := by
      dsimp [V] at hV_z
      have : max 0 (ε₀ / 2 - z.2) ≤ C₀ := by nlinarith [sq_nonneg (z.1 - xStar.1)]
      linarith [le_max_right (0 : ℝ) (ε₀ / 2 - z.2)]
    have hz2_high : z.2 ≤ a₁ + C₀ / lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ := by
      rcases le_total z.2 a₁ with hle | hge
      · linarith [div_nonneg (le_max_right (V (x 0)) 0) hphi_a₁.le]
      · have hcl_eq : clamp z.2 = z.2 := max_eq_right (by linarith)
        have hlt_z : lyapTermTwo r₃ γ δ xStar.1 xStar.2 z.2 ≤ C₀ := by
          dsimp [V] at hV_z
          rw [hcl_eq] at hV_z
          nlinarith [sq_nonneg (z.1 - xStar.1), le_max_left (0 : ℝ) (ε₀ / 2 - z.2)]
        have hsplit : lyapTermTwo r₃ γ δ xStar.1 xStar.2 z.2 =
            lyapTermTwo r₃ γ δ xStar.1 xStar.2 a₁ +
              ∫ s in a₁..z.2, lyapIntegrand r₃ γ δ xStar.1 xStar.2 s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_lyapIntegrand hδ hx₂_ioo.1 (hx₂_ioo.1.trans ha₁_gt))
            (intervalIntegrable_lyapIntegrand hδ (hx₂_ioo.1.trans ha₁_gt)
              ((hx₂_ioo.1.trans ha₁_gt).trans_le hge))).symm
        have ha1_nn := lyapTermTwo_nonneg hr₃ hγ hδ hx₁_ioo.1 hx₂_ioo.1
          (hx₂_ioo.1.trans ha₁_gt)
        have htail : lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ * (z.2 - a₁) ≤
            ∫ s in a₁..z.2, lyapIntegrand r₃ γ δ xStar.1 xStar.2 s := by
          have hconst : (∫ _ in a₁..z.2, lyapPhi r₃ γ δ xStar.1 xStar.2 a₁) =
              lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ * (z.2 - a₁) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          rw [← hconst]
          refine intervalIntegral.integral_mono_on hge intervalIntegrable_const
            (intervalIntegrable_lyapIntegrand hδ (hx₂_ioo.1.trans ha₁_gt)
              ((hx₂_ioo.1.trans ha₁_gt).trans_le hge)) fun s hs ↦ ?_
          have hs_pos : 0 < s := (hx₂_ioo.1.trans ha₁_gt).trans_le hs.1
          have hphi_ge : lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ ≤
              lyapPhi r₃ γ δ xStar.1 xStar.2 s := by
            rcases hs.1.eq_or_lt with rfl | hlt
            · exact le_rfl
            · exact (lyapPhi_strictMonoOn (x₂Star := xStar.2) hr₃ hγ hδ hx₁_ioo.1
                (hx₂_ioo.1.le.trans ha₁_gt.le) hs_pos.le hlt).le
          have hden_pos := one_sub_exp_neg_mul_pos hδ hs_pos
          have hden_le : 1 - Real.exp (-δ * s) ≤ 1 := by linarith [Real.exp_pos (-δ * s)]
          rw [lyapIntegrand]
          exact hphi_ge.trans (le_div_self (hphi_a₁.le.trans hphi_ge) hden_pos hden_le)
        have hprod_le : lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ * (z.2 - a₁) ≤ C₀ := by linarith
        linarith [(le_div_iff₀' hphi_a₁).mpr hprod_le]
    have ha₁_term_nn : 0 ≤ a₁ + C₀ / lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ := by
      have : 0 ≤ C₀ := le_max_right (V (x 0)) 0
      dsimp [a₁]
      linarith [hx₂_ioo.1, div_nonneg this hphi_a₁.le]
    have h2_abs : |z.2| ≤ |ε₀ / 2| + C₀ + a₁ + C₀ / lyapPhi r₃ γ δ xStar.1 xStar.2 a₁ := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (ε₀ / 2)]
      · linarith [abs_nonneg (ε₀ / 2), le_max_right (V (x 0)) 0]
    change max |z.1| |z.2| ≤ R
    exact max_le
      (by dsimp [R]; linarith [h1_abs, abs_nonneg (ε₀ / 2), le_max_right (V (x 0)) 0])
      (by dsimp [R]; linarith [h2_abs, abs_nonneg xStar.1, Real.sqrt_nonneg (2 * C₀)])
  let y : ℝ → ℝ × ℝ := fun t ↦ x (t + 1)
  have hKy_bdd : Bornology.IsBounded {z : ℝ × ℝ | V z ≤ V (y 0)} := by
    have hVy0 : V (y 0) ≤ V (x 0) := by
      change (V ∘ x) (0 + 1) ≤ (V ∘ x) 0
      rw [zero_add, hVx_eq 1 zero_le_one, hVx_eq 0 le_rfl]
      exact hV₀_le 1 zero_le_one
    exact hK_bdd.subset fun z hz ↦ hz.trans hVy0
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (iarVectorField r₂ r₃ γ δ (y t)) t := fun t ht ↦ by
    simpa [y, Function.comp_def] using
      (hx.hasDerivAt (by linarith : 0 < t + 1)).scomp t ((hasDerivAt_id' t).add_const 1)
  have hy_V_deriv : ∀ t ≥ 0, HasDerivWithinAt (V ∘ y) (V₀' (y t)) (Ici t) t := by
    intro t ht
    have hshift : HasDerivWithinAt (fun s ↦ (V₀ ∘ x) (s + 1)) (V₀' (x (t + 1))) (Ici t) t := by
      have hmaps : MapsTo (fun s : ℝ ↦ s + 1) (Ici t) (Ici (t + 1)) := fun s hs ↦ by
        have hts : t ≤ s := mem_Ici.mp hs
        exact mem_Ici.mpr (by linarith)
      have hc := (hV₀_deriv (t + 1) (by linarith)).scomp t
        ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt hmaps
      exact hc.congr_deriv (by simp)
    refine hshift.congr_of_eventuallyEq ?_ (hVx_eq (t + 1) (by linarith))
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : t ≤ s := mem_Ici.mp hs
    exact hVx_eq (s + 1) (by linarith)
  have hy_tendsto : Tendsto y atTop (𝓝 xStar) := by
    refine ODE.tendsto_of_lasalle_of_isBounded (continuous_iarVectorField r₂ r₃ γ δ)
      hy_deriv hV_cont hKy_bdd hW_cont hW_nonneg hy_V_deriv
      (fun t ht ↦ by dsimp [y]; rw [hVd_eq (t + 1) (by linarith)])
      (fun z _ hz t ht ↦ ?_)
    · have hWt : W (z t) = 0 := (hz t ht).2
      have hcu := hclamp_pos (z t).2
      have h1 : 0 ≤ (r₃ + lyapPhiOne γ δ (clamp (z t).2)) * ((z t).1 - xStar.1) ^ 2 :=
        mul_nonneg (add_nonneg hr₃.le (lyapPhiOne_nonneg hγ hδ.le hcu.le)) (sq_nonneg _)
      have h2 : 0 ≤ xStar.1 * (-lyapPhi r₃ γ δ xStar.1 xStar.2 (clamp (z t).2) *
          (scaledGenQuot δ (clamp (z t).2) - scaledGenQuot δ xStar.2)) /
            scaledGenQuot δ (clamp (z t).2) := by
        have hnp := lyapPhi_mul_scaledGenQuot_sub_nonpos hr₃ hγ hδ hx₁_ioo.1 hx₂_ioo.1 hcu
        exact div_nonneg (mul_nonneg hx₁_ioo.1.le (by linarith)) (scaledGenQuot_pos hδ hcu).le
      have hterm1_0 : (r₃ + lyapPhiOne γ δ (clamp (z t).2)) * ((z t).1 - xStar.1) ^ 2 = 0 := by
        dsimp [W] at hWt; linarith
      have hterm2_0 : xStar.1 * (-lyapPhi r₃ γ δ xStar.1 xStar.2 (clamp (z t).2) *
          (scaledGenQuot δ (clamp (z t).2) - scaledGenQuot δ xStar.2)) /
            scaledGenQuot δ (clamp (z t).2) = 0 := by
        dsimp [W] at hWt; linarith
      have hz1 : (z t).1 = xStar.1 := by
        have hpos_r : 0 < r₃ + lyapPhiOne γ δ (clamp (z t).2) := by
          linarith [lyapPhiOne_nonneg hγ hδ.le hcu.le]
        have hsq0 : ((z t).1 - xStar.1) ^ 2 = 0 :=
          (mul_eq_zero.mp hterm1_0).resolve_left hpos_r.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      have hcl_eq : clamp (z t).2 = xStar.2 := by
        have hnum0 : xStar.1 * (-lyapPhi r₃ γ δ xStar.1 xStar.2 (clamp (z t).2) *
            (scaledGenQuot δ (clamp (z t).2) - scaledGenQuot δ xStar.2)) = 0 :=
          (div_eq_zero_iff.mp hterm2_0).resolve_right (scaledGenQuot_pos hδ hcu).ne'
        have hprod0 := (mul_eq_zero.mp hnum0).resolve_left hx₁_ioo.1.ne'
        rcases mul_eq_zero.mp hprod0 with hp0 | hq0
        · have hphi0 : lyapPhi r₃ γ δ xStar.1 xStar.2 (clamp (z t).2) =
              lyapPhi r₃ γ δ xStar.1 xStar.2 xStar.2 := by
            rw [lyapPhi_self]; linarith
          exact (lyapPhi_strictMonoOn (x₂Star := xStar.2) hr₃ hγ hδ hx₁_ioo.1).injOn
            hcu.le hx₂_ioo.1.le hphi0
        · exact (scaledGenQuot_strictAntiOn hδ).injOn hcu hx₂_ioo.1 (sub_eq_zero.mp hq0)
      have hz2 : (z t).2 = xStar.2 := by
        have hlt_xStar : ε₀ / 2 < xStar.2 := (half_lt_self hε₀_pos).trans hε₀_lt_xStar
        rcases le_total (z t).2 (ε₀ / 2) with hle | hge
        · dsimp [clamp] at hcl_eq; rw [max_eq_left hle] at hcl_eq; linarith
        · dsimp [clamp] at hcl_eq; rw [max_eq_right hge] at hcl_eq; exact hcl_eq
      ext <;> assumption
  have hlim := hy_tendsto.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simp [y]

/-- **Proposition 3**: for all `0 ≤ r₂` and `1 - exp (-δ) ≤ r₂ < δ` (with `0 < r₃` and `0 ≤ γ`),
any interior steady state `x* ∈ 𝒮* = [0, 1] × (0, 1]` of `iarVectorField r₂ r₃ γ δ` is globally
asymptotically stable on `unitSquareStar`. -/
theorem isGloballyAsymptoticallyStableIn_unitSquareStar_majorShimmeringEquilibrium
    {r₂ r₃ γ δ : ℝ} {xStar : ℝ × ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ)
    (hmem : xStar ∈ unitSquareStar) (hzero : iarVectorField r₂ r₃ γ δ xStar = 0) :
    ODE.IsGloballyAsymptoticallyStableIn (iarVectorField r₂ r₃ γ δ) unitSquareStar xStar :=
  ⟨hmem,
    (isLocallyAsymptoticallyStable_majorShimmeringEquilibrium hr₂ hr₂_low hr₂_high hr₃ hγ
      hmem hzero).isLyapunovStable,
    fun _ hx hx0 ↦ tendsto_majorShimmeringEquilibrium_of_mem_unitSquareStar
      hr₂ hr₂_low hr₂_high hr₃ hγ hmem hzero hx hx0⟩

/-- **Proposition 3**: for all `0 ≤ r₂` and `1 - exp (-δ) ≤ r₂ < δ` (with `0 < r₃` and `0 ≤ γ`),
there exists a unique globally asymptotically stable steady state `x* ∈ 𝒮* = [0, 1] × (0, 1]` of
`iarVectorField r₂ r₃ γ δ` on `unitSquareStar`. -/
theorem existsUnique_isGloballyAsymptoticallyStableIn_unitSquareStar {r₂ r₃ γ δ : ℝ}
    (hr₂ : 0 ≤ r₂) (hr₂_low : 1 - Real.exp (-δ) ≤ r₂) (hr₂_high : r₂ < δ)
    (hr₃ : 0 < r₃) (hγ : 0 ≤ γ) :
    ∃! xStar : ℝ × ℝ, xStar ∈ unitSquareStar ∧
      ODE.IsGloballyAsymptoticallyStableIn (iarVectorField r₂ r₃ γ δ) unitSquareStar xStar := by
  obtain ⟨xStar, ⟨hx_mem, hx_zero⟩, hx_uniq⟩ :=
    existsUnique_majorShimmeringEquilibrium hr₂ hr₂_low hr₂_high hr₃ hγ
  refine ⟨xStar, ⟨hx_mem,
    isGloballyAsymptoticallyStableIn_unitSquareStar_majorShimmeringEquilibrium
      hr₂ hr₂_low hr₂_high hr₃ hγ hx_mem hx_zero⟩, fun y ⟨hy_mem, hy_gas⟩ ↦ ?_⟩
  exact hx_uniq y ⟨hy_mem, hy_gas.2.1.apply_eq_zero⟩

end GlobalStability

end Papers.arxiv_2401_14145

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v1), https://arxiv.org/abs/2409.17031v1, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import Papers.arxiv_2409_17031.Horizons
public import Papers.arxiv_2409_17031.PhotonSphereAndOrbits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Turning Points and Deflecting Null Geodesic Trajectories (OFK and OSK)

Outer (`r_d`) and inner (`r_f`) turning points for deflecting null geodesics (`b > b_p`),
positivity and derivative sign properties of `P_4` and `P_8`, exact cofactor and residual cubic
factorizations of `P_8`, interval integrability of the angular orbital integrand, and Fundamental
Theorem of Calculus verification for `ofkDeltaPhi` and `oskDeltaPhi`.

## Main declarations

- `MonopoleBHParams.outerRedshiftRadius_lt_photonSphereRadius`,
  `MonopoleBHParams.strictMonoOn_nullEffectivePotential_of_horizons`,
  `MonopoleBHParams.strictMonoOn_nullEffectivePotential_of_delta_gt`: causal-radius ordering and
  monotone potential domains.
- `MonopoleBHParams.outerTurningPoint`, `MonopoleBHParams.innerTurningPoint`: canonical turning
  points `r_d > r_p` and `r_f ∈ (r_5, r_p)`.
- `MonopoleBHParams.orbitalPolyEight_eq_sub_outerTurningPoint_mul`,
  `MonopoleBHParams.orbitalPolyEight_eq_sub_innerTurningPoint_mul`,
  `MonopoleBHParams.orbitalPolyEight_eq_cubic_factor`: degree-7 cofactor and cubic factorizations.
- `MonopoleBHParams.ofkDeltaPhi`, `MonopoleBHParams.oskDeltaPhi`,
  `MonopoleBHParams.intervalIntegrable_ofkIntegrand`,
  `MonopoleBHParams.intervalIntegrable_oskIntegrand`, `MonopoleBHParams.hasDerivAt_ofkDeltaPhi`,
  `MonopoleBHParams.hasDerivAt_oskDeltaPhi`: trajectory integrals and FTC ODE verification.

## Source correspondence

Formalized from `arXiv:2409.17031v1` (`Article_main.tex`, Section 3.2 `subsec:angular`,
Eqs. (483)–(585)).
-/

public section

namespace Papers.arxiv_2409_17031

open Filter MeasureTheory Polynomial Set Topology

noncomputable section

namespace MonopoleBHParams

private abbrev ofkIntegrand (p : MonopoleBHParams) (b s : ℝ) : ℝ :=
  Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s)

private lemma div_X_sub_C_spec {P : ℝ[X]} (hP : P ≠ 0) {r : ℝ} (hr : P.eval r = 0) :
    ∃ Q : ℝ[X], Q ≠ 0 ∧ Q.natDegree + 1 = P.natDegree ∧
      Q.leadingCoeff = P.leadingCoeff ∧ (X - C r) * Q = P := by
  let Q := P /ₘ (X - C r); have hm : (X - C r) * Q = P := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hQ : Q ≠ 0 := fun h0 ↦ hP (by rw [← hm, h0, mul_zero])
  have hd := natDegree_mul (X_sub_C_ne_zero r) hQ; rw [hm, natDegree_X_sub_C] at hd
  exact ⟨Q, hQ, by omega,
    by simpa [(monic_X_sub_C r).leadingCoeff] using congr_arg leadingCoeff hm, hm⟩

/-! ### 1. Turning Points `outerTurningPoint` (`r_d`) and `innerTurningPoint` (`r_f`) -/

/-- Unconditional ordering `r_5 < r_p`. -/
theorem outerRedshiftRadius_lt_photonSphereRadius (p : MonopoleBHParams) :
    p.outerRedshiftRadius < p.photonSphereRadius :=
  p.lt_photonSphereRadius_of_lapseB_root p.outerRedshiftRadius_pos
    p.lapseB_outerRedshiftRadius_eq_zero fun _ hr ↦ p.lapseB_pos_of_gt_outerRedshiftRadius hr

/-- Nonnegativity of `redshiftCubic.discr` whenever `coupling ≤ 0`. -/
theorem redshiftCubic_discr_nonneg_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) : 0 ≤ p.redshiftCubic.discr := by
  rcases eq_or_ne (p.coupling * p.deficit) 0 with h0 | hne
  · exact (p.redshiftCubic_realRoots_of_coupling_mul_deficit_zero h0).1.ge
  · exact (p.redshiftCubic_discr_pos_of_coupling_neg (p.deficit_nonneg.lt_of_ne'
      (right_ne_zero_of_mul hne)) (hα.lt_of_ne (left_ne_zero_of_mul hne))).le

/-- Ordering `eventHorizon ≤ outerRedshiftRadius` whenever `coupling ≤ 0`. -/
theorem eventHorizon_le_outerRedshiftRadius_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) : p.eventHorizon ≤ p.outerRedshiftRadius := by
  rcases eq_or_ne (p.coupling * p.deficit) 0 with h0 | hne
  · exact (p.eventHorizon_eq_outerRedshiftRadius_of_coupling_mul_deficit_zero h0).le
  · exact (p.eventHorizon_lt_outerRedshiftRadius_of_coupling_neg (p.deficit_nonneg.lt_of_ne'
      (right_ne_zero_of_mul hne)) (hα.lt_of_ne (left_ne_zero_of_mul hne))).le

/-- Strict ordering `eventHorizon < photonSphereRadius` whenever `coupling ≤ 0`. -/
theorem eventHorizon_lt_photonSphereRadius_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) : p.eventHorizon < p.photonSphereRadius :=
  (p.eventHorizon_le_outerRedshiftRadius_of_coupling_nonpos hα).trans_lt
    p.outerRedshiftRadius_lt_photonSphereRadius

/-- Strict ordering `eventHorizon < photonSphereRadius` in the Schwarzschild limit (`Δ = 0`). -/
theorem eventHorizon_lt_photonSphereRadius_of_deficit_zero (p : MonopoleBHParams)
    (hΔ : p.deficit = 0) : p.eventHorizon < p.photonSphereRadius := by
  rw [p.eventHorizon_of_deficit_zero hΔ, p.photonSphereRadius_of_deficit_zero hΔ,
    p.schwarzschildRadius_apply]; linarith [p.mass_pos]

/-- Strict monotonicity of `nullEffectivePotential` on `[r_5, r_p]` whenever
`photonCubic.discr < 0` or `coupling ≤ 0`. -/
theorem strictMonoOn_nullEffectivePotential_of_horizons (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) :
    StrictMonoOn p.nullEffectivePotential (Set.Icc p.outerRedshiftRadius p.photonSphereRadius) :=
  hreg.elim
    (fun h ↦ p.strictMonoOn_nullEffectivePotential_of_discr_neg h p.outerRedshiftRadius_pos)
    (fun h ↦ p.strictMonoOn_nullEffectivePotential_of_coupling_nonpos h p.outerRedshiftRadius_pos
      p.lapseB_outerRedshiftRadius_eq_zero fun _ hr ↦ p.lapseB_pos_of_gt_outerRedshiftRadius hr)

/-- Strict monotonicity of `nullEffectivePotential` on `[r_5, r_p]` whenever `8 / 45 < delta`. -/
theorem strictMonoOn_nullEffectivePotential_of_delta_gt (p : MonopoleBHParams)
    (hδ : 8 / 45 < p.delta) :
    StrictMonoOn p.nullEffectivePotential
      (Set.Icc p.outerRedshiftRadius p.photonSphereRadius) := by
  by_cases hα : p.coupling ≤ 0
  · exact p.strictMonoOn_nullEffectivePotential_of_horizons (Or.inr hα)
  · push Not at hα; rcases p.deficit_nonneg.eq_or_lt with h0 | hΔ
    · refine p.strictMonoOn_nullEffectivePotential p.outerRedshiftRadius_pos fun r hr ↦ ?_
      have h0' : p.coupling * p.deficit = 0 := by rw [← h0, mul_zero]
      have hr0 := p.outerRedshiftRadius_pos.trans hr.1
      have hlt : 2 * p.delta * r < 3 * p.schwarzschildRadius := by
        linarith [(lt_div_iff₀ (mul_pos two_pos p.delta_pos)).mp
          (p.photonSphereRadius_of_coupling_mul_deficit_zero h0' ▸ hr.2)]
      rw [p.deriv_nullEffectivePotential hr0.ne',
        p.photonCubic_toPoly_of_coupling_mul_deficit_zero h0']
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C]
      exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos hr0 2) (sub_neg.mpr hlt)))
        (pow_pos hr0 6)
    · exact p.strictMonoOn_nullEffectivePotential_of_horizons
        (Or.inl (p.photonCubic_discr_neg_of_delta_gt hδ hΔ hα))

/-- Canonical outer deflecting turning point `r_d > r_p` solving `V_0(r_d) = 1 / b^2` when
`b > b_p` (and defaulting to `r_p` otherwise). -/
def outerTurningPoint (p : MonopoleBHParams) (b : ℝ) : ℝ :=
  if hb : p.criticalImpactParam < b then
    Classical.choose (p.existsUnique_deflecting_outer_turningPoint hb).exists
  else p.photonSphereRadius

theorem outerTurningPoint_def :
    MonopoleBHParams.outerTurningPoint = fun p b ↦
      if hb : p.criticalImpactParam < b then
        Classical.choose (p.existsUnique_deflecting_outer_turningPoint hb).exists
      else p.photonSphereRadius := by rfl

/-- Specification of `outerTurningPoint` for `b > b_p`: `r_p < r_d` and `V_0(r_d) = 1 / b^2`. -/
theorem outerTurningPoint_spec (p : MonopoleBHParams) {b : ℝ} (hb : p.criticalImpactParam < b) :
    p.photonSphereRadius < p.outerTurningPoint b ∧
      p.nullEffectivePotential (p.outerTurningPoint b) = 1 / b ^ 2 := by
  rw [outerTurningPoint_def]; dsimp only; split_ifs
  exact Classical.choose_spec (p.existsUnique_deflecting_outer_turningPoint hb).exists

theorem photonSphereRadius_lt_outerTurningPoint (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) : p.photonSphereRadius < p.outerTurningPoint b :=
  (p.outerTurningPoint_spec hb).1

theorem outerRedshiftRadius_lt_outerTurningPoint (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) : p.outerRedshiftRadius < p.outerTurningPoint b :=
  p.outerRedshiftRadius_lt_photonSphereRadius.trans (p.photonSphereRadius_lt_outerTurningPoint hb)

theorem outerTurningPoint_pos (p : MonopoleBHParams) {b : ℝ} (hb : p.criticalImpactParam < b) :
    0 < p.outerTurningPoint b :=
  p.photonSphereRadius_pos.trans (p.photonSphereRadius_lt_outerTurningPoint hb)

theorem outerTurningPoint_ne_zero (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) : p.outerTurningPoint b ≠ 0 :=
  (p.outerTurningPoint_pos hb).ne'

theorem nullEffectivePotential_outerTurningPoint (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) :
    p.nullEffectivePotential (p.outerTurningPoint b) = 1 / b ^ 2 :=
  (p.outerTurningPoint_spec hb).2

theorem outerTurningPoint_unique (p : MonopoleBHParams) {b r : ℝ} (hb : p.criticalImpactParam < b)
    (hr : p.photonSphereRadius < r) (hV : p.nullEffectivePotential r = 1 / b ^ 2) :
    r = p.outerTurningPoint b :=
  (p.existsUnique_deflecting_outer_turningPoint hb).unique ⟨hr, hV⟩ (p.outerTurningPoint_spec hb)

private lemma eval_orbitalPolyEight_root (p : MonopoleBHParams) {b r₀ : ℝ}
    (hb : p.criticalImpactParam < b) (hr₀ : r₀ ≠ 0)
    (hV : p.nullEffectivePotential r₀ = 1 / b ^ 2) : (p.orbitalPolyEight b).eval r₀ = 0 := by
  rw [p.eval_orbitalPolyEight_eq_mul_one_sub b hr₀, hV,
    mul_one_div_cancel (pow_ne_zero 2 (p.criticalImpactParam_pos.trans hb).ne'), sub_self,
    mul_zero]

theorem orbitalPolyEight_eval_outerTurningPoint (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) :
    (p.orbitalPolyEight b).eval (p.outerTurningPoint b) = 0 :=
  p.eval_orbitalPolyEight_root hb (p.outerTurningPoint_ne_zero hb)
    (p.nullEffectivePotential_outerTurningPoint hb)

/-- Canonical inner deflecting turning point `r_f ∈ (r_5, r_p)` solving `V_0(r_f) = 1 / b^2` when
`photonCubic.discr < 0 ∨ coupling ≤ 0` and `b > b_p` (and defaulting to `r_5` otherwise). -/
def innerTurningPoint (p : MonopoleBHParams) (b : ℝ) : ℝ :=
  if h : (p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) ∧ p.criticalImpactParam < b then
    Classical.choose (p.existsUnique_deflecting_inner_turningPoint
      p.outerRedshiftRadius_pos p.lapseB_outerRedshiftRadius_eq_zero
      p.outerRedshiftRadius_lt_photonSphereRadius
      (p.strictMonoOn_nullEffectivePotential_of_horizons h.1) h.2).exists
  else p.outerRedshiftRadius

theorem innerTurningPoint_def :
    MonopoleBHParams.innerTurningPoint = fun p b ↦
      if h : (p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) ∧ p.criticalImpactParam < b then
        Classical.choose (p.existsUnique_deflecting_inner_turningPoint
          p.outerRedshiftRadius_pos p.lapseB_outerRedshiftRadius_eq_zero
          p.outerRedshiftRadius_lt_photonSphereRadius
          (p.strictMonoOn_nullEffectivePotential_of_horizons h.1) h.2).exists
      else p.outerRedshiftRadius := by rfl

private lemma inner_eu (p : MonopoleBHParams) (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0)
    {b : ℝ} (hb : p.criticalImpactParam < b) :
    ∃! r, r ∈ Set.Ioo p.outerRedshiftRadius p.photonSphereRadius ∧
      p.nullEffectivePotential r = 1 / b ^ 2 :=
  p.existsUnique_deflecting_inner_turningPoint p.outerRedshiftRadius_pos
    p.lapseB_outerRedshiftRadius_eq_zero p.outerRedshiftRadius_lt_photonSphereRadius
    (p.strictMonoOn_nullEffectivePotential_of_horizons hreg) hb

/-- Specification of `innerTurningPoint`: `r_f ∈ (r_5, r_p)` and `V_0(r_f) = 1 / b^2`. -/
theorem innerTurningPoint_spec (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b) :
    p.innerTurningPoint b ∈ Set.Ioo p.outerRedshiftRadius p.photonSphereRadius ∧
      p.nullEffectivePotential (p.innerTurningPoint b) = 1 / b ^ 2 := by
  have heq : p.innerTurningPoint b = Classical.choose (p.inner_eu hreg hb).exists := by
    rw [innerTurningPoint_def]; dsimp only; split_ifs with h; exacts [rfl, absurd ⟨hreg, hb⟩ h]
  exact heq ▸ Classical.choose_spec (p.inner_eu hreg hb).exists

theorem innerTurningPoint_pos (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b) :
    0 < p.innerTurningPoint b :=
  p.outerRedshiftRadius_pos.trans (p.innerTurningPoint_spec hreg hb).1.1

theorem innerTurningPoint_ne_zero (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b) :
    p.innerTurningPoint b ≠ 0 :=
  (p.innerTurningPoint_pos hreg hb).ne'

theorem innerTurningPoint_lt_outerTurningPoint (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b) :
    p.innerTurningPoint b < p.outerTurningPoint b :=
  (p.innerTurningPoint_spec hreg hb).1.2.trans (p.photonSphereRadius_lt_outerTurningPoint hb)

theorem innerTurningPoint_unique (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b r : ℝ} (hb : p.criticalImpactParam < b)
    (hr : r ∈ Set.Ioo p.outerRedshiftRadius p.photonSphereRadius)
    (hV : p.nullEffectivePotential r = 1 / b ^ 2) : r = p.innerTurningPoint b :=
  (p.inner_eu hreg hb).unique ⟨hr, hV⟩ (p.innerTurningPoint_spec hreg hb)

theorem orbitalPolyEight_eval_innerTurningPoint (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b) :
    (p.orbitalPolyEight b).eval (p.innerTurningPoint b) = 0 :=
  p.eval_orbitalPolyEight_root hb (p.innerTurningPoint_ne_zero hreg hb)
    (p.innerTurningPoint_spec hreg hb).2

/-- Positivity of `P_4(r)` for any `b ≠ 0` and `r > r_5`. -/
theorem orbitalPolyFour_pos_of_gt_outerRedshiftRadius (p : MonopoleBHParams) {b r : ℝ}
    (hb : b ≠ 0) (hr : p.outerRedshiftRadius < r) : 0 < (p.orbitalPolyFour b).eval r := by
  have hr0 := p.outerRedshiftRadius_pos.trans hr
  rw [p.eval_orbitalPolyFour_eq b hr0.ne']
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hb) (pow_pos hr0 4))
    (p.lapseB_pos_of_gt_outerRedshiftRadius hr)

private lemma orbitalPolyEight_pos_of_sub (p : MonopoleBHParams) {b r : ℝ}
    (hb : p.criticalImpactParam < b) (hr5 : p.outerRedshiftRadius < r) (hHor : p.eventHorizon < r)
    (hsub : 0 < 1 - b ^ 2 * p.nullEffectivePotential r) : 0 < (p.orbitalPolyEight b).eval r ∧
      0 < (p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r :=
  have hr0 := p.outerRedshiftRadius_pos.trans hr5
  have h8 := (p.eval_orbitalPolyEight_eq_mul_one_sub b hr0.ne').symm ▸ mul_pos
    (mul_pos (pow_pos hr0 8) (p.invMetricA_pos_of_gt_eventHorizon hHor)) hsub
  ⟨h8, div_pos (p.orbitalPolyFour_pos_of_gt_outerRedshiftRadius
    (p.criticalImpactParam_pos.trans hb).ne' hr5) h8⟩

/-- Positivity of `P_8(r)` and `P_4(r) / P_8(r)` on `(r_d, ∞)` whenever `r_+ ≤ r_d`. -/
theorem orbitalPolyEight_pos_of_gt_outerTurningPoint (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon ≤ p.outerTurningPoint b) {r : ℝ}
    (hr : p.outerTurningPoint b < r) :
    0 < (p.orbitalPolyEight b).eval r ∧
      0 < (p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r := by
  have hb0 := p.criticalImpactParam_pos.trans hb
  have hrd := p.photonSphereRadius_lt_outerTurningPoint hb
  refine p.orbitalPolyEight_pos_of_sub hb (p.outerRedshiftRadius_lt_photonSphereRadius.trans
    (hrd.trans hr)) (hHor.trans_lt hr) ?_
  rw [sub_pos, ← lt_div_iff₀' (sq_pos_of_pos hb0),
    ← p.nullEffectivePotential_outerTurningPoint hb]
  exact p.strictAntiOn_nullEffectivePotential hrd.le (hrd.trans hr).le hr

/-- Positivity of `P_8(r)` and `P_4(r) / P_8(r)` on `(max r_+ r_5, r_f)` for OSK trajectories. -/
theorem orbitalPolyEight_pos_on_Ioo_innerTurningPoint (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b)
    {r : ℝ} (hr : r ∈ Set.Ioo (max p.eventHorizon p.outerRedshiftRadius)
      (p.innerTurningPoint b)) :
    0 < (p.orbitalPolyEight b).eval r ∧
      0 < (p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r := by
  have hb0 := p.criticalImpactParam_pos.trans hb; have hr5 := (le_max_right _ _).trans_lt hr.1
  have hspec := p.innerTurningPoint_spec hreg hb
  refine p.orbitalPolyEight_pos_of_sub hb hr5 ((le_max_left _ _).trans_lt hr.1) ?_
  rw [sub_pos, ← lt_div_iff₀' (sq_pos_of_pos hb0), ← hspec.2]
  exact (p.strictMonoOn_nullEffectivePotential_of_horizons hreg)
    ⟨hr5.le, hr.2.le.trans hspec.1.2.le⟩ ⟨hspec.1.1.le, hspec.1.2.le⟩ hr.2

private lemma deriv_orbitalPolyEight_at_turningPoint (p : MonopoleBHParams) {b r₀ : ℝ}
    (hb0 : b ≠ 0) (hr₀ : 0 < r₀) (hV : p.nullEffectivePotential r₀ = 1 / b ^ 2) :
    ((p.orbitalPolyEight b).derivative).eval r₀ =
      r₀ ^ 2 * p.invMetricA r₀ * b ^ 2 * p.photonCubic.toPoly.eval r₀ := by
  have hg := ((hasDerivAt_pow 5 r₀).differentiableAt.mul
    (p.horizonCubic.toPoly.hasDerivAt r₀).differentiableAt).hasDerivAt
  have hh := (hasDerivAt_const r₀ 1).fun_sub
    ((hasDerivAt_const r₀ (b ^ 2)).fun_mul (p.hasDerivAt_nullEffectivePotential hr₀.ne'))
  have hh0 : 1 - b ^ 2 * p.nullEffectivePotential r₀ = 0 := by
    rw [hV, mul_one_div_cancel (pow_ne_zero 2 hb0), sub_self]
  have hev : (fun x ↦ (p.orbitalPolyEight b).eval x) =ᶠ[𝓝 r₀] fun x ↦
      (x ^ 5 * p.horizonCubic.toPoly.eval x) * (1 - b ^ 2 * p.nullEffectivePotential x) :=
    (eventually_ne_nhds hr₀.ne').mono fun x hx ↦ by
      dsimp only
      rw [p.eval_orbitalPolyEight_eq_mul_one_sub b hx, p.horizonCubic_toPoly_eval hx]; ring
  rw [((p.orbitalPolyEight b).hasDerivAt r₀).unique (((hg.fun_mul hh).congr_deriv
    (by rw [hh0, mul_zero, zero_add])).congr_of_eventuallyEq hev)]
  dsimp only [Pi.mul_apply]; rw [p.horizonCubic_toPoly_eval hr₀.ne']; field_simp [hr₀.ne']; ring

/-- Simplicity of `outerTurningPoint` in `P_8`: `0 < P_8'(r_d)` whenever `r_+ < r_d`. -/
theorem orbitalPolyEight_deriv_outerTurningPoint_pos (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b) :
    0 < ((p.orbitalPolyEight b).derivative).eval (p.outerTurningPoint b) := by
  have hb0 := p.criticalImpactParam_pos.trans hb
  rw [deriv_orbitalPolyEight_at_turningPoint p hb0.ne' (p.outerTurningPoint_pos hb)
    (p.nullEffectivePotential_outerTurningPoint hb)]
  exact mul_pos (mul_pos (mul_pos (pow_pos (p.outerTurningPoint_pos hb) 2)
    (p.invMetricA_pos_of_gt_eventHorizon hHor)) (sq_pos_of_pos hb0))
    (p.photonCubic_eval_pos_of_gt_photonSphereRadius
      (p.photonSphereRadius_lt_outerTurningPoint hb))

/-- Simplicity of `innerTurningPoint` in `P_8`: `P_8'(r_f) < 0` whenever `r_+ < r_f`. -/
theorem orbitalPolyEight_deriv_innerTurningPoint_neg (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b)
    (hHor : p.eventHorizon < p.innerTurningPoint b) :
    ((p.orbitalPolyEight b).derivative).eval (p.innerTurningPoint b) < 0 := by
  have hb0 := p.criticalImpactParam_pos.trans hb; have hspec := p.innerTurningPoint_spec hreg hb
  have hP_neg : p.photonCubic.toPoly.eval (p.innerTurningPoint b) < 0 := hreg.elim
    (fun hd ↦ (p.photonCubic_eval_neg_iff_of_discr_neg hd).mpr hspec.1.2)
    (fun hα ↦ p.photonCubic_eval_neg_on_Ioo_of_coupling_nonpos hα p.outerRedshiftRadius_pos
      p.lapseB_outerRedshiftRadius_eq_zero
      (fun _ hr ↦ p.lapseB_pos_of_gt_outerRedshiftRadius hr) hspec.1)
  rw [deriv_orbitalPolyEight_at_turningPoint p hb0.ne' (p.innerTurningPoint_pos hreg hb) hspec.2]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (pow_pos (p.innerTurningPoint_pos hreg hb) 2)
    (p.invMetricA_pos_of_gt_eventHorizon hHor)) (sq_pos_of_pos hb0)) hP_neg

/-! ### 2. Polynomial Factorizations, Deflecting Trajectory Integrals, and FTC -/

/-- Exact factorization `P_8 = horizonCubic * (X^5 - b^2 * redshiftCubic)`. -/
theorem orbitalPolyEight_eq_horizonCubic_mul (p : MonopoleBHParams) (b : ℝ) :
    p.orbitalPolyEight b =
      p.horizonCubic.toPoly * (X ^ 5 - C (b ^ 2) * p.redshiftCubic.toPoly) := by
  rw [p.orbitalPolyEight_eq b]; ring

private lemma orbitalPolyEight_div_X_sub_C_aux (p : MonopoleBHParams) {b r₀ : ℝ}
    (heval : (p.orbitalPolyEight b).eval r₀ = 0) : ∃ Q7 : ℝ[X],
      Q7.natDegree = 7 ∧ Q7.leadingCoeff = p.delta ∧ p.orbitalPolyEight b = (X - C r₀) * Q7 := by
  obtain ⟨Q7, _, hd, hl, hm⟩ := div_X_sub_C_spec (p.orbitalPolyEight_ne_zero b) heval
  exact ⟨Q7, by rw [p.natDegree_orbitalPolyEight b] at hd; omega,
    hl.trans (p.leadingCoeff_orbitalPolyEight b), hm.symm⟩

private lemma deriv_eval_at_root_mul {P Q : ℝ[X]} {r₀ : ℝ} (h : P = (X - C r₀) * Q) :
    Q.eval r₀ = P.derivative.eval r₀ := by
  simpa using (congr_arg (Polynomial.eval r₀) (congr_arg Polynomial.derivative h)).symm

/-- Degree-7 cofactor factorization of `P_8` around `outerTurningPoint` (`r_d`). -/
theorem orbitalPolyEight_eq_sub_outerTurningPoint_mul (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) :
    ∃ Q7 : ℝ[X], Q7.natDegree = 7 ∧ Q7.leadingCoeff = p.delta ∧
      p.orbitalPolyEight b = (X - C (p.outerTurningPoint b)) * Q7 ∧
      (p.eventHorizon < p.outerTurningPoint b →
        ∀ s, p.outerTurningPoint b ≤ s → 0 < Q7.eval s) := by
  obtain ⟨Q7, hd, hl, hfac⟩ :=
    p.orbitalPolyEight_div_X_sub_C_aux (p.orbitalPolyEight_eval_outerTurningPoint hb)
  refine ⟨Q7, hd, hl, hfac, fun hHor s hs ↦ ?_⟩; rcases hs.eq_or_lt with rfl | hgt
  · exact (deriv_eval_at_root_mul hfac).symm ▸
      p.orbitalPolyEight_deriv_outerTurningPoint_pos hb hHor
  · have h8 := (p.orbitalPolyEight_pos_of_gt_outerTurningPoint hb hHor.le hgt).1
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C] at h8
    exact pos_of_mul_pos_right h8 (sub_pos.mpr hgt).le

/-- Degree-7 cofactor factorization of `P_8` around `innerTurningPoint` (`r_f`). -/
theorem orbitalPolyEight_eq_sub_innerTurningPoint_mul (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b) :
    ∃ Q7 : ℝ[X], Q7.natDegree = 7 ∧ Q7.leadingCoeff = p.delta ∧
      p.orbitalPolyEight b = (X - C (p.innerTurningPoint b)) * Q7 ∧
      (p.eventHorizon < p.innerTurningPoint b →
        ∀ s ∈ Set.Ioc (max p.eventHorizon p.outerRedshiftRadius) (p.innerTurningPoint b),
          Q7.eval s < 0) := by
  obtain ⟨Q7, hd, hl, hfac⟩ :=
    p.orbitalPolyEight_div_X_sub_C_aux (p.orbitalPolyEight_eval_innerTurningPoint hreg hb)
  refine ⟨Q7, hd, hl, hfac, fun hHor s hs ↦ ?_⟩; rcases hs.2.eq_or_lt with rfl | hlt
  · exact (deriv_eval_at_root_mul hfac).symm ▸
      p.orbitalPolyEight_deriv_innerTurningPoint_neg hreg hb hHor
  · have h8 := (p.orbitalPolyEight_pos_on_Ioo_innerTurningPoint hreg hb ⟨hs.1, hlt⟩).1
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C] at h8; nlinarith [sub_neg.mpr hlt]

/-- Residual cubic factorization: dividing `X^5 - b^2 P_B` by `(X - r_d)(X - r_f)` yields a
monic real cubic `R3 : Cubic ℝ` (`R3.a = 1`) factoring `P_8 = P_A (X - r_d)(X - r_f) R3`. -/
theorem orbitalPolyEight_eq_cubic_factor (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b : ℝ} (hb : p.criticalImpactParam < b) :
    ∃ R3 : Cubic ℝ, R3.a = 1 ∧
      p.orbitalPolyEight b =
        p.horizonCubic.toPoly * (X - C (p.outerTurningPoint b)) *
          (X - C (p.innerTurningPoint b)) * R3.toPoly := by
  let R5 : ℝ[X] := X ^ 5 - C (b ^ 2) * p.redshiftCubic.toPoly
  let rd := p.outerTurningPoint b; let rf := p.innerTurningPoint b
  have hb0 := p.criticalImpactParam_pos.trans hb
  have hlt : (-(C (b ^ 2) * p.redshiftCubic.toPoly)).degree < (X ^ 5 : ℝ[X]).degree := by
    rw [degree_neg, degree_X_pow]; exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
      (by rw [Cubic.toPoly]; compute_degree! :
        (C (b ^ 2) * p.redshiftCubic.toPoly).natDegree ≤ 3))).trans_lt (by decide)
  have h5_lead : R5.leadingCoeff = 1 := by
    rw [show R5 = -(C (b ^ 2) * p.redshiftCubic.toPoly) + X ^ 5 by dsimp only [R5]; ring,
      leadingCoeff_add_of_degree_lt hlt, leadingCoeff_X_pow]
  have h5_deg : R5.natDegree = 5 := by
    rw [show R5 = X ^ 5 + -(C (b ^ 2) * p.redshiftCubic.toPoly) from sub_eq_add_neg _ _,
      natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hR5_ev : ∀ r₀ > 0, p.nullEffectivePotential r₀ = 1 / b ^ 2 → R5.eval r₀ = 0 := by
    intro r₀ hr₀ hV; rw [p.nullEffectivePotential_apply] at hV; dsimp only [R5]
    rw [eval_sub, eval_pow, eval_X, eval_mul, eval_C, p.redshiftCubic_toPoly_eval hr₀.ne']
    field_simp [hr₀.ne', hb0.ne'] at hV ⊢; linear_combination -r₀ ^ 3 * hV
  obtain ⟨R4, hR4_ne, _, hlead4, hmul4⟩ := div_X_sub_C_spec
    (fun h ↦ by simp [h] at h5_lead)
    (hR5_ev rd (p.outerTurningPoint_pos hb) (p.nullEffectivePotential_outerTurningPoint hb))
  obtain ⟨Q3, _, hdeg3, hlead3, hmul3⟩ := div_X_sub_C_spec hR4_ne <| (mul_eq_zero.mp (by
    simpa [hR5_ev rf (p.innerTurningPoint_pos hreg hb) (p.innerTurningPoint_spec hreg hb).2]
      using congr_arg (Polynomial.eval rf) hmul4)).resolve_left
    (sub_ne_zero.mpr (p.innerTurningPoint_lt_outerTurningPoint hreg hb).ne)
  let R3 : Cubic ℝ := ⟨Q3.coeff 3, Q3.coeff 2, Q3.coeff 1, Q3.coeff 0⟩
  have hQ3_deg : Q3.natDegree = 3 := by omega
  have hR3_eq : R3.toPoly = Q3 := by
    ext n; rcases lt_or_ge n 4 with hn | hn; · interval_cases n <;> simp [Cubic.toPoly, R3]
    · have hR3d : R3.toPoly.natDegree ≤ 3 := by rw [Cubic.toPoly]; compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (hR3d.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hQ3_deg ▸ show 3 < n by omega)]
  refine ⟨R3, by change Q3.coeff 3 = 1; rw [← hQ3_deg, ← leadingCoeff, hlead3, hlead4, h5_lead], ?_⟩
  rw [p.orbitalPolyEight_eq_horizonCubic_mul b, show X ^ 5 - C (b ^ 2) * p.redshiftCubic.toPoly =
    (X - C rd) * ((X - C rf) * Q3) by change R5 = _; rw [← hmul4, ← hmul3], hR3_eq]; ring

/-- Angular trajectory integral for OFK: `φ(r) - φ_0 = ∫ s in r_d..r, √(P_4(s) / P_8(s))`. -/
def ofkDeltaPhi (p : MonopoleBHParams) (b r : ℝ) : ℝ :=
  ∫ s in (p.outerTurningPoint b)..r,
    Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s)

theorem ofkDeltaPhi_def :
    MonopoleBHParams.ofkDeltaPhi = fun p b r ↦
      ∫ s in (p.outerTurningPoint b)..r,
        Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s) := by rfl

@[simp] theorem ofkDeltaPhi_apply (p : MonopoleBHParams) (b r : ℝ) :
    p.ofkDeltaPhi b r = ∫ s in (p.outerTurningPoint b)..r,
      Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s) := by rfl

theorem ofkDeltaPhi_self (p : MonopoleBHParams) (b : ℝ) :
    p.ofkDeltaPhi b (p.outerTurningPoint b) = 0 := by
  rw [ofkDeltaPhi_apply, intervalIntegral.integral_same]

/-- Angular trajectory integral for OSK: `φ(r) - φ_0 = ∫ s in r..r_f, √(P_4(s) / P_8(s))`. -/
def oskDeltaPhi (p : MonopoleBHParams) (b r : ℝ) : ℝ :=
  ∫ s in r..(p.innerTurningPoint b),
    Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s)

theorem oskDeltaPhi_def :
    MonopoleBHParams.oskDeltaPhi = fun p b r ↦
      ∫ s in r..(p.innerTurningPoint b),
        Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s) := by rfl

@[simp] theorem oskDeltaPhi_apply (p : MonopoleBHParams) (b r : ℝ) :
    p.oskDeltaPhi b r = ∫ s in r..(p.innerTurningPoint b),
      Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s) := by rfl

theorem oskDeltaPhi_self (p : MonopoleBHParams) (b : ℝ) :
    p.oskDeltaPhi b (p.innerTurningPoint b) = 0 := by
  rw [oskDeltaPhi_apply, intervalIntegral.integral_same]

private lemma intervalIntegrable_inv_sqrt_zero {w : ℝ} (hw : 0 ≤ w) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 w := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw]
  rcases hw.eq_or_lt with rfl | hlt; · simp
  · rw [intervalIntegral.integrableOn_Ioo_rpow_iff hlt]; norm_num

private lemma intervalIntegrable_inv_sqrt_sub_right (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-(1 / 2 : ℝ))) volume a b := by
  simpa using ((intervalIntegrable_inv_sqrt_zero (sub_nonneg.mpr hab)).comp_sub_left b).symm

private lemma intervalIntegrable_ofkIntegrand_of_factor (p : MonopoleBHParams) {b u v x : ℝ}
    {D : ℝ → ℝ} {Q : ℝ[X]} (hpow : IntervalIntegrable (fun s ↦ D s ^ (-(1 / 2 : ℝ))) volume u v)
    (hcont : ContinuousOn (fun s ↦ Real.sqrt ((p.orbitalPolyFour b).eval s / Q.eval s))
      (Set.uIcc u v)) (hfac : ∀ s, (p.orbitalPolyEight b).eval s = D s * Q.eval s)
    (hD : ∀ s ∈ Set.uIoc u v, s ≠ x → 0 < D s)
    (h4 : ∀ s ∈ Set.uIoc u v, s ≠ x → 0 ≤ (p.orbitalPolyFour b).eval s) :
    IntervalIntegrable (p.ofkIntegrand b) volume u v :=
  (hpow.mul_continuousOn hcont).congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
    MeasureTheory.ae_iff.mpr <| measure_mono_null (fun s hs ↦ by
      by_contra hne; exact hs fun hm ↦ by
        have hDs := (hD s hm hne).le; have h4s := h4 s hm hne; dsimp only [ofkIntegrand]
        rw [hfac, Real.sqrt_div h4s, Real.sqrt_div h4s, Real.sqrt_mul hDs, Real.rpow_neg hDs,
          ← Real.sqrt_eq_rpow]; ring) (measure_singleton x)

/-- Interval integrability of the OFK integrand on `[r_d, r]` for `r ≥ r_d` whenever
`eventHorizon < r_d`. -/
theorem intervalIntegrable_ofkIntegrand (p : MonopoleBHParams) {b r : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b)
    (hr : p.outerTurningPoint b ≤ r) :
    IntervalIntegrable
      (fun s ↦ Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s))
      volume (p.outerTurningPoint b) r := by
  obtain ⟨Q7, _, _, hfac, hQ7_pos⟩ := p.orbitalPolyEight_eq_sub_outerTurningPoint_mul hb
  let rd := p.outerTurningPoint b
  refine p.intervalIntegrable_ofkIntegrand_of_factor (x := rd) (D := fun s ↦ s - rd) (Q := Q7)
    (by change rd ≤ r at hr; simpa [sub_add_cancel] using
      (intervalIntegrable_inv_sqrt_zero (sub_nonneg.mpr hr)).comp_sub_right rd)
    ((Set.uIcc_of_le hr).symm ▸ ContinuousOn.sqrt
      ((p.orbitalPolyFour b).continuous.continuousOn.div Q7.continuous.continuousOn fun s hs ↦
        (hQ7_pos hHor s hs.1).ne'))
    (fun s ↦ by rw [hfac, eval_mul, eval_sub, eval_X, eval_C])
    (fun s hs _ ↦ sub_pos.mpr (Set.uIoc_of_le hr ▸ hs).1) fun s hs _ ↦
      (p.orbitalPolyFour_pos_of_gt_outerRedshiftRadius (p.criticalImpactParam_pos.trans hb).ne'
        ((p.outerRedshiftRadius_lt_outerTurningPoint hb).trans (Set.uIoc_of_le hr ▸ hs).1)).le

/-- Interval integrability of the OSK integrand on `[r, r_f]` for `max r_+ r_5 < r ≤ r_f`. -/
theorem intervalIntegrable_oskIntegrand (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b r : ℝ} (hb : p.criticalImpactParam < b)
    (hlo : max p.eventHorizon p.outerRedshiftRadius < r) (hr : r ≤ p.innerTurningPoint b) :
    IntervalIntegrable
      (fun s ↦ Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s))
      volume r (p.innerTurningPoint b) := by
  obtain ⟨Q7, _, _, hfac, hQ7_neg⟩ := p.orbitalPolyEight_eq_sub_innerTurningPoint_mul hreg hb
  let rf := p.innerTurningPoint b
  have hHor : p.eventHorizon < rf := (le_max_left _ _).trans_lt (hlo.trans_le hr)
  refine p.intervalIntegrable_ofkIntegrand_of_factor (x := rf) (D := fun s ↦ rf - s) (Q := -Q7)
    (intervalIntegrable_inv_sqrt_sub_right r rf hr)
    ((Set.uIcc_of_le hr).symm ▸ ContinuousOn.sqrt
      ((p.orbitalPolyFour b).continuous.continuousOn.div (-Q7).continuous.continuousOn
        fun s hs ↦ by
          rw [eval_neg]; exact neg_ne_zero.mpr (hQ7_neg hHor s ⟨hlo.trans_le hs.1, hs.2⟩).ne))
    (fun s ↦ by rw [hfac, eval_mul, eval_sub, eval_X, eval_C, eval_neg]; ring)
    (fun s hs hne ↦ sub_pos.mpr ((Set.uIoc_of_le hr ▸ hs).2.lt_of_ne hne)) fun s hs _ ↦
      (p.orbitalPolyFour_pos_of_gt_outerRedshiftRadius (p.criticalImpactParam_pos.trans hb).ne'
        ((le_max_right _ _).trans_lt (hlo.trans (Set.uIoc_of_le hr ▸ hs).1))).le

private lemma continuousOn_ofkIntegrand_of_pos (p : MonopoleBHParams) (b : ℝ) {S : Set ℝ}
    (hpos : ∀ s ∈ S, 0 < (p.orbitalPolyEight b).eval s) : ContinuousOn (p.ofkIntegrand b) S :=
  ContinuousOn.sqrt ((p.orbitalPolyFour b).continuous.continuousOn.div
    (p.orbitalPolyEight b).continuous.continuousOn fun s hs ↦ (hpos s hs).ne')

/-- Fundamental theorem of calculus for `ofkDeltaPhi` on `(r_d, ∞)`. -/
theorem hasDerivAt_ofkDeltaPhi (p : MonopoleBHParams) {b r : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b)
    (hr : p.outerTurningPoint b < r) :
    HasDerivAt (fun x ↦ p.ofkDeltaPhi b x)
      (Real.sqrt ((p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r)) r := by
  have hc := p.continuousOn_ofkIntegrand_of_pos b (S := Set.Ioi (p.outerTurningPoint b))
    fun _ hs ↦ (p.orbitalPolyEight_pos_of_gt_outerTurningPoint hb hHor.le hs).1
  exact intervalIntegral.integral_hasDerivAt_right (p.intervalIntegrable_ofkIntegrand hb hHor hr.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hc.continuousAt (isOpen_Ioi.mem_nhds hr))

/-- Verification that `(d(ofkDeltaPhi)/dr)^2 = P_4(r) / P_8(r)` on `(r_d, ∞)`. -/
theorem deriv_ofkDeltaPhi_sq (p : MonopoleBHParams) {b r : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b)
    (hr : p.outerTurningPoint b < r) :
    (deriv (fun x ↦ p.ofkDeltaPhi b x) r) ^ 2 =
      (p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r := by
  rw [(p.hasDerivAt_ofkDeltaPhi hb hHor hr).deriv]
  exact Real.sq_sqrt (p.orbitalPolyEight_pos_of_gt_outerTurningPoint hb hHor.le hr).2.le

/-- Fundamental theorem of calculus for `oskDeltaPhi` on `(max r_+ r_5, r_f)`. -/
theorem hasDerivAt_oskDeltaPhi (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b r : ℝ} (hb : p.criticalImpactParam < b)
    (hlo : max p.eventHorizon p.outerRedshiftRadius < r) (hr : r < p.innerTurningPoint b) :
    HasDerivAt (fun x ↦ p.oskDeltaPhi b x)
      (-Real.sqrt ((p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r)) r := by
  have hc := p.continuousOn_ofkIntegrand_of_pos b
    (S := Set.Ioo (max p.eventHorizon p.outerRedshiftRadius) (p.innerTurningPoint b))
    fun _ hs ↦ (p.orbitalPolyEight_pos_on_Ioo_innerTurningPoint hreg hb hs).1
  exact intervalIntegral.integral_hasDerivAt_left
    (p.intervalIntegrable_oskIntegrand hreg hb hlo hr.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r ⟨hlo, hr⟩)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ⟨hlo, hr⟩))

/-- Verification that `(d(oskDeltaPhi)/dr)^2 = P_4(r) / P_8(r)` on `(max r_+ r_5, r_f)`. -/
theorem deriv_oskDeltaPhi_sq (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b r : ℝ} (hb : p.criticalImpactParam < b)
    (hlo : max p.eventHorizon p.outerRedshiftRadius < r) (hr : r < p.innerTurningPoint b) :
    (deriv (fun x ↦ p.oskDeltaPhi b x) r) ^ 2 =
      (p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r := by
  rw [(p.hasDerivAt_oskDeltaPhi hreg hb hlo hr).deriv, neg_sq]
  exact Real.sq_sqrt (p.orbitalPolyEight_pos_on_Ioo_innerTurningPoint hreg hb ⟨hlo, hr⟩).2.le

end MonopoleBHParams

end

end Papers.arxiv_2409_17031

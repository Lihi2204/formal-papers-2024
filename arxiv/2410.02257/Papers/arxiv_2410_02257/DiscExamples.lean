module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Jaćimović and David Kalaj, "Conformal and holomorphic barycenters in hyperbolic balls",
arXiv:2410.02257, https://arxiv.org/abs/2410.02257. Original paper copyright (c) 2024
Vladimir Jaćimović and David Kalaj, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Poincare.Betweenness

/-!
# Planar Unit-Disc Möbius Reflections and Concrete Barycenter Examples

This file formalizes the planar orientation-preserving Möbius transformations of the open complex
unit disc together with all three concrete examples from Section 6 of Vladimir Jaćimović and
David Kalaj, *"Conformal and holomorphic barycenters in hyperbolic balls"* (`arXiv:2410.02257`),
and establishes sharp bounds alongside disproofs of two minor statement discrepancies in
Section 6.

## Main declarations

* `Papers.arxiv_2410_02257.discReflection`, `Papers.arxiv_2410_02257.discMoebius` — planar
  unit-disc involutive Möbius reflections `z ↦ (a - z) / (1 - conj a * z)` and
  orientation-preserving automorphisms `z ↦ exp (θ * I) * ((a - z) / (1 - conj a * z))`, with
  norm-defect, involution, self-map, and Poincaré-isometry lemmas
  (`one_sub_norm_sq_discReflection`, `discReflection_involutive`, `mapsTo_discReflection_unitDisc`,
  `hyperbolicDist_discReflection`).
* `Papers.arxiv_2410_02257.ellipseDomain`, `Papers.arxiv_2410_02257.eggDomain` — the open
  ellipse `{z : ℂ | 4 * z.re ^ 2 + 9 * z.im ^ 2 < 1}` and its Möbius image
  `discReflection (1 / 2) '' D`, vanishing of the Euclidean integral on the ellipse
  (`integral_ellipseDomain_id`), the exact 2D Jacobian change-of-variables identity
  (`integral_eggDomain_discReflection_half`), strict positivity of the real part
  (`eggDomain_integral_re_pos`, `eggDomain_integral_ne_zero`), and the discrepancy proof
  (`eggDomain_integral_re_lt_three_tenths`, `three_tenths_lt_paper_eggDomain_formula`,
  `eggDomain_integral_ne_paper_formula`).
* `Papers.arxiv_2410_02257.twoPointDiscPotential`,
  `Papers.arxiv_2410_02257.wirtingerDeriv`, `Papers.arxiv_2410_02257.twoPointDenom`,
  `Papers.arxiv_2410_02257.twoPointCritIn`, `Papers.arxiv_2410_02257.twoPointCritOut` — the
  two-point conformal potential on the unit disc, its Wirtinger derivative
  (`wirtingerDeriv_twoPointDiscPotential`), disproof of the spurious root `z₀ = 0` and removable
  singularity analysis (`twoPointDiscPotential_zero_not_stationary_of_add_ne_zero`,
  `twoPointClearedNumerator_zero`, `tendsto_twoPointQuotient_zero`), norms and inverse-pair
  relation of the quadratic roots (`norm_twoPointCritIn_lt_one`, `one_lt_norm_twoPointCritOut`,
  `norm_twoPointCritIn_mul_twoPointCritOut`), vanishing and uniqueness of the stationary point
  (`fderiv_twoPointDiscPotential_twoPointCritIn`, `fderiv_twoPointDiscPotential_eq_zero_iff`,
  `fderiv_twoPointDiscPotential_eq_zero_iff_of_add_eq_zero`), and the Poincaré geodesic midpoint
  property (`hyperbolicDist_left_twoPointCritIn`, `hyperbolicDist_twoPointCritIn_right`).
* `Papers.arxiv_2410_02257.threePointDiscPotential`,
  `Papers.arxiv_2410_02257.threePointExampleRadicand`,
  `Papers.arxiv_2410_02257.threePointExampleCoord`,
  `Papers.arxiv_2410_02257.threePointExampleBarycenter` — the closed-form Cardano coordinate `t`
  solving `t ^ 3 - 4 * t ^ 2 + 7 * t - 1 = 0` (`threePointExampleCoord_cubic`), enclosure
  `0.156 < t < 0.157` (`threePointExampleCoord_bounds`), and unique stationarity of `(1 + I) * t`
  for the three-point conformal potential of `{1 / 2, I / 2, 0}` on the open unit disc
  (`discReflection_threePointExampleBarycenter_sum`,
  `fderiv_threePointDiscPotential_threePointExampleBarycenter`,
  `fderiv_threePointDiscPotential_eq_zero_iff`).

## Source correspondence

* `\ref{Mobius_disc}` (Section 1): `discReflection`, `discMoebius`,
  `one_sub_norm_sq_discReflection`, `discReflection_involutive`, `mapsTo_discReflection_unitDisc`.
* Section 6, first example (ellipse and egg-shaped domain): `ellipseDomain`, `eggDomain`,
  `integral_ellipseDomain_id`, `integral_eggDomain_discReflection_half`,
  `eggDomain_integral_re_pos`, `eggDomain_integral_ne_zero`.
* Section 6, second example (two-point disc potential and geodesic midpoint):
  `twoPointDiscPotential`, `wirtingerDeriv`, `twoPointDenom`, `twoPointCritIn`, `twoPointCritOut`,
  `norm_twoPointCritIn_lt_one`, `one_lt_norm_twoPointCritOut`,
  `norm_twoPointCritIn_mul_twoPointCritOut`, `discReflection_twoPointCritIn_add_eq_zero`,
  `fderiv_twoPointDiscPotential_twoPointCritIn`, `fderiv_twoPointDiscPotential_eq_zero_iff`,
  `fderiv_twoPointDiscPotential_eq_zero_iff_of_add_eq_zero`, `hyperbolicDist_left_twoPointCritIn`,
  `hyperbolicDist_twoPointCritIn_right`.
* Section 6, third example (three-point closed-form conformal barycenter):
  `threePointDiscPotential`, `threePointExampleRadicand`, `threePointExampleCoord`,
  `threePointExampleBarycenter`, `threePointExampleCoord_cubic`, `threePointExampleCoord_bounds`,
  `discReflection_threePointExampleBarycenter_sum`,
  `fderiv_threePointDiscPotential_threePointExampleBarycenter`,
  `fderiv_threePointDiscPotential_eq_zero_iff`.

## Formalization notes

* In the first example of Section 6 (`arXiv:2410.02257`), the Jacobian identity
  `∫_{D₁} h_{1/2}(z) dλ(z) = ∫_D w (1 - 1/4)^2 / |1 - w/2|^4 dλ(w)` and the qualitative conclusion
  that this integral is nonzero hold (`eggDomain_integral_re_pos`), while the closed-form value
  `3 π (4426 √139 - 281475 artanh(2/√139)) / 111200 ≈ 0.336214` exceeds `3 / 10` whereas the true
  integral has real part strictly less than `3 / 10` (`eggDomain_integral_ne_paper_formula`).
* In the second example of Section 6 (`arXiv:2410.02257`), rewriting `g_z = 0` as
  `(2 / (-1 + |z|^2) + 1 / (1 - z conj z₁) + 1 / (1 - z conj z₂)) / z = 0` multiplies `g_z` by
  `-2 z` in the numerator before dividing by `z`; the numerator vanishes identically at `z = 0`
  (`twoPointClearedNumerator_zero`), but the quotient has removable-singularity limit
  `conj (z₁ + z₂)` as `z → 0` (`tendsto_twoPointQuotient_zero`). Whenever `z₁ + z₂ ≠ 0`, `z₀ = 0`
  is not a stationary point (`twoPointDiscPotential_zero_not_stationary_of_add_ne_zero`) and
  `twoPointCritIn z₁ z₂` is the unique stationary point in `ball 0 1`
  (`fderiv_twoPointDiscPotential_eq_zero_iff`); when `z₁ + z₂ = 0`, `z = 0` is the unique
  stationary point (`fderiv_twoPointDiscPotential_eq_zero_iff_of_add_eq_zero`).
-/

public section

namespace Papers.arxiv_2410_02257

open Complex MeasureTheory Metric Set

/-! ### Planar unit-disc Möbius reflections and automorphisms -/

/-- The involutive Möbius reflection `z ↦ (a - z) / (1 - conj a * z)` exchanging `0` and `a` on
the open unit disc of `ℂ`. -/
noncomputable def discReflection (a z : ℂ) : ℂ :=
  (a - z) / (1 - starRingEnd ℂ a * z)

/-- The orientation-preserving Möbius transformation
`z ↦ exp (θ * I) * ((a - z) / (1 - conj a * z))` of the complex unit disc. -/
noncomputable def discMoebius (θ : ℝ) (a z : ℂ) : ℂ :=
  Complex.exp (θ * Complex.I) * ((a - z) / (1 - starRingEnd ℂ a * z))

theorem discReflection_def (a z : ℂ) :
    discReflection a z = (a - z) / (1 - starRingEnd ℂ a * z) := by rfl

theorem discMoebius_def (θ : ℝ) (a z : ℂ) :
    discMoebius θ a z = Complex.exp (θ * Complex.I) * ((a - z) / (1 - starRingEnd ℂ a * z)) := by
  rfl

@[simp] theorem discMoebius_zero_angle (a z : ℂ) : discMoebius 0 a z = discReflection a z := by
  simp [discMoebius_def, discReflection_def]

@[simp] theorem discReflection_zero_left (z : ℂ) : discReflection 0 z = -z := by
  simp [discReflection_def]

@[simp] theorem discReflection_zero_right (a : ℂ) : discReflection a 0 = a := by
  simp [discReflection_def]

@[simp] theorem discReflection_self (a : ℂ) : discReflection a a = 0 := by
  simp [discReflection_def]

/-- Norm-defect identity for `discReflection`: whenever `1 - conj a * z ≠ 0`,
`1 - ‖discReflection a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2`. -/
theorem one_sub_norm_sq_discReflection {a z : ℂ} (h : 1 - starRingEnd ℂ a * z ≠ 0) :
    1 - ‖discReflection a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  have hden : ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a
  rw [discReflection_def, norm_div, div_pow, one_sub_div hden, norm_sub_rev a z]
  congr 1
  linarith

/-- On the open unit disc, `discReflection a` is an involution. -/
theorem discReflection_involutive {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discReflection a (discReflection a z) = z := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha
  have hden' : 1 - z * starRingEnd ℂ a ≠ 0 := by simpa [mul_comm] using hden
  have ha_ne : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha.le ha
  rw [discReflection_def, discReflection_def]
  have hnum : a - (a - z) / (1 - starRingEnd ℂ a * z) =
      z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    field_simp [hden, hden']; ring
  have hsub : 1 - starRingEnd ℂ a * ((a - z) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    field_simp [hden, hden']; ring
  rw [hnum, hsub, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ z ha_ne]

/-- For `‖a‖ < 1`, `discReflection a` maps the open unit disc into itself. -/
theorem mapsTo_discReflection_unitDisc {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (discReflection a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha
  have hpos : 0 < 1 - ‖discReflection a z‖ ^ 2 := by
    rw [one_sub_norm_sq_discReflection hden]
    exact div_pos (mul_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz)) (pow_pos (norm_pos_iff.mpr hden) 2)
  nlinarith [norm_nonneg (discReflection a z)]

/-- For `‖a‖ < 1`, `discReflection a` preserves the Poincaré hyperbolic distance on the open unit
disc. -/
theorem hyperbolicDist_discReflection {a z w : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    TauCeti.hyperbolicDist (discReflection a z) (discReflection a w) =
      TauCeti.hyperbolicDist z w := by
  have hneg (p : ℂ) : discReflection a p = (-1 : ℂ) * ((p - a) / (1 - starRingEnd ℂ a * p)) := by
    rw [discReflection_def]; ring
  rw [hneg z, hneg w, TauCeti.hyperbolicDist_def,
    TauCeti.pseudoHyperbolicExpr_const_mul (by norm_num : ‖(-1 : ℂ)‖ = 1),
    ← TauCeti.hyperbolicDist_def]
  exact TauCeti.hyperbolicDist_unitDiscMoebius (Complex.UnitDisc.mk a ha)
    (Complex.UnitDisc.mk z hz) (Complex.UnitDisc.mk w hw)

private lemma hasDerivAt_discReflection {a z : ℂ} (h : 1 - starRingEnd ℂ a * z ≠ 0) :
    HasDerivAt (discReflection a)
      (-(1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have hn : HasDerivAt (fun w : ℂ ↦ a - w) (-1) z := by simpa using (hasDerivAt_id z).const_sub a
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) (-(starRingEnd ℂ a)) z := by
    simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub 1
  have hq : HasDerivAt (discReflection a)
      ((-1 * (1 - starRingEnd ℂ a * z) - (a - z) * -(starRingEnd ℂ a)) /
        (1 - starRingEnd ℂ a * z) ^ 2) z := hn.div hd h
  have hval : -(1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2 =
      (-1 * (1 - starRingEnd ℂ a * z) - (a - z) * -(starRingEnd ℂ a)) /
        (1 - starRingEnd ℂ a * z) ^ 2 := by
    congr 1; ring
  exact hval ▸ hq

/-! ### First example: ellipse and egg-shaped Möbius image -/

/-- The open ellipse `{z : ℂ | 4 * z.re ^ 2 + 9 * z.im ^ 2 < 1}` with semi-axes `1 / 2` and
`1 / 3`. -/
def ellipseDomain : Set ℂ := {z : ℂ | 4 * z.re ^ 2 + 9 * z.im ^ 2 < 1}

/-- The egg-shaped domain `discReflection (1 / 2) '' ellipseDomain` inside the open unit disc. -/
noncomputable def eggDomain : Set ℂ := discReflection (1 / 2 : ℂ) '' ellipseDomain

theorem ellipseDomain_def : ellipseDomain = {z : ℂ | 4 * z.re ^ 2 + 9 * z.im ^ 2 < 1} := by rfl

@[simp] theorem mem_ellipseDomain {z : ℂ} : z ∈ ellipseDomain ↔ 4 * z.re ^ 2 + 9 * z.im ^ 2 < 1 :=
  Iff.rfl

theorem eggDomain_def : eggDomain = discReflection (1 / 2 : ℂ) '' ellipseDomain := by rfl

@[simp] theorem mem_eggDomain {z : ℂ} :
    z ∈ eggDomain ↔ ∃ w ∈ ellipseDomain, discReflection (1 / 2 : ℂ) w = z := Iff.rfl

/-- Every point of `ellipseDomain` lies in the open unit disc. -/
theorem ellipseDomain_subset_unitDisc : ellipseDomain ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  rw [mem_ellipseDomain] at hz
  rw [mem_ball_zero_iff]
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z, sq_nonneg z.re, sq_nonneg z.im]

private lemma norm_half_lt_one : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num

/-- The egg-shaped image `eggDomain` is contained in the open unit disc. -/
theorem eggDomain_subset_unitDisc : eggDomain ⊆ ball (0 : ℂ) 1 := by
  rw [eggDomain_def]
  exact ((mapsTo_discReflection_unitDisc norm_half_lt_one).mono_left
    ellipseDomain_subset_unitDisc).image_subset

/-- The ellipse `ellipseDomain` is an open subset of `ℂ`. -/
theorem isOpen_ellipseDomain : IsOpen ellipseDomain :=
  isOpen_lt (by fun_prop) continuous_const

/-- The ellipse `ellipseDomain` is symmetric under negation `z ↦ -z`. -/
theorem neg_mem_ellipseDomain (z : ℂ) : z ∈ ellipseDomain ↔ -z ∈ ellipseDomain := by
  simp [mem_ellipseDomain]

private lemma preimage_neg_ellipseDomain : Neg.neg ⁻¹' ellipseDomain = ellipseDomain :=
  Set.ext fun z ↦ (neg_mem_ellipseDomain z).symm

/-- The identity function `z ↦ z` is Bochner-integrable on `ellipseDomain` with respect to planar
Lebesgue measure. -/
theorem integrableOn_id_ellipseDomain : IntegrableOn (fun z : ℂ ↦ z) ellipseDomain volume :=
  (continuousOn_id.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    (ellipseDomain_subset_unitDisc.trans ball_subset_closedBall)

/-- The Euclidean (Lebesgue) integral of `z` over `ellipseDomain` vanishes, so `0` is the Lebesgue
barycenter of `ellipseDomain`. -/
theorem integral_ellipseDomain_id : ∫ z in ellipseDomain, z ∂volume = 0 := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℂ)
  have hpre := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℂ).measurableEmbedding
    (fun z : ℂ ↦ z) ellipseDomain
  change ∫ x in Neg.neg ⁻¹' ellipseDomain, -x ∂volume = ∫ y in ellipseDomain, y ∂volume at hpre
  rw [preimage_neg_ellipseDomain, integral_neg] at hpre
  exact CharZero.eq_neg_self_iff.mp hpre.symm

/-- The reflection `discReflection (1 / 2)` is Bochner-integrable on `eggDomain` with respect to
planar Lebesgue measure. -/
theorem integrableOn_discReflection_half_eggDomain :
    IntegrableOn (discReflection (1 / 2 : ℂ)) eggDomain volume := by
  have hcont : ContinuousOn (discReflection (1 / 2 : ℂ)) (closedBall (0 : ℂ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) norm_half_lt_one
  exact (hcont.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    (eggDomain_subset_unitDisc.trans ball_subset_closedBall)

private lemma discReflection_half_diff_and_inj :
    (∀ w ∈ ellipseDomain, DifferentiableAt ℂ (discReflection (1 / 2 : ℂ)) w) ∧
      InjOn (discReflection (1 / 2 : ℂ)) ellipseDomain := by
  refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_⟩
  · exact (hasDerivAt_discReflection
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hw)).le
        norm_half_lt_one)).differentiableAt
  · have h₁ : ‖w₁‖ < 1 := mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hw₁)
    have h₂ : ‖w₂‖ < 1 := mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hw₂)
    have := congrArg (discReflection (1 / 2 : ℂ)) heq
    rwa [discReflection_involutive norm_half_lt_one h₁,
      discReflection_involutive norm_half_lt_one h₂] at this

private lemma norm_deriv_sq_smul_discReflection_half {w : ℂ} (hw : w ∈ ellipseDomain) :
    ‖deriv (discReflection (1 / 2 : ℂ)) w‖ ^ 2 •
      discReflection (1 / 2 : ℂ) (discReflection (1 / 2 : ℂ) w) =
      w * (((1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4 : ℝ) : ℂ) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hw)
  have hden : 1 - starRingEnd ℂ (1 / 2 : ℂ) * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le norm_half_lt_one
  have hch : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
  rw [discReflection_involutive norm_half_lt_one hw1, (hasDerivAt_discReflection hden).deriv, hch]
  have h1 : -((1 : ℂ) - 1 / 2 * (1 / 2)) / (1 - 1 / 2 * w) ^ 2 =
      -(3 / 4 : ℂ) / (1 - w / 2) ^ 2 := by ring
  have hnorm : ‖-(3 / 4 : ℂ) / (1 - w / 2) ^ 2‖ ^ 2 =
      (1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4 := by
    rw [norm_div, norm_neg, norm_pow, div_pow]; norm_num; ring
  rw [h1, hnorm, Complex.real_smul, mul_comm]

/-- Exact 2D Jacobian change-of-variables identity for the Lebesgue integral of
`discReflection (1 / 2)` over `eggDomain = discReflection (1 / 2) '' ellipseDomain`. -/
theorem integral_eggDomain_discReflection_half :
    ∫ z in eggDomain, discReflection (1 / 2 : ℂ) z ∂volume =
      ∫ w in ellipseDomain,
        w * (((1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4 : ℝ) : ℂ) ∂volume := by
  obtain ⟨hdiff, hinj⟩ := discReflection_half_diff_and_inj
  rw [eggDomain_def, TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hdiff
    isOpen_ellipseDomain.measurableSet hinj]
  exact setIntegral_congr_fun isOpen_ellipseDomain.measurableSet fun _ hw ↦
    norm_deriv_sq_smul_discReflection_half hw

private noncomputable def eggPullbackRe (w : ℂ) : ℝ :=
  w.re * ((1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4)

private noncomputable def eggSymmIntegrand (w : ℂ) : ℝ :=
  (1 / 2 : ℝ) * (eggPullbackRe w + eggPullbackRe (-w))

private lemma one_sub_div_two_ne_zero_of_mem_ellipse {w : ℂ} (hw : w ∈ ellipseDomain) :
    1 - w / 2 ≠ 0 ∧ 1 + w / 2 ≠ 0 := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (ellipseDomain_subset_unitDisc hw)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : w = 2 := by linear_combination -2 * h
    rw [this] at hw1; norm_num at hw1
  · have : w = -2 := by linear_combination 2 * h
    rw [this] at hw1; norm_num at hw1

private lemma integrableOn_eggPullbackRe_and_symm :
    IntegrableOn eggPullbackRe ellipseDomain volume ∧
      IntegrableOn (fun w ↦ eggPullbackRe (-w)) ellipseDomain volume ∧
      IntegrableOn eggSymmIntegrand ellipseDomain volume := by
  have hcont : ContinuousOn eggPullbackRe (closedBall (0 : ℂ) (1 / 2)) := by
    refine ContinuousOn.mul Complex.continuous_re.continuousOn
      (ContinuousOn.div continuousOn_const (by fun_prop) fun w hw ↦ ?_)
    rw [mem_closedBall_zero_iff] at hw
    refine pow_ne_zero 4 (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
    have hw2 : w = 2 := by linear_combination -2 * h0
    rw [hw2] at hw; norm_num at hw
  have hint1 : IntegrableOn eggPullbackRe ellipseDomain volume := by
    refine (hcont.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) (1 / 2))).mono_set fun w hw ↦ ?_
    rw [mem_ellipseDomain] at hw; rw [mem_closedBall_zero_iff]
    have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg w, sq_nonneg w.re, sq_nonneg w.im]
  have hint2 : IntegrableOn (fun w ↦ eggPullbackRe (-w)) ellipseDomain volume := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℂ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℂ).measurableEmbedding).mpr hint1
    change IntegrableOn (fun w ↦ eggPullbackRe (-w)) (Neg.neg ⁻¹' ellipseDomain) volume at h
    rwa [preimage_neg_ellipseDomain] at h
  exact ⟨hint1, hint2, (hint1.add hint2).const_mul (1 / 2 : ℝ)⟩

private lemma eggDomain_integral_re_eq_symmetrized :
    (∫ z in eggDomain, discReflection (1 / 2 : ℂ) z ∂volume).re =
      ∫ w in ellipseDomain, eggSymmIntegrand w ∂volume := by
  obtain ⟨hdiff, hinj⟩ := discReflection_half_diff_and_inj
  have hint_c : IntegrableOn
      (fun w : ℂ ↦ w * (((1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4 : ℝ) : ℂ))
      ellipseDomain volume :=
    ((TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hdiff
      isOpen_ellipseDomain.measurableSet hinj (discReflection (1 / 2 : ℂ))).mp
        integrableOn_discReflection_half_eggDomain).congr_fun
      (fun _ hw ↦ norm_deriv_sq_smul_discReflection_half hw) isOpen_ellipseDomain.measurableSet
  rw [integral_eggDomain_discReflection_half, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hint_c,
    show ∫ w in ellipseDomain,
        Complex.reCLM (w * (((1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4 : ℝ) : ℂ)) ∂volume =
        ∫ w in ellipseDomain, eggPullbackRe w ∂volume from
      setIntegral_congr_fun isOpen_ellipseDomain.measurableSet fun _ _ ↦ by
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, eggPullbackRe]]
  have hneg_eq := (Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding eggPullbackRe ellipseDomain
  change ∫ x in Neg.neg ⁻¹' ellipseDomain, eggPullbackRe (-x) ∂volume =
    ∫ y in ellipseDomain, eggPullbackRe y ∂volume at hneg_eq
  rw [preimage_neg_ellipseDomain] at hneg_eq
  obtain ⟨hint1, hint2, _⟩ := integrableOn_eggPullbackRe_and_symm
  unfold eggSymmIntegrand; rw [integral_const_mul, integral_add hint1 hint2, hneg_eq]; ring

private lemma eggPullbackRe_add_neg (w : ℂ) (h1 : 1 - w / 2 ≠ 0) (h2 : 1 + w / 2 ≠ 0) :
    eggPullbackRe w + eggPullbackRe (-w) =
      (9 / 8 : ℝ) * w.re ^ 2 * (‖1 + w / 2‖ ^ 2 + ‖1 - w / 2‖ ^ 2) /
        (‖1 - w / 2‖ ^ 4 * ‖1 + w / 2‖ ^ 4) := by
  have hd1 : ‖1 - w / 2‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr h1)
  have hd2 : ‖1 + w / 2‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr h2)
  have hdiff : ‖1 + w / 2‖ ^ 2 - ‖1 - w / 2‖ ^ 2 = 2 * w.re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
      Complex.one_im]
    ring
  have hdiff4 : ‖1 + w / 2‖ ^ 4 - ‖1 - w / 2‖ ^ 4 =
      2 * w.re * (‖1 + w / 2‖ ^ 2 + ‖1 - w / 2‖ ^ 2) := by
    linear_combination (‖1 + w / 2‖ ^ 2 + ‖1 - w / 2‖ ^ 2) * hdiff
  unfold eggPullbackRe
  have hneg : 1 - -w / 2 = 1 + w / 2 := by ring
  rw [Complex.neg_re, hneg, ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hd1 hd2]
  congr 1
  linear_combination (9 / 16 : ℝ) * w.re * hdiff4

/-- The real part of `∫ z in eggDomain, discReflection (1 / 2) z ∂volume` is strictly positive. -/
theorem eggDomain_integral_re_pos :
    0 < (∫ z in eggDomain, discReflection (1 / 2 : ℂ) z ∂volume).re := by
  rw [eggDomain_integral_re_eq_symmetrized]
  have hint := integrableOn_eggPullbackRe_and_symm.2.2
  have hnn : ∀ w ∈ ellipseDomain, 0 ≤ eggSymmIntegrand w := fun w hw ↦ by
    obtain ⟨h1, h2⟩ := one_sub_div_two_ne_zero_of_mem_ellipse hw
    rw [eggSymmIntegrand, eggPullbackRe_add_neg w h1 h2]; positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem isOpen_ellipseDomain.measurableSet hnn) hint]
  have hcont : ContinuousOn eggSymmIntegrand ellipseDomain := by
    refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
    · exact Complex.continuous_re.continuousOn.mul
        (ContinuousOn.div continuousOn_const (by fun_prop) fun w hw ↦
          pow_ne_zero 4 (norm_ne_zero_iff.mpr (one_sub_div_two_ne_zero_of_mem_ellipse hw).1))
    · refine ContinuousOn.mul (by fun_prop)
        (ContinuousOn.div continuousOn_const (by fun_prop) fun w hw ↦ ?_)
      rw [show (1 : ℂ) - -w / 2 = 1 + w / 2 by ring]
      exact pow_ne_zero 4 (norm_ne_zero_iff.mpr (one_sub_div_two_ne_zero_of_mem_ellipse hw).2)
  have hopen : IsOpen (Function.support eggSymmIntegrand ∩ ellipseDomain) := by
    rw [Set.inter_comm]
    exact hcont.isOpen_inter_preimage isOpen_ellipseDomain (isOpen_compl_singleton (x := (0 : ℝ)))
  refine hopen.measure_pos volume ⟨(1 / 4 : ℂ), ?_, by simp [mem_ellipseDomain]; norm_num⟩
  rw [Function.mem_support]
  have hmem : (1 / 4 : ℂ) ∈ ellipseDomain := by simp [mem_ellipseDomain]; norm_num
  obtain ⟨h1, h2⟩ := one_sub_div_two_ne_zero_of_mem_ellipse hmem
  rw [eggSymmIntegrand, eggPullbackRe_add_neg (1 / 4 : ℂ) h1 h2,
    show ((1 / 4 : ℂ)).re = 1 / 4 by norm_num]
  have hd1 : 0 < ‖(1 : ℂ) - (1 / 4 : ℂ) / 2‖ := norm_pos_iff.mpr h1
  have hd2 : 0 < ‖(1 : ℂ) + (1 / 4 : ℂ) / 2‖ := norm_pos_iff.mpr h2
  positivity

/-- Because `∫ z in eggDomain, discReflection (1 / 2) z ∂volume` has strictly positive real part,
the integral is nonzero (`1 / 2` is not the Lebesgue barycenter of `eggDomain`). -/
theorem eggDomain_integral_ne_zero :
    ∫ z in eggDomain, discReflection (1 / 2 : ℂ) z ∂volume ≠ 0 := by
  intro h
  have hpos := eggDomain_integral_re_pos
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Upper bound `< 3 / 10` on the real part of `∫ z in eggDomain, discReflection (1 / 2) z ∂volume`,
separating the true integral from the closed-form numerical expression in `arXiv:2410.02257`. -/
theorem eggDomain_integral_re_lt_three_tenths :
    (∫ z in eggDomain, discReflection (1 / 2 : ℂ) z ∂volume).re < (3 / 10 : ℝ) := by
  rw [eggDomain_integral_re_eq_symmetrized]
  have hint := integrableOn_eggPullbackRe_and_symm.2.2
  have hbound_nonneg : ∀ w ∈ ellipseDomain, 0 ≤ w.re → eggSymmIntegrand w ≤ 4 / 9 := by
    intro w hw hwre
    rw [mem_ellipseDomain] at hw
    have hwre_le : w.re ≤ 1 / 2 := by nlinarith [sq_nonneg w.im]
    have hnorm_ge : (3 / 4 : ℝ) ≤ ‖1 - w / 2‖ :=
      calc (3 / 4 : ℝ) ≤ 1 - w.re / 2 := by linarith
        _ = (1 - w / 2).re := by simp
        _ ≤ |(1 - w / 2).re| := le_abs_self _
        _ ≤ ‖1 - w / 2‖ := Complex.abs_re_le_norm _
    have hpow_ge : (3 / 4 : ℝ) ^ 4 ≤ ‖1 - w / 2‖ ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hnorm_ge 4
    have hdiv_le : (1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4 ≤ 16 / 9 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hpow_ge)]; nlinarith
    have hneg_le : eggPullbackRe (-w) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by simp; linarith) (by positivity)
    have hpos_le : eggPullbackRe w ≤ 8 / 9 :=
      calc w.re * ((1 - (1 / 4 : ℝ)) ^ 2 / ‖1 - w / 2‖ ^ 4)
        ≤ (1 / 2) * (16 / 9) := mul_le_mul hwre_le hdiv_le (by positivity) (by norm_num)
        _ = 8 / 9 := by norm_num
    unfold eggSymmIntegrand; linarith
  have hbound : ∀ w ∈ ellipseDomain, eggSymmIntegrand w ≤ 4 / 9 := fun w hw ↦ by
    rcases le_total 0 w.re with h | h
    · exact hbound_nonneg w hw h
    · rw [show eggSymmIntegrand w = eggSymmIntegrand (-w) by
        simp [eggSymmIntegrand, add_comm]]
      exact hbound_nonneg (-w) ((neg_mem_ellipseDomain w).mp hw) (by simp; linarith)
  let rect : Set ℂ :=
    Complex.measurableEquivRealProd ⁻¹' (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 3 : ℝ) (1 / 3))
  have hsub : ellipseDomain ⊆ rect := fun w hw ↦ by
    rw [mem_ellipseDomain] at hw
    simp only [rect, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc]
    exact ⟨⟨by nlinarith [sq_nonneg w.im], by nlinarith [sq_nonneg w.im]⟩,
      ⟨by nlinarith [sq_nonneg w.re], by nlinarith [sq_nonneg w.re]⟩⟩
  have hvol_rect : volume rect = ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hvol_lt : volume ellipseDomain < ⊤ :=
    (measure_mono hsub).trans_lt (by rw [hvol_rect]; exact ENNReal.ofReal_lt_top)
  have hreal_le : volume.real ellipseDomain ≤ 2 / 3 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3), ← hvol_rect]
    exact ENNReal.toReal_mono (by rw [hvol_rect]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  calc ∫ w in ellipseDomain, eggSymmIntegrand w ∂volume
    ≤ ∫ _ in ellipseDomain, (4 / 9 : ℝ) ∂volume :=
      setIntegral_mono_on hint (integrableOn_const hvol_lt.ne) isOpen_ellipseDomain.measurableSet
        hbound
    _ = volume.real ellipseDomain * (4 / 9) := by simp [mul_comm]
    _ ≤ (2 / 3) * (4 / 9) := by nlinarith
    _ < 3 / 10 := by norm_num

private lemma artanh_le_add_cube_div {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.artanh u ≤ u + u ^ 3 / (3 * (1 - u ^ 2)) := by
  have hpos_u : 0 < 1 - u ^ 2 := by nlinarith
  rw [← Real.integral_one_sub_sq_inv_eq_artanh ⟨by linarith, hu1⟩]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2)⁻¹) volume 0 u := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_)
    rw [uIcc_of_le hu0] at ht
    exact (by nlinarith [ht.1, ht.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 1 + t ^ 2 / (1 - u ^ 2)) volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hFTC : ∫ t in (0 : ℝ)..u, (1 + t ^ 2 / (1 - u ^ 2)) = u + u ^ 3 / (3 * (1 - u ^ 2)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt (fun s : ℝ ↦ s + s ^ 3 / (3 * (1 - u ^ 2)))
        (1 + t ^ 2 / (1 - u ^ 2)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / (3 * (1 - u ^ 2)))
          (3 * t ^ 2 / (3 * (1 - u ^ 2))) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (3 * (1 - u ^ 2))
      have hsum := h1.add h2
      have hval : 1 + t ^ 2 / (1 - u ^ 2) = 1 + 3 * t ^ 2 / (3 * (1 - u ^ 2)) := by
        congr 1; field_simp [hpos_u.ne']
      exact hval ▸ hsum
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]; ring
  rw [← hFTC]
  refine intervalIntegral.integral_mono_on hu0 hint1 hint2 fun t ht ↦ ?_
  have ht_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [show (1 - t ^ 2)⁻¹ = 1 + t ^ 2 / (1 - t ^ 2) by field_simp [ht_pos.ne']; ring]
  have hdiv : t ^ 2 / (1 - t ^ 2) ≤ t ^ 2 / (1 - u ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg t) hpos_u (by nlinarith [ht.1, ht.2])
  linarith

/-- The closed-form value displayed in `arXiv:2410.02257` for the egg-domain integral strictly
exceeds `3 / 10`. -/
theorem three_tenths_lt_paper_eggDomain_formula :
    (3 / 10 : ℝ) <
      3 * Real.pi * (4426 * Real.sqrt 139 - 281475 * Real.artanh (2 / Real.sqrt 139)) / 111200 := by
  set s := Real.sqrt 139
  have hs_sq : s ^ 2 = 139 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : s < 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hu1 : 2 / s < 1 := (div_lt_one hs_pos).mpr <| by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hart := artanh_le_add_cube_div (by positivity : 0 ≤ 2 / s) hu1
  have hrhs : 2 / s + (2 / s) ^ 3 / (3 * (1 - (2 / s) ^ 2)) = 818 / (405 * s) := by
    rw [show 1 - (2 / s) ^ 2 = 135 / 139 by rw [div_pow, hs_sq]; norm_num]
    field_simp [hs_pos.ne']; nlinarith [hs_sq]
  rw [hrhs] at hart
  have h1 : 46704 / s ≤ 4426 * s - 281475 * (818 / (405 * s)) := by
    field_simp [hs_pos.ne']; nlinarith [hs_sq]
  have h2 : (3892 : ℝ) < 46704 / s := by rw [lt_div_iff₀ hs_pos]; linarith
  nlinarith [Real.pi_gt_three]

/-- Disproof of the numerical closed form in the first example of Section 6 (`arXiv:2410.02257`):
`∫ z in eggDomain, discReflection (1 / 2) z ∂volume` does not equal the displayed real formula. -/
theorem eggDomain_integral_ne_paper_formula :
    (∫ z in eggDomain, discReflection (1 / 2 : ℂ) z ∂volume) ≠
      ((3 * Real.pi *
        (4426 * Real.sqrt 139 - 281475 * Real.artanh (2 / Real.sqrt 139)) / 111200 : ℝ) : ℂ) := by
  intro heq
  have hre := congrArg Complex.re heq
  rw [Complex.ofReal_re] at hre
  linarith [eggDomain_integral_re_lt_three_tenths, three_tenths_lt_paper_eggDomain_formula]

/-! ### Second example: two-point potential, Wirtinger derivative, and geodesic midpoint -/

/-- The two-point conformal potential on the complex unit disc:
`-(1 / 2) * (log ((1 - ‖z‖ ^ 2)(1 - ‖z₁‖ ^ 2) / ‖1 - z * conj z₁‖ ^ 2) +
  log ((1 - ‖z‖ ^ 2)(1 - ‖z₂‖ ^ 2) / ‖1 - z * conj z₂‖ ^ 2))`. -/
noncomputable def twoPointDiscPotential (z₁ z₂ z : ℂ) : ℝ :=
  -(1 / 2 : ℝ) *
    (Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₁‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₁‖ ^ 2) +
      Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₂‖ ^ 2))

/-- The Wirtinger `∂ / ∂z` operator `(1 / 2) * (∂_x f - I * ∂_y f)` of a real-valued function on
`ℂ`, expressed via the real Fréchet derivative `fderiv ℝ f z` evaluated at `1` and `I`. -/
noncomputable def wirtingerDeriv (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((fderiv ℝ f z 1 : ℝ) - Complex.I * (fderiv ℝ f z Complex.I : ℝ))

theorem twoPointDiscPotential_def (z₁ z₂ z : ℂ) :
    twoPointDiscPotential z₁ z₂ z =
      -(1 / 2 : ℝ) *
        (Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₁‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₁‖ ^ 2) +
          Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₂‖ ^ 2)) := by
  rfl

theorem wirtingerDeriv_def (f : ℂ → ℝ) (z : ℂ) :
    wirtingerDeriv f z =
      (1 / 2 : ℂ) * ((fderiv ℝ f z 1 : ℝ) - Complex.I * (fderiv ℝ f z Complex.I : ℝ)) := by
  rfl

/-- The Wirtinger derivative of `f : ℂ → ℝ` at `z` vanishes if and only if the real Fréchet
derivative `fderiv ℝ f z` vanishes. -/
theorem wirtingerDeriv_eq_zero_iff_fderiv_eq_zero (f : ℂ → ℝ) (z : ℂ) :
    wirtingerDeriv f z = 0 ↔ fderiv ℝ f z = 0 := by
  rw [wirtingerDeriv_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre : (fderiv ℝ f z 1 : ℝ) = 0 := by
    have := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at this
    norm_num at this; linarith
  have him : (fderiv ℝ f z Complex.I : ℝ) = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.zero_im] at this
    norm_num at this; linarith
  ext v
  rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im],
    map_add, map_smul, map_smul, hre, him]
  simp

private noncomputable def discPotentialTerm (w z : ℂ) : ℝ :=
  -Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - z * starRingEnd ℂ w‖ ^ 2)

private lemma one_sub_mul_conj_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - z * starRingEnd ℂ w ≠ 0 := by
  rw [mul_comm]
  exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz hw

private lemma ofReal_norm_sq_eq_mul_conj (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma differentiableAt_and_wirtingerDeriv_term {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (discPotentialTerm w) z ∧
      wirtingerDeriv (discPotentialTerm w) z =
        starRingEnd ℂ z / (1 - (‖z‖ : ℂ) ^ 2) - starRingEnd ℂ w / (1 - z * starRingEnd ℂ w) := by
  rw [mem_ball_zero_iff] at hw hz
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  have hw_pos : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  have hden_ne : 1 - z * starRingEnd ℂ w ≠ 0 := one_sub_mul_conj_ne_zero hw hz.le
  have hden_pos : 0 < ‖1 - z * starRingEnd ℂ w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hre : HasFDerivAt Complex.reCLM Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.imCLM Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hn_fd := ((hre.mul hre).add (him.mul him)).const_sub 1
  have huRe_fd := ((hre.const_mul w.re).const_sub 1).sub (him.const_mul w.im)
  have huIm_fd := (hre.const_mul w.im).sub (him.const_mul w.re)
  have hd_fd := (huRe_fd.mul huRe_fd).add (huIm_fd.mul huIm_fd)
  let hnF : ℂ → ℝ :=
    fun ζ ↦ 1 - (⇑Complex.reCLM * ⇑Complex.reCLM + ⇑Complex.imCLM * ⇑Complex.imCLM) ζ
  let hdF : ℂ → ℝ :=
    (((fun x ↦ 1 - w.re * Complex.reCLM x) - fun y ↦ w.im * Complex.imCLM y) *
      ((fun x ↦ 1 - w.re * Complex.reCLM x) - fun y ↦ w.im * Complex.imCLM y) +
    ((fun y ↦ w.im * Complex.reCLM y) - fun y ↦ w.re * Complex.imCLM y) *
      ((fun y ↦ w.im * Complex.reCLM y) - fun y ↦ w.re * Complex.imCLM y))
  have hn_eq : ∀ ζ : ℂ, 1 - ‖ζ‖ ^ 2 = hnF ζ := fun ζ ↦ by
    simp [hnF, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hd_eq : ∀ ζ : ℂ, ‖1 - ζ * starRingEnd ℂ w‖ ^ 2 = hdF ζ := fun ζ ↦ by
    simp only [hdF, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have hn_pos' : hnF z ≠ 0 := by rw [← hn_eq z]; exact hz_pos.ne'
  have hd_pos' : hdF z ≠ 0 := by rw [← hd_eq z]; exact hden_pos.ne'
  have hterm_eq : discPotentialTerm w =ᶠ[nhds z] fun ζ ↦
      -(Real.log (hnF ζ) + Real.log (1 - ‖w‖ ^ 2) - Real.log (hdF ζ)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have hζ_pos : 0 < 1 - ‖ζ‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hζ
    have hζ_den : 0 < ‖1 - ζ * starRingEnd ℂ w‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (one_sub_mul_conj_ne_zero hw hζ.le))
    unfold discPotentialTerm
    rw [Real.log_div (mul_pos hζ_pos hw_pos).ne' hζ_den.ne',
      Real.log_mul hζ_pos.ne' hw_pos.ne', hn_eq ζ, hd_eq ζ]
  have hfull_fd := ((((hn_fd.log hn_pos').add_const (Real.log (1 - ‖w‖ ^ 2))).sub
    (hd_fd.log hd_pos')).neg).congr_of_eventuallyEq hterm_eq
  refine ⟨hfull_fd.differentiableAt, ?_⟩
  have hn_eq' := hn_eq z; have hd_eq' := hd_eq z; dsimp only [hnF, hdF] at hn_eq' hd_eq'
  rw [wirtingerDeriv_def, hfull_fd.fderiv, ← hn_eq', ← hd_eq']
  simp only [neg_apply, sub_apply, add_apply, smul_apply, Pi.sub_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  have hrew1 : starRingEnd ℂ z / (1 - (‖z‖ : ℂ) ^ 2) =
      ((1 - ‖z‖ ^ 2)⁻¹ : ℝ) * starRingEnd ℂ z := by
    rw [div_eq_mul_inv, mul_comm]; push_cast; rfl
  have hrew2 : starRingEnd ℂ w / (1 - z * starRingEnd ℂ w) =
      starRingEnd ℂ w * starRingEnd ℂ (1 - z * starRingEnd ℂ w) *
        ((‖1 - z * starRingEnd ℂ w‖ ^ 2)⁻¹ : ℝ) := by
    have hmul : (1 - z * starRingEnd ℂ w) * starRingEnd ℂ (1 - z * starRingEnd ℂ w) =
        ((‖1 - z * starRingEnd ℂ w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hinv : ((‖1 - z * starRingEnd ℂ w‖ ^ 2 : ℝ) : ℂ) *
        (((‖1 - z * starRingEnd ℂ w‖ ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hden_pos.ne', Complex.ofReal_one]
    rw [div_eq_iff hden_ne]
    linear_combination -starRingEnd ℂ w * hinv -
      starRingEnd ℂ w * (((‖1 - z * starRingEnd ℂ w‖ ^ 2)⁻¹ : ℝ) : ℂ) * hmul
  rw [hrew1, hrew2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im] <;> ring

private lemma conj_discReflection_div_one_sub_norm_sq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    starRingEnd ℂ z / (1 - (‖z‖ : ℂ) ^ 2) - starRingEnd ℂ w / (1 - z * starRingEnd ℂ w) =
      starRingEnd ℂ (discReflection z w) / (1 - (‖z‖ : ℂ) ^ 2) := by
  have hnorm := ofReal_norm_sq_eq_mul_conj z
  have hz1 : (1 : ℂ) - z * starRingEnd ℂ z ≠ 0 := by
    rw [← hnorm]; exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz).ne'
  have hz1' : (1 : ℂ) - starRingEnd ℂ z * z ≠ 0 := by simpa [mul_comm] using hz1
  have hden : 1 - z * starRingEnd ℂ w ≠ 0 := one_sub_mul_conj_ne_zero hw hz.le
  rw [discReflection_def, map_div₀, map_sub, show starRingEnd ℂ (1 - starRingEnd ℂ z * w) =
    1 - z * starRingEnd ℂ w by simp, hnorm]
  field_simp [hz1, hz1', hden]; ring

/-- The two-point potential `twoPointDiscPotential z₁ z₂` is `ℝ`-differentiable on the open unit
disc whenever `z₁, z₂ ∈ ball 0 1`. -/
theorem differentiableAt_twoPointDiscPotential {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (twoPointDiscPotential z₁ z₂) z := by
  rw [show twoPointDiscPotential z₁ z₂ =
    fun ζ ↦ (1 / 2 : ℝ) * (discPotentialTerm z₁ ζ + discPotentialTerm z₂ ζ) by
      ext ζ; simp only [twoPointDiscPotential_def, discPotentialTerm]; ring]
  exact ((differentiableAt_and_wirtingerDeriv_term hz₁ hz).1.add
    (differentiableAt_and_wirtingerDeriv_term hz₂ hz).1).const_mul (1 / 2 : ℝ)

/-- Explicit formula for the Wirtinger derivative of `twoPointDiscPotential z₁ z₂` on the open unit
disc. -/
theorem wirtingerDeriv_twoPointDiscPotential {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    wirtingerDeriv (twoPointDiscPotential z₁ z₂) z =
      starRingEnd ℂ z / (1 - (‖z‖ : ℂ) ^ 2) -
        (1 / 2 : ℂ) *
          (starRingEnd ℂ z₁ / (1 - z * starRingEnd ℂ z₁) +
            starRingEnd ℂ z₂ / (1 - z * starRingEnd ℂ z₂)) := by
  obtain ⟨hd₁, hw₁⟩ := differentiableAt_and_wirtingerDeriv_term hz₁ hz
  obtain ⟨hd₂, hw₂⟩ := differentiableAt_and_wirtingerDeriv_term hz₂ hz
  have hfderiv : fderiv ℝ (twoPointDiscPotential z₁ z₂) z =
      (1 / 2 : ℝ) • (fderiv ℝ (discPotentialTerm z₁) z + fderiv ℝ (discPotentialTerm z₂) z) := by
    rw [show twoPointDiscPotential z₁ z₂ =
      fun ζ ↦ (1 / 2 : ℝ) * (discPotentialTerm z₁ ζ + discPotentialTerm z₂ ζ) by
        ext ζ; simp only [twoPointDiscPotential_def, discPotentialTerm]; ring]
    exact ((hd₁.hasFDerivAt.add hd₂.hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv
  have hlin : wirtingerDeriv (twoPointDiscPotential z₁ z₂) z =
      (1 / 2 : ℂ) * (wirtingerDeriv (discPotentialTerm z₁) z +
        wirtingerDeriv (discPotentialTerm z₂) z) := by
    simp only [wirtingerDeriv_def, hfderiv, smul_apply, add_apply, smul_eq_mul]; push_cast; ring
  rw [hlin, hw₁, hw₂]; ring

/-- Möbius-reflection form of the Wirtinger derivative of `twoPointDiscPotential z₁ z₂` on the open
unit disc. -/
theorem wirtingerDeriv_twoPointDiscPotential_eq_discReflection {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    wirtingerDeriv (twoPointDiscPotential z₁ z₂) z =
      starRingEnd ℂ (discReflection z z₁ + discReflection z z₂) / (2 * (1 - (‖z‖ : ℂ) ^ 2)) := by
  have h1 := conj_discReflection_div_one_sub_norm_sq (mem_ball_zero_iff.mp hz)
    (mem_ball_zero_iff.mp hz₁)
  have h2 := conj_discReflection_div_one_sub_norm_sq (mem_ball_zero_iff.mp hz)
    (mem_ball_zero_iff.mp hz₂)
  rw [wirtingerDeriv_twoPointDiscPotential hz₁ hz₂ hz, map_add, mul_comm (2 : ℂ), ← div_div,
    add_div, ← h1, ← h2]
  ring

/-- Disproof of the spurious root `z₀ = 0` in the second example of Section 6
(`arXiv:2410.02257`): whenever `z₁, z₂ ∈ ball 0 1` satisfy `z₁ + z₂ ≠ 0`, `0` is not a
stationary point of `twoPointDiscPotential z₁ z₂` (neither `wirtingerDeriv` nor `fderiv ℝ` vanishes
at `0`). -/
theorem twoPointDiscPotential_zero_not_stationary_of_add_ne_zero {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    wirtingerDeriv (twoPointDiscPotential z₁ z₂) 0 ≠ 0 ∧
      fderiv ℝ (twoPointDiscPotential z₁ z₂) 0 ≠ 0 := by
  have hw0 : wirtingerDeriv (twoPointDiscPotential z₁ z₂) 0 ≠ 0 := by
    rw [wirtingerDeriv_twoPointDiscPotential_eq_discReflection hz₁ hz₂ (mem_ball_self zero_lt_one)]
    simp only [discReflection_zero_left, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero,
      sub_zero, mul_one]
    intro h0
    have hconj : starRingEnd ℂ (-z₁ + -z₂) = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (by norm_num)
    have hneg : -z₁ + -z₂ = 0 := (map_eq_zero (starRingEnd ℂ)).mp hconj
    exact hadd (by linear_combination -hneg)
  exact ⟨hw0, mt (wirtingerDeriv_eq_zero_iff_fderiv_eq_zero _ _).mpr hw0⟩

private lemma twoPointQuotient_eq {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    (2 / (-1 + z * starRingEnd ℂ z) + 1 / (1 - z * starRingEnd ℂ z₁) +
      1 / (1 - z * starRingEnd ℂ z₂)) / z =
      -2 * (starRingEnd ℂ z / (1 - (‖z‖ : ℂ) ^ 2) -
        (1 / 2 : ℂ) * (starRingEnd ℂ z₁ / (1 - z * starRingEnd ℂ z₁) +
          starRingEnd ℂ z₂ / (1 - z * starRingEnd ℂ z₂))) := by
  have hz_norm := ofReal_norm_sq_eq_mul_conj z
  have hd0 : (1 : ℂ) - z * starRingEnd ℂ z ≠ 0 := by
    rw [← hz_norm]
    exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne'
  have hd0' : (-1 : ℂ) + z * starRingEnd ℂ z ≠ 0 := fun h ↦ hd0 (by linear_combination -h)
  have hd1 : 1 - z * starRingEnd ℂ z₁ ≠ 0 :=
    one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz).le
  have hd2 : 1 - z * starRingEnd ℂ z₂ ≠ 0 :=
    one_sub_mul_conj_ne_zero (mem_ball_zero_iff.mp hz₂) (mem_ball_zero_iff.mp hz).le
  rw [hz_norm]; field_simp [hz0, hd0, hd0', hd1, hd2]; ring

/-- On the punctured disc `ball 0 1 \ {0}`, the rational expression displayed in the second example
of Section 6 equals `-2 * wirtingerDeriv (twoPointDiscPotential z₁ z₂) z`, hence vanishes if and
only if `wirtingerDeriv (twoPointDiscPotential z₁ z₂) z = 0`. -/
theorem wirtingerDeriv_twoPointDiscPotential_eq_zero_iff_of_ne_zero {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    wirtingerDeriv (twoPointDiscPotential z₁ z₂) z = 0 ↔
      (2 / (-1 + z * starRingEnd ℂ z) + 1 / (1 - z * starRingEnd ℂ z₁) +
        1 / (1 - z * starRingEnd ℂ z₂)) / z = 0 := by
  rw [wirtingerDeriv_twoPointDiscPotential hz₁ hz₂ hz, twoPointQuotient_eq hz₁ hz₂ hz hz0]; simp

/-- The cleared numerator `2 / (-1 + |z|^2) + 1 / (1 - z conj z₁) + 1 / (1 - z conj z₂)` vanishes
identically at `z = 0` for all `z₁, z₂ : ℂ`. -/
theorem twoPointClearedNumerator_zero (z₁ z₂ : ℂ) :
    (2 / (-1 + (0 : ℂ) * starRingEnd ℂ 0) + 1 / (1 - (0 : ℂ) * starRingEnd ℂ z₁) +
      1 / (1 - (0 : ℂ) * starRingEnd ℂ z₂)) = 0 := by
  norm_num

/-- As `z → 0` in the punctured disc, the rational quotient
`(2 / (-1 + |z|^2) + 1 / (1 - z conj z₁) + 1 / (1 - z conj z₂)) / z` has removable-singularity
limit `conj (z₁ + z₂)`, which is nonzero whenever `z₁ + z₂ ≠ 0`. -/
theorem tendsto_twoPointQuotient_zero {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    Filter.Tendsto
      (fun z : ℂ ↦ (2 / (-1 + z * starRingEnd ℂ z) + 1 / (1 - z * starRingEnd ℂ z₁) +
        1 / (1 - z * starRingEnd ℂ z₂)) / z)
      (nhdsWithin 0 {0}ᶜ) (nhds (starRingEnd ℂ (z₁ + z₂))) := by
  let g : ℂ → ℂ := fun z ↦
    -2 * (starRingEnd ℂ z / (1 - (‖z‖ : ℂ) ^ 2) -
      (1 / 2 : ℂ) * (starRingEnd ℂ z₁ / (1 - z * starRingEnd ℂ z₁) +
        starRingEnd ℂ z₂ / (1 - z * starRingEnd ℂ z₂)))
  have hg : ContinuousAt g 0 := by
    dsimp only [g]
    refine continuousAt_const.mul ((ContinuousAt.div Complex.continuous_conj.continuousAt
      (by fun_prop) (by norm_num)).sub (continuousAt_const.mul
        ((continuousAt_const.div (by fun_prop) (by norm_num)).add
          (continuousAt_const.div (by fun_prop) (by norm_num)))))
  have hg0 : g 0 = starRingEnd ℂ (z₁ + z₂) := by simp [g]
  have heq : (fun z : ℂ ↦ (2 / (-1 + z * starRingEnd ℂ z) + 1 / (1 - z * starRingEnd ℂ z₁) +
      1 / (1 - z * starRingEnd ℂ z₂)) / z) =ᶠ[nhdsWithin 0 {0}ᶜ] g := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
      self_mem_nhdsWithin] with z hz hz0
    exact twoPointQuotient_eq hz₁ hz₂ hz hz0
  exact ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm).trans (by rw [hg0])

/-- Common denominator `(1 - ‖z₁‖ ^ 2) * conj z₂ + (1 - ‖z₂‖ ^ 2) * conj z₁` of the two quadratic
roots in the two-point conformal barycenter problem. -/
noncomputable def twoPointDenom (z₁ z₂ : ℂ) : ℂ :=
  ((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ z₂ + ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ z₁

/-- The interior critical point `ẑ` of `twoPointDiscPotential z₁ z₂` inside the open unit disc. -/
noncomputable def twoPointCritIn (z₁ z₂ : ℂ) : ℂ :=
  (((1 - ‖z₁ * z₂‖ ^ 2 -
    Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖ : ℝ)) : ℂ) /
    twoPointDenom z₁ z₂

/-- The exterior companion root `z'` inverse to `twoPointCritIn z₁ z₂` across the unit circle. -/
noncomputable def twoPointCritOut (z₁ z₂ : ℂ) : ℂ :=
  (((1 - ‖z₁ * z₂‖ ^ 2 +
    Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖ : ℝ)) : ℂ) /
    twoPointDenom z₁ z₂

theorem twoPointDenom_def (z₁ z₂ : ℂ) :
    twoPointDenom z₁ z₂ =
      ((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ z₂ +
        ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ z₁ := by rfl

theorem twoPointCritIn_def (z₁ z₂ : ℂ) :
    twoPointCritIn z₁ z₂ =
      (((1 - ‖z₁ * z₂‖ ^ 2 -
        Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖ : ℝ)) : ℂ) /
        twoPointDenom z₁ z₂ := by rfl

theorem twoPointCritOut_def (z₁ z₂ : ℂ) :
    twoPointCritOut z₁ z₂ =
      (((1 - ‖z₁ * z₂‖ ^ 2 +
        Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖ : ℝ)) : ℂ) /
        twoPointDenom z₁ z₂ := by rfl

/-- On the open unit disc, `twoPointDenom z₁ z₂ = 0` if and only if `z₁ + z₂ = 0`. -/
theorem twoPointDenom_eq_zero_iff {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    twoPointDenom z₁ z₂ = 0 ↔ z₁ + z₂ = 0 := by
  rw [mem_ball_zero_iff] at hz₁ hz₂
  have hp₁ : 0 < 1 - ‖z₁‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₁
  have hp₂ : 0 < 1 - ‖z₂‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₂
  refine ⟨fun hd ↦ ?_, fun hsum ↦ ?_⟩
  · rw [twoPointDenom_def] at hd
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hd)
    simp only [norm_mul, norm_neg, Complex.norm_conj, Complex.norm_of_nonneg hp₁.le,
      Complex.norm_of_nonneg hp₂.le] at hnorm
    have hfac_r : (‖z₁‖ - ‖z₂‖) * (1 + ‖z₁‖ * ‖z₂‖) = 0 := by linarith
    have hr_eq : ‖z₁‖ = ‖z₂‖ := sub_eq_zero.mp <|
      (mul_eq_zero.mp hfac_r).resolve_right (by positivity)
    rw [hr_eq] at hd
    have hfac : ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z₁ + z₂) = 0 := by
      rw [map_add]; linear_combination hd
    exact (map_eq_zero (starRingEnd ℂ)).mp
      ((mul_eq_zero.mp hfac).resolve_left (by exact_mod_cast hp₂.ne'))
  · have hz₂_eq : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hsum
    subst hz₂_eq
    simp [twoPointDenom_def]

private lemma twoPoint_discriminant_identity {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) :
    (1 - ‖z₁ * z₂‖ ^ 2) ^ 2 -
      (Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖) ^ 2 =
      ‖twoPointDenom z₁ z₂‖ ^ 2 := by
  have hp₁ : 0 < 1 - ‖z₁‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₁
  have hp₂ : 0 < 1 - ‖z₂‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₂
  rw [mul_pow, Real.sq_sqrt (mul_pos hp₁ hp₂).le, norm_mul, mul_pow, twoPointDenom_def]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- Whenever `z₁, z₂ ∈ ball 0 1` satisfy `z₁ + z₂ ≠ 0`, the product `ẑ * z'` has unit modulus:
`‖twoPointCritIn z₁ z₂ * twoPointCritOut z₁ z₂‖ = 1`. -/
theorem norm_twoPointCritIn_mul_twoPointCritOut {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    ‖twoPointCritIn z₁ z₂ * twoPointCritOut z₁ z₂‖ = 1 := by
  have hd_ne : twoPointDenom z₁ z₂ ≠ 0 := mt (twoPointDenom_eq_zero_iff hz₁ hz₂).mp hadd
  rw [mem_ball_zero_iff] at hz₁ hz₂
  have hdisc := twoPoint_discriminant_identity hz₁ hz₂
  have hd_pos : 0 < ‖twoPointDenom z₁ z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hprod : (1 - ‖z₁ * z₂‖ ^ 2 -
      Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖) *
      (1 - ‖z₁ * z₂‖ ^ 2 +
      Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖) =
      ‖twoPointDenom z₁ z₂‖ ^ 2 := by linarith
  rw [twoPointCritIn_def, twoPointCritOut_def, div_mul_div_comm, ← Complex.ofReal_mul, hprod,
    norm_div, Complex.norm_of_nonneg hd_pos.le, ← sq, norm_pow, div_self hd_pos.ne']

/-- Whenever `z₁, z₂ ∈ ball 0 1` satisfy `z₁ + z₂ ≠ 0`, the exterior root satisfies
`1 < ‖twoPointCritOut z₁ z₂‖`. -/
theorem one_lt_norm_twoPointCritOut {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    1 < ‖twoPointCritOut z₁ z₂‖ := by
  have hd_ne : twoPointDenom z₁ z₂ ≠ 0 := mt (twoPointDenom_eq_zero_iff hz₁ hz₂).mp hadd
  rw [mem_ball_zero_iff] at hz₁ hz₂
  have hdisc := twoPoint_discriminant_identity hz₁ hz₂
  have hp₁ : 0 < 1 - ‖z₁‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₁
  have hp₂ : 0 < 1 - ‖z₂‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz₂
  have hB_pos : 0 < Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖ :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hp₁ hp₂))
      (norm_pos_iff.mpr (one_sub_mul_conj_ne_zero hz₂ hz₁.le))
  have hA_pos : 0 < 1 - ‖z₁ * z₂‖ ^ 2 := by
    rw [norm_mul]; nlinarith [norm_nonneg z₁, norm_nonneg z₂]
  have hd_pos : 0 < ‖twoPointDenom z₁ z₂‖ := norm_pos_iff.mpr hd_ne
  have hA_gt : ‖twoPointDenom z₁ z₂‖ < 1 - ‖z₁ * z₂‖ ^ 2 := by
    nlinarith [hdisc, sq_pos_of_pos hB_pos]
  rw [twoPointCritOut_def, norm_div, Complex.norm_of_nonneg (by linarith), one_lt_div hd_pos]
  linarith

/-- Whenever `z₁, z₂ ∈ ball 0 1` satisfy `z₁ + z₂ ≠ 0`, the interior critical point lies strictly
inside the open unit disc: `‖twoPointCritIn z₁ z₂‖ < 1`. -/
theorem norm_twoPointCritIn_lt_one {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    ‖twoPointCritIn z₁ z₂‖ < 1 := by
  have hprod := norm_twoPointCritIn_mul_twoPointCritOut hz₁ hz₂ hadd
  have hout := one_lt_norm_twoPointCritOut hz₁ hz₂ hadd
  rw [norm_mul] at hprod
  nlinarith [norm_nonneg (twoPointCritIn z₁ z₂)]

/-- The interior critical point `twoPointCritIn z₁ z₂` solves the two-point conformal barycenter
equation `discReflection ẑ z₁ + discReflection ẑ z₂ = 0`. -/
theorem discReflection_twoPointCritIn_add_eq_zero {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    discReflection (twoPointCritIn z₁ z₂) z₁ +
      discReflection (twoPointCritIn z₁ z₂) z₂ = 0 := by
  have hzin : ‖twoPointCritIn z₁ z₂‖ < 1 := norm_twoPointCritIn_lt_one hz₁ hz₂ hadd
  have hd_ne : twoPointDenom z₁ z₂ ≠ 0 := mt (twoPointDenom_eq_zero_iff hz₁ hz₂).mp hadd
  have hcd_ne : starRingEnd ℂ (twoPointDenom z₁ z₂) ≠ 0 :=
    mt (map_eq_zero (starRingEnd ℂ)).mp hd_ne
  rw [mem_ball_zero_iff] at hz₁ hz₂
  have hden₁ : 1 - starRingEnd ℂ (twoPointCritIn z₁ z₂) * z₁ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₁.le hzin
  have hden₂ : 1 - starRingEnd ℂ (twoPointCritIn z₁ z₂) * z₂ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz₂.le hzin
  set A : ℝ := 1 - ‖z₁ * z₂‖ ^ 2
  set B : ℝ := Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖
  set t : ℝ := A - B
  set D : ℂ := twoPointDenom z₁ z₂
  have hquad_r : t ^ 2 - 2 * A * t + ‖D‖ ^ 2 = 0 := by
    have hdisc : A ^ 2 - B ^ 2 = ‖D‖ ^ 2 := twoPoint_discriminant_identity hz₁ hz₂
    dsimp [t]; linarith
  have hquad_c : (t : ℂ) ^ 2 - 2 * (A : ℂ) * (t : ℂ) + D * starRingEnd ℂ D = 0 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; exact_mod_cast hquad_r
  have hA_c : (A : ℂ) = 1 - z₁ * starRingEnd ℂ z₁ * (z₂ * starRingEnd ℂ z₂) := by
    dsimp [A]; rw [norm_mul, mul_pow]; push_cast
    rw [ofReal_norm_sq_eq_mul_conj, ofReal_norm_sq_eq_mul_conj]
  have hD_c : D = (1 - z₁ * starRingEnd ℂ z₁) * starRingEnd ℂ z₂ +
      (1 - z₂ * starRingEnd ℂ z₂) * starRingEnd ℂ z₁ := by
    dsimp [D]; rw [twoPointDenom_def]; push_cast
    rw [ofReal_norm_sq_eq_mul_conj, ofReal_norm_sq_eq_mul_conj]
  have hDbar_c : starRingEnd ℂ D = (1 - z₁ * starRingEnd ℂ z₁) * z₂ +
      (1 - z₂ * starRingEnd ℂ z₂) * z₁ := by
    rw [hD_c]; simp only [map_add, map_mul, map_sub, map_one, Complex.conj_conj]; ring
  have hnum_zero : ((t : ℂ) - D * z₁) * (starRingEnd ℂ D - (t : ℂ) * z₂) +
      ((t : ℂ) - D * z₂) * (starRingEnd ℂ D - (t : ℂ) * z₁) = 0 := by
    rw [show ((t : ℂ) - D * z₁) * (starRingEnd ℂ D - (t : ℂ) * z₂) +
        ((t : ℂ) - D * z₂) * (starRingEnd ℂ D - (t : ℂ) * z₁) =
        -((t : ℂ) ^ 2 - 2 * (A : ℂ) * (t : ℂ) + D * starRingEnd ℂ D) * (z₁ + z₂) by
      rw [hA_c, hDbar_c, hD_c]; ring, hquad_c, neg_zero, zero_mul]
  have hz_eq : twoPointCritIn z₁ z₂ = (t : ℂ) / D := by rw [twoPointCritIn_def]
  have hcz_eq : starRingEnd ℂ (twoPointCritIn z₁ z₂) = (t : ℂ) / starRingEnd ℂ D := by
    rw [hz_eq, map_div₀, Complex.conj_ofReal]
  rw [discReflection_def, discReflection_def, div_add_div _ _ hden₁ hden₂, div_eq_zero_iff]
  left; rw [hcz_eq, hz_eq]; field_simp [hd_ne, hcd_ne]; linear_combination hnum_zero

/-- The interior point `twoPointCritIn z₁ z₂` is a stationary point of `twoPointDiscPotential z₁ z₂`
(`fderiv ℝ (twoPointDiscPotential z₁ z₂) (twoPointCritIn z₁ z₂) = 0`). -/
theorem fderiv_twoPointDiscPotential_twoPointCritIn {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    fderiv ℝ (twoPointDiscPotential z₁ z₂) (twoPointCritIn z₁ z₂) = 0 := by
  have hzin : twoPointCritIn z₁ z₂ ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_twoPointCritIn_lt_one hz₁ hz₂ hadd)
  rw [← wirtingerDeriv_eq_zero_iff_fderiv_eq_zero,
    wirtingerDeriv_twoPointDiscPotential_eq_discReflection hz₁ hz₂ hzin,
    discReflection_twoPointCritIn_add_eq_zero hz₁ hz₂ hadd, map_zero, zero_div]

private lemma one_sub_norm_mul_sq_pos {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z₁ * z₂‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one <| by
    rw [norm_mul]
    nlinarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂, norm_nonneg z₁, norm_nonneg z₂]

private lemma twoPoint_stationary_linear_eq {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (hf : fderiv ℝ (twoPointDiscPotential z₁ z₂) z = 0) :
    2 * ((1 - ‖z₁ * z₂‖ ^ 2 : ℝ) : ℂ) * z =
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (twoPointDenom z₁ z₂) := by
  have hz_n : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_z : (2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero
    (by exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_n).ne')
  have hw0 := (wirtingerDeriv_eq_zero_iff_fderiv_eq_zero _ _).mpr hf
  rw [wirtingerDeriv_twoPointDiscPotential_eq_discReflection hz₁ hz₂ hz] at hw0
  have hsum : discReflection z z₁ + discReflection z z₂ = 0 :=
    (map_eq_zero (starRingEnd ℂ)).mp ((div_eq_zero_iff.mp hw0).resolve_right hden_z)
  have hd1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp hz₁).le hz_n
  have hd2 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp hz₂).le hz_n
  rw [discReflection_def, discReflection_def, div_add_div _ _ hd1 hd2, div_eq_zero_iff] at hsum
  have heq : 2 * z + 2 * z₁ * z₂ * starRingEnd ℂ z = (1 + z * starRingEnd ℂ z) * (z₁ + z₂) := by
    linear_combination hsum.resolve_right (mul_ne_zero hd1 hd2)
  have heq' := congrArg (starRingEnd ℂ) heq
  simp only [map_add, map_mul, map_one, map_ofNat, Complex.conj_conj] at heq'
  rw [twoPointDenom_def, norm_mul, mul_pow]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]; push_cast
  rw [ofReal_norm_sq_eq_mul_conj z₁, ofReal_norm_sq_eq_mul_conj z₂, ofReal_norm_sq_eq_mul_conj z]
  linear_combination heq - z₁ * z₂ * heq'

/-- When `z₁ + z₂ ≠ 0`, `twoPointCritIn z₁ z₂` is the unique stationary point of
`twoPointDiscPotential z₁ z₂` in `ball 0 1`. -/
theorem fderiv_twoPointDiscPotential_eq_zero_iff {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (hadd : z₁ + z₂ ≠ 0) :
    fderiv ℝ (twoPointDiscPotential z₁ z₂) z = 0 ↔ z = twoPointCritIn z₁ z₂ := by
  refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ fderiv_twoPointDiscPotential_twoPointCritIn hz₁ hz₂ hadd⟩
  have hlin := twoPoint_stationary_linear_eq hz₁ hz₂ hz hf
  set A : ℝ := 1 - ‖z₁ * z₂‖ ^ 2
  set B : ℝ := Real.sqrt ((1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) * ‖1 - z₁ * starRingEnd ℂ z₂‖
  set D : ℂ := twoPointDenom z₁ z₂
  have hd_ne : D ≠ 0 := mt (twoPointDenom_eq_zero_iff hz₁ hz₂).mp hadd
  have hA_pos : 0 < A := one_sub_norm_mul_sq_pos hz₁ hz₂
  set t : ℝ := (1 + ‖z‖ ^ 2) * ‖D‖ ^ 2 / (2 * A)
  have hzD : z * D = (t : ℂ) := by
    have hmul := congrArg (· * D) hlin
    have hDD : starRingEnd ℂ D * D = (‖D‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h2A : (2 : ℂ) * (A : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hA_pos.ne')
    dsimp [t]; push_cast at hmul ⊢; rw [eq_div_iff h2A]
    linear_combination hmul + (1 + (‖z‖ : ℂ) ^ 2) * hDD
  have hz_eq : z = (t : ℂ) / D := eq_div_of_mul_eq hd_ne hzD
  have htsq : t ^ 2 = ‖z‖ ^ 2 * ‖D‖ ^ 2 := by
    have := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hzD; simpa [mul_pow] using this.symm
  have hdisc : A ^ 2 - B ^ 2 = ‖D‖ ^ 2 :=
    twoPoint_discriminant_identity (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  have hquad : (t - (A - B)) * (t - (A + B)) = 0 := by
    have ht2 : 2 * A * t = (1 + ‖z‖ ^ 2) * ‖D‖ ^ 2 := by dsimp [t]; field_simp [hA_pos.ne']
    linarith [htsq, hdisc, ht2]
  rcases mul_eq_zero.mp hquad with h | h
  · rw [hz_eq, sub_eq_zero.mp h, twoPointCritIn_def]
  · have hout : z = twoPointCritOut z₁ z₂ := by rw [hz_eq, sub_eq_zero.mp h, twoPointCritOut_def]
    linarith [hout ▸ one_lt_norm_twoPointCritOut hz₁ hz₂ hadd, mem_ball_zero_iff.mp hz]

/-- When `z₁ + z₂ = 0`, `z = 0` is the unique stationary point of `twoPointDiscPotential z₁ z₂`
in `ball 0 1`. -/
theorem fderiv_twoPointDiscPotential_eq_zero_iff_of_add_eq_zero {z₁ z₂ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (hadd : z₁ + z₂ = 0) :
    fderiv ℝ (twoPointDiscPotential z₁ z₂) z = 0 ↔ z = 0 := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · have hlin := twoPoint_stationary_linear_eq hz₁ hz₂ hz hf
    rw [(twoPointDenom_eq_zero_iff hz₁ hz₂).mpr hadd, map_zero, mul_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left
      (mul_ne_zero two_ne_zero (by exact_mod_cast (one_sub_norm_mul_sq_pos hz₁ hz₂).ne'))
  · subst h
    rw [← wirtingerDeriv_eq_zero_iff_fderiv_eq_zero,
      wirtingerDeriv_twoPointDiscPotential_eq_discReflection hz₁ hz₂ (mem_ball_self zero_lt_one)]
    simp [show -z₁ + -z₂ = 0 by linear_combination -hadd]

private lemma hyperbolicDist_twoPointCritIn_both {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    TauCeti.hyperbolicDist z₁ (twoPointCritIn z₁ z₂) = (1 / 2) * TauCeti.hyperbolicDist z₁ z₂ ∧
      TauCeti.hyperbolicDist (twoPointCritIn z₁ z₂) z₂ =
        (1 / 2) * TauCeti.hyperbolicDist z₁ z₂ := by
  set m := twoPointCritIn z₁ z₂
  have hm : ‖m‖ < 1 := norm_twoPointCritIn_lt_one hz₁ hz₂ hadd
  have hz₁' : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂' : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
  set w₁ := discReflection m z₁
  set w₂ := discReflection m z₂
  have hw₁ : ‖w₁‖ < 1 := mem_ball_zero_iff.mp (mapsTo_discReflection_unitDisc hm hz₁)
  have hw₂ : ‖w₂‖ < 1 := mem_ball_zero_iff.mp (mapsTo_discReflection_unitDisc hm hz₂)
  have hw₂_eq : w₂ = -w₁ :=
    eq_neg_of_add_eq_zero_right (discReflection_twoPointCritIn_add_eq_zero hz₁ hz₂ hadd)
  have hseg : (0 : ℂ) ∈ segment ℝ w₁ w₂ := by
    rw [segment_eq_image_lineMap]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [AffineMap.lineMap_apply_module, hw₂_eq, Complex.real_smul]
    norm_num
  have hadd_dist : TauCeti.hyperbolicDist w₁ 0 + TauCeti.hyperbolicDist 0 w₂ =
      TauCeti.hyperbolicDist w₁ w₂ :=
    (TauCeti.hyperbolicDist_add_zero_eq_iff_of_norm_lt_one hw₁ hw₂).mpr hseg
  have hd_eq : TauCeti.hyperbolicDist w₁ 0 = TauCeti.hyperbolicDist 0 w₂ := by
    rw [TauCeti.hyperbolicDist_comm 0 w₂, TauCeti.hyperbolicDist_zero_right,
      TauCeti.hyperbolicDist_zero_right, hw₂_eq, norm_neg]
  have hd_iso₁ : TauCeti.hyperbolicDist z₁ m = TauCeti.hyperbolicDist w₁ 0 := by
    rw [← hyperbolicDist_discReflection hm hz₁' hm, discReflection_self]
  have hd_iso₂ : TauCeti.hyperbolicDist m z₂ = TauCeti.hyperbolicDist 0 w₂ := by
    rw [← hyperbolicDist_discReflection hm hm hz₂', discReflection_self]
  have hd_iso₁₂ : TauCeti.hyperbolicDist z₁ z₂ = TauCeti.hyperbolicDist w₁ w₂ :=
    (hyperbolicDist_discReflection hm hz₁' hz₂').symm
  exact ⟨by linarith, by linarith⟩

/-- Geodesic midpoint property (left half): when `z₁ + z₂ ≠ 0`, the hyperbolic distance from `z₁`
to `twoPointCritIn z₁ z₂` is half the hyperbolic distance from `z₁` to `z₂`. -/
theorem hyperbolicDist_left_twoPointCritIn {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    TauCeti.hyperbolicDist z₁ (twoPointCritIn z₁ z₂) = (1 / 2) * TauCeti.hyperbolicDist z₁ z₂ :=
  (hyperbolicDist_twoPointCritIn_both hz₁ hz₂ hadd).1

/-- Geodesic midpoint property (right half): when `z₁ + z₂ ≠ 0`, the hyperbolic distance from
`twoPointCritIn z₁ z₂` to `z₂` is half the hyperbolic distance from `z₁` to `z₂`. -/
theorem hyperbolicDist_twoPointCritIn_right {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hadd : z₁ + z₂ ≠ 0) :
    TauCeti.hyperbolicDist (twoPointCritIn z₁ z₂) z₂ = (1 / 2) * TauCeti.hyperbolicDist z₁ z₂ :=
  (hyperbolicDist_twoPointCritIn_both hz₁ hz₂ hadd).2

/-! ### Third example: closed-form three-point conformal barycenter -/

/-- The three-point conformal potential on the complex unit disc:
`-(1 / 3) * ∑_{k=1}^3 log ((1 - ‖z‖ ^ 2)(1 - ‖z_k‖ ^ 2) / ‖1 - z * conj z_k‖ ^ 2)`. -/
noncomputable def threePointDiscPotential (z₁ z₂ z₃ z : ℂ) : ℝ :=
  -(1 / 3 : ℝ) *
    (Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₁‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₁‖ ^ 2) +
      Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₂‖ ^ 2) +
      Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₃‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₃‖ ^ 2))

/-- The Cardano radicand `38636 + 1164 * √1101` for the three-point conformal barycenter of
`{1 / 2, I / 2, 0}`. -/
noncomputable def threePointExampleRadicand : ℝ := 38636 + 1164 * Real.sqrt 1101

/-- The real coordinate
`4 / 3 + 5 * √2 / (3 * (38636 + 1164 * √1101) ^ (1 / 6)) - (38636 + 1164 * √1101) ^ (1 / 6) /
  (3 * √2)` of the conformal barycenter of `{1 / 2, I / 2, 0}`. -/
noncomputable def threePointExampleCoord : ℝ :=
  4 / 3 + 5 * Real.sqrt 2 / (3 * threePointExampleRadicand ^ (1 / 6 : ℝ)) -
    threePointExampleRadicand ^ (1 / 6 : ℝ) / (3 * Real.sqrt 2)

/-- The closed-form conformal barycenter `(1 + I) * threePointExampleCoord` of the three points
`z₁ = 1 / 2`, `z₂ = I / 2`, `z₃ = 0`. -/
noncomputable def threePointExampleBarycenter : ℂ :=
  (1 + Complex.I) * (threePointExampleCoord : ℂ)

theorem threePointDiscPotential_def (z₁ z₂ z₃ z : ℂ) :
    threePointDiscPotential z₁ z₂ z₃ z =
      -(1 / 3 : ℝ) *
        (Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₁‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₁‖ ^ 2) +
          Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₂‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₂‖ ^ 2) +
          Real.log ((1 - ‖z‖ ^ 2) * (1 - ‖z₃‖ ^ 2) / ‖1 - z * starRingEnd ℂ z₃‖ ^ 2)) := by rfl

theorem threePointExampleRadicand_def :
    threePointExampleRadicand = 38636 + 1164 * Real.sqrt 1101 := by rfl

theorem threePointExampleCoord_def :
    threePointExampleCoord =
      4 / 3 + 5 * Real.sqrt 2 / (3 * threePointExampleRadicand ^ (1 / 6 : ℝ)) -
        threePointExampleRadicand ^ (1 / 6 : ℝ) / (3 * Real.sqrt 2) := by rfl

theorem threePointExampleBarycenter_def :
    threePointExampleBarycenter = (1 + Complex.I) * (threePointExampleCoord : ℂ) := by rfl

/-- The Cardano coordinate `threePointExampleCoord` is a root of the cubic polynomial
`t ^ 3 - 4 * t ^ 2 + 7 * t - 1 = 0`. -/
theorem threePointExampleCoord_cubic :
    threePointExampleCoord ^ 3 - 4 * threePointExampleCoord ^ 2 +
      7 * threePointExampleCoord - 1 = 0 := by
  set R := threePointExampleRadicand
  set R' : ℝ := 38636 - 1164 * Real.sqrt 1101
  have h1101 : Real.sqrt 1101 ^ 2 = 1101 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR_pos : 0 < R := by dsimp [R]; rw [threePointExampleRadicand_def]; positivity
  have hRR' : R * R' = 1000000 := by
    dsimp [R, R']; rw [threePointExampleRadicand_def]; nlinarith [h1101]
  have hR_gt_R' : R' < R := by
    dsimp [R, R']; rw [threePointExampleRadicand_def]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1101)]
  set r := R ^ (1 / 6 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hR_pos (1 / 6 : ℝ)
  have hr6 : r ^ 6 = R := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set y := r / Real.sqrt 2
  have hy_pos : 0 < y := div_pos hr_pos hsqrt2_pos
  have hy6 : y ^ 6 = R / 8 := by
    dsimp [y]; rw [div_pow, hr6, show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, h2]; norm_num
  have hinv_sq : (125 / y ^ 3) ^ 2 = R' / 8 := by
    rw [div_pow, ← pow_mul, hy6]; field_simp [hR_pos.ne']; nlinarith [hRR']
  have hdiff_sq : (y ^ 3 - 125 / y ^ 3) ^ 2 = 97 ^ 2 := by
    have hexp : (y ^ 3 - 125 / y ^ 3) ^ 2 = y ^ 6 - 250 + (125 / y ^ 3) ^ 2 := by
      field_simp [hy_pos.ne']; ring
    have hsum : R + R' = 77272 := by dsimp [R, R']; rw [threePointExampleRadicand_def]; ring
    rw [hexp, hy6, hinv_sq]; linarith
  have hy_gt : 125 / y ^ 3 < y ^ 3 := by
    have hsq_lt : (125 / y ^ 3) ^ 2 < (y ^ 3) ^ 2 := by rw [hinv_sq, ← pow_mul, hy6]; linarith
    nlinarith [pow_pos hy_pos 3]
  have hy_diff : y ^ 3 - 125 / y ^ 3 = 97 := by nlinarith
  have ht_eq : threePointExampleCoord = (4 - (y - 5 / y)) / 3 := by
    rw [threePointExampleCoord_def]
    have hterm1 : 5 / y / 3 = 5 * Real.sqrt 2 / (3 * r) := by
      dsimp [y]; field_simp [hr_pos.ne', hsqrt2_pos.ne']
    have hterm2 : y / 3 = r / (3 * Real.sqrt 2) := by dsimp [y]; ring
    change 4 / 3 + 5 * Real.sqrt 2 / (3 * r) - r / (3 * Real.sqrt 2) = _
    rw [← hterm1, ← hterm2]; ring
  rw [ht_eq]; field_simp [hy_pos.ne']
  have hy_poly : y ^ 6 - 97 * y ^ 3 - 125 = 0 := by
    have h := congrArg (· * y ^ 3) hy_diff
    field_simp [pow_ne_zero 3 hy_pos.ne'] at h; linarith
  linear_combination -hy_poly

/-- Sharp rational enclosure `0.156 < threePointExampleCoord < 0.157` obtained from strict
monotonicity of `t ↦ t ^ 3 - 4 * t ^ 2 + 7 * t - 1`. -/
theorem threePointExampleCoord_bounds :
    0.156 < threePointExampleCoord ∧ threePointExampleCoord < 0.157 := by
  have hcub := threePointExampleCoord_cubic
  have hmono : ∀ a b : ℝ, (a ^ 3 - 4 * a ^ 2 + 7 * a - 1) - (b ^ 3 - 4 * b ^ 2 + 7 * b - 1) =
      (a - b) * ((a + (b - 4) / 2) ^ 2 + (3 / 4) * (b - 4 / 3) ^ 2 + 5 / 3) := fun _ _ ↦ by ring
  refine ⟨?_, ?_⟩
  · have h1 := hmono threePointExampleCoord 0.156
    have hpos : 0 < (threePointExampleCoord + ((0.156 : ℝ) - 4) / 2) ^ 2 +
        (3 / 4) * ((0.156 : ℝ) - 4 / 3) ^ 2 + 5 / 3 := by positivity
    rw [hcub] at h1
    nlinarith [show (0 : ℝ) < -((0.156 : ℝ) ^ 3 - 4 * (0.156 : ℝ) ^ 2 + 7 * (0.156 : ℝ) - 1) by
      norm_num]
  · have h2 := hmono 0.157 threePointExampleCoord
    have hpos : 0 < ((0.157 : ℝ) + (threePointExampleCoord - 4) / 2) ^ 2 +
        (3 / 4) * (threePointExampleCoord - 4 / 3) ^ 2 + 5 / 3 := by positivity
    rw [hcub] at h2
    nlinarith [show (0 : ℝ) < (0.157 : ℝ) ^ 3 - 4 * (0.157 : ℝ) ^ 2 + 7 * (0.157 : ℝ) - 1 by
      norm_num]

/-- The closed-form barycenter `threePointExampleBarycenter` lies inside the open unit disc. -/
theorem threePointExampleBarycenter_mem_unitDisc :
    threePointExampleBarycenter ∈ ball (0 : ℂ) 1 := by
  obtain ⟨hlo, hhi⟩ := threePointExampleCoord_bounds
  rw [mem_ball_zero_iff, threePointExampleBarycenter_def]
  have hnsq : ‖(1 + Complex.I) * (threePointExampleCoord : ℂ)‖ ^ 2 =
      2 * threePointExampleCoord ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, map_mul, Complex.normSq_ofReal, ← sq]
    have h1I : Complex.normSq (1 + Complex.I) = 2 := by simp [Complex.normSq_apply]; norm_num
    rw [h1I]
  nlinarith [norm_nonneg ((1 + Complex.I) * (threePointExampleCoord : ℂ))]

private lemma discReflection_diag_sum_iff {t : ℝ}
    (ht : ‖(1 + Complex.I) * (t : ℂ)‖ < 1) :
    discReflection ((1 + Complex.I) * (t : ℂ)) 0 +
      discReflection ((1 + Complex.I) * (t : ℂ)) (1 / 2 : ℂ) +
      discReflection ((1 + Complex.I) * (t : ℂ)) (Complex.I / 2) = 0 ↔
      t ^ 3 - 4 * t ^ 2 + 7 * t - 1 = 0 := by
  set a : ℂ := (1 + Complex.I) * (t : ℂ)
  have hd1 : 1 - starRingEnd ℂ a * (1 / 2 : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (by norm_num) ht
  have hd2 : 1 - starRingEnd ℂ a * (Complex.I / 2) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (by rw [norm_div, Complex.norm_I]; norm_num) ht
  let d : ℂ := (1 - starRingEnd ℂ a * (1 / 2 : ℂ)) * (1 - starRingEnd ℂ a * (Complex.I / 2))
  have hd : d ≠ 0 := mul_ne_zero hd1 hd2
  have hmul_eq : (discReflection a 0 + discReflection a (1 / 2 : ℂ) +
      discReflection a (Complex.I / 2)) * d =
      ((1 + Complex.I) / 2 : ℂ) * ((t ^ 3 - 4 * t ^ 2 + 7 * t - 1 : ℝ) : ℂ) := by
    rw [discReflection_zero_right, discReflection_def, discReflection_def]
    have h1 : (a - 1 / 2) / (1 - starRingEnd ℂ a * (1 / 2 : ℂ)) * d =
        (a - 1 / 2) * (1 - starRingEnd ℂ a * (Complex.I / 2)) := by
      dsimp [d]; rw [← mul_assoc, div_mul_cancel₀ _ hd1]
    have h2 : (a - Complex.I / 2) / (1 - starRingEnd ℂ a * (Complex.I / 2)) * d =
        (a - Complex.I / 2) * (1 - starRingEnd ℂ a * (1 / 2 : ℂ)) := by
      dsimp [d]; rw [mul_comm (1 - starRingEnd ℂ a * (1 / 2 : ℂ)), ← mul_assoc,
        div_mul_cancel₀ _ hd2]
    rw [add_mul, add_mul, h1, h2]
    dsimp [d, a]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im] <;> ring
  have h1I_ne : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    norm_num [Complex.div_ofNat_re] at this
  constructor
  · intro hsum
    rw [hsum, zero_mul] at hmul_eq
    have hc := (mul_eq_zero.mp hmul_eq.symm).resolve_left h1I_ne
    exact_mod_cast hc
  · intro hcub
    have hprod0 : (discReflection a 0 + discReflection a (1 / 2 : ℂ) +
        discReflection a (Complex.I / 2)) * d = 0 := by
      rw [hmul_eq, hcub, Complex.ofReal_zero, mul_zero]
    exact (mul_eq_zero.mp hprod0).resolve_right hd

/-- Verification of the three-point Möbius balance identity
`discReflection a 0 + discReflection a (1 / 2) + discReflection a (I / 2) = 0` at
`a = threePointExampleBarycenter`. -/
theorem discReflection_threePointExampleBarycenter_sum :
    discReflection threePointExampleBarycenter 0 +
      discReflection threePointExampleBarycenter (1 / 2 : ℂ) +
      discReflection threePointExampleBarycenter (Complex.I / 2) = 0 := by
  have ha : ‖threePointExampleBarycenter‖ < 1 :=
    mem_ball_zero_iff.mp threePointExampleBarycenter_mem_unitDisc
  rw [threePointExampleBarycenter_def] at ha ⊢
  exact (discReflection_diag_sum_iff ha).mpr threePointExampleCoord_cubic

private lemma wirtingerDeriv_threePointDiscPotential_eq_discReflection {z₁ z₂ z₃ z : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hz₃ : z₃ ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    wirtingerDeriv (threePointDiscPotential z₁ z₂ z₃) z =
      starRingEnd ℂ (discReflection z z₁ + discReflection z z₂ + discReflection z z₃) /
        (3 * (1 - (‖z‖ : ℂ) ^ 2)) := by
  obtain ⟨hd₁, hw₁⟩ := differentiableAt_and_wirtingerDeriv_term hz₁ hz
  obtain ⟨hd₂, hw₂⟩ := differentiableAt_and_wirtingerDeriv_term hz₂ hz
  obtain ⟨hd₃, hw₃⟩ := differentiableAt_and_wirtingerDeriv_term hz₃ hz
  have hfderiv : fderiv ℝ (threePointDiscPotential z₁ z₂ z₃) z =
      (1 / 3 : ℝ) • (fderiv ℝ (discPotentialTerm z₁) z +
        fderiv ℝ (discPotentialTerm z₂) z + fderiv ℝ (discPotentialTerm z₃) z) := by
    rw [show threePointDiscPotential z₁ z₂ z₃ = fun ζ ↦ (1 / 3 : ℝ) *
      (discPotentialTerm z₁ ζ + discPotentialTerm z₂ ζ + discPotentialTerm z₃ ζ) by
        ext ζ; simp only [threePointDiscPotential_def, discPotentialTerm]; ring]
    exact (((hd₁.hasFDerivAt.add hd₂.hasFDerivAt).add hd₃.hasFDerivAt).const_mul (1 / 3 : ℝ)).fderiv
  have hlin : wirtingerDeriv (threePointDiscPotential z₁ z₂ z₃) z =
      (1 / 3 : ℂ) * (wirtingerDeriv (discPotentialTerm z₁) z +
        wirtingerDeriv (discPotentialTerm z₂) z + wirtingerDeriv (discPotentialTerm z₃) z) := by
    simp only [wirtingerDeriv_def, hfderiv, smul_apply, add_apply, smul_eq_mul]; push_cast; ring
  have hz_lt := mem_ball_zero_iff.mp hz
  have hz1 : (1 : ℂ) - (‖z‖ : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt).ne'
  rw [hlin, hw₁, hw₂, hw₃,
    conj_discReflection_div_one_sub_norm_sq hz_lt (mem_ball_zero_iff.mp hz₁),
    conj_discReflection_div_one_sub_norm_sq hz_lt (mem_ball_zero_iff.mp hz₂),
    conj_discReflection_div_one_sub_norm_sq hz_lt (mem_ball_zero_iff.mp hz₃), map_add, map_add]
  field_simp [hz1]

/-- The real Fréchet derivative of `threePointDiscPotential (1 / 2) (I / 2) 0` vanishes at
`threePointExampleBarycenter`. -/
theorem fderiv_threePointDiscPotential_threePointExampleBarycenter :
    fderiv ℝ (threePointDiscPotential (1 / 2 : ℂ) (Complex.I / 2) 0)
      threePointExampleBarycenter = 0 := by
  have hz₁ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hz₂ : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
  rw [← wirtingerDeriv_eq_zero_iff_fderiv_eq_zero,
    wirtingerDeriv_threePointDiscPotential_eq_discReflection hz₁ hz₂ (mem_ball_self zero_lt_one)
      threePointExampleBarycenter_mem_unitDisc]
  rw [show discReflection threePointExampleBarycenter (1 / 2 : ℂ) +
      discReflection threePointExampleBarycenter (Complex.I / 2) +
      discReflection threePointExampleBarycenter 0 = 0 by
    linear_combination discReflection_threePointExampleBarycenter_sum, map_zero, zero_div]

/-- On the open unit disc, `threePointExampleBarycenter` is the unique stationary point of
`threePointDiscPotential (1 / 2) (I / 2) 0`. -/
theorem fderiv_threePointDiscPotential_eq_zero_iff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ (threePointDiscPotential (1 / 2 : ℂ) (Complex.I / 2) 0) z = 0 ↔
      z = threePointExampleBarycenter := by
  refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ fderiv_threePointDiscPotential_threePointExampleBarycenter⟩
  have hz₁ : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hz₂ : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
  have hw0 := (wirtingerDeriv_eq_zero_iff_fderiv_eq_zero _ _).mpr hf
  rw [wirtingerDeriv_threePointDiscPotential_eq_discReflection hz₁ hz₂
    (mem_ball_self zero_lt_one) hz] at hw0
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_z : (3 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num)
    (by exact_mod_cast (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_norm).ne')
  have hsum : discReflection z 0 + discReflection z (1 / 2 : ℂ) +
      discReflection z (Complex.I / 2) = 0 := by
    have := (map_eq_zero (starRingEnd ℂ)).mp ((div_eq_zero_iff.mp hw0).resolve_right hden_z)
    linear_combination this
  set x := z.re; set y := z.im
  have hr2 : x ^ 2 + y ^ 2 < 1 := by
    have hnsq : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  have hd1_ne : 1 - starRingEnd ℂ z * (1 / 2 : ℂ) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (by norm_num) hz_norm
  have hd2_ne : 1 - starRingEnd ℂ z * (Complex.I / 2) ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (by rw [norm_div, Complex.norm_I]; norm_num) hz_norm
  set p1 : ℂ := (((2 - x) ^ 2 + y ^ 2 : ℝ) : ℂ)
  set p2 : ℂ := (((2 - y) ^ 2 + x ^ 2 : ℝ) : ℂ)
  have hd1_r : p1 ≠ 0 := by
    dsimp [p1]; exact_mod_cast (by nlinarith [sq_nonneg y] : (0 : ℝ) < (2 - x) ^ 2 + y ^ 2).ne'
  have hd2_r : p2 ≠ 0 := by
    dsimp [p2]; exact_mod_cast (by nlinarith [sq_nonneg x] : (0 : ℝ) < (2 - y) ^ 2 + x ^ 2).ne'
  have hrat1 : discReflection z (1 / 2 : ℂ) = (2 * z - 1) * (2 - z) / p1 := by
    have hprod : (1 - starRingEnd ℂ z * (1 / 2 : ℂ)) * (2 - z) = p1 / 2 := by
      apply Complex.ext <;>
        simp only [p1, x, y, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat] <;> ring
    rw [discReflection_def, div_eq_div_iff hd1_ne hd1_r]; linear_combination -(2 * z - 1) * hprod
  have hrat2 : discReflection z (Complex.I / 2) =
      (2 * z - Complex.I) * (2 + Complex.I * z) / p2 := by
    have hprod : (1 - starRingEnd ℂ z * (Complex.I / 2)) * (2 + Complex.I * z) = p2 / 2 := by
      apply Complex.ext <;>
        simp only [p2, x, y, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat] <;> ring
    rw [discReflection_def, div_eq_div_iff hd2_ne hd2_r]
    linear_combination -(2 * z - Complex.I) * hprod
  have hclear : z * p1 * p2 + (2 * z - 1) * (2 - z) * p2 +
      (2 * z - Complex.I) * (2 + Complex.I * z) * p1 = 0 := by
    have hsum' := hsum
    rw [discReflection_zero_right, hrat1, hrat2] at hsum'
    have := congrArg (fun w ↦ w * p1 * p2) hsum'
    field_simp [hd1_r, hd2_r] at this; linear_combination this
  have hdiag_im := congrArg (fun w : ℂ ↦ ((1 - Complex.I) * w).im) hclear
  simp only [p1, p2, x, y, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
    Complex.zero_im] at hdiag_im
  have hfac : (y - x) * ((x ^ 2 + y ^ 2 - 4 * (x + y) + 1) ^ 2 +
      8 * (x + y - 11 / 4) ^ 2 - 27 / 2) = 0 := by
    dsimp [x, y]; linear_combination hdiag_im
  have hB_pos : 0 < (x ^ 2 + y ^ 2 - 4 * (x + y) + 1) ^ 2 +
      8 * (x + y - 11 / 4) ^ 2 - 27 / 2 := by
    have hs_lt : x + y < 10 / 7 := by nlinarith [sq_nonneg (x - y)]
    have hsq : (37 / 28 : ℝ) ^ 2 < (x + y - 11 / 4) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2 + y ^ 2 - 4 * (x + y) + 1)]
  have hyx : y = x := by
    have := (mul_eq_zero.mp hfac).resolve_right hB_pos.ne'; linarith
  have hz_diag : z = (1 + Complex.I) * (x : ℂ) := by apply Complex.ext <;> simp [x, y, hyx]
  rw [hz_diag] at hz_norm hsum
  have hxcub : x ^ 3 - 4 * x ^ 2 + 7 * x - 1 = 0 := (discReflection_diag_sum_iff hz_norm).mp hsum
  have hdiff : (x - threePointExampleCoord) *
      ((x + (threePointExampleCoord - 4) / 2) ^ 2 +
        (3 / 4) * (threePointExampleCoord - 4 / 3) ^ 2 + 5 / 3) = 0 := by
    linear_combination hxcub - threePointExampleCoord_cubic
  have hx_eq : x = threePointExampleCoord := by
    have hq_pos : 0 < (x + (threePointExampleCoord - 4) / 2) ^ 2 +
        (3 / 4) * (threePointExampleCoord - 4 / 3) ^ 2 + 5 / 3 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hq_pos.ne')
  rw [hz_diag, hx_eq, threePointExampleBarycenter_def]

end Papers.arxiv_2410_02257

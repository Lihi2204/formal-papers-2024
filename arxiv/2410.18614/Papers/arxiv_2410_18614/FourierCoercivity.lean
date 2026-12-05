module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.LevyKineticProcess

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Kinetic Fourier Exponent and Coercivity

Definition, basic scaling identities, and lower ellipticity/coercivity bounds for the kinetic
Fourier exponent $\phi_\nu(t, w)$ for Haojie Hou and Xicheng
Zhang, *"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in
Lean with standard Lean axioms.

## Main declarations

* `kineticFourierExponent`: $\phi_\nu(t, w) := \int_0^t \psi_\nu(s \xi + \eta)\,ds$.
* `kineticFourierExponent_eq_smul_one`: time rescaling
  $\phi_\nu(t, w) = t \phi_\nu(1, (t\xi, \eta))$.
* `kineticFourierExponent_smul_measure`: linearity in the Lévy measure.
* `re_kineticLevyExponent_smallJump_ge`: small-jump ellipticity `\label{MC2}`.
* `re_kineticFourierExponent_smallJump_ge`: small-jump kinetic coercivity `\label{eq20}`.
* `re_kineticFourierExponent_ge`: general kinetic coercivity for dominating Lévy measures.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: `\label{MC2}` and `\label{eq20}`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

/-! ### Kinetic Fourier exponent and coercivity -/

section FourierExponent

/-- Kinetic Fourier exponent
$\phi_\nu(t, w) := \int_0^t \psi_\nu(s \xi + \eta)\,ds$
for $w = (\xi, \eta) \in \mathbb{R}^{2d}$. -/
@[expose] def kineticFourierExponent {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (w : PhaseSpace d) : ℂ :=
  ∫ s in (0 : ℝ)..t, kineticLevyExponent ν (s • phasePos w + phaseVel w)

theorem kineticFourierExponent_def {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (w : PhaseSpace d) :
    kineticFourierExponent ν t w =
      ∫ s in (0 : ℝ)..t, kineticLevyExponent ν (s • phasePos w + phaseVel w) := rfl

@[simp, grind =] theorem kineticFourierExponent_zero_time {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (w : PhaseSpace d) :
    kineticFourierExponent ν 0 w = 0 := by
  simp [kineticFourierExponent_def]

@[simp, grind =] theorem kineticFourierExponent_zero_right {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    kineticFourierExponent ν t 0 = 0 := by
  simp [kineticFourierExponent_def]

/-- Time rescaling of the kinetic Fourier exponent:
$\phi_\nu(t, w) = t \, \phi_\nu(1, (t \xi, \eta))$. -/
theorem kineticFourierExponent_eq_smul_one {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (w : PhaseSpace d) :
    kineticFourierExponent ν t w =
      (t : ℂ) * kineticFourierExponent ν 1 (phaseVec (t • phasePos w) (phaseVel w)) := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [kineticFourierExponent_def, kineticFourierExponent_def]
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ kineticLevyExponent ν (s • phasePos w + phaseVel w)) ht
    simp only [mul_zero, mul_one] at hsub
    have hcongr : ∫ u in (0 : ℝ)..1,
          kineticLevyExponent ν (u • phasePos (phaseVec (t • phasePos w) (phaseVel w)) +
            phaseVel (phaseVec (t • phasePos w) (phaseVel w))) =
        ∫ u in (0 : ℝ)..1, kineticLevyExponent ν ((t * u) • phasePos w + phaseVel w) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [phasePos_phaseVec, phaseVel_phaseVec, smul_smul, mul_comm u t]
    rw [hcongr, hsub, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ht), one_mul]

/-- Linearity of `kineticFourierExponent` under positive scaling of the Lévy measure. -/
theorem kineticFourierExponent_smul_measure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {lam : ℝ} (hlam : 0 ≤ lam)
    (t : ℝ) (w : PhaseSpace d) :
    kineticFourierExponent (ENNReal.ofReal lam • ν) t w =
      (lam : ℂ) * kineticFourierExponent ν t w := by
  have hexp : ∀ ζ : EuclideanSpace ℝ (Fin d),
      kineticLevyExponent (ENNReal.ofReal lam • ν) ζ =
        (lam : ℂ) * kineticLevyExponent ν ζ := fun ζ ↦ by
    rw [kineticLevyExponent_def, kineticLevyExponent_def, integral_smul_measure,
      ENNReal.toReal_ofReal hlam, Complex.real_smul]
  simp_rw [kineticFourierExponent_def, hexp, intervalIntegral.integral_const_mul]

private lemma integrable_sphere_indicator {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) ν := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x) :=
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      Complex.I * (⟪ζ, y⟫ : ℂ)).indicator isClosed_sphere.measurableSet
  refine (hν.integrable_min_one_norm_sq.const_mul ‖ζ‖).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  · have hx1 : ‖x‖ = 1 := by simpa using hx
    rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hx1, one_pow, min_self, mul_one]
    simpa [hx1] using abs_real_inner_le_norm ζ x
  · simp only [Set.indicator_of_notMem hx, norm_zero]
    exact mul_nonneg (norm_nonneg ζ) (le_min zero_le_one (sq_nonneg _))

private lemma kineticLevyExponent_eq_ball_add_sphere {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    kineticLevyExponent ν ζ = ballLevyExponent 0 0 ν ζ +
      ∫ x, (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν := by
  have hball := hν.integrable_ballLevyIntegrand ζ
  have hsph := integrable_sphere_indicator hν ζ
  rw [kineticLevyExponent_def, ballLevyExponent_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Matrix.zero_mulVec,
    dotProduct_zero, zero_add, ← integral_add hball hsph]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : ‖x‖ < 1
  · have hb : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx
    have hc : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx.le
    have hs : x ∉ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx.ne
    rw [ballLevyIntegrand_def, Set.indicator_of_mem hb, Set.indicator_of_mem hc,
      Set.indicator_of_notMem hs]; ring
  · by_cases hx1 : ‖x‖ = 1
    · have hb : x ∉ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx
      have hc : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx1.le
      have hs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx1
      rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_mem hc,
        Set.indicator_of_mem hs]; ring
    · have hb : x ∉ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx
      have hc : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]
        exact lt_of_le_of_ne (not_lt.1 hx) (Ne.symm hx1)
      have hs : x ∉ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simpa using hx1
      rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_notMem hc,
        Set.indicator_of_notMem hs]; ring

private lemma continuous_kineticLevyExponent_of_isLevyMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν) :
    Continuous (kineticLevyExponent ν) := by
  have heq : kineticLevyExponent ν =
      fun ζ ↦ ballLevyExponent 0 0 ν ζ +
        ∫ x, (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
          (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν :=
    funext (kineticLevyExponent_eq_ball_add_sphere hν)
  rw [heq]
  refine (continuous_ballLevyExponent 0 0 hν).add ?_
  let v₀ := ∫ x in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, x ∂ν
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ v₀))
  have hfin : ν (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) < ∞ := by
    refine (hν.isFiniteMeasure_restrict_norm_ge zero_lt_one).measure_univ_lt_top.trans_le' ?_
    rw [Measure.restrict_apply_univ]
    refine measure_mono fun x hx ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hx
    change (1 : ℝ) ≤ ‖x‖
    rw [hx]
  have hint_id : IntegrableOn id (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ν :=
    (integrableOn_const hfin.ne (C := (1 : ℝ))).mono'
      measurable_id.aestronglyMeasurable.restrict
      (by rw [ae_restrict_iff' isClosed_sphere.measurableSet]
          refine ae_of_all _ fun x hx ↦ ?_
          rw [Metric.mem_sphere, dist_zero_right] at hx
          change ‖id x‖ ≤ 1
          rw [id_eq, hx])
  have hlin : (fun ζ ↦ ∫ x, (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
      (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν) = L := by
    ext ζ
    rw [integral_indicator isClosed_sphere.measurableSet]
    let M : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
      Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
    have hM_comm : ∫ x in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, M x ∂ν = M v₀ :=
      M.integral_comp_comm hint_id
    change ∫ x in sphere (0 : EuclideanSpace ℝ (Fin d)) 1, M x ∂ν = L ζ
    rw [hM_comm]
    simp [L, M, real_inner_comm]
  rw [hlin]
  exact L.continuous

private lemma re_kineticLevyExponent_eq {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    (kineticLevyExponent ν ζ).re = ∫ x, (1 - Real.cos ⟪ζ, x⟫) ∂ν := by
  have hball := hν.integrable_ballLevyIntegrand ζ
  have hsph := integrable_sphere_indicator hν ζ
  rw [kineticLevyExponent_eq_ball_add_sphere hν ζ, Complex.add_re, ballLevyExponent_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Matrix.zero_mulVec,
    dotProduct_zero, zero_add]
  have hre1 : (∫ x, ballLevyIntegrand ζ x ∂ν).re = ∫ x, (ballLevyIntegrand ζ x).re ∂ν := by
    simpa using (Complex.reCLM.integral_comp_comm hball).symm
  have hre2 : (∫ x, (sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
      (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x ∂ν).re =
      ∫ x, ((sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).re ∂ν := by
    simpa using (Complex.reCLM.integral_comp_comm hsph).symm
  have hball_int_re : Integrable (fun x ↦ (ballLevyIntegrand ζ x).re) ν :=
    Complex.reCLM.integrable_comp hball
  have hsph_int_re : Integrable (fun x ↦
      ((sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).re) ν :=
    Complex.reCLM.integrable_comp hsph
  rw [hre1, hre2, ← integral_add hball_int_re hsph_int_re]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hball_re : (ballLevyIntegrand ζ x).re = 1 - Real.cos ⟪ζ, x⟫ := by
    rw [ballLevyIntegrand_def, Complex.add_re, Complex.sub_re, Complex.one_re, mul_comm (Complex.I),
      Complex.exp_ofReal_mul_I_re]
    have hind0 : ((ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).re = 0 := by
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
        simp [hx, mul_comm Complex.I]
    linarith
  have hsph_re : ((sphere (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
      (fun y ↦ Complex.I * (⟪ζ, y⟫ : ℂ)) x).re = 0 := by
    by_cases hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    · simp [Set.indicator_of_mem hx, mul_comm Complex.I]
    · simp [Set.indicator_of_notMem hx]
  linarith

private lemma one_sub_cos_ge_eighth_sq {θ : ℝ} (hθ : |θ| ≤ 1) :
    (1 / 8 : ℝ) * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hhalf]
  have habs_sin : |θ| / 4 ≤ |Real.sin (θ / 2)| := by
    rcases le_or_gt 0 θ with h0 | h0
    · have hle1 : θ ≤ 1 := by rwa [abs_of_nonneg h0] at hθ
      rw [abs_of_nonneg h0, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      rcases eq_or_lt_of_le h0 with rfl | hpos
      · simp
      · have hgt := Real.sin_gt_sub_cube (by positivity : 0 < θ / 2)
        nlinarith [sq_nonneg θ]
    · have hneg : 0 < -θ := neg_pos.2 h0
      have hle1 : -θ ≤ 1 := by rwa [abs_of_neg h0] at hθ
      rw [abs_of_neg h0, ← abs_neg, ← Real.sin_neg, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      have hgt := Real.sin_gt_sub_cube (by positivity : 0 < -θ / 2)
      rw [show -(θ / 2) = -θ / 2 by ring]
      nlinarith [sq_nonneg θ]
  have hsq : (|θ| / 4) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 : 0 ≤ |θ| / 4 := by positivity
    nlinarith [abs_nonneg (Real.sin (θ / 2)), sq_abs (Real.sin (θ / 2))]
  rw [div_pow, sq_abs] at hsq
  linarith

private lemma one_sub_cos_le_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 := by
  have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h0 : 0 ≤ |Real.sin (θ / 2)| := abs_nonneg _
    nlinarith [sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2)]
  have hq : (θ / 2) ^ 2 = θ ^ 2 / 4 := by ring
  linarith [sq_nonneg θ]

private lemma integrableOn_rpow_norm_closedBall {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα2 : α < 2)
    (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d + α : ℝ)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
  have : NeZero d := ⟨by omega⟩
  rw [← integrable_indicator_iff measurableSet_closedBall]
  let g : ℝ → ℝ := fun r ↦ if r ≤ R then r ^ (2 - (d + α : ℝ)) else 0
  have heq : (closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d + α : ℝ))) = fun x ↦ g ‖x‖ := by
    ext x; simp [Set.indicator, Metric.mem_closedBall, g]
  rw [heq, integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  rcases le_or_gt R 0 with hR0 | hRpos
  · refine (integrableOn_zero (μ := volume) (s := Ioi (0 : ℝ))).congr_fun (fun r hr ↦ ?_)
      measurableSet_Ioi
    have hr_not : ¬r ≤ R := not_le.2 (lt_of_le_of_lt hR0 hr)
    simp [g, hr_not]
  · have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) R ∪ Ioi R := by
      ext r; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro hr; rcases le_or_gt r R with h | h <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr h]
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · exact lt_trans hRpos hr
    rw [hunion, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo (0 : ℝ) R) := by
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff hRpos]
        linarith
      refine (hint1.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      have hr0 : 0 < r := hr.1
      dsimp only [g]
      rw [smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h,
        ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr0, Nat.cast_sub hd, Nat.cast_one,
        show ((d : ℝ) - 1) + (2 - ((d : ℝ) + α)) = 1 - α by ring]
    · refine (integrableOn_zero (μ := volume) (s := Ioi R)).congr_fun (fun r hr ↦ ?_)
        measurableSet_Ioi
      simp [g, not_le.2 hr]

private lemma integrableOn_coord_mul_rpow_norm {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα2 : α < 2)
    (i j : Fin d) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * ‖x‖ ^ (-(d + α : ℝ)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
  have hmeas_ij : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      x i * x j * ‖x‖ ^ (-(d + α : ℝ))) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.mul
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable).mul
      (continuous_norm.measurable.pow_const _))
  refine (integrableOn_rpow_norm_closedBall hd hα2 1).mono'
    hmeas_ij.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
  by_cases hx0 : x = 0
  · simp only [hx0, PiLp.zero_apply, zero_mul, norm_zero]
    exact Real.rpow_nonneg le_rfl _
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hxi : |x i| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i
    have hxj : |x j| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    calc |x i| * |x j| * ‖x‖ ^ (-(d + α : ℝ))
        ≤ ‖x‖ * ‖x‖ * ‖x‖ ^ (-(d + α : ℝ)) := by gcongr
      _ = ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(d + α : ℝ)) := by rw [Real.rpow_two]; ring
      _ = ‖x‖ ^ (2 - (d + α : ℝ)) := by rw [← Real.rpow_add hx_pos]; ring_nf

private lemma integrableOn_inner_sq_rpow_norm {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα2 : α < 2)
    (u : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪u, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ))) :=
    ((continuous_const.inner continuous_id).measurable.pow_const 2).mul
      (continuous_norm.measurable.pow_const _)
  refine ((integrableOn_rpow_norm_closedBall hd hα2 R).const_mul (‖u‖ ^ 2)).mono'
    hmeas.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
  by_cases hx0 : x = 0
  · simp only [hx0, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, norm_zero]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg le_rfl _)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hcs : ⟪u, x⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      have h := abs_real_inner_le_norm u x
      nlinarith [abs_nonneg ⟪u, x⟫, sq_abs ⟪u, x⟫, norm_nonneg u, norm_nonneg x]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg hx_pos.le _))]
    calc ⟪u, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ))
        ≤ (‖u‖ ^ 2 * ‖x‖ ^ 2) * ‖x‖ ^ (-(d + α : ℝ)) := by gcongr
      _ = ‖u‖ ^ 2 * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(d + α : ℝ))) := by rw [Real.rpow_two]; ring
      _ = ‖u‖ ^ 2 * ‖x‖ ^ (2 - (d + α : ℝ)) := by rw [← Real.rpow_add hx_pos]; ring_nf

private lemma integrableOn_one_sub_cos_rpow_norm {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα2 : α < 2)
    (u : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - Real.cos ⟪u, x⟫) * ‖x‖ ^ (-(d + α : ℝ)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - Real.cos ⟪u, x⟫) * ‖x‖ ^ (-(d + α : ℝ))) :=
    ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.inner continuous_id))).measurable.mul
      (continuous_norm.measurable.pow_const _))
  refine (integrableOn_inner_sq_rpow_norm hd hα2 u R).mono'
    hmeas.aestronglyMeasurable.restrict (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.2 (Real.cos_le_one _))
    (Real.rpow_nonneg (norm_nonneg x) _))]
  exact mul_le_mul_of_nonneg_right (one_sub_cos_le_sq _) (Real.rpow_nonneg (norm_nonneg x) _)

private def ballQuadConst (d : ℕ) (hd : 1 ≤ d) (α : ℝ) : ℝ :=
  ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
    (x ⟨0, by omega⟩) ^ 2 * ‖x‖ ^ (-(d + α : ℝ))

private lemma ballQuadConst_pos {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα2 : α < 2) :
    0 < ballQuadConst d hd α := by
  have : NeZero d := ⟨by omega⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x i₀) ^ 2 * ‖x‖ ^ (-(d + α : ℝ)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    simpa only [sq] using integrableOn_coord_mul_rpow_norm hd hα2 i₀ i₀
  have hsub : ball ((1 / 2 : ℝ) • e₀) (1 / 4 : ℝ) ⊆
      support (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i₀) ^ 2 * ‖x‖ ^ (-(d + α : ℝ))) ∩
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hhalf_norm : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by rw [norm_smul, he₀]; norm_num
    have hx_rev : ‖(1 / 2 : ℝ) • e₀ - x‖ < 1 / 4 := by rwa [norm_sub_rev]
    have htri1 := norm_add_le (x - (1 / 2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀)
    simp only [sub_add_cancel] at htri1
    have htri2 := norm_add_le ((1 / 2 : ℝ) • e₀ - x) x
    simp only [sub_add_cancel] at htri2
    have hx_le1 : ‖x‖ ≤ 1 := by linarith
    have hx_ge : 1 / 4 ≤ ‖x‖ := by linarith
    have hxi_diff : |(x - (1 / 2 : ℝ) • e₀) i₀| ≤ ‖x - (1 / 2 : ℝ) • e₀‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i₀
    have hcomp_val : (x - (1 / 2 : ℝ) • e₀) i₀ = x i₀ - 1 / 2 := by
      change x.ofLp i₀ - ((1 / 2 : ℝ) • e₀).ofLp i₀ = x i₀ - 1 / 2
      simp [e₀, i₀]
    rw [hcomp_val] at hxi_diff
    have hxi_pos : 1 / 4 ≤ x i₀ := by linarith [(abs_le.1 hxi_diff).1]
    refine ⟨?_, by simpa [Metric.mem_closedBall] using hx_le1⟩
    rw [mem_support]
    exact mul_ne_zero (pow_ne_zero 2 (by linarith))
      (Real.rpow_pos_of_pos (by linarith) _).ne'
  rw [ballQuadConst, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ by positivity) hint]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num)) (measure_mono hsub)

private lemma integral_inner_sq_closedBall {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα2 : α < 2)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ⟪u, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ)) =
      ‖u‖ ^ 2 * ballQuadConst d hd α := by
  have : NeZero d := ⟨by omega⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  have hcoord : ∀ i j : Fin d,
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, x i * x j * ‖x‖ ^ (-(d + α : ℝ)) =
        if i = j then ballQuadConst d hd α else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      let σ : Equiv.Perm (Fin d) := Equiv.swap i i₀
      let φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ k)
          invFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ k)
          left_inv := fun x ↦ by ext k; change x (σ (σ k)) = x k; simp [σ]
          right_inv := fun x ↦ by ext k; change x (σ (σ k)) = x k; simp [σ]
          map_add' := fun x y ↦ by ext k; rfl
          map_smul' := fun c x ↦ by ext k; rfl
          norm_map' := fun x ↦ by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq]
            exact Equiv.sum_comp σ (fun k ↦ ‖x k‖ ^ 2) }
      have hmp : MeasurePreserving φ volume volume := φ.measurePreserving
      have hpre : φ ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
          closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        ext x; simp [Metric.mem_closedBall]
      have hcomp : ∀ x : EuclideanSpace ℝ (Fin d), (φ x i₀) ^ 2 * ‖φ x‖ ^ (-(d + α : ℝ)) =
          (x i) ^ 2 * ‖x‖ ^ (-(d + α : ℝ)) := by
        intro x
        have hxi : φ x i₀ = x i := by change x (σ i₀) = x i; simp [σ]
        rw [hxi, φ.norm_map]
      have hset := hmp.setIntegral_preimage_emb φ.toHomeomorph.measurableEmbedding
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i₀) ^ 2 * ‖x‖ ^ (-(d + α : ℝ)))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      rw [hpre] at hset
      simp_rw [hcomp] at hset
      rw [ballQuadConst, ← hset]
      refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
      rw [sq]
    · let ε : Fin d → ℝ := fun k ↦ if k = i then -1 else 1
      have hε_sq : ∀ k, ε k * ε k = 1 := fun k ↦ by dsimp [ε]; split_ifs <;> norm_num
      let R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ ε k * x k
          invFun := fun x ↦ WithLp.toLp 2 fun k ↦ ε k * x k
          left_inv := fun x ↦ by
            ext k; change ε k * (ε k * x k) = x k; rw [← mul_assoc, hε_sq, one_mul]
          right_inv := fun x ↦ by
            ext k; change ε k * (ε k * x k) = x k; rw [← mul_assoc, hε_sq, one_mul]
          map_add' := fun x y ↦ by ext k; change ε k * (x k + y k) = ε k * x k + ε k * y k; ring
          map_smul' := fun c x ↦ by ext k; change ε k * (c * x k) = c * (ε k * x k); ring
          norm_map' := fun x ↦ by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change ‖ε k * x k‖ ^ 2 = ‖x k‖ ^ 2
            rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
              show ε k ^ 2 = ε k * ε k by ring, hε_sq, one_mul] }
      have hmp : MeasurePreserving R volume volume := R.measurePreserving
      have hpre : R ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
          closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        ext x; simp [Metric.mem_closedBall]
      have hcomp : ∀ x : EuclideanSpace ℝ (Fin d),
          (R x i) * (R x j) * ‖R x‖ ^ (-(d + α : ℝ)) = -(x i * x j * ‖x‖ ^ (-(d + α : ℝ))) := by
        intro x
        have hRi : R x i = -x i := by simp [R, ε]
        have hRj : R x j = x j := by simp [R, ε, Ne.symm hij]
        rw [hRi, hRj, R.norm_map]; ring
      have hset := hmp.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * ‖x‖ ^ (-(d + α : ℝ)))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      rw [hpre] at hset
      simp_rw [hcomp, integral_neg] at hset
      linarith
  have hexp : ∀ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ)) =
      ∑ i : Fin d, ∑ j : Fin d, (u i * u j) * (x i * x j * ‖x‖ ^ (-(d + α : ℝ))) := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrableOn_coord_mul_rpow_norm hd hα2 i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ ↦
    (integrableOn_coord_mul_rpow_norm hd hα2 _ j).const_mul _, integral_const_mul, hcoord]
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [↓reduceIte, Real.norm_eq_abs, sq_abs]
  ring

/-- Lower ellipticity bound `\label{MC2}` for the small-jump characteristic exponent:
$\mathrm{Re}\,\psi_{\nu^{(0)}}(\zeta) \ge c \, \kappa_0 \min(\|\zeta\|^2, \|\zeta\|^\alpha)$
for all $\zeta \in \mathbb{R}^d$. -/
theorem re_kineticLevyExponent_smallJump_ge {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ)
      (ζ : EuclideanSpace ℝ (Fin d)),
      c * min (‖ζ‖ ^ 2) (‖ζ‖ ^ α) ≤
        (kineticLevyExponent (smallJumpMeasure0 α κ) ζ).re / hκ.κ₀ := by
  have : NeZero d := ⟨by omega⟩
  have hbq_pos : 0 < ballQuadConst d hd α := ballQuadConst_pos hd hα2
  refine ⟨(1 / 8 : ℝ) * ballQuadConst d hd α,
    mul_pos (by norm_num) hbq_pos, fun {κ} hκ ζ ↦ ?_⟩
  by_cases hζ : ζ = 0
  · simp [hζ, Real.zero_rpow hα0.ne']
  · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have hν₀ := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
    have hre := re_kineticLevyExponent_eq hν₀ ζ
    have hint_cos : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.cos ⟪ζ, x⟫)
        (smallJumpMeasure0 α κ) := hν₀.integrable_one_sub_cos ζ
    have hmeas_dens : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (if x = 0 then 0 else κ x * ‖x‖ ^ (-(d + α : ℝ)))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hκ.measurable_κ.mul (continuous_norm.measurable.pow_const _)))
    have hint_dom := integrableOn_one_sub_cos_rpow_norm hd hα2 ζ 1
    have hre_ge : hκ.κ₀ * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) ≤
        (kineticLevyExponent (smallJumpMeasure0 α κ) ζ).re := by
      rw [hre, smallJumpMeasure0_def, stableLikeLevyMeasure_def,
        setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_dens
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall,
        ← integral_const_mul]
      refine setIntegral_mono_on (hint_dom.const_mul hκ.κ₀) ?_ measurableSet_closedBall ?_
      · rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
          restrict_withDensity measurableSet_closedBall,
          integrable_withDensity_iff hmeas_dens
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_cos
        exact hint_cos.congr (ae_of_all _ fun x ↦ mul_comm _ _)
      · intro x _
        by_cases hx0 : x = 0
        · simp [hx0]
        · rw [ite_eq_right hx0, ENNReal.toReal_ofReal (mul_nonneg
            (hκ.κ₀_pos.le.trans (hκ.lower x)) (Real.rpow_nonneg (norm_nonneg x) _)), smul_eq_mul]
          have hcos0 : 0 ≤ 1 - Real.cos ⟪ζ, x⟫ := sub_nonneg.2 (Real.cos_le_one _)
          have hr0 : 0 ≤ ‖x‖ ^ (-(d + α : ℝ)) := Real.rpow_nonneg (norm_nonneg x) _
          have hk0 : hκ.κ₀ ≤ κ x := hκ.lower x
          nlinarith [mul_nonneg hcos0 hr0]
    let u : EuclideanSpace ℝ (Fin d) := ‖ζ‖⁻¹ • ζ
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hζ_pos), inv_mul_cancel₀ hζ_pos.ne']
    have hu_quad : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪u, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ)) = ballQuadConst d hd α := by
      rw [integral_inner_sq_closedBall hd hα2 u, hu_norm, one_pow, one_mul]
    have hball_u : (1 / 8 : ℝ) * ballQuadConst d hd α ≤
        ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          (1 - Real.cos ⟪u, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) := by
      rw [← hu_quad, ← integral_const_mul]
      refine setIntegral_mono_on ((integrableOn_inner_sq_rpow_norm hd hα2 u 1).const_mul _)
        (integrableOn_one_sub_cos_rpow_norm hd hα2 u 1) measurableSet_closedBall fun x hx ↦ ?_
      have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
      have habs_ux : |⟪u, x⟫| ≤ 1 := by
        calc |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
          _ = 1 * ‖x‖ := by rw [hu_norm]
          _ ≤ 1 := by linarith
      calc (1 / 8 : ℝ) * (⟪u, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ)))
          = ((1 / 8 : ℝ) * ⟪u, x⟫ ^ 2) * ‖x‖ ^ (-(d + α : ℝ)) := by ring
        _ ≤ (1 - Real.cos ⟪u, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) :=
            mul_le_mul_of_nonneg_right (one_sub_cos_ge_eighth_sq habs_ux)
              (Real.rpow_nonneg (norm_nonneg x) _)
    rw [le_div_iff₀ hκ.κ₀_pos, mul_comm _ hκ.κ₀]
    refine le_trans ?_ hre_ge
    refine mul_le_mul_of_nonneg_left ?_ hκ.κ₀_pos.le
    rcases le_or_gt ‖ζ‖ 1 with hle1 | hgt1
    · have hmin_le : min (‖ζ‖ ^ 2) (‖ζ‖ ^ α) ≤ ‖ζ‖ ^ 2 := min_le_left _ _
      have hquad_ζ : ‖ζ‖ ^ 2 * ballQuadConst d hd α =
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            ⟪ζ, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ)) :=
        (integral_inner_sq_closedBall hd hα2 ζ).symm
      have hball_ζ : (1 / 8 : ℝ) * ‖ζ‖ ^ 2 * ballQuadConst d hd α ≤
          ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) := by
        rw [mul_assoc, hquad_ζ, ← integral_const_mul]
        refine setIntegral_mono_on ((integrableOn_inner_sq_rpow_norm hd hα2 ζ 1).const_mul _)
          hint_dom measurableSet_closedBall fun x hx ↦ ?_
        have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
        have habs_ζx : |⟪ζ, x⟫| ≤ 1 := by
          calc |⟪ζ, x⟫| ≤ ‖ζ‖ * ‖x‖ := abs_real_inner_le_norm ζ x
            _ ≤ 1 * 1 := mul_le_mul hle1 hx1 (norm_nonneg x) zero_le_one
            _ = 1 := one_mul 1
        calc (1 / 8 : ℝ) * (⟪ζ, x⟫ ^ 2 * ‖x‖ ^ (-(d + α : ℝ)))
            = ((1 / 8 : ℝ) * ⟪ζ, x⟫ ^ 2) * ‖x‖ ^ (-(d + α : ℝ)) := by ring
          _ ≤ (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) :=
              mul_le_mul_of_nonneg_right (one_sub_cos_ge_eighth_sq habs_ζx)
                (Real.rpow_nonneg (norm_nonneg x) _)
      calc (1 / 8 : ℝ) * ballQuadConst d hd α * min (‖ζ‖ ^ 2) (‖ζ‖ ^ α)
          ≤ (1 / 8 : ℝ) * ballQuadConst d hd α * ‖ζ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (by norm_num) hbq_pos.le)
        _ = (1 / 8 : ℝ) * ‖ζ‖ ^ 2 * ballQuadConst d hd α := by ring
        _ ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
              (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) := hball_ζ
    · let r := ‖ζ‖
      have hr : 1 < r := hgt1
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hmin_le : min (‖ζ‖ ^ 2) (‖ζ‖ ^ α) ≤ r ^ α := min_le_right _ _
      let finv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ r⁻¹ • y
      have hfinv_meas : Measurable finv := measurable_id.const_smul r⁻¹
      have hscale : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) =
          r ^ α * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
            (1 - Real.cos ⟪u, y⟫) * ‖y‖ ^ (-(d + α : ℝ)) := by
        have hpre : finv ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
            closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
          ext y
          simp only [finv, mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos)]
          exact inv_mul_le_one₀ hr_pos
        have hvol_inv : (volume : Measure (EuclideanSpace ℝ (Fin d))).map finv =
            ENNReal.ofReal (r ^ (d : ℝ)) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
          ext s hs
          rw [Measure.map_apply hfinv_meas hs, smul_apply, smul_eq_mul]
          have hpre_s : finv ⁻¹' s = (r • ·) '' s := by
            ext y; constructor
            · intro hy; refine ⟨r⁻¹ • y, hy, ?_⟩
              dsimp; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
            · rintro ⟨w, hw, rfl⟩; simpa [finv, smul_smul, inv_mul_cancel₀ hr_pos.ne'] using hw
          rw [hpre_s]
          open scoped Pointwise in
          have hadd := Measure.addHaar_smul volume r s
          simp [abs_of_pos (pow_pos hr_pos d), Real.rpow_natCast]
        have hmeas_ind : AEStronglyMeasurable
            ((closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
              (fun x ↦ (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ))))
            ((volume : Measure (EuclideanSpace ℝ (Fin d))).map finv) :=
          (((continuous_const.sub (Real.continuous_cos.comp
            (continuous_const.inner continuous_id))).measurable.mul
            (continuous_norm.measurable.pow_const _)).indicator
            measurableSet_closedBall).aestronglyMeasurable
        have hmap_r : ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
              (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) =
            ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
              r ^ (-(d : ℝ)) * ((1 - Real.cos ⟪ζ, r⁻¹ • y⟫) * ‖r⁻¹ • y‖ ^ (-(d + α : ℝ))) := by
          rw [← integral_indicator measurableSet_closedBall,
            ← integral_indicator measurableSet_closedBall]
          have h1 := integral_map hfinv_meas.aemeasurable hmeas_ind
          rw [hvol_inv, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le _),
            smul_eq_mul] at h1
          have h2 : ∫ x, (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
                (fun x ↦ (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ))) x ∂volume =
              r ^ (-(d : ℝ)) * ∫ y, (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
                (fun x ↦ (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ))) (finv y) ∂volume := by
            rw [← h1, ← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          rw [h2, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r
          · have hy1 : finv y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by rwa [← hpre] at hy
            rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy]
          · have hy1 : finv y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
              rwa [← hpre] at hy
            rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy, mul_zero]
        rw [hmap_r, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_
        have hinner_uy : ⟪ζ, r⁻¹ • y⟫ = ⟪u, y⟫ := by
          dsimp [u, r]
          rw [real_inner_smul_right, real_inner_smul_left, mul_comm ‖ζ‖⁻¹]
        rw [hinner_uy, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos),
          Real.mul_rpow (inv_nonneg.2 hr_pos.le) (norm_nonneg y), Real.inv_rpow hr_pos.le,
          ← Real.rpow_neg hr_pos.le, neg_neg]
        have hpow_eq : r ^ (-(d : ℝ)) * r ^ (d + α) = r ^ α := by
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        calc r ^ (-(d : ℝ)) * ((1 - Real.cos ⟪u, y⟫) * (r ^ (d + α) * ‖y‖ ^ (-(d + α : ℝ))))
            = (r ^ (-(d : ℝ)) * r ^ (d + α)) * ((1 - Real.cos ⟪u, y⟫) * ‖y‖ ^ (-(d + α : ℝ))) := by
              ring
          _ = r ^ α * ((1 - Real.cos ⟪u, y⟫) * ‖y‖ ^ (-(d + α : ℝ))) := by rw [hpow_eq]
      have hmono_r : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            (1 - Real.cos ⟪u, y⟫) * ‖y‖ ^ (-(d + α : ℝ)) ≤
          ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
            (1 - Real.cos ⟪u, y⟫) * ‖y‖ ^ (-(d + α : ℝ)) :=
        setIntegral_mono_set (integrableOn_one_sub_cos_rpow_norm hd hα2 u r)
          (ae_of_all _ fun y ↦ mul_nonneg (sub_nonneg.2 (Real.cos_le_one _))
            (Real.rpow_nonneg (norm_nonneg y) _))
          (Eventually.of_forall (Metric.closedBall_subset_closedBall hr.le))
      calc (1 / 8 : ℝ) * ballQuadConst d hd α * min (‖ζ‖ ^ 2) (‖ζ‖ ^ α)
          ≤ ((1 / 8 : ℝ) * ballQuadConst d hd α) * r ^ α :=
            mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (by norm_num) hbq_pos.le)
        _ = r ^ α * ((1 / 8 : ℝ) * ballQuadConst d hd α) := by ring
        _ ≤ r ^ α * ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
              (1 - Real.cos ⟪u, y⟫) * ‖y‖ ^ (-(d + α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hball_u.trans hmono_r) (Real.rpow_nonneg hr_pos.le _)
        _ = ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
              (1 - Real.cos ⟪ζ, x⟫) * ‖x‖ ^ (-(d + α : ℝ)) := hscale.symm

private lemma integral_min_sq_rpow_ge {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (w : PhaseSpace d) :
    (1 / 800 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α) ≤
      ∫ s in (0 : ℝ)..1, min (‖s • phasePos w + phaseVel w‖ ^ 2)
        (‖s • phasePos w + phaseVel w‖ ^ α) := by
  let ξ := phasePos w
  let η := phaseVel w
  have hw_le : ‖w‖ ≤ ‖ξ‖ + ‖η‖ := norm_le_norm_phasePos_add_norm_phaseVel w
  have hmon : ∀ r : ℝ, (1 / 10 : ℝ) * ‖w‖ ≤ r →
      (1 / 100 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α) ≤ min (r ^ 2) (r ^ α) := by
    intro r hr
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
    have hr0 : 0 ≤ r := le_trans (by positivity) hr
    have h1 : (1 / 100 : ℝ) * ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith
    have h10_le : (1 / 100 : ℝ) ≤ (1 / 10 : ℝ) ^ α := by
      have h10_sq : (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h10_sq]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα2.le
    have h2 : (1 / 100 : ℝ) * ‖w‖ ^ α ≤ r ^ α := by
      calc (1 / 100 : ℝ) * ‖w‖ ^ α
          ≤ (1 / 10 : ℝ) ^ α * ‖w‖ ^ α :=
            mul_le_mul_of_nonneg_right h10_le (Real.rpow_nonneg hw0 _)
        _ = ((1 / 10 : ℝ) * ‖w‖) ^ α := (Real.mul_rpow (by norm_num) hw0).symm
        _ ≤ r ^ α := Real.rpow_le_rpow (by positivity) hr hα0.le
    exact le_min (le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) h1)
      (le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) h2)
  have hint_cont : Continuous (fun s : ℝ ↦
      min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α)) :=
    ((continuous_norm.comp (by fun_prop : Continuous fun s : ℝ ↦ s • ξ + η)).pow 2).min
      ((continuous_norm.comp (by fun_prop : Continuous fun s : ℝ ↦ s • ξ + η)).rpow_const
        fun _ ↦ Or.inr hα0.le)
  rcases le_or_gt ‖ξ‖ (4 * ‖η‖) with hcase | hcase
  · have hη_ge : (1 / 5 : ℝ) * ‖w‖ ≤ ‖η‖ := by linarith
    have hsub_int : ∫ s in (0 : ℝ)..(1 / 8 : ℝ), min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) ≤
        ∫ s in (0 : ℝ)..1, min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_cont.intervalIntegrable 0 (1 / 8)) (hint_cont.intervalIntegrable (1 / 8) 1)]
      refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ ?_)
      exact le_min (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hlow : (1 / 800 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α) ≤
        ∫ s in (0 : ℝ)..(1 / 8 : ℝ), min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) := by
      calc (1 / 800 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α)
          = ∫ _ in (0 : ℝ)..(1 / 8 : ℝ), ((1 / 100 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ s in (0 : ℝ)..(1 / 8 : ℝ), min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              intervalIntegrable_const (hint_cont.intervalIntegrable _ _) fun s hs ↦ ?_
            have htri := norm_sub_le (s • ξ + η) (s • ξ)
            rw [add_sub_cancel_left] at htri
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at htri
            apply hmon
            nlinarith [hs.2, norm_nonneg ξ]
    exact hlow.trans hsub_int
  · have hξ_ge : (4 / 5 : ℝ) * ‖w‖ ≤ ‖ξ‖ := by linarith
    have hsub_int : ∫ s in (1 / 2 : ℝ)..1, min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) ≤
        ∫ s in (0 : ℝ)..1, min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_cont.intervalIntegrable 0 (1 / 2)) (hint_cont.intervalIntegrable (1 / 2) 1)]
      refine le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ ?_)
      exact le_min (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hlow : (1 / 800 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α) ≤
        ∫ s in (1 / 2 : ℝ)..1, min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) := by
      have hnonneg : 0 ≤ min (‖w‖ ^ 2) (‖w‖ ^ α) :=
        le_min (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      calc (1 / 800 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α)
          ≤ (1 / 200 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α) := by nlinarith
        _ = ∫ _ in (1 / 2 : ℝ)..1, ((1 / 100 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ s in (1 / 2 : ℝ)..1, min (‖s • ξ + η‖ ^ 2) (‖s • ξ + η‖ ^ α) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              intervalIntegrable_const (hint_cont.intervalIntegrable _ _) fun s hs ↦ ?_
            have htri := norm_sub_le (s • ξ + η) η
            rw [add_sub_cancel_right] at htri
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hs.1] : 0 ≤ s)] at htri
            apply hmon
            nlinarith [hs.1, norm_nonneg ξ]
    exact hlow.trans hsub_int

/-- Coercivity bound `\label{eq20}` (first part) for $\phi_{\nu^{(0)}}(1, w)$:
$\mathrm{Re}\,\phi_{\nu^{(0)}}(1, w) \ge c' \, \kappa_0 \min(\|w\|^2, \|w\|^\alpha)$
for all $w \in \mathbb{R}^{2d}$. -/
theorem re_kineticFourierExponent_smallJump_ge {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ)
      (w : PhaseSpace d),
      c' * hκ.κ₀ * min (‖w‖ ^ 2) (‖w‖ ^ α) ≤
        (kineticFourierExponent (smallJumpMeasure0 α κ) 1 w).re := by
  obtain ⟨c, hc_pos, hc⟩ := re_kineticLevyExponent_smallJump_ge hd hα0 hα2
  refine ⟨c / 800, by positivity, fun {κ} hκ w ↦ ?_⟩
  have hν₀ := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
  have hcont_ψ := continuous_kineticLevyExponent_of_isLevyMeasure hν₀
  have hre_comm : (kineticFourierExponent (smallJumpMeasure0 α κ) 1 w).re =
      ∫ s in (0 : ℝ)..1, (kineticLevyExponent (smallJumpMeasure0 α κ)
        (s • phasePos w + phaseVel w)).re := by
    rw [kineticFourierExponent_def]
    have hint := (hcont_ψ.comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).intervalIntegrable
      (μ := volume) 0 1
    simpa using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  have hint_min : IntervalIntegrable (fun s : ℝ ↦
      min (‖s • phasePos w + phaseVel w‖ ^ 2) (‖s • phasePos w + phaseVel w‖ ^ α)) volume 0 1 := by
    have hcont_min : Continuous (fun s : ℝ ↦
        min (‖s • phasePos w + phaseVel w‖ ^ 2) (‖s • phasePos w + phaseVel w‖ ^ α)) :=
      ((continuous_norm.comp
        (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).pow 2).min
        ((continuous_norm.comp
          (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w)).rpow_const
          fun _ ↦ Or.inr hα0.le)
    exact hcont_min.intervalIntegrable (μ := volume) 0 1
  have hint_re : IntervalIntegrable (fun s : ℝ ↦
      (kineticLevyExponent (smallJumpMeasure0 α κ) (s • phasePos w + phaseVel w)).re) volume 0 1 :=
    (Complex.continuous_re.comp (hcont_ψ.comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w))).intervalIntegrable
      (μ := volume) 0 1
  calc c / 800 * hκ.κ₀ * min (‖w‖ ^ 2) (‖w‖ ^ α)
      = (c * hκ.κ₀) * ((1 / 800 : ℝ) * min (‖w‖ ^ 2) (‖w‖ ^ α)) := by ring
    _ ≤ (c * hκ.κ₀) * ∫ s in (0 : ℝ)..1,
          min (‖s • phasePos w + phaseVel w‖ ^ 2) (‖s • phasePos w + phaseVel w‖ ^ α) :=
        mul_le_mul_of_nonneg_left (integral_min_sq_rpow_ge hα0 hα2 w)
          (mul_nonneg hc_pos.le hκ.κ₀_pos.le)
    _ = ∫ s in (0 : ℝ)..1, (c * hκ.κ₀ *
          min (‖s • phasePos w + phaseVel w‖ ^ 2) (‖s • phasePos w + phaseVel w‖ ^ α)) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ s in (0 : ℝ)..1,
          (kineticLevyExponent (smallJumpMeasure0 α κ) (s • phasePos w + phaseVel w)).re := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint_min.const_mul _) hint_re
          fun s _ ↦ ?_
        have hζ := hc hκ (s • phasePos w + phaseVel w)
        rw [le_div_iff₀ hκ.κ₀_pos] at hζ
        linarith
    _ = (kineticFourierExponent (smallJumpMeasure0 α κ) 1 w).re := hre_comm.symm

/-- Coercivity bound for $\mathrm{Re}\,\phi_\nu(t, w)$ at arbitrary time $t > 0$ and any Lévy
measure $\nu$ dominating `smallJumpMeasure0 α κ` (including `stableLikeLevyMeasure α κ` and
`smallJumpMeasure0 α κ`). -/
theorem re_kineticFourierExponent_ge {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ)
      {ν : Measure (EuclideanSpace ℝ (Fin d))}, IsLevyMeasure ν →
      smallJumpMeasure0 α κ ≤ ν →
      ∀ {t : ℝ}, 0 < t → ∀ w : PhaseSpace d,
        c' * hκ.κ₀ * t *
          min (‖phaseVec (t • phasePos w) (phaseVel w)‖ ^ 2)
            (‖phaseVec (t • phasePos w) (phaseVel w)‖ ^ α) ≤
          (kineticFourierExponent ν t w).re := by
  obtain ⟨c', hc'_pos, hc'⟩ := re_kineticFourierExponent_smallJump_ge hd hα0 hα2
  refine ⟨c', hc'_pos, fun {κ} hκ {ν} hν hν_dom {t} ht w ↦ ?_⟩
  have hν₀ := isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ
  have hle_ψ : ∀ ζ : EuclideanSpace ℝ (Fin d),
      (kineticLevyExponent (smallJumpMeasure0 α κ) ζ).re ≤ (kineticLevyExponent ν ζ).re := by
    intro ζ
    rw [re_kineticLevyExponent_eq hν₀ ζ, re_kineticLevyExponent_eq hν ζ]
    have h1 := hν₀.integrable_one_sub_cos ζ
    have h2 := hν.integrable_one_sub_cos ζ
    have hl1 := ofReal_integral_eq_lintegral_ofReal h1
      (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one _))
    have hl2 := ofReal_integral_eq_lintegral_ofReal h2
      (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one _))
    have hlint : ∫⁻ x, ENNReal.ofReal (1 - Real.cos ⟪ζ, x⟫) ∂smallJumpMeasure0 α κ ≤
        ∫⁻ x, ENNReal.ofReal (1 - Real.cos ⟪ζ, x⟫) ∂ν := lintegral_mono' hν_dom le_rfl
    rw [← hl1, ← hl2] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun x ↦ sub_nonneg.2 (Real.cos_le_one _))).1 hlint
  rw [kineticFourierExponent_eq_smul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  let wt := phaseVec (t • phasePos w) (phaseVel w)
  have hcont₀ := continuous_kineticLevyExponent_of_isLevyMeasure hν₀
  have hcont_ν := continuous_kineticLevyExponent_of_isLevyMeasure hν
  have h1_le : (kineticFourierExponent (smallJumpMeasure0 α κ) 1 wt).re ≤
      (kineticFourierExponent ν 1 wt).re := by
    rw [kineticFourierExponent_def, kineticFourierExponent_def]
    have hint₀ := (hcont₀.comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos wt + phaseVel wt)).intervalIntegrable
      (μ := volume) 0 1
    have hint₁ := (hcont_ν.comp
      (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos wt + phaseVel wt)).intervalIntegrable
      (μ := volume) 0 1
    have hre₀ : (∫ s in (0 : ℝ)..1, kineticLevyExponent (smallJumpMeasure0 α κ)
        (s • phasePos wt + phaseVel wt)).re =
        ∫ s in (0 : ℝ)..1, (kineticLevyExponent (smallJumpMeasure0 α κ)
          (s • phasePos wt + phaseVel wt)).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint₀).symm
    have hre₁ : (∫ s in (0 : ℝ)..1, kineticLevyExponent ν
        (s • phasePos wt + phaseVel wt)).re =
        ∫ s in (0 : ℝ)..1, (kineticLevyExponent ν
          (s • phasePos wt + phaseVel wt)).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm hint₁).symm
    rw [hre₀, hre₁]
    have hcont_re₀ : Continuous (fun s : ℝ ↦
        (kineticLevyExponent (smallJumpMeasure0 α κ) (s • phasePos wt + phaseVel wt)).re) :=
      Complex.continuous_re.comp (hcont₀.comp
        (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos wt + phaseVel wt))
    have hcont_re₁ : Continuous (fun s : ℝ ↦
        (kineticLevyExponent ν (s • phasePos wt + phaseVel wt)).re) :=
      Complex.continuous_re.comp (hcont_ν.comp
        (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos wt + phaseVel wt))
    exact intervalIntegral.integral_mono_on zero_le_one
      (hcont_re₀.intervalIntegrable (μ := volume) 0 1)
      (hcont_re₁.intervalIntegrable (μ := volume) 0 1) fun s _ ↦ hle_ψ _
  calc c' * hκ.κ₀ * t * min (‖wt‖ ^ 2) (‖wt‖ ^ α)
      = t * (c' * hκ.κ₀ * min (‖wt‖ ^ 2) (‖wt‖ ^ α)) := by ring
    _ ≤ t * (kineticFourierExponent (smallJumpMeasure0 α κ) 1 wt).re :=
        mul_le_mul_of_nonneg_left (hc' hκ wt) ht.le
    _ ≤ t * (kineticFourierExponent ν 1 wt).re :=
        mul_le_mul_of_nonneg_left h1_le ht.le

end FourierExponent

end Papers.arxiv_2410_18614

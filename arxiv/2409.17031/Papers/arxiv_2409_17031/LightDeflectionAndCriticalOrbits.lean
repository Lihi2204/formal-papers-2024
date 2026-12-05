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
public import Papers.arxiv_2409_17031.TurningPointsAndDeflectingOrbits
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Gravitational Light Deflection Angle and Critical Orbit Divergence

Gravitational light deflection angle `\hat{υ}` along OFK trajectories (`b > b_p`), improper
integrability on `(r_d, ∞)`, strict positivity in the Schwarzschild limit (`Δ = 0`), weak-field
asymptotic limit `\hat{υ}(b) → π (1 / √δ - 1)` as `b → ∞` and comparison with Schwarzschild black
holes, concrete deflecting non-vacuity witness on `typicalMonopoleParams`, and non-integrability
of the critical orbital integral at `b = b_p`.

## Main declarations

- `MonopoleBHParams.lightDeflectionAngle`: light deflection `\hat{υ}(b)`.
- `MonopoleBHParams.integrableOn_ofkIntegrand_Ioi`: improper integrability on `(r_d, ∞)`.
- `MonopoleBHParams.lightDeflectionAngle_pos_of_deficit_zero`: positive Schwarzschild bending.
- `MonopoleBHParams.outerTurningPoint_tendsto_atTop`,
  `MonopoleBHParams.outerTurningPoint_div_tendsto`, `MonopoleBHParams.lightDeflectionAngle_tendsto`,
  `eventually_lightDeflectionAngle_sbh_lt`: weak-field deflection asymptotics and SBH comparison.
- `typicalMonopoleParams_deflecting_witness`: concrete deflecting witness (`b = 10`).
- `MonopoleBHParams.not_integrableOn_critical_Ioc`: critical orbital divergence at `b = b_p`.

## Source correspondence & errata

Formalized from `arXiv:2409.17031v1` (`Article_main.tex`, Section 3.2 `subsec:angular`,
Eq. (596), Fig. 6 `fig:hatupsilon`, and l. 638). Erratum vs. l. 638: at `b = b_p`, `P_8(r)` has
root multiplicity `≥ 2` at `r_p`, so the critical orbital integral diverges near `r_p`.
-/

public section

namespace Papers.arxiv_2409_17031

open Filter MeasureTheory Polynomial Set Topology

noncomputable section

namespace MonopoleBHParams

private abbrev ofkIntegrand (p : MonopoleBHParams) (b s : ℝ) : ℝ :=
  Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s)

private lemma ofkIntegrand_mul_eq_sqrt (p : MonopoleBHParams) (b s c : ℝ) (hc : 0 ≤ c) :
    p.ofkIntegrand b s * c =
      Real.sqrt (((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s) * c ^ 2) := by
  conv_lhs => rhs; rw [← Real.sqrt_sq hc]
  rw [← Real.sqrt_mul' _ (sq_nonneg _)]

private lemma continuousOn_ofkIntegrand_of_pos (p : MonopoleBHParams) (b : ℝ) {S : Set ℝ}
    (hpos : ∀ s ∈ S, 0 < (p.orbitalPolyEight b).eval s) : ContinuousOn (p.ofkIntegrand b) S :=
  ContinuousOn.sqrt ((p.orbitalPolyFour b).continuous.continuousOn.div
    (p.orbitalPolyEight b).continuous.continuousOn fun s hs ↦ (hpos s hs).ne')

private lemma tendsto_cubic_rat_atTop (c0 c1 c2 c3 : ℝ) :
    Tendsto (fun r : ℝ ↦ c0 - c1 / r + c2 / r ^ 2 - c3 / r ^ 3) atTop (𝓝 c0) := by
  simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).add
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) two_ne_zero))).sub
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) (by norm_num : 3 ≠ 0)))

private lemma intervalIntegrable_inv_sqrt_zero {w : ℝ} (hw : 0 ≤ w) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 w := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw]
  rcases hw.eq_or_lt with rfl | hlt; · simp
  · rw [intervalIntegral.integrableOn_Ioo_rpow_iff hlt]; norm_num

private lemma intervalIntegrable_inv_sqrt_sub_right (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-(1 / 2 : ℝ))) volume a b := by
  simpa using ((intervalIntegrable_inv_sqrt_zero (sub_nonneg.mpr hab)).comp_sub_left b).symm

/-! ### 1. Gravitational Light Deflection Angle `lightDeflectionAngle` (`\hat{υ}`) -/

/-- Gravitational light deflection angle `\hat{υ}` along an OFK trajectory (Eq. (596)):
`\hat{υ} = 2 ∫_{r_d}^∞ √(P_4(r) / P_8(r)) dr - π`. -/
def lightDeflectionAngle (p : MonopoleBHParams) (b : ℝ) : ℝ :=
  2 * (∫ r in Set.Ioi (p.outerTurningPoint b),
    Real.sqrt ((p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r)) - Real.pi

theorem lightDeflectionAngle_def :
    MonopoleBHParams.lightDeflectionAngle = fun p b ↦
      2 * (∫ r in Set.Ioi (p.outerTurningPoint b),
        Real.sqrt ((p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r)) - Real.pi := by
  rfl

@[simp] theorem lightDeflectionAngle_apply (p : MonopoleBHParams) (b : ℝ) :
    p.lightDeflectionAngle b =
      2 * (∫ r in Set.Ioi (p.outerTurningPoint b),
        Real.sqrt ((p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r)) - Real.pi := by
  rfl

/-- Improper integrability of the OFK orbital integrand on `(r_d, ∞)` for `b > b_p` and
`r_+ < r_d`. -/
theorem integrableOn_ofkIntegrand_Ioi (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b) :
    IntegrableOn
      (fun r ↦ Real.sqrt ((p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r))
      (Set.Ioi (p.outerTurningPoint b)) volume := by
  let rd := p.outerTurningPoint b; have hrd := p.outerTurningPoint_pos hb
  have hB : Tendsto p.lapseB atTop (𝓝 p.delta) :=
    (tendsto_cubic_rat_atTop _ _ _ _).congr fun r ↦ (p.lapseB_apply r).symm
  have hA : Tendsto p.invMetricA atTop (𝓝 p.delta) :=
    (tendsto_cubic_rat_atTop _ _ _ _).congr fun r ↦ (p.invMetricA_apply r).symm
  have hV : Tendsto (fun r ↦ b ^ 2 * p.nullEffectivePotential r) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b ^ 2)).mul p.nullEffectivePotential_tendsto_zero
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((eventually_gt_atTop rd).and
    (((tendsto_order.mp hB).2 (2 * p.delta) (by linarith [p.delta_pos])).and
      (((tendsto_order.mp hA).1 (p.delta / 2) (by linarith [p.delta_pos])).and
        ((tendsto_order.mp hV).2 (1 / 2) (by norm_num)))))
  have hR_gt : rd < R := (hR R le_rfl).1; rw [← Set.Ioc_union_Ioi_eq_Ioi hR_gt.le]
  refine (p.intervalIntegrable_ofkIntegrand hb hHor hR_gt.le).1.union
    (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (hrd.trans hR_gt)).const_mul (Real.sqrt 8 * b)).mono'
      ((p.continuousOn_ofkIntegrand_of_pos b fun _ hr ↦
        (p.orbitalPolyEight_pos_of_gt_outerTurningPoint hb hHor.le
          (hR_gt.trans hr)).1).aestronglyMeasurable measurableSet_Ioi) <|
      (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr ↦ ?_))
  obtain ⟨hr_rd, _, hrA, hrV⟩ := hR r hr.le; have hr0 := hrd.trans hr_rd
  have hb0 : 0 < b := p.criticalImpactParam_pos.trans hb
  have hA_pos := (half_pos p.delta_pos).trans hrA
  have h1V : 0 < 1 - b ^ 2 * p.nullEffectivePotential r := by linarith
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    show (r ^ (-2 : ℝ)) ^ 2 = (r ^ 4)⁻¹ by
      rw [Real.rpow_neg hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hr0.ne'],
    p.eval_orbitalPolyFour_eq b hr0.ne', p.eval_orbitalPolyEight_eq_mul_one_sub b hr0.ne',
    show b ^ 2 * r ^ 4 * p.lapseB r / (r ^ 8 * p.invMetricA r * (1 - b ^ 2 *
      p.nullEffectivePotential r)) = (b ^ 2 * (r ^ 4)⁻¹) * (p.lapseB r / (p.invMetricA r *
        (1 - b ^ 2 * p.nullEffectivePotential r))) by field_simp [hr0.ne', hA_pos.ne', h1V.ne']]
  exact (mul_le_mul_of_nonneg_left (((div_le_iff₀ (mul_pos hA_pos h1V)).mpr
    (by nlinarith [p.delta_pos]) : _ ≤ (8 : ℝ))) (by positivity)).trans_eq (by ring)

/-- Strictly positive Schwarzschild light deflection angle (`Δ = 0`, `b > b_p`):
`0 < lightDeflectionAngle p b`. -/
theorem lightDeflectionAngle_pos_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0)
    {b : ℝ} (hb : p.criticalImpactParam < b) : 0 < p.lightDeflectionAngle b := by
  let rd := p.outerTurningPoint b; let f := p.ofkIntegrand b
  have hb0 := p.criticalImpactParam_pos.trans hb
  have hrd_pos : 0 < rd := p.outerTurningPoint_pos hb
  have hrd_ne : rd ≠ 0 := hrd_pos.ne'; have hHor : p.eventHorizon < rd :=
    (p.eventHorizon_lt_photonSphereRadius_of_deficit_zero hΔ).trans
      (p.photonSphereRadius_lt_outerTurningPoint hb)
  have hint_f := p.integrableOn_ofkIntegrand_Ioi hb hHor
  let g : ℝ → ℝ := fun r ↦ -Real.arcsin (rd / r)
  let g' : ℝ → ℝ := fun r ↦ rd / (r * Real.sqrt (r ^ 2 - rd ^ 2))
  have hcg : ContinuousWithinAt g (Set.Ici rd) rd := (Real.continuous_arcsin.continuousAt.comp
    (continuousAt_const.div continuousAt_id hrd_ne)).neg.continuousWithinAt
  have hd_g : ∀ r ∈ Set.Ioi rd, HasDerivAt g (g' r) r := fun r hr ↦ by
    have hr0 := hrd_pos.trans hr; have hsq : 0 < r ^ 2 - rd ^ 2 := by nlinarith [hr.out]
    refine ((Real.hasDerivAt_arcsin (by linarith [div_pos hrd_pos hr0])
      ((div_lt_one hr0).mpr hr).ne).comp r ((hasDerivAt_const r rd).fun_div (hasDerivAt_id' r)
        hr0.ne')).neg.congr_deriv ?_
    dsimp only [g']; rw [show 1 - (rd / r) ^ 2 = (r ^ 2 - rd ^ 2) / r ^ 2 by field_simp [hr0.ne'],
      Real.sqrt_div hsq.le, Real.sqrt_sq hr0.le]
    field_simp [hr0.ne', (Real.sqrt_pos.mpr hsq).ne']; ring
  have hg'_nn : ∀ r ∈ Set.Ioi rd, 0 ≤ g' r := fun r hr ↦
    div_nonneg hrd_pos.le (mul_nonneg (hrd_pos.trans hr).le (Real.sqrt_nonneg _))
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.continuous_arcsin.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_id)).neg
  have hg'_int := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcg hd_g hg'_nn hg_lim
  have hg'_val : ∫ r in Set.Ioi rd, g' r = Real.pi / 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcg hd_g hg'_nn hg_lim]
    dsimp only [g]; rw [zero_sub, neg_neg, div_self hrd_ne, Real.arcsin_one]
  have hrd_2M : 2 * p.mass < rd := by
    rw [← p.schwarzschildRadius_apply, ← p.eventHorizon_of_deficit_zero hΔ]; exact hHor
  have h1b2 : 1 / b ^ 2 = (1 - 2 * p.mass / rd) / rd ^ 2 := by
    have hV := p.nullEffectivePotential_outerTurningPoint hb
    rwa [p.nullEffectivePotential_apply, p.lapseB_of_deficit_zero hΔ, eq_comm] at hV
  have h_lt : ∀ r ∈ Set.Ioi rd, g' r < f r := fun r hr ↦ by
    have hr0 := hrd_pos.trans hr; have hrd_gt := p.photonSphereRadius_lt_outerTurningPoint hb
    have hden : 0 < r ^ 2 / b ^ 2 - (1 - 2 * p.mass / r) := by
      rw [show r ^ 2 / b ^ 2 - (1 - 2 * p.mass / r) = (r ^ 2 / b ^ 2) * (1 - b ^ 2 *
        p.nullEffectivePotential r) by rw [p.nullEffectivePotential_apply,
          p.lapseB_of_deficit_zero hΔ]; field_simp [hb0.ne', hr0.ne']]
      refine mul_pos (div_pos (sq_pos_of_pos hr0) (sq_pos_of_pos hb0)) ?_
      rw [sub_pos, ← lt_div_iff₀' (sq_pos_of_pos hb0),
        ← p.nullEffectivePotential_outerTurningPoint hb]
      exact p.strictAntiOn_nullEffectivePotential hrd_gt.le (hrd_gt.trans hr).le hr
    have hdiff : r ^ 2 / b ^ 2 - (1 - 2 * p.mass / r) < r ^ 2 / rd ^ 2 - 1 := by
      rw [← sub_pos, show (r ^ 2 / rd ^ 2 - 1) - (r ^ 2 / b ^ 2 - (1 - 2 * p.mass / r)) = 2 *
        p.mass * (r ^ 3 - rd ^ 3) / (r * rd ^ 3) by
          rw [show r ^ 2 / b ^ 2 = r ^ 2 * (1 / b ^ 2) by ring, h1b2]
          field_simp [hr0.ne', hrd_ne]; ring]
      exact div_pos (mul_pos (mul_pos two_pos p.mass_pos) (sub_pos.mpr
        (pow_lt_pow_left₀ hr hrd_pos.le (by norm_num)))) (mul_pos hr0 (pow_pos hrd_pos 3))
    have hfsq : f r ^ 2 = 1 / (r ^ 2 * (r ^ 2 / b ^ 2 - (1 - 2 * p.mass / r))) := by
      dsimp only [f, ofkIntegrand]; rw [Real.sq_sqrt
          (p.orbitalPolyEight_pos_of_gt_outerTurningPoint hb hHor.le hr).2.le,
        p.eval_orbitalPolyFour_eq b hr0.ne', p.eval_orbitalPolyEight_eq_mul_one_sub b hr0.ne',
        p.invMetricA_of_deficit_zero hΔ, p.lapseB_of_deficit_zero hΔ,
        p.nullEffectivePotential_apply, p.lapseB_of_deficit_zero hΔ]
      field_simp [hb0.ne', hr0.ne', sub_ne_zero.mpr (hrd_2M.trans hr).ne', hden.ne']
    have hgsq : g' r ^ 2 = 1 / (r ^ 2 * (r ^ 2 / rd ^ 2 - 1)) := by
      dsimp only [g']; rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith [hr.out]), div_sub_one
        (pow_ne_zero 2 hrd_ne)]
      field_simp [hr0.ne', hrd_ne, (by nlinarith [hr.out] : r ^ 2 - rd ^ 2 ≠ 0)]
    have hlt_sq : g' r ^ 2 < f r ^ 2 := by
      rw [hgsq, hfsq]
      exact one_div_lt_one_div_of_lt (mul_pos (sq_pos_of_pos hr0) hden)
        (mul_lt_mul_of_pos_left hdiff (sq_pos_of_pos hr0))
    nlinarith [hg'_nn r hr, hlt_sq,
      Real.sqrt_nonneg ((p.orbitalPolyFour b).eval r / (p.orbitalPolyEight b).eval r)]
  have hpos : 0 < ∫ r in Set.Ioi rd, (f r - g' r) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff'
        measurableSet_Ioi).mpr <| Filter.Eventually.of_forall fun r hr ↦ sub_nonneg.mpr
        (h_lt r hr).le) (hint_f.sub hg'_int),
      Set.inter_eq_self_of_subset_right fun r hr ↦ sub_ne_zero.mpr (h_lt r hr).ne',
      Real.volume_Ioi]; simp
  rw [MeasureTheory.integral_sub hint_f hg'_int, hg'_val] at hpos
  rw [lightDeflectionAngle_apply]; linarith

/-! ### 2. Weak-Field Deflection Asymptotics (`b → ∞`) and SBH Comparison -/

/-- Divergence of the outer turning point: `outerTurningPoint b → ∞` as `b → ∞`. -/
theorem outerTurningPoint_tendsto_atTop (p : MonopoleBHParams) :
    Tendsto p.outerTurningPoint atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun R ↦ ?_
  let R' := max R (p.photonSphereRadius + 1)
  have hRp : p.photonSphereRadius < R' := by
    dsimp only [R']; linarith [le_max_right R (p.photonSphereRadius + 1)]
  have hV_pos : 0 < p.nullEffectivePotential R' := by
    have hR0 := p.photonSphereRadius_pos.trans hRp
    rw [p.nullEffectivePotential_apply]
    exact div_pos
      (p.lapseB_pos_of_gt_outerRedshiftRadius
        (p.outerRedshiftRadius_lt_photonSphereRadius.trans hRp))
      (sq_pos_of_pos hR0)
  refine ⟨max (p.criticalImpactParam + 1)
    (1 / Real.sqrt (p.nullEffectivePotential R') + 1), fun b hb ↦ ?_⟩
  have hbc : p.criticalImpactParam < b :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hb)
  have hbb : 1 / Real.sqrt (p.nullEffectivePotential R') < b :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hb)
  have hb0 := p.criticalImpactParam_pos.trans hbc
  have hinv : 1 / b ^ 2 < p.nullEffectivePotential R' := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hV_pos)] at hbb
    rw [div_lt_iff₀ (sq_pos_of_pos hb0), ← Real.sq_sqrt hV_pos.le]
    nlinarith [hbb, Real.sqrt_pos.mpr hV_pos]
  by_contra! hle
  have hle' : p.outerTurningPoint b ≤ R' := hle.le.trans (le_max_left _ _)
  have hanti := p.strictAntiOn_nullEffectivePotential.antitoneOn
    (p.photonSphereRadius_lt_outerTurningPoint hbc).le hRp.le hle'
  rw [p.nullEffectivePotential_outerTurningPoint hbc] at hanti
  linarith

/-- Asymptotic turning-point ratio: `outerTurningPoint b / b → √δ` as `b → ∞`. -/
theorem outerTurningPoint_div_tendsto (p : MonopoleBHParams) :
    Tendsto (fun b ↦ p.outerTurningPoint b / b) atTop (𝓝 (Real.sqrt p.delta)) := by
  have hB : Tendsto p.lapseB atTop (𝓝 p.delta) :=
    (tendsto_cubic_rat_atTop _ _ _ _).congr fun r ↦ (p.lapseB_apply r).symm
  have hsq : Tendsto (fun b ↦ (p.outerTurningPoint b / b) ^ 2) atTop (𝓝 p.delta) := by
    refine (hB.comp p.outerTurningPoint_tendsto_atTop).congr'
      ((eventually_gt_atTop p.criticalImpactParam).mono fun b hb ↦ ?_)
    have hb0 := p.criticalImpactParam_pos.trans hb
    have hrd := p.outerTurningPoint_pos hb
    have hV := p.nullEffectivePotential_outerTurningPoint hb
    rw [p.nullEffectivePotential_apply] at hV
    dsimp only [Function.comp_apply]
    field_simp [hb0.ne', hrd.ne'] at hV ⊢
    linear_combination hV
  refine (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr'
    ((eventually_gt_atTop p.criticalImpactParam).mono fun b hb ↦ ?_)
  exact Real.sqrt_sq (div_nonneg (p.outerTurningPoint_pos hb).le
    (p.criticalImpactParam_pos.trans hb).le)

private abbrev asympIntegrand (p : MonopoleBHParams) (rd u : ℝ) : ℝ :=
  Real.sqrt
    (p.lapseB (rd / u) / (p.invMetricA (rd / u) * (p.lapseB rd - u ^ 2 * p.lapseB (rd / u))))

private lemma one_sub_pow_le_mul_one_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u ^ 3 ≤ 3 * (1 - u ^ 2) ∧ 1 - u ^ 4 ≤ 4 * (1 - u ^ 2) ∧
      1 - u ^ 5 ≤ 5 * (1 - u ^ 2) := by
  have h1 : 1 - u ≤ 1 - u ^ 2 := by nlinarith
  have h3 : 1 - u ^ 3 = (1 - u) * (1 + u + u ^ 2) := by ring
  have h4 : 1 - u ^ 4 = (1 - u) * (1 + u + u ^ 2 + u ^ 3) := by ring
  have h5 : 1 - u ^ 5 = (1 - u) * (1 + u + u ^ 2 + u ^ 3 + u ^ 4) := by ring
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> [rw [h3]; rw [h4]; rw [h5]] <;> nlinarith

private lemma lapseB_sub_sq_mul_lapseB_div (p : MonopoleBHParams) {rd u : ℝ} (hrd : rd ≠ 0) :
    p.lapseB rd - u ^ 2 * p.lapseB (rd / u) =
      p.delta * (1 - u ^ 2) - (2 * p.mass / rd) * (1 - u ^ 3) +
        (20 * p.coupling * p.deficit / rd ^ 2) * (1 - u ^ 4) -
        (30 * p.coupling * p.deficit * p.mass / rd ^ 3) * (1 - u ^ 5) := by
  rw [p.lapseB_apply, p.lapseB_apply, p.schwarzschildRadius_apply]
  field_simp [hrd]; ring

private lemma integrableOn_inv_sqrt_one_sub_sq :
    IntegrableOn (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) (Set.Ioo 0 1) volume := by
  have hint : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_inv_sqrt_sub_right 0 1 zero_le_one)
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) (Set.Ioo 0 1) :=
    continuousOn_const.div (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_id.pow 2)))
      fun u hu ↦ (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])).ne'
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_))
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hsq : 1 - u ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  rw [Real.norm_of_nonneg (by positivity), one_div, Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow]
  exact inv_anti₀ (Real.sqrt_pos.mpr h1u) (Real.sqrt_le_sqrt hsq)

private lemma integral_Ioo_inv_sqrt_one_sub_sq :
    ∫ u in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - u ^ 2) = Real.pi / 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    integrableOn_inv_sqrt_one_sub_sq
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u :=
    fun u hu ↦ Real.hasDerivAt_arcsin (by linarith [hu.1]) (by linarith [hu.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint
    Real.continuous_arcsin.continuousWithinAt Real.continuous_arcsin.continuousWithinAt,
    Real.arcsin_one, Real.arcsin_zero, sub_zero]

private lemma asympIntegrand_bound_and_meas (p : MonopoleBHParams) :
    ∃ R0 : ℝ, max p.eventHorizon p.photonSphereRadius < R0 ∧
      ∀ rd : ℝ, R0 ≤ rd →
        AEStronglyMeasurable (asympIntegrand p rd) (volume.restrict (Set.Ioo 0 1)) ∧
          ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            ‖asympIntegrand p rd u‖ ≤ Real.sqrt (8 / p.delta) * (1 / Real.sqrt (1 - u ^ 2)) := by
  have hδ := p.delta_pos
  have hB : Tendsto p.lapseB atTop (𝓝 p.delta) :=
    (tendsto_cubic_rat_atTop _ _ _ _).congr fun r ↦ (p.lapseB_apply r).symm
  have hA : Tendsto p.invMetricA atTop (𝓝 p.delta) :=
    (tendsto_cubic_rat_atTop _ _ _ _).congr fun r ↦ (p.invMetricA_apply r).symm
  have ht1 : Tendsto (fun r : ℝ ↦ 6 * p.mass / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht2 : Tendsto (fun r : ℝ ↦ 80 * |p.coupling| * p.deficit / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have ht3 : Tendsto (fun r : ℝ ↦ 150 * |p.coupling| * p.deficit * p.mass / r ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (max p.eventHorizon p.photonSphereRadius)).and
      (((tendsto_order.mp hA).1 (p.delta / 2) (by linarith)).and
        (((tendsto_order.mp hB).1 (p.delta / 2) (by linarith)).and
          (((tendsto_order.mp hB).2 (2 * p.delta) (by linarith)).and
            (((tendsto_order.mp ht1).2 (p.delta / 6) (by linarith)).and
              (((tendsto_order.mp ht2).2 (p.delta / 6) (by linarith)).and
                ((tendsto_order.mp ht3).2 (p.delta / 6) (by linarith))))))))
  refine ⟨R0, (hR0 R0 le_rfl).1, fun rd hrd ↦ ?_⟩
  have h_pos_rd : 0 < rd :=
    (p.photonSphereRadius_pos.trans_le (le_max_right _ _)).trans_le ((hR0 R0 le_rfl).1.le.trans hrd)
  have hdiff_lb : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      p.delta / 2 * (1 - u ^ 2) ≤ p.lapseB rd - u ^ 2 * p.lapseB (rd / u) := fun u hu ↦ by
    obtain ⟨_, _, _, _, ht1', ht2', ht3'⟩ := hR0 rd hrd
    obtain ⟨h13, h14, h15⟩ := one_sub_pow_le_mul_one_sub_sq hu.1.le hu.2.le
    have h12 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h1u4 : 0 ≤ 1 - u ^ 4 := by nlinarith [hu.1, hu.2]
    have h1u5 : 0 ≤ 1 - u ^ 5 := by nlinarith [hu.1, hu.2]
    have hb1 : (2 * p.mass / rd) * (1 - u ^ 3) ≤ p.delta / 6 * (1 - u ^ 2) := by
      calc (2 * p.mass / rd) * (1 - u ^ 3) ≤ (2 * p.mass / rd) * (3 * (1 - u ^ 2)) :=
            mul_le_mul_of_nonneg_left h13 (by have := p.mass_pos; positivity)
        _ = (6 * p.mass / rd) * (1 - u ^ 2) := by ring
        _ ≤ (p.delta / 6) * (1 - u ^ 2) := mul_le_mul_of_nonneg_right ht1'.le h12.le
    have hb2 : -(p.delta / 6 * (1 - u ^ 2)) ≤
        (20 * p.coupling * p.deficit / rd ^ 2) * (1 - u ^ 4) := by
      have habs : |(20 * p.coupling * p.deficit / rd ^ 2) * (1 - u ^ 4)| ≤
          p.delta / 6 * (1 - u ^ 2) := by
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
          abs_of_nonneg p.deficit_nonneg, abs_of_pos (sq_pos_of_pos h_pos_rd),
          abs_of_nonneg h1u4]
        calc (20 * |p.coupling| * p.deficit / rd ^ 2) * (1 - u ^ 4)
            ≤ (20 * |p.coupling| * p.deficit / rd ^ 2) * (4 * (1 - u ^ 2)) :=
              mul_le_mul_of_nonneg_left h14 (by have := p.deficit_nonneg; positivity)
          _ = (80 * |p.coupling| * p.deficit / rd ^ 2) * (1 - u ^ 2) := by ring
          _ ≤ (p.delta / 6) * (1 - u ^ 2) := mul_le_mul_of_nonneg_right ht2'.le h12.le
      exact (abs_le.mp habs).1
    have hb3 : (30 * p.coupling * p.deficit * p.mass / rd ^ 3) * (1 - u ^ 5) ≤
        p.delta / 6 * (1 - u ^ 2) := by
      have habs : |(30 * p.coupling * p.deficit * p.mass / rd ^ 3) * (1 - u ^ 5)| ≤
          p.delta / 6 * (1 - u ^ 2) := by
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 30), abs_of_nonneg p.deficit_nonneg,
          abs_of_pos p.mass_pos, abs_of_pos (pow_pos h_pos_rd 3), abs_of_nonneg h1u5]
        calc (30 * |p.coupling| * p.deficit * p.mass / rd ^ 3) * (1 - u ^ 5)
            ≤ (30 * |p.coupling| * p.deficit * p.mass / rd ^ 3) * (5 * (1 - u ^ 2)) :=
              mul_le_mul_of_nonneg_left h15
                (by have := p.deficit_nonneg; have := p.mass_pos; positivity)
          _ = (150 * |p.coupling| * p.deficit * p.mass / rd ^ 3) * (1 - u ^ 2) := by ring
          _ ≤ (p.delta / 6) * (1 - u ^ 2) := mul_le_mul_of_nonneg_right ht3'.le h12.le
      exact (abs_le.mp habs).2
    rw [lapseB_sub_sq_mul_lapseB_div p h_pos_rd.ne']; linarith
  have h_ru_ge : ∀ u ∈ Set.Ioo (0 : ℝ) 1, R0 ≤ rd / u := fun u hu ↦
    hrd.trans ((le_div_iff₀ hu.1).mpr (by nlinarith [hu.2]))
  have h_ru_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < rd / u := fun u hu ↦ div_pos h_pos_rd hu.1
  have hcont : ContinuousOn (asympIntegrand p rd) (Set.Ioo 0 1) := by
    have hdiv : ContinuousOn (fun u : ℝ ↦ rd / u) (Set.Ioo 0 1) :=
      continuousOn_const.div continuousOn_id fun _ hu ↦ hu.1.ne'
    have hB_cont : ContinuousOn (fun u : ℝ ↦ p.lapseB (rd / u)) (Set.Ioo 0 1) := by
      have heq : Set.EqOn (fun u : ℝ ↦ p.lapseB (rd / u)) (fun u : ℝ ↦
          p.delta - p.schwarzschildRadius / (rd / u) + 20 * p.coupling * p.deficit / (rd / u) ^ 2 -
            30 * p.coupling * p.deficit * p.mass / (rd / u) ^ 3) (Set.Ioo 0 1) :=
        fun u _ ↦ p.lapseB_apply _
      refine (((continuousOn_const.sub (continuousOn_const.div hdiv fun u hu ↦
        (h_ru_pos u hu).ne')).add (continuousOn_const.div (hdiv.pow 2) fun u hu ↦
          pow_ne_zero 2 (h_ru_pos u hu).ne')).sub
        (continuousOn_const.div (hdiv.pow 3) fun u hu ↦
          pow_ne_zero 3 (h_ru_pos u hu).ne')).congr heq
    have hA_cont : ContinuousOn (fun u : ℝ ↦ p.invMetricA (rd / u)) (Set.Ioo 0 1) := by
      have heq : Set.EqOn (fun u : ℝ ↦ p.invMetricA (rd / u)) (fun u : ℝ ↦
          p.delta - p.schwarzschildRadius / (rd / u) + 14 * p.coupling * p.deficit / (rd / u) ^ 2 -
            18 * p.coupling * p.deficit * p.mass / (rd / u) ^ 3) (Set.Ioo 0 1) :=
        fun u _ ↦ p.invMetricA_apply _
      refine (((continuousOn_const.sub (continuousOn_const.div hdiv fun u hu ↦
        (h_ru_pos u hu).ne')).add (continuousOn_const.div (hdiv.pow 2) fun u hu ↦
          pow_ne_zero 2 (h_ru_pos u hu).ne')).sub
        (continuousOn_const.div (hdiv.pow 3) fun u hu ↦
          pow_ne_zero 3 (h_ru_pos u hu).ne')).congr heq
    refine ContinuousOn.sqrt (hB_cont.div (hA_cont.mul (continuousOn_const.sub
      ((continuousOn_id.pow 2).mul hB_cont))) fun u hu ↦ ?_)
    have hA_pos := (half_pos hδ).trans (hR0 (rd / u) (h_ru_ge u hu)).2.1
    have hD_pos := lt_of_lt_of_le (mul_pos (half_pos hδ) (by nlinarith [hu.1, hu.2]))
      (hdiff_lb u hu)
    exact mul_ne_zero hA_pos.ne' hD_pos.ne'
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, fun u hu ↦ ?_⟩
  obtain ⟨_, hAu, _, hBu, _⟩ := hR0 (rd / u) (h_ru_ge u hu)
  have h12 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hAu' : p.delta / 2 < p.invMetricA (rd / u) := hAu
  have hBu' : p.lapseB (rd / u) < 2 * p.delta := hBu
  have hD' : p.delta / 2 * (1 - u ^ 2) ≤ p.lapseB rd - u ^ 2 * p.lapseB (rd / u) := hdiff_lb u hu
  have hA_pos : 0 < p.invMetricA (rd / u) := (half_pos hδ).trans hAu'
  dsimp only [asympIntegrand]
  have h1s : Real.sqrt (8 / p.delta * (1 / (1 - u ^ 2))) =
      Real.sqrt (8 / p.delta) * (1 / Real.sqrt (1 - u ^ 2)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← h1s]
  apply Real.sqrt_le_sqrt
  have hden : (p.delta / 2) * (p.delta / 2 * (1 - u ^ 2)) ≤
      p.invMetricA (rd / u) * (p.lapseB rd - u ^ 2 * p.lapseB (rd / u)) :=
    mul_le_mul hAu'.le hD' (mul_pos (half_pos hδ) h12).le hA_pos.le
  calc p.lapseB (rd / u) / (p.invMetricA (rd / u) * (p.lapseB rd - u ^ 2 * p.lapseB (rd / u)))
      ≤ (2 * p.delta) / ((p.delta / 2) * (p.delta / 2 * (1 - u ^ 2))) :=
        div_le_div₀ (by positivity) hBu'.le (mul_pos (half_pos hδ) (mul_pos (half_pos hδ) h12)) hden
    _ = 8 / p.delta * (1 / (1 - u ^ 2)) := by field_simp [hδ.ne', h12.ne']; ring

private lemma integral_ofkIntegrand_Ioi_eq_Ioo (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b)
    (hintH : IntegrableOn (asympIntegrand p (p.outerTurningPoint b)) (Set.Ioo 0 1) volume) :
    ∫ r in Set.Ioi (p.outerTurningPoint b), p.ofkIntegrand b r =
      ∫ u in Set.Ioo (0 : ℝ) 1, asympIntegrand p (p.outerTurningPoint b) u := by
  let rd := p.outerTurningPoint b; let f := p.ofkIntegrand b
  have hb0 := p.criticalImpactParam_pos.trans hb
  have hrd_pos := p.outerTurningPoint_pos hb
  have hintIoi := p.integrableOn_ofkIntegrand_Ioi hb hHor
  have hB_rd : 0 < p.lapseB rd :=
    p.lapseB_pos_of_gt_outerRedshiftRadius (p.outerRedshiftRadius_lt_outerTurningPoint hb)
  have hV_rd : b ^ 2 * p.lapseB rd = rd ^ 2 := by
    have hV := p.nullEffectivePotential_outerTurningPoint hb
    rw [p.nullEffectivePotential_apply] at hV
    field_simp [hb0.ne', hrd_pos.ne'] at hV
    rw [mul_comm] at hV; exact hV
  have hsub : ∀ R : ℝ, rd < R →
      ∫ r in rd..R, f r = ∫ u in (rd / R)..1, asympIntegrand p rd u := by
    intro R hR; have hR0 := hrd_pos.trans hR; have hu₀ := div_pos hrd_pos hR0
    have hu₀_lt := (div_lt_one hR0).mpr hR; let φ : ℝ → ℝ := fun u ↦ rd / u
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (f := φ)
      (f' := fun u ↦ -rd / u ^ 2) (g := f)
      (by rw [Set.uIcc_of_le hu₀_lt.le]; exact (continuousOn_const.div continuousOn_id
        fun u hu ↦ (hu₀.trans_le hu.1).ne'))
      (fun u hu ↦ ((hasDerivAt_const u rd).fun_div (hasDerivAt_id' u)
        (hu₀.trans (min_eq_left hu₀_lt.le ▸ hu.1)).ne').congr_deriv (by ring))
      (fun _ _ ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrd_pos.le) (sq_nonneg _))
    rw [show φ (rd / R) = R by
        dsimp only [φ]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hrd_pos.ne'],
      show φ 1 = rd by dsimp only [φ]; exact div_one rd,
      intervalIntegral.integral_symm rd R] at hcomp
    rw [← neg_neg (∫ x in rd..R, f x), ← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_iff.mpr
      (measure_mono_null (fun u hu ↦ ?_) (measure_singleton 1)))
    change u = 1; by_contra hu1; apply hu; intro hmem; rw [Set.uIoc_of_le hu₀_lt.le] at hmem
    have hu_pos := hu₀.trans hmem.1; have hu_lt := hmem.2.lt_of_ne hu1
    have hr_gt : rd < rd / u := (lt_div_iff₀ hu_pos).mpr (by nlinarith)
    have hr_pos := hrd_pos.trans hr_gt
    have hA_r := p.invMetricA_pos_of_gt_eventHorizon (hHor.trans hr_gt)
    have h1V : 0 < 1 - b ^ 2 * p.nullEffectivePotential (rd / u) := by
      rw [sub_pos, ← lt_div_iff₀' (sq_pos_of_pos hb0),
        ← p.nullEffectivePotential_outerTurningPoint hb]
      exact p.strictAntiOn_nullEffectivePotential
        (p.photonSphereRadius_lt_outerTurningPoint hb).le
        ((p.photonSphereRadius_lt_outerTurningPoint hb).trans hr_gt).le hr_gt
    have h1V_eq : 1 - b ^ 2 * p.nullEffectivePotential (rd / u) =
        (p.lapseB rd - u ^ 2 * p.lapseB (rd / u)) / p.lapseB rd := by
      rw [p.nullEffectivePotential_apply, div_pow, div_div_eq_mul_div,
        sub_div, div_self hB_rd.ne']
      congr 1
      rw [← hV_rd, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hb0.ne'),
        mul_comm (p.lapseB (rd / u))]
    have hdiff_pos : 0 < p.lapseB rd - u ^ 2 * p.lapseB (rd / u) := by
      rw [h1V_eq, lt_div_iff₀ hB_rd, zero_mul] at h1V; exact h1V
    have hr_pow : (rd / u) ^ 4 / (rd / u) ^ 8 * (rd / u ^ 2) ^ 2 = 1 / rd ^ 2 := by
      have hrd2 : rd ≠ 0 := hrd_pos.ne'
      have hu2 : u ≠ 0 := hu_pos.ne'
      field_simp
    dsimp only [Function.comp_apply, f, φ, asympIntegrand]
    rw [show -(p.ofkIntegrand b (rd / u) * (-rd / u ^ 2)) =
      p.ofkIntegrand b (rd / u) * (rd / u ^ 2) by ring,
      p.ofkIntegrand_mul_eq_sqrt b (rd / u) (rd / u ^ 2) (by positivity)]
    congr 1; rw [p.eval_orbitalPolyFour_eq b hr_pos.ne',
      p.eval_orbitalPolyEight_eq_mul_one_sub b hr_pos.ne', h1V_eq]
    have h1 : (rd / u) ^ 8 ≠ 0 := pow_ne_zero 8 (div_ne_zero hrd_pos.ne' hu_pos.ne')
    have h2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    have hfrac : b ^ 2 * (rd / u) ^ 4 * p.lapseB (rd / u) /
        ((rd / u) ^ 8 * p.invMetricA (rd / u) *
          ((p.lapseB rd - u ^ 2 * p.lapseB (rd / u)) / p.lapseB rd)) *
        (rd / u ^ 2) ^ 2 =
      ((rd / u) ^ 4 / (rd / u) ^ 8 * (rd / u ^ 2) ^ 2) *
        ((b ^ 2 * p.lapseB rd) *
          (p.lapseB (rd / u) /
            (p.invMetricA (rd / u) * (p.lapseB rd - u ^ 2 * p.lapseB (rd / u))))) := by
      field_simp [h1, h2, hA_r.ne', hB_rd.ne', hdiff_pos.ne']
    rw [hfrac, hr_pow, hV_rd, one_div, inv_mul_cancel_left₀ (pow_ne_zero 2 hrd_pos.ne')]
  have hlim_rhs : Tendsto (fun R : ℝ ↦ ∫ u in (rd / R)..1, asympIntegrand p rd u)
      atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, asympIntegrand p rd u)) := by
    have ht_ind : Tendsto (fun R : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
        Set.indicator (Set.Ioc (rd / R) 1) (asympIntegrand p rd) u)
        atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, asympIntegrand p rd u)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun u ↦ ‖asympIntegrand p rd u‖) ?_ ?_ hintH.norm ?_
      · exact (eventually_gt_atTop rd).mono fun _ _ ↦
          hintH.aestronglyMeasurable.indicator measurableSet_Ioc
      · exact Filter.Eventually.of_forall fun R ↦ ae_of_all _ fun u ↦
          norm_indicator_le_norm_self _ _
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
        have hlt : ∀ᶠ R in atTop, rd / R < u :=
          (tendsto_order.mp (tendsto_const_nhds.div_atTop tendsto_id)).2 u hu.1
        refine tendsto_const_nhds.congr' (hlt.mono fun R hR ↦ ?_)
        exact (Set.indicator_of_mem (⟨hR, hu.2.le⟩ : u ∈ Set.Ioc (rd / R) 1) _).symm
    refine ht_ind.congr' ((eventually_gt_atTop rd).mono fun R hR ↦ ?_)
    have hlt1 : rd / R < 1 := (div_lt_one (hrd_pos.trans hR)).mpr hR
    have hpos0 : 0 < rd / R := div_pos hrd_pos (hrd_pos.trans hR)
    dsimp only
    rw [intervalIntegral.integral_of_le hlt1.le, setIntegral_indicator measurableSet_Ioc,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc (rd / R) 1 = Set.Ioo (rd / R) 1 by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h0, h1, _⟩ ↦ ⟨h1, h0.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hpos0.trans h1, h2⟩, h1, h2.le⟩⟩,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact tendsto_nhds_unique
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi rd hintIoi tendsto_id)
    (hlim_rhs.congr' ((eventually_gt_atTop rd).mono fun R hR ↦ (hsub R hR).symm))

/-- Asymptotic gravitational light deflection angle:
`lightDeflectionAngle b → π * (1 / √δ - 1)` as `b → ∞` (recovering `0` when `δ = 1`). -/
theorem lightDeflectionAngle_tendsto (p : MonopoleBHParams) :
    Tendsto p.lightDeflectionAngle atTop (𝓝 (Real.pi * (1 / Real.sqrt p.delta - 1))) := by
  obtain ⟨R0, hR0_gt, hbound⟩ := asympIntegrand_bound_and_meas p
  have hB : Tendsto p.lapseB atTop (𝓝 p.delta) :=
    (tendsto_cubic_rat_atTop _ _ _ _).congr fun r ↦ (p.lapseB_apply r).symm
  have hA : Tendsto p.invMetricA atTop (𝓝 p.delta) :=
    (tendsto_cubic_rat_atTop _ _ _ _).congr fun r ↦ (p.invMetricA_apply r).symm
  have hrd_top := p.outerTurningPoint_tendsto_atTop
  have hdom_int : IntegrableOn
      (fun u : ℝ ↦ Real.sqrt (8 / p.delta) * (1 / Real.sqrt (1 - u ^ 2)))
      (Set.Ioo 0 1) volume :=
    integrableOn_inv_sqrt_one_sub_sq.const_mul _
  have h_ev_R0 : ∀ᶠ b in atTop, R0 ≤ p.outerTurningPoint b :=
    hrd_top.eventually (eventually_ge_atTop R0)
  have h_pt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun b ↦ asympIntegrand p (p.outerTurningPoint b) u) atTop
        (𝓝 (1 / Real.sqrt p.delta * (1 / Real.sqrt (1 - u ^ 2)))) := fun u hu ↦ by
    have hru_top : Tendsto (fun b ↦ p.outerTurningPoint b / u) atTop atTop :=
      hrd_top.atTop_div_const hu.1
    have hBu := hB.comp hru_top
    have hAu := hA.comp hru_top
    have hBrd := hB.comp hrd_top
    have hden_lim : Tendsto (fun b ↦ p.invMetricA (p.outerTurningPoint b / u) *
        (p.lapseB (p.outerTurningPoint b) - u ^ 2 * p.lapseB (p.outerTurningPoint b / u)))
        atTop (𝓝 (p.delta * (p.delta - u ^ 2 * p.delta))) :=
      hAu.mul (hBrd.sub (tendsto_const_nhds.mul hBu))
    have h12 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hdp : p.delta - u ^ 2 * p.delta = p.delta * (1 - u ^ 2) := by ring
    have hden_ne : p.delta * (p.delta - u ^ 2 * p.delta) ≠ 0 := by
      rw [hdp]; exact mul_ne_zero p.delta_ne_zero (mul_ne_zero p.delta_ne_zero h12.ne')
    have hq_lim := Real.continuous_sqrt.continuousAt.tendsto.comp (hBu.div hden_lim hden_ne)
    rw [show Real.sqrt (p.delta / (p.delta * (p.delta - u ^ 2 * p.delta))) =
        1 / Real.sqrt p.delta * (1 / Real.sqrt (1 - u ^ 2)) by
      rw [show p.delta / (p.delta * (p.delta - u ^ 2 * p.delta)) =
        (1 / p.delta) * (1 / (1 - u ^ 2)) by field_simp [p.delta_ne_zero, h12.ne'],
        Real.sqrt_mul (one_div_nonneg.mpr p.delta_pos.le), Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_div zero_le_one, Real.sqrt_one]] at hq_lim
    exact hq_lim
  have h_int_lim : Tendsto
      (fun b ↦ ∫ u in Set.Ioo (0 : ℝ) 1, asympIntegrand p (p.outerTurningPoint b) u)
      atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1,
        1 / Real.sqrt p.delta * (1 / Real.sqrt (1 - u ^ 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u ↦ Real.sqrt (8 / p.delta) * (1 / Real.sqrt (1 - u ^ 2))) ?_ ?_ hdom_int ?_
    · exact h_ev_R0.mono fun b hb ↦ (hbound _ hb).1
    · exact h_ev_R0.mono fun b hb ↦ (ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun u hu ↦ (hbound _ hb).2 u hu)
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall h_pt)
  have hIoi_lim : Tendsto
      (fun b ↦ ∫ r in Set.Ioi (p.outerTurningPoint b), p.ofkIntegrand b r) atTop
      (𝓝 (1 / Real.sqrt p.delta * (Real.pi / 2))) := by
    have hval : ∫ u in Set.Ioo (0 : ℝ) 1,
        1 / Real.sqrt p.delta * (1 / Real.sqrt (1 - u ^ 2)) =
        1 / Real.sqrt p.delta * (Real.pi / 2) := by
      rw [integral_const_mul, integral_Ioo_inv_sqrt_one_sub_sq]
    rw [← hval]
    refine h_int_lim.congr' (((eventually_gt_atTop p.criticalImpactParam).and h_ev_R0).mono
      fun b ⟨hb, hR⟩ ↦ ?_)
    have hHor : p.eventHorizon < p.outerTurningPoint b :=
      (hR0_gt.trans_le' (le_max_left _ _)).trans_le hR
    have hintH : IntegrableOn (asympIntegrand p (p.outerTurningPoint b)) (Set.Ioo 0 1) volume :=
      hdom_int.mono' (hbound _ hR).1 ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun u hu ↦ (hbound _ hR).2 u hu))
    exact (p.integral_ofkIntegrand_Ioi_eq_Ioo hb hHor hintH).symm
  have h_fin := (hIoi_lim.const_mul 2).sub_const Real.pi
  rw [show 2 * (1 / Real.sqrt p.delta * (Real.pi / 2)) - Real.pi =
    Real.pi * (1 / Real.sqrt p.delta - 1) by ring] at h_fin
  exact h_fin

end MonopoleBHParams

/-- For any global monopole black hole (`0 < Δ`, so `δ < 1`) and any Schwarzschild black hole
(`Δ = 0`, `δ = 1`), the monopole light deflection angle strictly exceeds the Schwarzschild
deflection angle for all sufficiently large impact parameters `b`. -/
theorem eventually_lightDeflectionAngle_sbh_lt (p ps : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hΔs : ps.deficit = 0) :
    ∀ᶠ b in atTop, ps.lightDeflectionAngle b < p.lightDeflectionAngle b := by
  have hp := p.lightDeflectionAngle_tendsto
  have hps := ps.lightDeflectionAngle_tendsto
  have hδs : ps.delta = 1 := by rw [ps.delta_apply, hΔs, sub_zero]
  have h0 : Real.pi * (1 / Real.sqrt ps.delta - 1) = 0 := by
    rw [hδs, Real.sqrt_one, div_one, sub_self, mul_zero]
  have hpos : 0 < Real.pi * (1 / Real.sqrt p.delta - 1) := by
    have hδ_lt : p.delta < 1 := by rw [p.delta_apply]; linarith
    have hs_lt : Real.sqrt p.delta < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt p.delta_pos.le hδ_lt
    have hinv : 1 < 1 / Real.sqrt p.delta := (one_lt_div (Real.sqrt_pos.mpr p.delta_pos)).mpr hs_lt
    exact mul_pos Real.pi_pos (sub_pos.mpr hinv)
  rw [h0] at hps
  exact ((tendsto_order.mp hps).2 (Real.pi * (1 / Real.sqrt p.delta - 1) / 2)
    (half_pos hpos)).mp (((tendsto_order.mp hp).1 (Real.pi * (1 / Real.sqrt p.delta - 1) / 2)
      (by linarith)).mono fun b hp' hps' ↦ hps'.trans hp')

namespace MonopoleBHParams

/-! ### 3. Concrete Deflecting Non-Vacuity Witness (`typicalMonopoleParams`, `b = 10`) -/

/-- Concrete non-vacuity witness on `typicalMonopoleParams` (`M = 1`, `Δ = 3/10`, `α = 1/5`) with
impact parameter `b = 10 > b_p`: `r_+ < 27/10 < r_f < r_p < r_d < 10`, `0 < ofkDeltaPhi`, and
improper integrability on `(r_d, ∞)`. -/
theorem typicalMonopoleParams_deflecting_witness :
    typicalMonopoleParams.criticalImpactParam < 10 ∧
      typicalMonopoleParams.eventHorizon < typicalMonopoleParams.innerTurningPoint 10 ∧
      typicalMonopoleParams.eventHorizon < typicalMonopoleParams.outerTurningPoint 10 ∧
      typicalMonopoleParams.outerTurningPoint 10 < 10 ∧
      0 < typicalMonopoleParams.ofkDeltaPhi 10 10 ∧
      IntegrableOn (fun r ↦ Real.sqrt ((typicalMonopoleParams.orbitalPolyFour 10).eval r /
          (typicalMonopoleParams.orbitalPolyEight 10).eval r))
        (Set.Ioi (typicalMonopoleParams.outerTurningPoint 10)) volume := by
  let p := typicalMonopoleParams; have hsp := typicalMonopoleParams_photonSphere_spec
  have hsh := typicalMonopoleParams_horizon_ordering
  have hreg : _ ∨ p.coupling ≤ 0 := Or.inl hsp.1
  have hb : p.criticalImpactParam < 10 := by linarith [hsp.2.2.2.2]
  have hrp : p.eventHorizon < 27 / 10 := (p.invMetricA_pos_iff_of_discr_neg hsh.1
    (by norm_num)).mp (by
      simp [p, invMetricA_apply, delta_apply, schwarzschildRadius_apply]; norm_num)
  have hV27 : p.nullEffectivePotential (27 / 10) < 1 / 10 ^ 2 := by
    simp [p, nullEffectivePotential_apply, lapseB_apply, delta_apply, schwarzschildRadius_apply]
    norm_num
  have hV10 : p.nullEffectivePotential 10 < 1 / 10 ^ 2 := by
    simp [p, nullEffectivePotential_apply, lapseB_apply, delta_apply, schwarzschildRadius_apply]
    norm_num
  have hrf := p.innerTurningPoint_spec hreg hb
  have hHor_rf : p.eventHorizon < p.innerTurningPoint 10 := hrp.trans (by
    by_contra! hle; have := (p.strictMonoOn_nullEffectivePotential_of_horizons hreg).monotoneOn
      ⟨hrf.1.1.le, hrf.1.2.le⟩ ⟨(hsh.2.2.2.trans hrp).le, by linarith [hsp.2.1]⟩ hle
    linarith [hrf.2])
  have hHor_rd := hHor_rf.trans (p.innerTurningPoint_lt_outerTurningPoint hreg hb)
  have hrd_10 : p.outerTurningPoint 10 < 10 := by
    by_contra! hle; have := p.strictAntiOn_nullEffectivePotential.antitoneOn
      (by linarith [hsp.2.2.1] : p.photonSphereRadius ≤ 10)
      (p.photonSphereRadius_lt_outerTurningPoint hb).le hle
    linarith [p.nullEffectivePotential_outerTurningPoint hb]
  exact ⟨hb, hHor_rf, hHor_rd, hrd_10, by
    rw [ofkDeltaPhi_apply]; exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (p.intervalIntegrable_ofkIntegrand hb hHor_rd hrd_10.le) (fun r hr ↦ Real.sqrt_pos.mpr
        (p.orbitalPolyEight_pos_of_gt_outerTurningPoint hb hHor_rd.le hr.1).2) hrd_10,
    p.integrableOn_ofkIntegrand_Ioi hb hHor_rd⟩

/-! ### 4. Critical Orbit Divergence (`b = b_p`, line 638) -/

/-- Non-integrability of the critical null orbital integrand (`b = b_p`) on `(r_p, r_p + 1]`
whenever `eventHorizon < photonSphereRadius`, confirming critical orbits spiral infinitely around
the photon sphere rather than terminating in a finite Lauricella integral. -/
theorem not_integrableOn_critical_Ioc (p : MonopoleBHParams)
    (hHor : p.eventHorizon < p.photonSphereRadius) :
    ¬ IntegrableOn
      (fun r ↦ Real.sqrt ((p.orbitalPolyFour p.criticalImpactParam).eval r /
        (p.orbitalPolyEight p.criticalImpactParam).eval r))
      (Set.Ioc p.photonSphereRadius (p.photonSphereRadius + 1)) volume := by
  intro hint; let b := p.criticalImpactParam; let rp := p.photonSphereRadius
  obtain ⟨R6, hR6⟩ := (le_rootMultiplicity_iff (p.orbitalPolyEight_ne_zero b)).mp
    p.two_le_rootMultiplicity_orbitalPolyEight_critical
  have hR6_pos : ∀ r, rp < r → 0 < R6.eval r := fun r hr ↦ by
    have hr0 := p.photonSphereRadius_pos.trans hr
    have h8 : 0 < (p.orbitalPolyEight b).eval r := by
      rw [p.eval_orbitalPolyEight_eq_mul_one_sub b hr0.ne']
      refine mul_pos (mul_pos (pow_pos hr0 8) (p.invMetricA_pos_of_gt_eventHorizon
        (hHor.trans hr))) ?_
      rw [sub_pos, ← lt_div_iff₀' (sq_pos_of_pos p.criticalImpactParam_pos),
        ← p.nullEffectivePotential_photonSphereRadius_eq]
      exact p.strictAntiOn_nullEffectivePotential le_rfl hr.le hr
    rw [hR6, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h8
    exact pos_of_mul_pos_right h8 (sq_nonneg _)
  obtain ⟨r_min, hm_mem, hr_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : rp ≤ rp + 1))
    (p.orbitalPolyFour b).continuous.continuousOn
  obtain ⟨r_max, _, hr_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : rp ≤ rp + 1)) R6.continuous.continuousOn
  let m4 := (p.orbitalPolyFour b).eval r_min; let M6 := R6.eval r_max
  let c := Real.sqrt (m4 / M6)
  have hm4 : 0 < m4 := p.orbitalPolyFour_pos_of_gt_outerRedshiftRadius
    p.criticalImpactParam_ne_zero (p.outerRedshiftRadius_lt_photonSphereRadius.trans_le hm_mem.1)
  have hM6 : 0 < M6 := (hR6_pos (rp + 1) (by linarith)).trans_le
    (hr_max (Set.right_mem_Icc.mpr (by linarith)))
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hm4 hM6)
  have hcont : ContinuousOn (fun r : ℝ ↦ c * (r - rp) ^ (-1 : ℝ)) (Set.Ioo rp (rp + 1)) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow continuousOn_const
      fun _ hr ↦ Or.inl (sub_pos.mpr hr.1).ne')
  have hc_int : IntegrableOn (fun r ↦ c * (r - rp) ^ (-1 : ℝ)) (Set.Ioo rp (rp + 1)) volume :=
    (hint.mono_set Set.Ioo_subset_Ioc_self).mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun r hr ↦ by
        have hr_sub := sub_pos.mpr hr.1; have h6_pos := hR6_pos r hr.1
        have h4 : m4 ≤ (p.orbitalPolyFour b).eval r := hr_min (Set.Ioo_subset_Icc_self hr)
        have h6 : R6.eval r ≤ M6 := hr_max (Set.Ioo_subset_Icc_self hr)
        rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hr_sub.le _))]
        refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, Real.sq_sqrt (div_pos hm4 hM6).le,
          Real.rpow_neg_one, inv_pow, ← div_eq_mul_inv, div_div, mul_comm M6 _, hR6, eval_mul,
          eval_pow, eval_sub, eval_X, eval_C]
        gcongr; exact hm4.le.trans h4))
  have h_shift : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 : ℝ)) volume 0 1 := by
    have hrpow : IntegrableOn (fun r ↦ (r - rp) ^ (-1 : ℝ)) (Set.Ioo rp (rp + 1)) volume :=
      IntegrableOn.congr_fun (hc_int.const_mul c⁻¹) (fun r _ ↦ by simp [hc.ne']) measurableSet_Ioo
    simpa using ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : rp ≤ rp + 1)).mpr
      hrpow).comp_add_right rp
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h_shift; linarith

/-- Non-integrability of the critical orbital integrand whenever `coupling ≤ 0`. -/
theorem not_integrableOn_critical_Ioc_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) :
    ¬ IntegrableOn
      (fun r ↦ Real.sqrt ((p.orbitalPolyFour p.criticalImpactParam).eval r /
        (p.orbitalPolyEight p.criticalImpactParam).eval r))
      (Set.Ioc p.photonSphereRadius (p.photonSphereRadius + 1)) volume :=
  p.not_integrableOn_critical_Ioc (p.eventHorizon_lt_photonSphereRadius_of_coupling_nonpos hα)

/-- Non-integrability of the critical orbital integrand in the Schwarzschild limit (`Δ = 0`). -/
theorem not_integrableOn_critical_Ioc_of_deficit_zero (p : MonopoleBHParams)
    (hΔ : p.deficit = 0) :
    ¬ IntegrableOn
      (fun r ↦ Real.sqrt ((p.orbitalPolyFour p.criticalImpactParam).eval r /
        (p.orbitalPolyEight p.criticalImpactParam).eval r))
      (Set.Ioc p.photonSphereRadius (p.photonSphereRadius + 1)) volume :=
  p.not_integrableOn_critical_Ioc (p.eventHorizon_lt_photonSphereRadius_of_deficit_zero hΔ)

/-- Non-vacuity witness: critical orbital divergence on `typicalMonopoleParams`. -/
theorem typicalMonopoleParams_critical_not_integrable :
    ¬ IntegrableOn
      (fun r ↦ Real.sqrt ((typicalMonopoleParams.orbitalPolyFour
          typicalMonopoleParams.criticalImpactParam).eval r /
        (typicalMonopoleParams.orbitalPolyEight
          typicalMonopoleParams.criticalImpactParam).eval r))
      (Set.Ioc typicalMonopoleParams.photonSphereRadius
        (typicalMonopoleParams.photonSphereRadius + 1)) volume :=
  typicalMonopoleParams.not_integrableOn_critical_Ioc
    (typicalMonopoleParams_deflecting_witness.2.1.trans
      (typicalMonopoleParams.innerTurningPoint_spec
        (Or.inl typicalMonopoleParams_photonSphere_spec.1)
        typicalMonopoleParams_deflecting_witness.1).1.2)

end MonopoleBHParams

end

end Papers.arxiv_2409_17031

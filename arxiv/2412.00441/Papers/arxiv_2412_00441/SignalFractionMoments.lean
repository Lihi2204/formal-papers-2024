module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00441.PoissonVehicleMoments

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# PLCP Conditional Success Probability Moments

Formalizes the 2D Poisson line process intensity `plpLineIntensity2D`, marked PLCP line-vehicle
Poisson random measure `plcpProb`, conditional success probability `plcpCondSuccessProb`, and
exact complex (`Re b ≥ 0` for `0 < p ≤ 1`, and all `b : ℂ` for `0 < p < 1`) and arbitrary real
(`b : ℝ`, including `b = -1`) `b`-th moment formulas (`Lemma 3`, `main.tex:567-578`) from
`arXiv:2412.00441v1` (Section 4.2).

## Main declarations

- `plpLineIntensity2D`, `plpLineIntensity2D_def`, `integral_plpLineIntensity2D_eq`: 2D PLP
  intensity measure on `(0, ∞) × [0, 2π)` and iterated integral evaluation.
- `plcpIntensity`, `plcpProb`, `plcpCondSuccessProb`, `plcpCondSuccessProb_pos`,
  `plcpCondSuccessProb_le_one`, `plcpMomentExpr`, `plcpMomentExpr_ofReal`: PLCP marked Cox
  probability space, conditional success probability, and closed-form moment expression.
- `plcp_moment_eq_of_re_nonneg`, `plcp_moment_eq`, `plcp_real_moment_eq`: exact complex
  (`0 ≤ b.re` and general `b : ℂ`) and real (`b : ℝ`) `b`-th moment identities for PLCP
  (`Lemma 3`).

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 4.2, Lemma 3 (`le:lemm_md1`): `plpLineIntensity2D`, `plcpIntensity`,
    `plcpProb`, `plcpCondSuccessProb`, `plcpMomentExpr`, `plcp_moment_eq_of_re_nonneg`,
    `plcp_moment_eq`, `plcp_real_moment_eq`.

## Formalization notes

See `BinomialMomentsAndDetection` for the missing outer parentheses in `main.tex:560-561`
(`eq:eq_md2`) and the Lemma 4 / Corollary 1 (`eq:cor_2`) errata.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_00441

/-! ### Section 4.2: PLCP Line Intensity and Moment Formulas (`Lemma 3`) -/

/-- Two-dimensional intensity measure `lamL dr dθ` of the Poisson line process (PLP) on
`(0, ∞) × [0, 2π)` in normal coordinates `(r, θ)`. -/
def plpLineIntensity2D (lamL : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal lamL) • (volume.restrict (Ioi 0 ×ˢ Ico 0 (2 * Real.pi)))

/-- Defining equation for `plpLineIntensity2D`. -/
theorem plpLineIntensity2D_def (lamL : ℝ) :
    plpLineIntensity2D lamL =
      (ENNReal.ofReal lamL) • (volume.restrict (Ioi 0 ×ˢ Ico 0 (2 * Real.pi))) := (rfl)

/-- `plpLineIntensity2D lamL` is `σ`-finite. -/
theorem sigmaFinite_plpLineIntensity2D (lamL : ℝ) : SigmaFinite (plpLineIntensity2D lamL) := by
  rw [plpLineIntensity2D_def]
  exact sigmaFinite_ofReal_smul _ _

/-- Iterated integral evaluation against `plpLineIntensity2D lamL` for `lamL ≥ 0`. -/
theorem integral_plpLineIntensity2D_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {lamL : ℝ} (hlamL : 0 ≤ lamL)
    {H : ℝ × ℝ → E} (hH : Integrable H (plpLineIntensity2D lamL)) :
    ∫ x, H x ∂(plpLineIntensity2D lamL) =
      lamL • ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi), H (r, θ) := by
  rcases eq_or_lt_of_le hlamL with rfl | hpos
  · simp [plpLineIntensity2D_def]
  · have hH' : Integrable H
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ico (0 : ℝ) (2 * Real.pi)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hpos).ne'
        ENNReal.ofReal_ne_top).mp hH
    rw [plpLineIntensity2D_def, integral_smul_measure, ENNReal.toReal_ofReal hlamL,
      Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hH']
    congr 1; refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Intensity measure on `(ℝ × ℝ) × Measure ℝ` for the independently marked PLCP line-vehicle
Poisson random measure. -/
def plcpIntensity (lamV lamL : ℝ) : Measure ((ℝ × ℝ) × Measure ℝ) :=
  (plpLineIntensity2D lamL).prod (lineVehicleLaw lamV)

/-- Defining equation for `plcpIntensity`. -/
theorem plcpIntensity_def (lamV lamL : ℝ) :
    plcpIntensity lamV lamL = (plpLineIntensity2D lamL).prod (lineVehicleLaw lamV) := (rfl)

/-- `plcpIntensity lamV lamL` is `σ`-finite. -/
theorem sigmaFinite_plcpIntensity (lamV lamL : ℝ) : SigmaFinite (plcpIntensity lamV lamL) := by
  have := sigmaFinite_ofReal_smul
    (volume.restrict (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) (2 * Real.pi))) lamL
  rw [plcpIntensity_def, plpLineIntensity2D_def]
  exact inferInstance

/-- Joint Palm probability measure of the PLCP network
(`Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ)`), pairing the independent 1D ego-street vehicle PPP
on `[0, R_P]` with the marked line-vehicle Poisson random measure. -/
def plcpProb (lamV lamL R_P : ℝ) : Measure (Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ)) :=
  (@Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R_P)))
    (sigmaFinite_ofReal_smul _ _)).prod
    (@Measure.poissonLaw ((ℝ × ℝ) × Measure ℝ) _ (plcpIntensity lamV lamL)
      (sigmaFinite_plcpIntensity lamV lamL))

/-- Defining equation for `plcpProb`. -/
theorem plcpProb_def (lamV lamL R_P : ℝ) :
    plcpProb lamV lamL R_P =
      (@Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R_P)))
        (sigmaFinite_ofReal_smul _ _)).prod
        (@Measure.poissonLaw ((ℝ × ℝ) × Measure ℝ) _ (plcpIntensity lamV lamL)
          (sigmaFinite_plcpIntensity lamV lamL)) := (rfl)

/-- Conditional success probability `p_{SF, P}(β_SF)` for a realization `(ω.1, ω.2)` of the PLCP
ego-street and marked line-vehicle point processes. -/
def plcpCondSuccessProb (p β_SF' α R_P : ℝ) (a_P b_P : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ)) : ℝ :=
  Real.exp (∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω.1 +
    ∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
      Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω.2)

/-- Defining equation for `plcpCondSuccessProb`. -/
theorem plcpCondSuccessProb_def (p β_SF' α R_P : ℝ) (a_P b_P : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ)) :
    plcpCondSuccessProb p β_SF' α R_P a_P b_P ω =
      Real.exp (∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω.1 +
        ∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
          Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2)
          ∂ω.2) := (rfl)

/-- Strict positivity of `plcpCondSuccessProb`. -/
theorem plcpCondSuccessProb_pos (p β_SF' α R_P : ℝ) (a_P b_P : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ)) :
    0 < plcpCondSuccessProb p β_SF' α R_P a_P b_P ω :=
  Real.exp_pos _

/-- Upper bound `plcpCondSuccessProb ≤ 1` for `p ∈ (0, 1]` and `0 ≤ β_SF'`. -/
theorem plcpCondSuccessProb_le_one {p β_SF' α R_P : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hβ : 0 ≤ β_SF') (a_P b_P : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ)) :
    plcpCondSuccessProb p β_SF' α R_P a_P b_P ω ≤ 1 := by
  rw [plcpCondSuccessProb_def, Real.exp_le_one_iff]
  have h1 : ∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω.1 ≤ 0 :=
    integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun v hv ↦ log_condSuccessFactor_nonpos (α := α) hp0 hp1 hβ hv.1))
  have h2 : ∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
      Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω.2 ≤
      0 :=
    integral_nonpos_of_ae (ae_of_all _ fun q ↦ integral_nonpos_of_ae (ae_of_all _ fun _ ↦
      log_condSuccessFactor_nonpos (α := α) hp0 hp1 hβ (plcpInterferingDist_nonneg _ _ _)))
  linarith

/-- Closed-form complex `b`-th moment expression `M_{b, P}(β_SF)` (Lemma 3, `le:lemm_md1`)
for the PLCP conditional success probability. -/
def plcpMomentExpr (lamV lamL p β_SF' α R_P : ℝ) (a_P b_P : ℝ × ℝ → ℝ) (b : ℂ) : ℂ :=
  Complex.exp (- (lamV : ℂ) * (∫ v in (0 : ℝ)..R_P,
    (1 - ((condSuccessFactor p β_SF' α v : ℝ) : ℂ) ^ b)) -
    (lamL : ℂ) * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Complex.exp (- (lamV : ℂ) * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
        (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v) : ℝ) : ℂ) ^ b))))

/-- Defining equation for `plcpMomentExpr`. -/
theorem plcpMomentExpr_def (lamV lamL p β_SF' α R_P : ℝ) (a_P b_P : ℝ × ℝ → ℝ) (b : ℂ) :
    plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P b =
      Complex.exp (- (lamV : ℂ) * (∫ v in (0 : ℝ)..R_P,
        (1 - ((condSuccessFactor p β_SF' α v : ℝ) : ℂ) ^ b)) -
        (lamL : ℂ) * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Complex.exp (- (lamV : ℂ) * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
            (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v) : ℝ) : ℂ) ^ b)))) :=
  (rfl)

/-- Real specialization of `plcpMomentExpr` for real order `b : ℝ`. -/
theorem plcpMomentExpr_ofReal
    {lamV lamL p β_SF' α R_P : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hR_P : 0 < R_P) (b : ℝ) :
    plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P (b : ℂ) =
      ((Real.exp (- lamV * (∫ v in (0 : ℝ)..R_P, (1 - (condSuccessFactor p β_SF' α v) ^ b)) -
        lamL * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
            (1 - (condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b)))) : ℝ) : ℂ) := by
  rw [plcpMomentExpr_def]
  have h1 : (∫ v in (0 : ℝ)..R_P, (1 - ((condSuccessFactor p β_SF' α v : ℝ) : ℂ) ^ (b : ℂ))) =
      ((∫ v in (0 : ℝ)..R_P, (1 - (condSuccessFactor p β_SF' α v) ^ b) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hR_P.le] at hv
    rw [← Complex.ofReal_cpow (condSuccessFactor_pos hp0 hp1 hβ hv.1).le b]; push_cast; rfl
  have h2 : (∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Complex.exp (- (lamV : ℂ) * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
        (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v) : ℝ) : ℂ) ^ (b : ℂ))))) =
      ((∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
          (1 - (condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b))) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hv : (∫ v in (a_P (r, θ))..(b_P (r, θ)),
        (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v) : ℝ) : ℂ) ^ (b : ℂ))) =
        ((∫ v in (a_P (r, θ))..(b_P (r, θ)),
          (1 - (condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [← Complex.ofReal_cpow
        (condSuccessFactor_pos hp0 hp1 hβ (plcpInterferingDist_nonneg r θ v)).le b]
      push_cast; rfl
    rw [hv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg]
  rw [h1, h2]; push_cast; rfl

private def plcpUraw (p β_SF' α : ℝ) (a_P b_P : ℝ × ℝ → ℝ) (q : (ℝ × ℝ) × Measure ℝ) : ℝ :=
  ∫ v in Icc (a_P q.1) (b_P q.1),
    - Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2

private def plcpUgood (p β_SF' α : ℝ) (a_P b_P : ℝ × ℝ → ℝ) (q : (ℝ × ℝ) × Measure ℝ) : ℝ :=
  egoFinSet.indicator (fun η ↦ ∫ v in Icc (a_P q.1) (b_P q.1),
    - Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂η) q.2

private lemma measurable_plcpUgood {p β_SF' α : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) :
    Measurable (plcpUgood p β_SF' α a_P b_P) := by
  have h := measurable_street_u_good (p := p) (β_SF' := β_SF') (α := α) (r₀ := 0) ha_meas hb_meas
  simp_rw [blcpInterferingDist_zero] at h
  exact h

private lemma plcpUgood_nonneg {p β_SF' α : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF')
    (a_P b_P : ℝ × ℝ → ℝ) (q : (ℝ × ℝ) × Measure ℝ) : 0 ≤ plcpUgood p β_SF' α a_P b_P q :=
  Set.indicator_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ neg_nonneg.mpr
    (log_condSuccessFactor_nonpos (α := α) hp0 hp1 hβ (plcpInterferingDist_nonneg _ _ _))) _

private lemma ae_bad_plcpIntensity (lamV lamL : ℝ) :
    ∀ᵐ ω ∂(@Measure.poissonLaw _ _ (plcpIntensity lamV lamL)
      (sigmaFinite_plcpIntensity lamV lamL)),
      ω ((univ : Set (ℝ × ℝ)) ×ˢ egoFinSetᶜ) = 0 := by
  have := sigmaFinite_plcpIntensity lamV lamL
  exact ae_measure_bad_eq_zero (Λ := plcpIntensity lamV lamL)
    (MeasurableSet.univ.prod measurableSet_egoFinSet.compl)
    (by rw [plcpIntensity_def, Measure.prod_prod, lineVehicleLaw_egoFinSet_compl, mul_zero])

private lemma plcp_integral_log_eq
    {p β_SF' α : ℝ} {a_P b_P : ℝ × ℝ → ℝ} {ω₂ : Measure ((ℝ × ℝ) × Measure ℝ)}
    (hω₂ : ω₂ ((univ : Set (ℝ × ℝ)) ×ˢ egoFinSetᶜ) = 0) :
    (∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
      Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω₂) =
      - ∫ q, plcpUgood p β_SF' α a_P b_P q ∂ω₂ := by
  have hae_q : plcpUraw p β_SF' α a_P b_P =ᵐ[ω₂] plcpUgood p β_SF' α a_P b_P := by
    rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun q hq ↦ ?_) hω₂
    by_contra hnot; have hmem : q.2 ∈ egoFinSet := by simpa using hnot
    exact hq (by simp [plcpUgood, plcpUraw, hmem])
  rw [← integral_congr_ae hae_q, ← integral_neg]; congr 1 with q; dsimp only [plcpUraw]
  rw [integral_neg, neg_neg]

/-- **Lemma 3 (`le:lemm_md1`, right-half-plane complex moments)**: for any complex order `b`
with `0 ≤ b.re`, the `b`-th moment of the PLCP conditional success probability equals
`plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P b`. -/
theorem plcp_moment_eq_of_re_nonneg
    {lamV lamL p β_SF' α R_P : ℝ} {a_P b_P : ℝ × ℝ → ℝ} {b : ℂ}
    (hb : 0 ≤ b.re) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL)) :
    ∫ ω, ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ b ∂(plcpProb lamV lamL R_P) =
      plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P b := by
  classical
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_P)) lamV
  have := sigmaFinite_plcpIntensity lamV lamL
  have := sigmaFinite_plpLineIntensity2D lamL
  let Λ₀ : Measure ℝ := (ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R_P))
  let P₀ : Measure (Measure ℝ) := Λ₀.poissonLaw
  let Λ_P : Measure ((ℝ × ℝ) × Measure ℝ) := plcpIntensity lamV lamL
  let P_P : Measure (Measure ((ℝ × ℝ) × Measure ℝ)) := Λ_P.poissonLaw
  have _ : IsProbabilityMeasure P₀ := inferInstance
  have _ : IsProbabilityMeasure P_P := inferInstance
  let F_ego : Measure ℝ → ℂ := fun ω₁ ↦
    ((Real.exp (∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) : ℝ) : ℂ) ^ b
  let F_lines : Measure ((ℝ × ℝ) × Measure ℝ) → ℂ := fun ω₂ ↦
    ((Real.exp (∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
      Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω₂) :
      ℝ) : ℂ) ^ b
  have hsplit : (fun ω : Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ) ↦
      ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ b) =
      fun ω ↦ F_ego ω.1 * F_lines ω.2 := by
    ext ω; simp only [plcpCondSuccessProb_def, F_ego, F_lines, Real.exp_add, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (Real.exp_pos _).le]
  rw [plcpProb_def, hsplit, integral_prod_mul F_ego F_lines]
  have hego_eq := egoStreet_complex_moment hb hp0 hp1 hβ hlamV hR_P (α := α)
  let u_good := plcpUgood p β_SF' α a_P b_P
  have hu_meas : Measurable u_good := measurable_plcpUgood ha_meas hb_meas
  have hu_nonneg : ∀ q, 0 ≤ u_good q := plcpUgood_nonneg hp0 hp1 hβ a_P b_P
  have hae_bad := ae_bad_plcpIntensity lamV lamL
  let g_P : ((ℝ × ℝ) × Measure ℝ) → ℂ := fun q ↦ b * (u_good q : ℂ)
  have hg_meas : Measurable g_P := measurable_const.mul hu_meas.complex_ofReal
  have hg_re : ∀ q, 0 ≤ (g_P q).re := fun q ↦ by
    simp only [g_P, Complex.re_mul_ofReal]; exact mul_nonneg hb (hu_nonneg q)
  have hline_mom : ∀ (x : ℝ × ℝ) {s : ℂ}, 0 ≤ s.re →
      ∫ η : Measure ℝ,
        ((Real.exp (∫ v in Icc (a_P x) (b_P x), Real.log (condSuccessFactor p β_SF' α
          (plcpInterferingDist x.1 x.2 v)) ∂η) : ℝ) : ℂ) ^ s ∂(lineVehicleLaw lamV) =
        Complex.exp (- (lamV : ℂ) * ∫ v in (a_P x)..(b_P x),
          (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^ s)) :=
    fun x {s} hs ↦ lineVehicle_complex_moment (w := plcpInterferingDist x.1 x.2)
      hs hp0 hp1 hβ hlamV (hab x)
      (show Measurable fun v ↦ plcpInterferingDist x.1 x.2 v by
        simp_rw [plcpInterferingDist_def]; fun_prop)
      (fun v ↦ plcpInterferingDist_nonneg x.1 x.2 v)
      (by
        simpa [plcpInterferingDist_def] using
          integrableOn_neg_log_condSuccessFactor_blcp (r₀ := 0) (r := x.1) (θ := x.2)
            (a := a_P x) (b := b_P x) hp0 hp1 hβ)
  have hg_int : Integrable (fun q ↦ min ‖g_P q‖ 1) Λ_P := by
    refine ⟨(hg_meas.norm.min measurable_const).aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hen_eq : (fun q ↦ ‖min ‖g_P q‖ 1‖ₑ) =
        fun q ↦ ENNReal.ofReal (min (‖b‖ * u_good q) 1) := by
      ext q; rw [← ofReal_norm, Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      simp [g_P, Complex.norm_real, Real.norm_of_nonneg (hu_nonneg q)]
    rw [hen_eq]
    let C_b : ℝ := 2 * max ‖b‖ 1
    have hpt_le : ∀ q, ENNReal.ofReal (min (‖b‖ * u_good q) 1) ≤
        ENNReal.ofReal C_b * ENNReal.ofReal (1 - Real.exp (- u_good q)) := fun q ↦ by
      have h1 := min_mul_le_max_mul_min (norm_nonneg b) (hu_nonneg q)
      have h2 := Real.min_le_two_mul_one_sub_exp_neg (hu_nonneg q)
      have h3 : min (‖b‖ * u_good q) 1 ≤ C_b * (1 - Real.exp (- u_good q)) := by
        dsimp [C_b]; nlinarith [le_max_right ‖b‖ 1]
      rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal h3
    refine (lintegral_mono hpt_le).trans_lt ?_
    have hm_sub : Measurable fun q ↦ ENNReal.ofReal (1 - Real.exp (- u_good q)) :=
      (measurable_const.sub hu_meas.neg.exp).ennreal_ofReal
    rw [lintegral_const_mul _ hm_sub]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    dsimp only [Λ_P]; rw [plcpIntensity_def, lintegral_prod _ hm_sub.aemeasurable]
    have hinner_le : ∀ x : ℝ × ℝ,
        (∫⁻ η : Measure ℝ, ENNReal.ofReal (1 - Real.exp (- u_good (x, η)))
          ∂(lineVehicleLaw lamV)) ≤
          ENNReal.ofReal (max lamV 1) * ENNReal.ofReal (min (b_P x - a_P x) 1) := by
      intro x
      have hm_η : Measurable fun η : Measure ℝ ↦ 1 - Real.exp (- u_good (x, η)) :=
        measurable_const.sub (hu_meas.comp measurable_prodMk_left).neg.exp
      have hint_η : Integrable (fun η : Measure ℝ ↦ 1 - Real.exp (- u_good (x, η)))
          (lineVehicleLaw lamV) := by
        refine Integrable.of_bound hm_η.aestronglyMeasurable 1 (ae_of_all _ fun η ↦ ?_)
        have hnn := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu_nonneg (x, η))))
        rw [Real.norm_of_nonneg hnn]
        linarith [Real.exp_pos (- u_good (x, η))]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_η
        (ae_of_all _ fun η ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (hu_nonneg (x, η)))))]
      have heq_real : ∫ η : Measure ℝ, (1 - Real.exp (- u_good (x, η))) ∂(lineVehicleLaw lamV) =
          1 - Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
            (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) := by
        have hc1 := hline_mom x (s := (1 : ℂ)) (by simp)
        have hlhs1 : (∫ η : Measure ℝ,
            ((Real.exp (∫ v in Icc (a_P x) (b_P x), Real.log (condSuccessFactor p β_SF' α
              (plcpInterferingDist x.1 x.2 v)) ∂η) : ℝ) : ℂ) ^ (1 : ℂ)
            ∂(lineVehicleLaw lamV)) =
            ((∫ η : Measure ℝ, Real.exp (- u_good (x, η)) ∂(lineVehicleLaw lamV) : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]; refine integral_congr_ae ?_
          filter_upwards [ae_mem_egoFinSet_lineVehicleLaw lamV] with η hη
          simp only [Complex.cpow_one, Complex.ofReal_inj, u_good, plcpUgood,
            Set.indicator_of_mem hη]
          congr 1; rw [integral_neg, neg_neg]
        have hrhs1 : Complex.exp (- (lamV : ℂ) * ∫ v in (a_P x)..(b_P x),
            (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^
              (1 : ℂ))) =
            ((Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
              (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) : ℝ) : ℂ) := by
          have hint_eq : (∫ v in (a_P x)..(b_P x),
              (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^
                (1 : ℂ))) =
              ((∫ v in (a_P x)..(b_P x),
                (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) : ℝ) : ℂ) := by
            rw [← intervalIntegral.integral_ofReal]
            exact intervalIntegral.integral_congr fun v _ ↦ by simp
          rw [hint_eq]; simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
        have hexp_eq : ∫ η : Measure ℝ, Real.exp (- u_good (x, η)) ∂(lineVehicleLaw lamV) =
            Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
              (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) :=
          Complex.ofReal_injective (hlhs1.symm.trans (hc1.trans hrhs1))
        have hint_exp : Integrable (fun η : Measure ℝ ↦ Real.exp (- u_good (x, η)))
            (lineVehicleLaw lamV) := by
          have h1 : (fun η : Measure ℝ ↦ Real.exp (- u_good (x, η))) =
              fun η ↦ 1 - (1 - Real.exp (- u_good (x, η))) := by ext η; ring
          rw [h1]; exact (integrable_const 1).sub hint_η
        rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ,
          smul_eq_mul, mul_one, hexp_eq]
      rw [heq_real, ← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right lamV 1))]
      exact ENNReal.ofReal_le_ofReal (lineVehicle_one_sub_exp_le hp0 hp1 hβ hlamV (hab x)
        (show Measurable fun v ↦ plcpInterferingDist x.1 x.2 v by
          simp_rw [plcpInterferingDist_def]; fun_prop)
        (fun v ↦ plcpInterferingDist_nonneg x.1 x.2 v))
    refine (lintegral_mono hinner_le).trans_lt ?_
    have hm_seg : Measurable fun x : ℝ × ℝ ↦ ENNReal.ofReal (min (b_P x - a_P x) 1) :=
      ((hb_meas.sub ha_meas).min measurable_const).ennreal_ofReal
    rw [lintegral_const_mul _ hm_seg]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hen_seg : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (min (b_P x - a_P x) 1)) =
        fun x : ℝ × ℝ ↦ ‖min (b_P x - a_P x) 1‖ₑ := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (le_min (sub_nonneg.mpr (hab x)) zero_le_one)]
    rw [hen_seg]; exact hint_seg.2
  have hlap_P := (isPoissonRandomMeasure_poissonLaw Λ_P).complex_laplace_eq hg_meas hg_re hg_int
  have hlines_lhs : ∫ ω₂, F_lines ω₂ ∂P_P = ∫ ω₂, Complex.exp (- ∫ q, g_P q ∂ω₂) ∂P_P := by
    refine integral_congr_ae (hae_bad.mono fun ω₂ hω₂ ↦ ?_)
    have hint_eq := plcp_integral_log_eq (p := p) (β_SF' := β_SF') (α := α) (a_P := a_P)
      (b_P := b_P) hω₂
    have hg_eq : ∫ q, g_P q ∂ω₂ = b * ((∫ q, u_good q ∂ω₂ : ℝ) : ℂ) := by
      simp only [g_P]; rw [integral_const_mul, integral_complex_ofReal]
    dsimp only [F_lines]; rw [hint_eq, complex_ofReal_exp_cpow, hg_eq, Complex.ofReal_neg]
    congr 1; ring
  have hH_int : Integrable (fun q ↦ 1 - Complex.exp (- g_P q)) Λ_P :=
    integrable_one_sub_cexp_neg_of_integrable_min hg_meas hg_re hg_int
  have hlines_rhs : ∫ q, (1 - Complex.exp (- g_P q)) ∂Λ_P =
      (lamL : ℂ) * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - Complex.exp (- (lamV : ℂ) * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
          (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v) : ℝ) : ℂ) ^ b))) := by
    dsimp only [Λ_P]; rw [plcpIntensity_def, integral_prod _ hH_int]
    have hinner_eq : (fun x : ℝ × ℝ ↦
        ∫ η : Measure ℝ, (1 - Complex.exp (- g_P (x, η))) ∂(lineVehicleLaw lamV)) =
        fun x : ℝ × ℝ ↦
          1 - Complex.exp (- (lamV : ℂ) * ∫ v in (a_P x)..(b_P x),
            (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^
              b)) := by
      ext x
      have hm_cexp : Measurable fun η : Measure ℝ ↦ Complex.exp (- g_P (x, η)) :=
        (hg_meas.comp measurable_prodMk_left).neg.cexp
      have hint_cexp : Integrable (fun η : Measure ℝ ↦ Complex.exp (- g_P (x, η)))
          (lineVehicleLaw lamV) := by
        refine Integrable.of_bound hm_cexp.aestronglyMeasurable 1 (ae_of_all _ fun η ↦ ?_)
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg_re (x, η)))
      have hsub : ∫ η : Measure ℝ, (1 - Complex.exp (- g_P (x, η))) ∂(lineVehicleLaw lamV) =
          (∫ _ : Measure ℝ, (1 : ℂ) ∂(lineVehicleLaw lamV)) -
            ∫ η : Measure ℝ, Complex.exp (- g_P (x, η)) ∂(lineVehicleLaw lamV) :=
        integral_sub (integrable_const (1 : ℂ)) hint_cexp
      rw [hsub, integral_const, probReal_univ, one_smul]
      congr 1
      have hae_η : (fun η : Measure ℝ ↦ Complex.exp (- g_P (x, η))) =ᵐ[lineVehicleLaw lamV]
          fun η : Measure ℝ ↦ ((Real.exp (∫ v in Icc (a_P x) (b_P x),
            Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ∂η) : ℝ) :
              ℂ) ^ b := by
        filter_upwards [ae_mem_egoFinSet_lineVehicleLaw lamV] with η hη
        simp only [g_P, u_good, plcpUgood, Set.indicator_of_mem hη]
        rw [integral_neg, Complex.ofReal_neg, mul_neg, neg_neg, complex_ofReal_exp_cpow]
      rw [integral_congr_ae hae_η, hline_mom x hb]
    have hint_outer : Integrable (fun x : ℝ × ℝ ↦
        ∫ η : Measure ℝ, (1 - Complex.exp (- g_P (x, η))) ∂(lineVehicleLaw lamV))
        (plpLineIntensity2D lamL) :=
      hH_int.integral_norm_prod_left.mono' hH_int.aestronglyMeasurable.integral_prod_right'
        (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
    rw [integral_plpLineIntensity2D_eq hlamL hint_outer, Complex.real_smul]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    exact intervalIntegral.integral_congr fun θ _ ↦ congr_fun hinner_eq (r, θ)
  dsimp only [F_ego]
  rw [hego_eq, hlines_lhs]
  dsimp only [P_P]
  rw [show (fun ω₂ : Measure ((ℝ × ℝ) × Measure ℝ) ↦ Complex.exp (- ∫ q, g_P q ∂ω₂)) =
      fun ω₂ ↦ Complex.exp (- ∫ q, g_P q ∂id ω₂) from rfl,
    hlap_P.2, hlines_rhs, ← Complex.exp_add, plcpMomentExpr_def]
  congr 1

/-- **Lemma 3 (`le:lemm_md1`, real moments of all orders `b : ℝ`, including `b < 0`)**:
for `0 < p < 1` and any real order `b : ℝ` (including `b = -1`), the `b`-th real moment of the
PLCP conditional success probability equals the real part of `plcpMomentExpr`. -/
theorem plcp_real_moment_eq
    {lamV lamL p β_SF' α R_P : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x) (b : ℝ)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL))
    (hint_outer : Integrable (fun x : ℝ × ℝ ↦
      Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
        ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b - 1)) - 1)
      (plpLineIntensity2D lamL)) :
    ∫ ω, (plcpCondSuccessProb p β_SF' α R_P a_P b_P ω) ^ b ∂(plcpProb lamV lamL R_P) =
      (plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P (b : ℂ)).re := by
  rw [plcpMomentExpr_ofReal hp0 hp1.le hβ hR_P b, Complex.ofReal_re]
  rcases le_or_gt 0 b with hb | hb
  · have hc := plcp_moment_eq_of_re_nonneg (α := α) (b := (b : ℂ)) (by simpa using hb)
      hp0 hp1.le hβ hlamV hlamL hR_P ha_meas hb_meas hab hint_seg
    rw [plcpMomentExpr_ofReal hp0 hp1.le hβ hR_P b] at hc
    refine Complex.ofReal_injective ?_; rw [← integral_complex_ofReal]
    have hpt : (fun ω ↦ ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω ^ b : ℝ) : ℂ)) =
        fun ω ↦ ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ (b : ℂ) := by
      ext ω; exact Complex.ofReal_cpow (plcpCondSuccessProb_pos p β_SF' α R_P a_P b_P ω).le b
    rw [hpt, hc]
  · classical
    have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_P)) lamV
    have := sigmaFinite_plcpIntensity lamV lamL
    have := sigmaFinite_plpLineIntensity2D lamL
    let Λ₀ : Measure ℝ := (ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R_P))
    let P₀ : Measure (Measure ℝ) := Λ₀.poissonLaw
    let Λ_P : Measure ((ℝ × ℝ) × Measure ℝ) := plcpIntensity lamV lamL
    let P_P : Measure (Measure ((ℝ × ℝ) × Measure ℝ)) := Λ_P.poissonLaw
    have _ : IsProbabilityMeasure P₀ := inferInstance
    have _ : IsProbabilityMeasure P_P := inferInstance
    let F_ego : Measure ℝ → ℝ := fun ω₁ ↦
      (Real.exp (∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁)) ^ b
    let F_lines : Measure ((ℝ × ℝ) × Measure ℝ) → ℝ := fun ω₂ ↦
      (Real.exp (∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
        Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω₂)) ^
        b
    have hsplit : (fun ω ↦ (plcpCondSuccessProb p β_SF' α R_P a_P b_P ω) ^ b) =
        fun ω ↦ F_ego ω.1 * F_lines ω.2 := by
      ext ω; simp only [plcpCondSuccessProb_def, F_ego, F_lines, Real.exp_add]
      exact Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le
    rw [plcpProb_def, hsplit, integral_prod_mul F_ego F_lines]
    have hego := (egoStreet_real_moment hp0 hp1 hβ hlamV hR_P b (α := α)).2
    let u_good := plcpUgood p β_SF' α a_P b_P
    have hu_meas : Measurable u_good := measurable_plcpUgood ha_meas hb_meas
    have hu_nonneg : ∀ q, 0 ≤ u_good q := plcpUgood_nonneg hp0 hp1.le hβ a_P b_P
    let U : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦ (-b) * u_good q
    have hU_meas : Measurable U := measurable_const.mul hu_meas
    have hU0 : ∀ q, 0 ≤ U q := fun q ↦ mul_nonneg (by linarith) (hu_nonneg q)
    have hinner_mom : ∀ x : ℝ × ℝ,
        Integrable (fun η : Measure ℝ ↦ Real.exp (U (x, η)) - 1) (lineVehicleLaw lamV) ∧
          ∫ η : Measure ℝ, (Real.exp (U (x, η)) - 1) ∂(lineVehicleLaw lamV) =
            Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
              ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b - 1)) - 1 := by
      intro x
      obtain ⟨hint1, hmom1⟩ := lineVehicle_real_moment (w := plcpInterferingDist x.1 x.2)
        hp0 hp1 hβ hlamV (hab x)
        (show Measurable fun v ↦ plcpInterferingDist x.1 x.2 v by
          simp_rw [plcpInterferingDist_def]; fun_prop)
        (fun v ↦ plcpInterferingDist_nonneg x.1 x.2 v) b
      have hae_η : (fun η : Measure ℝ ↦ Real.exp (U (x, η))) =ᵐ[lineVehicleLaw lamV]
          fun η : Measure ℝ ↦ (Real.exp (∫ v in Icc (a_P x) (b_P x),
            Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ∂η)) ^
            b := by
        filter_upwards [ae_mem_egoFinSet_lineVehicleLaw lamV] with η hη
        simp only [U, u_good, plcpUgood, Set.indicator_of_mem hη]; rw [← Real.exp_mul]; congr 1
        rw [integral_neg]; ring
      have hint_exp : Integrable (fun η : Measure ℝ ↦ Real.exp (U (x, η)))
          (lineVehicleLaw lamV) :=
        hint1.congr hae_η.symm
      refine ⟨hint_exp.sub (integrable_const 1), ?_⟩
      rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, mul_one, integral_congr_ae hae_η, hmom1]
      congr 2
      have hint_neg : (∫ v in (a_P x)..(b_P x), (1 - condSuccessFactor p β_SF' α
          (plcpInterferingDist x.1 x.2 v) ^ b)) =
          - ∫ v in (a_P x)..(b_P x),
            (condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) ^ b - 1) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun v _ ↦ by ring
      rw [hint_neg]; ring
    have hU_int : Integrable (fun q ↦ Real.exp (U q) - 1) Λ_P := by
      refine ⟨(hU_meas.exp.sub measurable_const).aestronglyMeasurable, ?_⟩
      dsimp only [HasFiniteIntegral]
      have hen : (fun q ↦ ‖Real.exp (U q) - 1‖ₑ) =
          fun q ↦ ENNReal.ofReal (Real.exp (U q) - 1) := by
        ext q; rw [← ofReal_norm, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (hU0 q)))]
      have hm_u : AEMeasurable (fun q ↦ ENNReal.ofReal (Real.exp (U q) - 1))
          ((plpLineIntensity2D lamL).prod (lineVehicleLaw lamV)) :=
        (hU_meas.exp.sub measurable_const).ennreal_ofReal.aemeasurable
      rw [hen]; dsimp only [Λ_P]; rw [plcpIntensity_def, lintegral_prod _ hm_u]
      have hlin_x : (fun x : ℝ × ℝ ↦
          ∫⁻ η : Measure ℝ, ENNReal.ofReal (Real.exp (U (x, η)) - 1) ∂(lineVehicleLaw lamV)) =
          fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b - 1)) - 1) := by
        ext x
        rw [← ofReal_integral_eq_lintegral_ofReal (hinner_mom x).1
          (ae_of_all _ fun η ↦ sub_nonneg.mpr (Real.one_le_exp (hU0 (x, η)))),
          (hinner_mom x).2]
      rw [hlin_x]
      have hen2 : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
          ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b - 1)) - 1)) =
          fun x : ℝ × ℝ ↦ ‖Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b - 1)) - 1‖ₑ := by
        ext x; have hnn : 0 ≤ Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b - 1)) - 1 := by
          rw [← (hinner_mom x).2]
          exact integral_nonneg fun η ↦ sub_nonneg.mpr (Real.one_le_exp (hU0 (x, η)))
        rw [← ofReal_norm, Real.norm_of_nonneg hnn]
      rw [hen2]; exact hint_outer.2
    obtain ⟨_, hP_eq⟩ := poisson_exp_integral_nonneg (isPoissonRandomMeasure_poissonLaw Λ_P)
      hU_meas hU0 hU_int
    have hae_bad := ae_bad_plcpIntensity lamV lamL
    have hlines_lhs : ∫ ω₂, F_lines ω₂ ∂P_P = ∫ ω₂, Real.exp (∫ q, U q ∂ω₂) ∂P_P := by
      refine integral_congr_ae (hae_bad.mono fun ω₂ hω₂ ↦ ?_)
      have hint_eq := plcp_integral_log_eq (p := p) (β_SF' := β_SF') (α := α) (a_P := a_P)
        (b_P := b_P) hω₂
      dsimp only [F_lines, U]; rw [integral_const_mul, hint_eq, ← Real.exp_mul]; congr 1; ring
    have hlines_rhs : ∫ q, (Real.exp (U q) - 1) ∂Λ_P =
        - lamL * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
            (1 - (condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b))) := by
      dsimp only [Λ_P]; rw [plcpIntensity_def, integral_prod _ hU_int]
      have hinner_fn : (fun x : ℝ × ℝ ↦
          ∫ η : Measure ℝ, (Real.exp (U (x, η)) - 1) ∂(lineVehicleLaw lamV)) =
          fun x : ℝ × ℝ ↦ Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b - 1)) - 1 :=
        funext fun x ↦ (hinner_mom x).2
      have h_int_eq : (∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.exp (lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b - 1)) - 1)) =
          - ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (1 - Real.exp (- lamV * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
              (1 - (condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b))) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hint_v : (∫ v in (a_P (r, θ))..(b_P (r, θ)),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b - 1)) =
            - ∫ v in (a_P (r, θ))..(b_P (r, θ)),
              (1 - (condSuccessFactor p β_SF' α (plcpInterferingDist r θ v)) ^ b) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hint_v, mul_neg, neg_mul, neg_sub]
      rw [hinner_fn, integral_plpLineIntensity2D_eq hlamL hint_outer, smul_eq_mul]
      dsimp only
      rw [h_int_eq]; ring
    dsimp only [F_ego]
    rw [hego, hlines_lhs]
    dsimp only [P_P]
    rw [show (fun ω₂ : Measure ((ℝ × ℝ) × Measure ℝ) ↦ Real.exp (∫ q, U q ∂ω₂)) =
        fun ω₂ ↦ Real.exp (∫ q, U q ∂id ω₂) from rfl,
      hP_eq, hlines_rhs, ← Real.exp_add]
    congr 1; ring

/-- **Lemma 3 (`le:lemm_md1`, arbitrary complex moments `b : ℂ`, including `b.re < 0`)**:
for `0 < p < 1` and any complex order `b : ℂ`, `((plcpCondSuccessProb ...)^b)` is integrable and
its expectation equals `plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P b`. -/
theorem plcp_moment_eq
    {lamV lamL p β_SF' α R_P : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF')
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x) (b : ℂ)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL))
    (hint_outer : Integrable (fun x : ℝ × ℝ ↦
      Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
        ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b.re - 1)) - 1)
      (plpLineIntensity2D lamL)) :
    Integrable (fun ω ↦ ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ b)
      (plcpProb lamV lamL R_P) ∧
      ∫ ω, ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ b
        ∂(plcpProb lamV lamL R_P) =
        plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P b := by
  classical
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_P)) lamV
  have := sigmaFinite_plcpIntensity lamV lamL
  have := sigmaFinite_plpLineIntensity2D lamL
  let Λ_P : Measure ((ℝ × ℝ) × Measure ℝ) := plcpIntensity lamV lamL
  let P_P : Measure (Measure ((ℝ × ℝ) × Measure ℝ)) := Λ_P.poissonLaw
  have _ : IsProbabilityMeasure P_P := inferInstance
  let F_ego : Measure ℝ → ℂ := fun ω₁ ↦
    ((Real.exp (∫ v in Icc 0 R_P, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) : ℝ) : ℂ) ^ b
  let F_lines : Measure ((ℝ × ℝ) × Measure ℝ) → ℂ := fun ω₂ ↦
    ((Real.exp (∫ q, (∫ v in Icc (a_P q.1) (b_P q.1),
      Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist q.1.1 q.1.2 v)) ∂q.2) ∂ω₂) :
      ℝ) : ℂ) ^ b
  have hsplit : (fun ω : Measure ℝ × Measure ((ℝ × ℝ) × Measure ℝ) ↦
      ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ b) =
      fun ω ↦ F_ego ω.1 * F_lines ω.2 := by
    ext ω; simp only [plcpCondSuccessProb_def, F_ego, F_lines, Real.exp_add, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (Real.exp_pos _).le]
  obtain ⟨hF_ego_int, hF_ego_eq⟩ :=
    egoStreet_complex_moment_of_lt_one hp0 hp1 hβ hlamV hR_P (α := α) b
  let u_good := plcpUgood p β_SF' α a_P b_P
  have hu_meas : Measurable u_good := measurable_plcpUgood ha_meas hb_meas
  have hu_nonneg : ∀ q, 0 ≤ u_good q := plcpUgood_nonneg hp0 hp1.le hβ a_P b_P
  have hae_bad := ae_bad_plcpIntensity lamV lamL
  have hline_mom : ∀ (x : ℝ × ℝ) (s : ℂ),
      Integrable (fun η : Measure ℝ ↦ Complex.exp (-s * (u_good (x, η) : ℂ)))
        (lineVehicleLaw lamV) ∧
      ∫ η : Measure ℝ, Complex.exp (-s * (u_good (x, η) : ℂ)) ∂(lineVehicleLaw lamV) =
        Complex.exp (- (lamV : ℂ) * ∫ v in (a_P x)..(b_P x),
          (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^ s)) := by
    intro x s
    obtain ⟨h1, h2⟩ := lineVehicle_complex_moment_of_lt_one (w := plcpInterferingDist x.1 x.2)
      (α := α) hp0 hp1 hβ hlamV (hab x)
      (show Measurable fun v ↦ plcpInterferingDist x.1 x.2 v by
        simp_rw [plcpInterferingDist_def]; fun_prop)
      (fun v ↦ plcpInterferingDist_nonneg x.1 x.2 v) s
    have hae_η :
        (fun η : Measure ℝ ↦ Complex.exp (-s * (u_good (x, η) : ℂ))) =ᵐ[lineVehicleLaw lamV]
        fun η : Measure ℝ ↦ ((Real.exp (∫ v in Icc (a_P x) (b_P x),
          Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ∂η) : ℝ) :
            ℂ) ^ s := by
      filter_upwards [ae_mem_egoFinSet_lineVehicleLaw lamV] with η hη
      simp only [u_good, plcpUgood, Set.indicator_of_mem hη]
      rw [integral_neg, Complex.ofReal_neg, neg_mul_neg, complex_ofReal_exp_cpow]
    exact ⟨h1.congr hae_η.symm, (integral_congr_ae hae_η).trans h2⟩
  have hu_min : Integrable (fun q ↦ min (u_good q) 1) Λ_P := by
    refine ⟨(hu_meas.min measurable_const).aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hen_eq : (fun q ↦ ‖min (u_good q) 1‖ₑ) = fun q ↦ ENNReal.ofReal (min (u_good q) 1) := by
      ext q; rw [← ofReal_norm, Real.norm_of_nonneg (le_min (hu_nonneg q) zero_le_one)]
    rw [hen_eq]
    have hpt_le : ∀ q, ENNReal.ofReal (min (u_good q) 1) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (1 - Real.exp (- u_good q)) := fun q ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.min_le_two_mul_one_sub_exp_neg (hu_nonneg q))
    refine (lintegral_mono hpt_le).trans_lt ?_
    have hm_sub : Measurable fun q ↦ ENNReal.ofReal (1 - Real.exp (- u_good q)) :=
      (measurable_const.sub hu_meas.neg.exp).ennreal_ofReal
    rw [lintegral_const_mul _ hm_sub]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    dsimp only [Λ_P]; rw [plcpIntensity_def, lintegral_prod _ hm_sub.aemeasurable]
    have hinner_le : ∀ x : ℝ × ℝ,
        (∫⁻ η : Measure ℝ, ENNReal.ofReal (1 - Real.exp (- u_good (x, η)))
          ∂(lineVehicleLaw lamV)) ≤
          ENNReal.ofReal (max lamV 1) * ENNReal.ofReal (min (b_P x - a_P x) 1) := by
      intro x
      have hm_η : Measurable fun η : Measure ℝ ↦ 1 - Real.exp (- u_good (x, η)) :=
        measurable_const.sub (hu_meas.comp measurable_prodMk_left).neg.exp
      have hint_η : Integrable (fun η : Measure ℝ ↦ 1 - Real.exp (- u_good (x, η)))
          (lineVehicleLaw lamV) := by
        refine Integrable.of_bound hm_η.aestronglyMeasurable 1 (ae_of_all _ fun η ↦ ?_)
        have hnn := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu_nonneg (x, η))))
        rw [Real.norm_of_nonneg hnn]
        linarith [Real.exp_pos (- u_good (x, η))]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_η
        (ae_of_all _ fun η ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (hu_nonneg (x, η)))))]
      have hc1 := (hline_mom x (1 : ℂ)).2
      have hlhs1 : (∫ η : Measure ℝ,
          Complex.exp (-(1 : ℂ) * (u_good (x, η) : ℂ)) ∂(lineVehicleLaw lamV)) =
          ((∫ η : Measure ℝ, Real.exp (- u_good (x, η)) ∂(lineVehicleLaw lamV) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact integral_congr_ae (ae_of_all _ fun η ↦ by simp [Complex.ofReal_exp])
      have hrhs1 : Complex.exp (- (lamV : ℂ) * ∫ v in (a_P x)..(b_P x),
          (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^
            (1 : ℂ))) =
          ((Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
            (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) : ℝ) : ℂ) := by
        have hint_eq : (∫ v in (a_P x)..(b_P x),
            (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^
              (1 : ℂ))) =
            ((∫ v in (a_P x)..(b_P x),
              (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) : ℝ) : ℂ) := by
          rw [← intervalIntegral.integral_ofReal]
          exact intervalIntegral.integral_congr fun v _ ↦ by simp
        rw [hint_eq]; simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      have hexp_eq : ∫ η : Measure ℝ, Real.exp (- u_good (x, η)) ∂(lineVehicleLaw lamV) =
          Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
            (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) :=
        Complex.ofReal_injective (hlhs1.symm.trans (hc1.trans hrhs1))
      have hint_exp : Integrable (fun η : Measure ℝ ↦ Real.exp (- u_good (x, η)))
          (lineVehicleLaw lamV) := by
        have h1 : (fun η : Measure ℝ ↦ Real.exp (- u_good (x, η))) =
            fun η ↦ 1 - (1 - Real.exp (- u_good (x, η))) := by ext η; ring
        rw [h1]; exact (integrable_const 1).sub hint_η
      have heq_real : ∫ η : Measure ℝ, (1 - Real.exp (- u_good (x, η))) ∂(lineVehicleLaw lamV) =
          1 - Real.exp (- lamV * ∫ v in (a_P x)..(b_P x),
            (1 - condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v))) := by
        rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ,
          smul_eq_mul, mul_one, hexp_eq]
      rw [heq_real, ← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right lamV 1))]
      exact ENNReal.ofReal_le_ofReal (lineVehicle_one_sub_exp_le hp0 hp1.le hβ hlamV (hab x)
        (show Measurable fun v ↦ plcpInterferingDist x.1 x.2 v by
          simp_rw [plcpInterferingDist_def]; fun_prop)
        (fun v ↦ plcpInterferingDist_nonneg x.1 x.2 v))
    refine (lintegral_mono hinner_le).trans_lt ?_
    have hm_seg : Measurable fun x : ℝ × ℝ ↦ ENNReal.ofReal (min (b_P x - a_P x) 1) :=
      ((hb_meas.sub ha_meas).min measurable_const).ennreal_ofReal
    rw [lintegral_const_mul _ hm_seg]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hen_seg : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (min (b_P x - a_P x) 1)) =
        fun x : ℝ × ℝ ↦ ‖min (b_P x - a_P x) 1‖ₑ := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (le_min (sub_nonneg.mpr (hab x)) zero_le_one)]
    rw [hen_seg]; exact hint_seg.2
  have hexp_int : Integrable (fun q ↦ Real.exp ((-b.re) * u_good q) - 1) Λ_P := by
    rcases le_or_gt 0 b.re with hb | hb
    · refine (hu_min.const_mul (max b.re 1)).mono'
        ((measurable_const.mul hu_meas).exp.sub measurable_const).aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      have hle : Real.exp ((-b.re) * u_good q) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hu_nonneg q))
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_mul]
      exact (one_sub_exp_neg_le_min (mul_nonneg hb (hu_nonneg q))).trans
        (min_mul_le_max_mul_min hb (hu_nonneg q))
    · refine ⟨((measurable_const.mul hu_meas).exp.sub measurable_const).aestronglyMeasurable, ?_⟩
      dsimp only [HasFiniteIntegral]
      have hU0 : ∀ q, 0 ≤ (-b.re) * u_good q := fun q ↦ mul_nonneg (by linarith) (hu_nonneg q)
      have hen : (fun q ↦ ‖Real.exp ((-b.re) * u_good q) - 1‖ₑ) =
          fun q ↦ ENNReal.ofReal (Real.exp ((-b.re) * u_good q) - 1) := by
        ext q; rw [← ofReal_norm, Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (hU0 q)))]
      have hm_u : AEMeasurable (fun q ↦ ENNReal.ofReal (Real.exp ((-b.re) * u_good q) - 1))
          ((plpLineIntensity2D lamL).prod (lineVehicleLaw lamV)) :=
        ((measurable_const.mul hu_meas).exp.sub measurable_const).ennreal_ofReal.aemeasurable
      rw [hen]; dsimp only [Λ_P]; rw [plcpIntensity_def, lintegral_prod _ hm_u]
      have hinner_real : ∀ x : ℝ × ℝ,
          Integrable (fun η : Measure ℝ ↦ Real.exp ((-b.re) * u_good (x, η)) - 1)
            (lineVehicleLaw lamV) ∧
          ∫ η : Measure ℝ, (Real.exp ((-b.re) * u_good (x, η)) - 1) ∂(lineVehicleLaw lamV) =
            Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
              ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b.re - 1)) - 1 := by
        intro x
        obtain ⟨hint1, hmom1⟩ := lineVehicle_real_moment (w := plcpInterferingDist x.1 x.2)
          (α := α) hp0 hp1 hβ hlamV (hab x)
          (show Measurable fun v ↦ plcpInterferingDist x.1 x.2 v by
            simp_rw [plcpInterferingDist_def]; fun_prop)
          (fun v ↦ plcpInterferingDist_nonneg x.1 x.2 v) b.re
        have hae_η :
            (fun η : Measure ℝ ↦ Real.exp ((-b.re) * u_good (x, η))) =ᵐ[lineVehicleLaw lamV]
            fun η : Measure ℝ ↦ (Real.exp (∫ v in Icc (a_P x) (b_P x),
              Real.log (condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ∂η)) ^
              b.re := by
          filter_upwards [ae_mem_egoFinSet_lineVehicleLaw lamV] with η hη
          simp only [u_good, plcpUgood, Set.indicator_of_mem hη]; rw [← Real.exp_mul]; congr 1
          rw [integral_neg]; ring
        have hint_exp := hint1.congr hae_η.symm
        refine ⟨hint_exp.sub (integrable_const 1), ?_⟩
        rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ,
          smul_eq_mul, mul_one, integral_congr_ae hae_η, hmom1]
        congr 2
        have hint_neg : (∫ v in (a_P x)..(b_P x), (1 - condSuccessFactor p β_SF' α
            (plcpInterferingDist x.1 x.2 v) ^ b.re)) =
            - ∫ v in (a_P x)..(b_P x),
              (condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) ^ b.re - 1) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hint_neg]; ring
      have hlin_x : (fun x : ℝ × ℝ ↦
          ∫⁻ η : Measure ℝ, ENNReal.ofReal (Real.exp ((-b.re) * u_good (x, η)) - 1)
            ∂(lineVehicleLaw lamV)) =
          fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b.re - 1)) - 1) := by
        ext x
        rw [← ofReal_integral_eq_lintegral_ofReal (hinner_real x).1
          (ae_of_all _ fun η ↦ sub_nonneg.mpr (Real.one_le_exp (hU0 (x, η)))),
          (hinner_real x).2]
      rw [hlin_x]
      have hen2 : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
          ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b.re - 1)) - 1)) =
          fun x : ℝ × ℝ ↦ ‖Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b.re - 1)) - 1‖ₑ := by
        ext x; have hnn : 0 ≤ Real.exp (lamV * ∫ v in (a_P x)..(b_P x),
            ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ b.re - 1)) - 1 := by
          rw [← (hinner_real x).2]
          exact integral_nonneg fun η ↦ sub_nonneg.mpr (Real.one_le_exp (hU0 (x, η)))
        rw [← ofReal_norm, Real.norm_of_nonneg hnn]
      rw [hen2]; exact hint_outer.2
  obtain ⟨hP_int, hP_eq⟩ :=
    poisson_complex_exp_integral (isPoissonRandomMeasure_poissonLaw Λ_P) hu_meas hu_nonneg
      hu_min hexp_int
  have hae_Flines : F_lines =ᵐ[P_P] fun ω₂ ↦ Complex.exp (-b * ((∫ q, u_good q ∂ω₂ : ℝ) : ℂ)) := by
    refine hae_bad.mono fun ω₂ hω₂ ↦ ?_
    have hint_eq := plcp_integral_log_eq (p := p) (β_SF' := β_SF') (α := α) (a_P := a_P)
      (b_P := b_P) hω₂
    dsimp only [F_lines]; rw [hint_eq, complex_ofReal_exp_cpow, Complex.ofReal_neg]
    congr 1; ring
  have hF_lines_int : Integrable F_lines P_P := hP_int.congr hae_Flines.symm
  have hF_lines_eq : ∫ ω₂, F_lines ω₂ ∂P_P =
      Complex.exp (∫ q, (Complex.exp (-b * (u_good q : ℂ)) - 1) ∂Λ_P) :=
    (integral_congr_ae hae_Flines).trans hP_eq
  have hH_int : Integrable (fun q ↦ Complex.exp (-b * (u_good q : ℂ)) - 1) Λ_P := by
    have hm_H : Measurable fun q ↦ Complex.exp (-b * (u_good q : ℂ)) - 1 :=
      (measurable_const.mul hu_meas.complex_ofReal).cexp.sub measurable_const
    rcases le_or_gt 0 b.re with hb | hb
    · refine (hu_min.const_mul (2 * max ‖b‖ 1)).mono' hm_H.aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      have h1 : ‖Complex.exp (-b * (u_good q : ℂ)) - 1‖ =
          ‖1 - Complex.exp (-(b * (u_good q : ℂ)))‖ := by
        rw [← neg_mul, ← norm_neg]; congr 1; ring
      have h2 := Complex.norm_one_sub_exp_neg_le_min (z := b * (u_good q : ℂ))
        (by rw [Complex.re_mul_ofReal]; exact mul_nonneg hb (hu_nonneg q))
      have hnorm_z : ‖b * (u_good q : ℂ)‖ = ‖b‖ * u_good q := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu_nonneg q)]
      have hle2 : min (‖b‖ * u_good q) 2 ≤ 2 * min (‖b‖ * u_good q) 1 := by
        rcases le_or_gt (‖b‖ * u_good q) 1 with hr | hr
        · rw [min_eq_left hr, min_eq_left (hr.trans (by norm_num))]
          linarith [mul_nonneg (norm_nonneg b) (hu_nonneg q)]
        · rw [min_eq_right hr.le]
          exact (min_le_right _ _).trans (by norm_num)
      rw [h1, mul_assoc]
      exact h2.trans (hnorm_z ▸ hle2.trans (mul_le_mul_of_nonneg_left
        (min_mul_le_max_mul_min (norm_nonneg b) (hu_nonneg q)) (by norm_num)))
    · refine (hexp_int.add (hu_min.const_mul (2 * max |b.im| 1))).mono' hm_H.aestronglyMeasurable
        (ae_of_all _ fun q ↦ norm_cexp_neg_mul_ofReal_sub_one_le hb.le (hu_nonneg q))
  have hlines_rhs : ∫ q, (Complex.exp (-b * (u_good q : ℂ)) - 1) ∂Λ_P =
      - (lamL : ℂ) * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - Complex.exp (- (lamV : ℂ) * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
          (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v) : ℝ) : ℂ) ^ b))) := by
    dsimp only [Λ_P]; rw [plcpIntensity_def, integral_prod _ hH_int]
    have hinner_eq : (fun x : ℝ × ℝ ↦
        ∫ η : Measure ℝ, (Complex.exp (-b * (u_good (x, η) : ℂ)) - 1) ∂(lineVehicleLaw lamV)) =
        fun x : ℝ × ℝ ↦
          Complex.exp (- (lamV : ℂ) * ∫ v in (a_P x)..(b_P x),
            (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v) : ℝ) : ℂ) ^
              b)) - 1 := by
      ext x
      rw [integral_sub (hline_mom x b).1 (integrable_const 1), integral_const, probReal_univ,
        one_smul, (hline_mom x b).2]
    have hint_outer_c : Integrable (fun x : ℝ × ℝ ↦
        ∫ η : Measure ℝ, (Complex.exp (-b * (u_good (x, η) : ℂ)) - 1) ∂(lineVehicleLaw lamV))
        (plpLineIntensity2D lamL) :=
      hH_int.integral_prod_left
    rw [integral_plpLineIntensity2D_eq hlamL hint_outer_c, Complex.real_smul]
    have hneg_eq : (∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ η : Measure ℝ, (Complex.exp (-b * (u_good ((r, θ), η) : ℂ)) - 1)
          ∂(lineVehicleLaw lamV)) =
        - ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Complex.exp (- (lamV : ℂ) * ∫ v in (a_P (r, θ))..(b_P (r, θ)),
            (1 - ((condSuccessFactor p β_SF' α (plcpInterferingDist r θ v) : ℝ) : ℂ) ^
              b))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [congr_fun hinner_eq (r, θ)]; ring
    rw [hneg_eq]; ring
  rw [plcpProb_def, hsplit]
  refine ⟨hF_ego_int.mul_prod hF_lines_int, ?_⟩
  rw [integral_prod_mul F_ego F_lines, hF_ego_eq, hF_lines_eq, hlines_rhs, ← Complex.exp_add,
    plcpMomentExpr_def]
  congr 1; ring

end Papers.arxiv_2412_00441

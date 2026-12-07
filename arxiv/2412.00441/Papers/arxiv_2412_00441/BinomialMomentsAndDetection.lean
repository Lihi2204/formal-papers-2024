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

public import Papers.arxiv_2412_00441.SignalFractionMoments
import Papers.arxiv_2412_00441.BinomialLineGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# BLCP Conditional Success Probability Moments, Detection Probability, and Source Discrepancies

Formalizes the BLCP street law `blpStreetLaw`, marked single-street law `blpSingleStreetLaw`,
BLCP probability measure `blcpProb`, conditional success probability `blcpCondSuccessProb`, and
complex (`Re b ≥ 0` for `0 < p ≤ 1`; arbitrary `b : ℂ` for `0 < p < 1`) and real (`b : ℝ`)
moment identities (`Lemma 4`, `le:lemm_md2`) from `arXiv:2412.00441v1` (Section 4.2),
together with bounded-segment/bounded-support complex and real discharges, Remark 2 and Corollary 1
(`eq:cor_1`, repaired `eq:cor_2`), and verified source discrepancy witnesses.

## Statement notes

- `eq:cor_2` (`main.tex:632–636`) writes `∫_R^{R_B}` and exponent `n_B` instead of `∫_0^{R_B}`
  and `n_B - 1` (`cor2_literal_discrepancy`, `cor2_literal_exponent_discrepancy`).
- `eq:eq_md2` (`main.tex:560–561`) omits outer parentheses (`eq_md2_literal_parens_discrepancy`).
- `main.tex:319` omits `4π` (`main_tex_319_vs_323_four_pi`); `main.tex:582, 605` omit exponent `b`
  (`plcp_proof_display_missing_b_discrepancy`, `blcp_proof_display_missing_b_discrepancy`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_00441

/-! ### Section 4.2: BLP Street Law and BLCP Palm Probability Space -/

/-- Normalized uniform law `(1 / (2π R_g)) dr dθ` on `[0, R_g] × [0, 2π)` for a BLP street. -/
def blpStreetLaw (R_g : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (1 / (2 * Real.pi * R_g))) • volume.restrict (Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi))

/-- Defining equation for `blpStreetLaw`. -/
theorem blpStreetLaw_def (R_g : ℝ) : blpStreetLaw R_g = (ENNReal.ofReal
    (1 / (2 * Real.pi * R_g))) • volume.restrict (Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi)) := (rfl)

/-- For `R_g > 0`, `blpStreetLaw R_g` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_blpStreetLaw {R_g : ℝ} (hRg : 0 < R_g) :
    IsProbabilityMeasure (blpStreetLaw R_g) := ⟨by
  rw [blpStreetLaw_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, Real.volume_Ico,
    sub_zero, ← ENNReal.ofReal_mul hRg.le, ← ENNReal.ofReal_mul (by positivity),
    show (1 / (2 * Real.pi * R_g)) * (R_g * (2 * Real.pi)) = 1 by field_simp, ENNReal.ofReal_one]⟩

/-- Iterated interval-integral evaluation against `blpStreetLaw R_g` for `R_g > 0`. -/
theorem integral_blpStreetLaw_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R_g : ℝ} (hRg : 0 < R_g) {H : ℝ × ℝ → E} (hH : Integrable H (blpStreetLaw R_g)) :
    ∫ x, H x ∂(blpStreetLaw R_g) = (1 / (2 * Real.pi * R_g)) •
      ∫ r in (0 : ℝ)..R_g, ∫ θ in (0 : ℝ)..(2 * Real.pi), H (r, θ) := by
  have hpos : 0 < 1 / (2 * Real.pi * R_g) := by positivity
  rw [blpStreetLaw_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top] at hH
  rw [blpStreetLaw_def, integral_smul_measure, ENNReal.toReal_ofReal hpos.le,
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hH,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hRg.le]
  simp_rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Joint law of a BLP street `(r, θ)` paired with an independent 1D vehicle PPP (`lamV`). -/
def blpSingleStreetLaw (lamV R_g : ℝ) : Measure ((ℝ × ℝ) × Measure ℝ) :=
  (blpStreetLaw R_g).prod (lineVehicleLaw lamV)

/-- Defining equation for `blpSingleStreetLaw`. -/
theorem blpSingleStreetLaw_def (lamV R_g : ℝ) :
    blpSingleStreetLaw lamV R_g = (blpStreetLaw R_g).prod (lineVehicleLaw lamV) := (rfl)

/-- For `R_g > 0`, `blpSingleStreetLaw lamV R_g` is a probability measure. -/
theorem isProbabilityMeasure_blpSingleStreetLaw {lamV R_g : ℝ} (hRg : 0 < R_g) :
    IsProbabilityMeasure (blpSingleStreetLaw lamV R_g) := by
  have := isProbabilityMeasure_blpStreetLaw hRg; rw [blpSingleStreetLaw_def]; infer_instance

/-- Joint Palm probability measure of the BLCP network on `[0, R_B]` and `n_B - 1` streets. -/
def blcpProb (n_B : ℕ) (lamV R_g R_B : ℝ) :
    Measure (Measure ℝ × (Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ))) :=
  (@Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R_B)))
    (sigmaFinite_ofReal_smul _ _)).prod (Measure.pi fun _ ↦ blpSingleStreetLaw lamV R_g)

/-- Defining equation for `blcpProb`. -/
theorem blcpProb_def (n_B : ℕ) (lamV R_g R_B : ℝ) : blcpProb n_B lamV R_g R_B =
    (@Measure.poissonLaw ℝ _ ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R_B)))
      (sigmaFinite_ofReal_smul _ _)).prod (Measure.pi fun _ ↦ blpSingleStreetLaw lamV R_g) := (rfl)

/-- For `R_g > 0`, `blcpProb n_B lamV R_g R_B` is a probability measure. -/
theorem isProbabilityMeasure_blcpProb (n_B : ℕ) {lamV R_g R_B : ℝ} (hRg : 0 < R_g) :
    IsProbabilityMeasure (blcpProb n_B lamV R_g R_B) := by
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_B)) lamV
  have := isProbabilityMeasure_blpSingleStreetLaw (lamV := lamV) hRg
  rw [blcpProb_def]; infer_instance

/-! ### Section 4.2: BLCP Conditional Success Probability and Moment Expression -/

/-- Conditional success probability `p_{SF, B}(β_SF)` for a BLCP realization `(ω.1, ω.2)`. -/
def blcpCondSuccessProb (n_B : ℕ) (p β_SF' α R_B r₀ : ℝ) (a_B b_B : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × (Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ))) : ℝ :=
  Real.exp (∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω.1 +
    ∑ i : Fin (n_B - 1), ∫ v in Icc (a_B (ω.2 i).1) (b_B (ω.2 i).1),
      Real.log (condSuccessFactor p β_SF' α
        (blcpInterferingDist r₀ (ω.2 i).1.1 (ω.2 i).1.2 v)) ∂(ω.2 i).2)

/-- Defining equation for `blcpCondSuccessProb`. -/
theorem blcpCondSuccessProb_def (n_B : ℕ) (p β_SF' α R_B r₀ : ℝ) (a_B b_B : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × (Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ))) :
    blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω =
      Real.exp (∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω.1 +
        ∑ i : Fin (n_B - 1), ∫ v in Icc (a_B (ω.2 i).1) (b_B (ω.2 i).1),
          Real.log (condSuccessFactor p β_SF' α
            (blcpInterferingDist r₀ (ω.2 i).1.1 (ω.2 i).1.2 v)) ∂(ω.2 i).2) := (rfl)

/-- Strict positivity of `blcpCondSuccessProb`. -/
theorem blcpCondSuccessProb_pos (n_B : ℕ) (p β_SF' α R_B r₀ : ℝ) (a_B b_B : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × (Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ))) :
    0 < blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω := Real.exp_pos _

/-- Upper bound `blcpCondSuccessProb ≤ 1` for `p ∈ (0, 1]` and `0 ≤ β_SF'`. -/
theorem blcpCondSuccessProb_le_one {n_B : ℕ} {p β_SF' α R_B r₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (a_B b_B : ℝ × ℝ → ℝ)
    (ω : Measure ℝ × (Fin (n_B - 1) → ((ℝ × ℝ) × Measure ℝ))) :
    blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω ≤ 1 := by
  rw [blcpCondSuccessProb_def, Real.exp_le_one_iff]
  have hlog : ∀ (μ : Measure ℝ) a b (w : ℝ → ℝ), (∀ v ∈ Icc a b, 0 ≤ w v) →
      ∫ v in Icc a b, Real.log (condSuccessFactor p β_SF' α (w v)) ∂μ ≤ 0 := fun μ a b w hw ↦
    integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun v hv ↦ log_condSuccessFactor_nonpos (α := α) hp0 hp1 hβ (hw v hv)))
  exact add_nonpos (hlog ω.1 0 R_B id fun _ hv ↦ hv.1)
    (Finset.sum_nonpos fun i _ ↦ hlog (ω.2 i).2 _ _ _ fun _ _ ↦ blcpInterferingDist_nonneg ..)

/-- Closed-form complex `b`-th moment expression `M_{b, B}(β_SF)` (Lemma 4, `le:lemm_md2`). -/
def blcpMomentExpr (n_B : ℕ) (lamV R_g p β_SF' α R_B r₀ : ℝ) (a_B b_B : ℝ × ℝ → ℝ)
    (b : ℂ) : ℂ :=
  Complex.exp (- (lamV : ℂ) * (∫ v in (0 : ℝ)..R_B,
    (1 - ((condSuccessFactor p β_SF' α v : ℝ) : ℂ) ^ b))) *
    (((1 / (2 * Real.pi * R_g) : ℝ) : ℂ) * (∫ r in (0 : ℝ)..R_g,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (- (lamV : ℂ) * (∫ v in (a_B (r, θ))..(b_B (r, θ)),
          (1 - ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v) : ℝ) : ℂ) ^
            b))))) ^ (n_B - 1)

/-- Defining equation for `blcpMomentExpr`. -/
theorem blcpMomentExpr_def (n_B : ℕ) (lamV R_g p β_SF' α R_B r₀ : ℝ) (a_B b_B : ℝ × ℝ → ℝ)
    (b : ℂ) : blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B b =
      Complex.exp (- (lamV : ℂ) * (∫ v in (0 : ℝ)..R_B,
        (1 - ((condSuccessFactor p β_SF' α v : ℝ) : ℂ) ^ b))) *
        (((1 / (2 * Real.pi * R_g) : ℝ) : ℂ) * (∫ r in (0 : ℝ)..R_g,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (- (lamV : ℂ) * (∫ v in (a_B (r, θ))..(b_B (r, θ)),
              (1 - ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v) : ℝ) : ℂ) ^
                b))))) ^ (n_B - 1) := (rfl)

private lemma intervalIntegral_one_sub_cf_ofReal {p β_SF' α a b s : ℝ} {w : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hw : ∀ v ∈ uIcc a b, 0 ≤ w v) :
    (∫ v in a..b, (1 - ((condSuccessFactor p β_SF' α (w v) : ℝ) : ℂ) ^ (s : ℂ))) =
      ((∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (w v)) ^ s) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun v hv ↦ by
    rw [← Complex.ofReal_cpow (condSuccessFactor_pos hp0 hp1 hβ (hw v hv)).le s]; push_cast; rfl

/-- Real specialization of `blcpMomentExpr` for real order `b : ℝ`. -/
theorem blcpMomentExpr_ofReal {n_B : ℕ} {lamV R_g p β_SF' α R_B r₀ : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hR_B : 0 < R_B) (b : ℝ) :
    blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B (b : ℂ) =
      ((Real.exp (- lamV * (∫ v in (0 : ℝ)..R_B, (1 - (condSuccessFactor p β_SF' α v) ^ b))) *
        ((1 / (2 * Real.pi * R_g)) * (∫ r in (0 : ℝ)..R_g, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (- lamV * (∫ v in (a_B (r, θ))..(b_B (r, θ)),
            (1 - (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ b))))) ^
          (n_B - 1) : ℝ) : ℂ) := by
  rw [blcpMomentExpr_def, intervalIntegral_one_sub_cf_ofReal (w := fun v ↦ v) hp0 hp1 hβ
    fun _ hv ↦ by rw [uIcc_of_le hR_B.le] at hv; exact hv.1]
  simp_rw [intervalIntegral_one_sub_cf_ofReal hp0 hp1 hβ fun _ _ ↦ blcpInterferingDist_nonneg ..,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    intervalIntegral.integral_ofReal]; push_cast; rfl

/-! ### Section 4.2: Lemma 4 BLCP Moments and Bounded-Segment Discharges -/

private lemma blcp_prod_integral_eq {𝕜 : Type*} [RCLike 𝕜] {n_B : ℕ} {lamV R_g R_B : ℝ}
    (hRg : 0 < R_g) {F_ego : Measure ℝ → 𝕜} {f_raw f_good : (ℝ × ℝ) × Measure ℝ → 𝕜}
    (hagree : ∀ q, q.2 ∈ egoFinSet → f_raw q = f_good q) :
    ∫ ω : Measure ℝ × (Fin (n_B - 1) → (ℝ × ℝ) × Measure ℝ),
        F_ego ω.1 * (∏ i : Fin (n_B - 1), f_raw (ω.2 i)) ∂(blcpProb n_B lamV R_g R_B) =
      (∫ ω₁, F_ego ω₁ ∂(@Measure.poissonLaw ℝ _
        ((ENNReal.ofReal lamV) • (volume.restrict (Icc 0 R_B))) (sigmaFinite_ofReal_smul _ _))) *
      (∫ q, f_good q ∂(blpSingleStreetLaw lamV R_g)) ^ (n_B - 1) := by
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_B)) lamV
  have := isProbabilityMeasure_blpSingleStreetLaw (lamV := lamV) hRg
  rw [blcpProb_def, integral_prod_mul F_ego
    (fun ω₂ : Fin (n_B - 1) → (ℝ × ℝ) × Measure ℝ ↦ ∏ i, f_raw (ω₂ i))]; congr 1
  have hae : ∀ᵐ ω₂ ∂(Measure.pi fun _ : Fin (n_B - 1) ↦ blpSingleStreetLaw lamV R_g),
      ∀ i, (ω₂ i).2 ∈ egoFinSet := ae_all_iff.mpr fun i ↦
    ((blpSingleStreetLaw_def lamV R_g ▸ Measure.quasiMeasurePreserving_snd).comp
      (measurePreserving_eval _ i).quasiMeasurePreserving).ae
      (ae_mem_egoFinSet_lineVehicleLaw lamV)
  rw [integral_congr_ae (hae.mono fun _ hω₂ ↦ Finset.prod_congr rfl fun i _ ↦ hagree _ (hω₂ i)),
    integral_fintype_prod_eq_prod fun _ q ↦ f_good q, Finset.prod_const, Finset.card_fin]

private lemma integral_blpSingleStreetLaw_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lamV R_g : ℝ} (hRg : 0 < R_g) {f : (ℝ × ℝ) × Measure ℝ → E}
    (hf : Integrable f (blpSingleStreetLaw lamV R_g)) {H : ℝ × ℝ → E}
    (hH : ∀ x, ∫ η, f (x, η) ∂(lineVehicleLaw lamV) = H x) :
    ∫ q, f q ∂(blpSingleStreetLaw lamV R_g) = (1 / (2 * Real.pi * R_g)) •
      ∫ r in (0 : ℝ)..R_g, ∫ θ in (0 : ℝ)..(2 * Real.pi), H (r, θ) := by
  have := isProbabilityMeasure_blpStreetLaw hRg
  rw [blpSingleStreetLaw_def, integral_prod f hf,
    integral_blpStreetLaw_eq hRg hf.integral_prod_left]; simp only [hH]

private lemma measurable_blcpDist (r₀ r θ : ℝ) : Measurable (blcpInterferingDist r₀ r θ) := by
  rw [show blcpInterferingDist r₀ r θ = _ from funext (blcpInterferingDist_def r₀ r θ)]; fun_prop

private def blcpUgood (p β_SF' α r₀ : ℝ) (a_B b_B : ℝ × ℝ → ℝ)
    (q : (ℝ × ℝ) × Measure ℝ) : ℝ :=
  egoFinSet.indicator (fun η ↦ ∫ v in Icc (a_B q.1) (b_B q.1),
    - Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂η) q.2

private lemma blcpUgood_eq_of_mem {p β_SF' α r₀ : ℝ}
    {a_B b_B : ℝ × ℝ → ℝ} {q : (ℝ × ℝ) × Measure ℝ} (hq : q.2 ∈ egoFinSet) :
    blcpUgood p β_SF' α r₀ a_B b_B q = - ∫ v in Icc (a_B q.1) (b_B q.1),
      Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂q.2 := by
  dsimp only [blcpUgood]; rw [Set.indicator_of_mem hq, integral_neg]

private lemma blcpUgood_nonneg {p β_SF' α r₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (a_B b_B : ℝ × ℝ → ℝ)
    (q : (ℝ × ℝ) × Measure ℝ) : 0 ≤ blcpUgood p β_SF' α r₀ a_B b_B q :=
  Set.indicator_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ neg_nonneg.mpr <|
    log_condSuccessFactor_nonpos (α := α) hp0 hp1 hβ (blcpInterferingDist_nonneg ..)) _

/-- **Lemma 4 (`le:lemm_md2`, right-half-plane complex moments)**: for any complex order `b`
with `0 ≤ b.re`, the `b`-th moment of `blcpCondSuccessProb` equals `blcpMomentExpr`. -/
theorem blcp_moment_eq_of_re_nonneg
    {n_B : ℕ} {lamV R_g p β_SF' α R_B r₀ : ℝ} {a_B b_B : ℝ × ℝ → ℝ} {b : ℂ}
    (hb : 0 ≤ b.re) (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV)
    (hRg : 0 < R_g) (hR_B : 0 < R_B) (ha_meas : Measurable a_B) (hb_meas : Measurable b_B)
    (hab : ∀ x, a_B x ≤ b_B x) :
    ∫ ω, ((blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω : ℝ) : ℂ) ^ b
      ∂(blcpProb n_B lamV R_g R_B) =
      blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B b := by
  classical
  let f_ego : Measure ℝ → ℂ := fun ω₁ ↦
    ((Real.exp (∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) : ℝ) : ℂ) ^ b
  let f_raw : (ℝ × ℝ) × Measure ℝ → ℂ := fun q ↦ ((Real.exp (∫ v in Icc (a_B q.1) (b_B q.1),
    Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂q.2) :
    ℝ) : ℂ) ^ b
  let f_good : (ℝ × ℝ) × Measure ℝ → ℂ :=
    fun q ↦ Complex.exp (- (b * (blcpUgood p β_SF' α r₀ a_B b_B q : ℂ)))
  have hsplit : (fun ω ↦ ((blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω : ℝ) : ℂ) ^ b) =
      fun ω ↦ f_ego ω.1 * (∏ i : Fin (n_B - 1), f_raw (ω.2 i)) := by
    ext ω; simp only [blcpCondSuccessProb_def, f_ego, f_raw, Real.exp_add, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1
    rw [complex_ofReal_exp_cpow, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ (complex_ofReal_exp_cpow _ b).symm
  have := isProbabilityMeasure_blpSingleStreetLaw (lamV := lamV) hRg
  have hf_good_int : Integrable f_good (blpSingleStreetLaw lamV R_g) := by
    refine Integrable.of_bound ((measurable_const.mul (measurable_street_u_good (p := p)
      (β_SF' := β_SF') (α := α) (r₀ := r₀) ha_meas hb_meas).complex_ofReal).neg.cexp
      ).aestronglyMeasurable 1 (ae_of_all _ fun q ↦ ?_)
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hb (blcpUgood_nonneg hp0 hp1 hβ a_B b_B q))
  have hagree : ∀ q, q.2 ∈ egoFinSet → f_raw q = f_good q := fun q hq ↦ by
    simp only [f_raw, f_good, complex_ofReal_exp_cpow, blcpUgood_eq_of_mem hq, neg_neg,
      Complex.ofReal_neg, mul_neg]
  have hsingle_eq := integral_blpSingleStreetLaw_eq hRg hf_good_int
    (H := fun x ↦ Complex.exp (- (lamV : ℂ) * (∫ v in (a_B x)..(b_B x), (1 -
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v) : ℝ) : ℂ) ^ b))))
    fun x ↦ by
      rw [integral_congr_ae ((ae_mem_egoFinSet_lineVehicleLaw lamV).mono fun η hη ↦
        (hagree (x, η) hη).symm)]
      exact lineVehicle_complex_moment hb hp0 hp1 hβ hlamV (hab x)
        (measurable_blcpDist r₀ x.1 x.2) (blcpInterferingDist_nonneg r₀ x.1 x.2) <| by
          simpa [blcpInterferingDist_def] using
            integrableOn_neg_log_condSuccessFactor_blcp hp0 hp1 hβ
  dsimp only at hsingle_eq; rw [Complex.real_smul] at hsingle_eq
  rw [hsplit, blcp_prod_integral_eq (F_ego := f_ego) hRg hagree]; dsimp only [f_ego]
  rw [egoStreet_complex_moment hb hp0 hp1 hβ hlamV hR_B (α := α), hsingle_eq, blcpMomentExpr_def]

private lemma neg_lamV_integral_one_sub_rpow (lamV p β_SF' α r₀ r θ a b s : ℝ) :
    - lamV * ∫ v in a..b, (1 - (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ s) =
      lamV * ∫ v in a..b,
        ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ s - 1) := by
  rw [neg_mul, ← mul_neg, ← intervalIntegral.integral_neg]; simp_rw [neg_sub]

/-- **Lemma 4 (`le:lemm_md2`, arbitrary complex moments `b : ℂ`, including `b.re < 0`)**:
for `0 < p < 1` and any complex order `b : ℂ`, when the outer street integrand at `b.re` is
`blpStreetLaw`-integrable, `((blcpCondSuccessProb ...)^b)` is integrable and its expectation equals
`blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B b`. -/
theorem blcp_moment_eq
    {n_B : ℕ} {lamV R_g p β_SF' α R_B r₀ : ℝ} {a_B b_B : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x) (b : ℂ)
    (hint_outer : Integrable (fun x : ℝ × ℝ ↦ Real.exp (lamV * (∫ v in (a_B x)..(b_B x),
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ b.re - 1))))
      (blpStreetLaw R_g)) :
    Integrable (fun ω ↦ ((blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω : ℝ) : ℂ) ^ b)
      (blcpProb n_B lamV R_g R_B) ∧
      ∫ ω, ((blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω : ℝ) : ℂ) ^ b
        ∂(blcpProb n_B lamV R_g R_B) =
        blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B b := by
  classical
  have := sigmaFinite_ofReal_smul (volume.restrict (Icc (0 : ℝ) R_B)) lamV
  have := isProbabilityMeasure_blpStreetLaw hRg
  have := isProbabilityMeasure_blpSingleStreetLaw (lamV := lamV) hRg
  let f_ego : Measure ℝ → ℂ := fun ω₁ ↦
    ((Real.exp (∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁) : ℝ) : ℂ) ^ b
  let f_raw : (ℝ × ℝ) × Measure ℝ → ℂ := fun q ↦ ((Real.exp (∫ v in Icc (a_B q.1) (b_B q.1),
    Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂q.2) :
    ℝ) : ℂ) ^ b
  let f_good : (ℝ × ℝ) × Measure ℝ → ℂ :=
    fun q ↦ Complex.exp (- (b * (blcpUgood p β_SF' α r₀ a_B b_B q : ℂ)))
  have hsplit : (fun ω ↦ ((blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω : ℝ) : ℂ) ^ b) =
      fun ω ↦ f_ego ω.1 * (∏ i : Fin (n_B - 1), f_raw (ω.2 i)) := by
    ext ω; simp only [blcpCondSuccessProb_def, f_ego, f_raw, Real.exp_add, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1
    rw [complex_ofReal_exp_cpow, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ (complex_ofReal_exp_cpow _ b).symm
  have hagree : ∀ q, q.2 ∈ egoFinSet → f_raw q = f_good q := fun q hq ↦ by
    simp only [f_raw, f_good, complex_ofReal_exp_cpow, blcpUgood_eq_of_mem hq, neg_neg,
      Complex.ofReal_neg, mul_neg]
  let g_real : (ℝ × ℝ) × Measure ℝ → ℝ :=
    fun q ↦ (Real.exp (- blcpUgood p β_SF' α r₀ a_B b_B q)) ^ b.re
  let I : ℝ × ℝ → ℝ := fun x ↦ Real.exp (lamV * (∫ v in (a_B x)..(b_B x),
    ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ b.re - 1)))
  have hinner_real : ∀ x : ℝ × ℝ, Integrable (fun η ↦ g_real (x, η)) (lineVehicleLaw lamV) ∧
      ∫ η, g_real (x, η) ∂(lineVehicleLaw lamV) = I x := fun x ↦ by
    obtain ⟨h1, h2⟩ := lineVehicle_real_moment (α := α) hp0 hp1 hβ hlamV (hab x)
      (measurable_blcpDist r₀ x.1 x.2) (blcpInterferingDist_nonneg r₀ x.1 x.2) b.re
    have hae := (ae_mem_egoFinSet_lineVehicleLaw lamV).mono fun η hη ↦
      show (Real.exp (∫ v in Icc (a_B x) (b_B x),
        Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ∂η)) ^ b.re =
        g_real (x, η) by dsimp only [g_real]; rw [blcpUgood_eq_of_mem hη, neg_neg]
    exact ⟨h1.congr hae, by rw [← integral_congr_ae hae, h2, neg_lamV_integral_one_sub_rpow]⟩
  have hg_real_int : Integrable g_real (blpSingleStreetLaw lamV R_g) := by
    have hm_g : Measurable g_real := (measurable_street_u_good (p := p) (β_SF' := β_SF')
      (α := α) (r₀ := r₀) ha_meas hb_meas).neg.exp.pow_const b.re
    rw [blpSingleStreetLaw_def, integrable_prod_iff hm_g.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hinner_real x).1, hint_outer.congr (ae_of_all _ fun x ↦ ?_)⟩
    simp_rw [Real.norm_of_nonneg (show 0 ≤ g_real _ from Real.rpow_nonneg (Real.exp_pos _).le b.re),
      (hinner_real x).2]; rfl
  have hf_good_int : Integrable f_good (blpSingleStreetLaw lamV R_g) := by
    have hm_f : Measurable f_good := (measurable_const.mul (measurable_street_u_good (p := p)
      (β_SF' := β_SF') (α := α) (r₀ := r₀) ha_meas hb_meas).complex_ofReal).neg.cexp
    refine hg_real_int.mono' hm_f.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    dsimp only [f_good, g_real]
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, ← Real.exp_mul]
    exact le_of_eq (congr_arg Real.exp (by ring))
  have hae_single : ∀ᵐ q ∂(blpSingleStreetLaw lamV R_g), q.2 ∈ egoFinSet :=
    (blpSingleStreetLaw_def lamV R_g ▸ Measure.quasiMeasurePreserving_snd).ae
      (ae_mem_egoFinSet_lineVehicleLaw lamV)
  have hf_raw_int : Integrable f_raw (blpSingleStreetLaw lamV R_g) :=
    hf_good_int.congr (hae_single.mono fun q hq ↦ (hagree q hq).symm)
  obtain ⟨hf_ego_int, hf_ego_eq⟩ :=
    egoStreet_complex_moment_of_lt_one (α := α) hp0 hp1 hβ hlamV hR_B b
  have hsingle_eq := integral_blpSingleStreetLaw_eq hRg hf_good_int
    (H := fun x ↦ Complex.exp (- (lamV : ℂ) * (∫ v in (a_B x)..(b_B x), (1 -
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v) : ℝ) : ℂ) ^ b))))
    fun x ↦ by
      obtain ⟨_, h2⟩ := lineVehicle_complex_moment_of_lt_one (α := α) hp0 hp1 hβ hlamV (hab x)
        (measurable_blcpDist r₀ x.1 x.2) (blcpInterferingDist_nonneg r₀ x.1 x.2) b
      have hae := (ae_mem_egoFinSet_lineVehicleLaw lamV).mono fun η hη ↦ (hagree (x, η) hη).symm
      exact (integral_congr_ae hae).trans h2
  dsimp only at hsingle_eq; rw [Complex.real_smul] at hsingle_eq
  rw [blcpProb_def, hsplit]
  refine ⟨hf_ego_int.mul_prod (Integrable.fintype_prod fun _ ↦ hf_raw_int), ?_⟩
  rw [← blcpProb_def, blcp_prod_integral_eq (F_ego := f_ego) hRg hagree]
  dsimp only [f_ego]; rw [hf_ego_eq, hsingle_eq, blcpMomentExpr_def]

/-- **Lemma 4 (`le:lemm_md2`, real moments of all orders `b : ℝ`, including `b < 0`)**:
for `0 < p < 1` and any real `b`, the `b`-th real moment of `blcpCondSuccessProb` equals
`(blcpMomentExpr ... (b : ℂ)).re` when the outer street integrand is `blpStreetLaw`-integrable. -/
theorem blcp_real_moment_eq
    {n_B : ℕ} {lamV R_g p β_SF' α R_B r₀ : ℝ} {a_B b_B : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x) (b : ℝ)
    (hint_outer : Integrable (fun x : ℝ × ℝ ↦ Real.exp (lamV * (∫ v in (a_B x)..(b_B x),
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ b - 1))))
      (blpStreetLaw R_g)) :
    ∫ ω, (blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω) ^ b
      ∂(blcpProb n_B lamV R_g R_B) =
      (blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B (b : ℂ)).re := by
  classical
  rw [blcpMomentExpr_ofReal hp0 hp1.le hβ hR_B b, Complex.ofReal_re]
  let f_ego : Measure ℝ → ℝ := fun ω₁ ↦
    (Real.exp (∫ v in Icc 0 R_B, Real.log (condSuccessFactor p β_SF' α v) ∂ω₁)) ^ b
  let f_raw : (ℝ × ℝ) × Measure ℝ → ℝ := fun q ↦ (Real.exp (∫ v in Icc (a_B q.1) (b_B q.1),
    Real.log (condSuccessFactor p β_SF' α (blcpInterferingDist r₀ q.1.1 q.1.2 v)) ∂q.2)) ^ b
  let f_good : (ℝ × ℝ) × Measure ℝ → ℝ :=
    fun q ↦ (Real.exp (- blcpUgood p β_SF' α r₀ a_B b_B q)) ^ b
  have hsplit : (fun ω ↦ (blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω) ^ b) =
      fun ω ↦ f_ego ω.1 * (∏ i : Fin (n_B - 1), f_raw (ω.2 i)) := by
    ext ω; simp only [blcpCondSuccessProb_def, f_ego, f_raw, Real.exp_add]
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1
    rw [← Real.exp_mul, Finset.sum_mul, Real.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ Real.exp_mul _ b
  have hagree : ∀ q, q.2 ∈ egoFinSet → f_raw q = f_good q := fun q hq ↦ by
    simp only [f_raw, f_good, blcpUgood_eq_of_mem hq, neg_neg]
  let I : ℝ × ℝ → ℝ := fun x ↦ Real.exp (lamV * (∫ v in (a_B x)..(b_B x),
    ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ b - 1)))
  have hinner_mom : ∀ x : ℝ × ℝ, Integrable (fun η ↦ f_good (x, η)) (lineVehicleLaw lamV) ∧
      ∫ η, f_good (x, η) ∂(lineVehicleLaw lamV) = I x := fun x ↦ by
    obtain ⟨h1, h2⟩ := lineVehicle_real_moment hp0 hp1 hβ hlamV (hab x)
      (measurable_blcpDist r₀ x.1 x.2) (blcpInterferingDist_nonneg r₀ x.1 x.2) b
    have hae := (ae_mem_egoFinSet_lineVehicleLaw lamV).mono fun η hη ↦ hagree (x, η) hη
    exact ⟨h1.congr hae, by rw [← integral_congr_ae hae, h2, neg_lamV_integral_one_sub_rpow]⟩
  have hf_good_int : Integrable f_good (blpSingleStreetLaw lamV R_g) := by
    have hm : Measurable f_good := (measurable_street_u_good (p := p) (β_SF' := β_SF') (α := α)
      (r₀ := r₀) ha_meas hb_meas).neg.exp.pow_const b
    rw [blpSingleStreetLaw_def, integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hinner_mom x).1, hint_outer.congr (ae_of_all _ fun x ↦ ?_)⟩
    simp_rw [Real.norm_of_nonneg (show 0 ≤ f_good _ from Real.rpow_nonneg (Real.exp_pos _).le b),
      (hinner_mom x).2]; rfl
  have hsingle_eq := integral_blpSingleStreetLaw_eq hRg hf_good_int fun x ↦ (hinner_mom x).2
  rw [hsplit, blcp_prod_integral_eq (F_ego := f_ego) hRg hagree]; dsimp only [f_ego]
  rw [(egoStreet_real_moment hp0 hp1 hβ hlamV hR_B b (α := α)).2, hsingle_eq, smul_eq_mul]
  simp_rw [I, ← neg_lamV_integral_one_sub_rpow]

private lemma stronglyMeasurable_intervalIntegral_rpow_sub {p β_SF' α r₀ : ℝ}
    {a b : ℝ × ℝ → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b) (hab : ∀ x, a x ≤ b x)
    (s : ℝ) : StronglyMeasurable (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x),
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ s - 1)) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun x v ↦ if a x < v ∧ v ≤ b x then
    ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ s - 1) else 0
  have hF : Measurable (uncurry F) := Measurable.ite
    ((measurableSet_lt (ha_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb_meas.comp measurable_fst)))
    (by simp_rw [condSuccessFactor_def, blcpInterferingDist_def]; fun_prop) measurable_const
  rw [show (fun x : ℝ × ℝ ↦ ∫ v in (a x)..(b x), ((condSuccessFactor p β_SF' α
      (blcpInterferingDist r₀ x.1 x.2 v)) ^ s - 1)) = fun x : ℝ × ℝ ↦ ∫ v : ℝ, F x v from
    funext fun x ↦ by
      rw [intervalIntegral.integral_of_le (hab x), ← integral_indicator measurableSet_Ioc]
      congr 1 with v; by_cases hv : a x < v ∧ v ≤ b x <;> simp [F, hv]]
  exact hF.stronglyMeasurable.integral_prod_right

private lemma intervalIntegral_rpow_sub_le {p β_SF' α r₀ r θ a b C : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF') (hab : a ≤ b) (hC : b - a ≤ C) (s : ℝ) :
    ∫ v in a..b, ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) ^ s - 1) ≤
      max C 0 * max ((1 - p) ^ s) 1 := by
  have hm := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_condSuccessFactor_rpow_sub (α := α) hp0 hp1 hβ hab s)
    (intervalIntegrable_const (c := max ((1 - p) ^ s) 1)) fun v _ ↦ by
      have hw0 := blcpInterferingDist_nonneg r₀ r θ v
      refine (sub_le_self _ zero_le_one).trans ?_
      rcases le_or_gt 0 s with hs | hs
      · exact (Real.rpow_le_one (condSuccessFactor_nonneg hp0.le hp1.le hβ hw0)
          (condSuccessFactor_le_one hp0.le hβ hw0) hs).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hp1)
          (sub_le_condSuccessFactor hp0.le hβ hw0) hs.le).trans (le_max_left _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (hC.trans (le_max_left C 0))
    (zero_le_one.trans (le_max_right _ _)))

private lemma blp_outer_integrable_of_bounded
    {lamV R_g p β_SF' α r₀ C : ℝ} {a_B b_B : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hRg : 0 < R_g)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) (s : ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ Real.exp (lamV * (∫ v in (a_B x)..(b_B x),
      ((condSuccessFactor p β_SF' α (blcpInterferingDist r₀ x.1 x.2 v)) ^ s - 1))))
      (blpStreetLaw R_g) := by
  have := isProbabilityMeasure_blpStreetLaw hRg
  have hae := blpStreetLaw_def R_g ▸
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)) _
  refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_id.const_mul lamV)
    ).comp_stronglyMeasurable (stronglyMeasurable_intervalIntegral_rpow_sub
      (p := p) (β_SF' := β_SF') (α := α) (r₀ := r₀) ha_meas hb_meas hab s)
    ).aestronglyMeasurable (Real.exp (lamV * (max C 0 * max ((1 - p) ^ s) 1))) ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral_rpow_sub_le hp0 hp1 hβ (hab x) (hC x hx) s) hlamV

/-- **Lemma 4 (bounded-segment arbitrary complex moments)**: when `0 < p < 1` and
`b_B x - a_B x ≤ C` on `[0, R_g] × [0, 2π)`, all complex moments `b : ℂ` (including `b.re < 0`)
hold with no integrability hypothesis. -/
theorem blcp_moment_eq_of_bounded
    {n_B : ℕ} {lamV R_g p β_SF' α R_B r₀ C : ℝ} {a_B b_B : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) (b : ℂ) :
    Integrable (fun ω ↦ ((blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω : ℝ) : ℂ) ^ b)
      (blcpProb n_B lamV R_g R_B) ∧
      ∫ ω, ((blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω : ℝ) : ℂ) ^ b
        ∂(blcpProb n_B lamV R_g R_B) =
        blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B b :=
  blcp_moment_eq hp0 hp1 hβ hlamV hRg hR_B ha_meas hb_meas hab b
    (blp_outer_integrable_of_bounded hp0 hp1 hβ hlamV hRg ha_meas hb_meas hab hC b.re)

/-- **Lemma 4 (bounded-segment real moments)**: when `b_B x - a_B x ≤ C` on
`[0, R_g] × [0, 2π)`, all real moments `b : ℝ` hold with no integrability hypothesis. -/
theorem blcp_real_moment_eq_of_bounded
    {n_B : ℕ} {lamV R_g p β_SF' α R_B r₀ C : ℝ} {a_B b_B : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x)
    (hC : ∀ x ∈ Icc 0 R_g ×ˢ Ico 0 (2 * Real.pi), b_B x - a_B x ≤ C) (b : ℝ) :
    ∫ ω, (blcpCondSuccessProb n_B p β_SF' α R_B r₀ a_B b_B ω) ^ b
      ∂(blcpProb n_B lamV R_g R_B) =
      (blcpMomentExpr n_B lamV R_g p β_SF' α R_B r₀ a_B b_B (b : ℂ)).re :=
  blcp_real_moment_eq hp0 hp1 hβ hlamV hRg hR_B ha_meas hb_meas hab b
    (blp_outer_integrable_of_bounded hp0 hp1 hβ hlamV hRg ha_meas hb_meas hab hC b)

private lemma plp_integrable_of_supp {lamL R_max M : ℝ} {g : ℝ × ℝ → ℝ}
    (hsm : StronglyMeasurable g) (hbd : ∀ x ∈ Ioc 0 R_max ×ˢ Ico 0 (2 * Real.pi), ‖g x‖ ≤ M)
    (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → g x = 0) :
    Integrable g (plpLineIntensity2D lamL) := by
  let S : Set (ℝ × ℝ) := Ioc 0 R_max ×ˢ Ico 0 (2 * Real.pi)
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ico
  have hS_fin : (plpLineIntensity2D lamL) S < ∞ := by
    rw [plpLineIntensity2D_def, smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top <| (measure_mono inter_subset_left).trans_lt ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hae := plpLineIntensity2D_def lamL ▸
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ico)) _
  rw [integrable_congr (g := S.indicator g) (hae.mono fun x hx ↦ by
    by_cases hxS : x ∈ S <;> simp only [hxS, indicator_of_mem, not_false_eq_true,
      indicator_of_notMem]
    exact hsupp x (not_le.mp fun h ↦ hxS ⟨⟨hx.1, h⟩, hx.2⟩)), integrable_indicator_iff hS]
  exact (integrableOn_const (C := M) (hs := hS_fin.ne)).mono' hsm.aestronglyMeasurable.restrict
    ((ae_restrict_iff' hS).mpr (ae_of_all _ hbd))

private lemma plp_seg_integrable_of_supp
    {lamL R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) :
    Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL) :=
  plp_integrable_of_supp (lamL := lamL) (R_max := R_max) (M := 1)
    ((hb_meas.sub ha_meas).min measurable_const).stronglyMeasurable
    (fun x _ ↦ (Real.norm_of_nonneg (le_min (sub_nonneg.mpr (hab x)) zero_le_one)).le.trans
      (min_le_right _ _))
    fun x hx ↦ by simp [hsupp x hx]

private lemma plp_outer_integrable_of_supp
    {lamV lamL p β_SF' α C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hC : ∀ x, b_P x - a_P x ≤ C) (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) (s : ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ Real.exp (lamV * (∫ v in (a_P x)..(b_P x),
      ((condSuccessFactor p β_SF' α (plcpInterferingDist x.1 x.2 v)) ^ s - 1))) - 1)
      (plpLineIntensity2D lamL) := by
  have hsm0 := stronglyMeasurable_intervalIntegral_rpow_sub
    (p := p) (β_SF' := β_SF') (α := α) (r₀ := 0) ha_meas hb_meas hab s
  simp_rw [blcpInterferingDist_zero] at hsm0
  exact plp_integrable_of_supp (lamL := lamL) (R_max := R_max)
    (M := Real.exp (lamV * (max C 0 * max ((1 - p) ^ s) 1)) + 1)
    (((continuous_sub_right (1 : ℝ)).comp
      (Real.continuous_exp.comp (continuous_id.const_mul lamV))).comp_stronglyMeasurable hsm0)
    (fun x _ ↦ (norm_sub_le _ _).trans <| add_le_add ((Real.norm_of_nonneg
      (Real.exp_pos _).le).le.trans <| Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
        (by simpa [blcpInterferingDist_zero] using
          intervalIntegral_rpow_sub_le (r₀ := 0) hp0 hp1 hβ (hab x) (hC x) s) hlamV) (by simp))
    fun x hx ↦ by simp [hsupp x hx]

/-- **Lemma 3 (bounded-support arbitrary complex moments)**: for PLCP with `0 < p < 1`, when
`b_P x - a_P x ≤ C` everywhere and `a_P x = b_P x` for `x.1 > R_max`, all complex moments
`b : ℂ` (including `b.re < 0`) hold with no integrability assumptions. -/
theorem plcp_moment_eq_of_bounded_support
    {lamV lamL p β_SF' α R_P C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hC : ∀ x, b_P x - a_P x ≤ C) (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) (b : ℂ) :
    Integrable (fun ω ↦ ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ b)
      (plcpProb lamV lamL R_P) ∧
      ∫ ω, ((plcpCondSuccessProb p β_SF' α R_P a_P b_P ω : ℝ) : ℂ) ^ b ∂(plcpProb lamV lamL R_P) =
        plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P b :=
  plcp_moment_eq hp0 hp1 hβ hlamV hlamL hR_P ha_meas hb_meas hab b
    (plp_seg_integrable_of_supp ha_meas hb_meas hab hsupp)
    (plp_outer_integrable_of_supp hp0 hp1 hβ hlamV ha_meas hb_meas hab hC hsupp b.re)

/-- **Lemma 3 (bounded-support real moments)**: for PLCP, when `b_P x - a_P x ≤ C` everywhere
and `a_P x = b_P x` for `x.1 > R_max`, both integrability assumptions hold automatically. -/
theorem plcp_real_moment_eq_of_bounded_support
    {lamV lamL p β_SF' α R_P C R_max : ℝ} {a_P b_P : ℝ × ℝ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 0 ≤ β_SF') (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hC : ∀ x, b_P x - a_P x ≤ C) (hsupp : ∀ x : ℝ × ℝ, R_max < x.1 → a_P x = b_P x) (b : ℝ) :
    ∫ ω, (plcpCondSuccessProb p β_SF' α R_P a_P b_P ω) ^ b ∂(plcpProb lamV lamL R_P) =
      (plcpMomentExpr lamV lamL p β_SF' α R_P a_P b_P (b : ℂ)).re :=
  plcp_real_moment_eq hp0 hp1 hβ hlamV hlamL hR_P ha_meas hb_meas hab b
    (plp_seg_integrable_of_supp ha_meas hb_meas hab hsupp)
    (plp_outer_integrable_of_supp hp0 hp1 hβ hlamV ha_meas hb_meas hab hC hsupp b)

/-! ### Section 4.2: Remark 2 and Corollary 1 Detection Success Probability -/

/-- Effective scaled SIR threshold `β' = 4π β / (σ_bar R^{-2α})` used in Corollary 1. -/
def betaPrime (β σ_bar R α : ℝ) : ℝ := 4 * Real.pi * β / (σ_bar * R ^ (-2 * α))

/-- Defining equation for `betaPrime`. -/
theorem betaPrime_def (β σ_bar R α : ℝ) :
    betaPrime β σ_bar R α = 4 * Real.pi * β / (σ_bar * R ^ (-2 * α)) := (rfl)

/-- Nonnegativity of `betaPrime` for `0 ≤ β`, `0 ≤ σ_bar`, and `0 ≤ R`. -/
theorem betaPrime_nonneg {β σ_bar R α : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ_bar) (hR : 0 ≤ R) :
    0 ≤ betaPrime β σ_bar R α := by
  rw [betaPrime_def]; exact div_nonneg (by positivity) (mul_nonneg hσ (Real.rpow_nonneg hR _))

/-- Remark 2 / Corollary 1 threshold identity: substituting `β_SF = β / (1 + β)` into
`betaSFPrime` yields `betaPrime β σ_bar R α` whenever `β ≠ -1`. -/
theorem betaSFPrime_sir_threshold {β σ_bar R α : ℝ} (hβ : β ≠ -1) :
    betaSFPrime (β / (1 + β)) σ_bar R α = betaPrime β σ_bar R α := by
  rw [betaSFPrime_def, betaPrime_def]
  rcases eq_or_ne (σ_bar * R ^ (-2 * α)) 0 with hden | hden
  · rw [hden, zero_mul, div_zero, div_zero]
  · have h1β : 1 + β ≠ 0 := fun h ↦ hβ (by linarith); field_simp; ring

/-- PLCP detection success probability `p_{D, P}(β) = M_{1, P}(β / (1 + β))`
(Corollary 1, `eq:cor_1`). -/
def plcpDetectionSuccessProb (lamV lamL p β σ_bar R α R_P : ℝ) (a_P b_P : ℝ × ℝ → ℝ) : ℝ :=
  ∫ ω, plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P ω ∂(plcpProb lamV lamL R_P)

/-- Defining equation for `plcpDetectionSuccessProb`. -/
theorem plcpDetectionSuccessProb_def (lamV lamL p β σ_bar R α R_P : ℝ) (a_P b_P : ℝ × ℝ → ℝ) :
    plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P a_P b_P =
      ∫ ω, plcpCondSuccessProb p (betaPrime β σ_bar R α) α R_P a_P b_P ω
        ∂(plcpProb lamV lamL R_P) := (rfl)

/-- BLCP detection success probability `p_{D, B}(β) = M_{1, B}(β / (1 + β))`
(Corollary 1, `eq:cor_2`). -/
def blcpDetectionSuccessProb (n_B : ℕ) (lamV R_g p β σ_bar R α R_B r₀ : ℝ)
    (a_B b_B : ℝ × ℝ → ℝ) : ℝ :=
  ∫ ω, blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B ω
    ∂(blcpProb n_B lamV R_g R_B)

/-- Defining equation for `blcpDetectionSuccessProb`. -/
theorem blcpDetectionSuccessProb_def (n_B : ℕ) (lamV R_g p β σ_bar R α R_B r₀ : ℝ)
    (a_B b_B : ℝ × ℝ → ℝ) :
    blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ a_B b_B =
      ∫ ω, blcpCondSuccessProb n_B p (betaPrime β σ_bar R α) α R_B r₀ a_B b_B ω
        ∂(blcpProb n_B lamV R_g R_B) := (rfl)

/-- **Corollary 1 (`eq:cor_1`, PLCP)**: explicit closed form for
`plcpDetectionSuccessProb`. -/
theorem plcp_detectionSuccessProb_eq {lamV lamL p β σ_bar R α R_P : ℝ} {a_P b_P : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hlamL : 0 ≤ lamL) (hR_P : 0 < R_P)
    (ha_meas : Measurable a_P) (hb_meas : Measurable b_P) (hab : ∀ x, a_P x ≤ b_P x)
    (hint_seg : Integrable (fun x : ℝ × ℝ ↦ min (b_P x - a_P x) 1) (plpLineIntensity2D lamL)) :
    plcpDetectionSuccessProb lamV lamL p β σ_bar R α R_P a_P b_P =
      Real.exp (- lamV * (∫ v in (0 : ℝ)..R_P,
          (1 - condSuccessFactor p (betaPrime β σ_bar R α) α v)) -
        lamL * ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.exp (- lamV * (∫ v in (a_P (r, θ))..(b_P (r, θ)),
            (1 - condSuccessFactor p (betaPrime β σ_bar R α) α
              (plcpInterferingDist r θ v)))))) := by
  have hβ' := betaPrime_nonneg (α := α) hβ hσ.le hR.le
  exact Complex.ofReal_injective <| by
    rw [plcpDetectionSuccessProb_def, ← integral_complex_ofReal]
    simpa only [Complex.ofReal_one, Complex.cpow_one, Real.rpow_one] using
      (plcp_moment_eq_of_re_nonneg (α := α) (b := ((1 : ℝ) : ℂ)) (by simp) hp0 hp1 hβ' hlamV
        hlamL hR_P ha_meas hb_meas hab hint_seg).trans (plcpMomentExpr_ofReal hp0 hp1 hβ' hR_P 1)

/-- **Corollary 1 (repaired `eq:cor_2`, BLCP)**: explicit closed form for
`blcpDetectionSuccessProb` (ego lower limit `0` and outer exponent `n_B - 1`). -/
theorem blcp_detectionSuccessProb_eq
    {n_B : ℕ} {lamV R_g p β σ_bar R α R_B r₀ : ℝ} {a_B b_B : ℝ × ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hσ : 0 < σ_bar) (hR : 0 < R)
    (hlamV : 0 ≤ lamV) (hRg : 0 < R_g) (hR_B : 0 < R_B)
    (ha_meas : Measurable a_B) (hb_meas : Measurable b_B) (hab : ∀ x, a_B x ≤ b_B x) :
    blcpDetectionSuccessProb n_B lamV R_g p β σ_bar R α R_B r₀ a_B b_B =
      Real.exp (- lamV * (∫ v in (0 : ℝ)..R_B,
          (1 - condSuccessFactor p (betaPrime β σ_bar R α) α v))) *
        ((1 / (2 * Real.pi * R_g)) * (∫ r in (0 : ℝ)..R_g, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (- lamV * (∫ v in (a_B (r, θ))..(b_B (r, θ)),
            (1 - condSuccessFactor p (betaPrime β σ_bar R α) α
              (blcpInterferingDist r₀ r θ v)))))) ^ (n_B - 1) := by
  have hβ' := betaPrime_nonneg (α := α) hβ hσ.le hR.le
  exact Complex.ofReal_injective <| by
    rw [blcpDetectionSuccessProb_def, ← integral_complex_ofReal]
    simpa only [Complex.ofReal_one, Complex.cpow_one, Real.rpow_one] using
      (blcp_moment_eq_of_re_nonneg (n_B := n_B) (α := α) (r₀ := r₀) (b := ((1 : ℝ) : ℂ))
        (by simp) hp0 hp1 hβ' hlamV hRg hR_B ha_meas hb_meas hab).trans
        (blcpMomentExpr_ofReal hp0 hp1 hβ' hR_B 1)

/-! ### Verified Source Discrepancy Witnesses -/

/-- Literal formula printed in `eq:cor_2` of `arXiv:2412.00441v1` (`∫_R^{R_B}`, exponent `n_B`). -/
def paperCor2Literal (n_B : ℕ) (lamV R_g p β σ_bar R α R_B r₀ : ℝ)
    (a_B b_B : ℝ × ℝ → ℝ) : ℝ :=
  Real.exp (- lamV * (∫ v in R..R_B, (1 - condSuccessFactor p (betaPrime β σ_bar R α) α v))) *
    ((1 / (2 * Real.pi * R_g)) * (∫ r in (0 : ℝ)..R_g, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (- lamV * (∫ v in (a_B (r, θ))..(b_B (r, θ)),
        (1 - condSuccessFactor p (betaPrime β σ_bar R α) α
          (blcpInterferingDist r₀ r θ v)))))) ^ n_B

/-- Defining equation for `paperCor2Literal`. -/
theorem paperCor2Literal_def (n_B : ℕ) (lamV R_g p β σ_bar R α R_B r₀ : ℝ)
    (a_B b_B : ℝ × ℝ → ℝ) : paperCor2Literal n_B lamV R_g p β σ_bar R α R_B r₀ a_B b_B =
      Real.exp (- lamV * (∫ v in R..R_B,
          (1 - condSuccessFactor p (betaPrime β σ_bar R α) α v))) *
        ((1 / (2 * Real.pi * R_g)) * (∫ r in (0 : ℝ)..R_g, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (- lamV * (∫ v in (a_B (r, θ))..(b_B (r, θ)),
            (1 - condSuccessFactor p (betaPrime β σ_bar R α) α
              (blcpInterferingDist r₀ r θ v)))))) ^ n_B := (rfl)

private lemma intervalIntegrable_one_sub_cf_blcp {p β_SF' α r₀ r θ a b : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF') (hab : a ≤ b) :
    IntervalIntegrable (fun v ↦
      1 - condSuccessFactor p β_SF' α (blcpInterferingDist r₀ r θ v)) volume a b :=
  (intervalIntegrable_condSuccessFactor_rpow_sub (α := α) (r₀ := r₀) (r := r) (θ := θ)
    hp0 hp1 hβ hab 1).neg.congr fun _ _ ↦ by simp

private lemma intervalIntegrable_one_sub_cf_nonneg {p β_SF' α a b : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 ≤ β_SF') (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun v ↦ 1 - condSuccessFactor p β_SF' α v) volume a b :=
  (intervalIntegrable_one_sub_cf_blcp (α := α) (r₀ := 0) (r := 0) (θ := 0) hp0 hp1 hβ hab).congr
    fun v hv ↦ by rw [Set.uIoc_of_le hab] at hv; simp [blcpInterferingDist_def, ha.trans hv.1.le]

private lemma intervalIntegral_one_sub_cf_pos {p β_SF' R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hβ : 0 < β_SF') (hR : 0 < R) :
    0 < ∫ v in (0 : ℝ)..R, (1 - condSuccessFactor p β_SF' 1 v) := by
  have h0h : (0 : ℝ) ≤ R / 2 := by positivity
  have hi1 := intervalIntegrable_one_sub_cf_nonneg (α := 1) hp0 hp1 hβ.le le_rfl h0h
  have hi2 := intervalIntegrable_one_sub_cf_nonneg (α := 1) hp0 hp1 hβ.le h0h
    (by linarith : R / 2 ≤ R)
  have h1 : 0 ≤ ∫ v in (0 : ℝ)..(R / 2), (1 - condSuccessFactor p β_SF' 1 v) :=
    intervalIntegral.integral_nonneg h0h fun _ hv ↦
      sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ.le hv.1)
  let c : ℝ := p * (β_SF' * R⁻¹) / (1 + β_SF' * R⁻¹)
  have h2 := intervalIntegral.integral_mono_on (by linarith : R / 2 ≤ R)
    (intervalIntegrable_const (c := c)) hi2 fun v hv ↦ by
      have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv.1
      rw [condSuccessFactor_def, Real.rpow_neg_one,
        show c = p - p / (1 + β_SF' * R⁻¹) by dsimp [c]; field_simp; ring]
      linarith [div_le_div_of_nonneg_left hp0.le (by positivity : 0 < 1 + β_SF' * R⁻¹)
        (by have := inv_anti₀ hv0 hv.2; gcongr : 1 + β_SF' * R⁻¹ ≤ 1 + β_SF' * v⁻¹)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  linarith [mul_pos (by linarith : 0 < R - R / 2) (by positivity : 0 < c)]

/-- Lower-limit discrepancy in `eq:cor_2`: for `n_B = 1`, `blcpDetectionSuccessProb` integrates
from `0` to `R_B`, whereas `paperCor2Literal` integrates from `R` to `R_B`. -/
theorem cor2_literal_discrepancy :
    blcpDetectionSuccessProb 1 1 1 (1 / 2) 1 1 1 1 2 0 (fun _ ↦ 0) (fun _ ↦ 0) <
      paperCor2Literal 1 1 1 (1 / 2) 1 1 1 1 2 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [blcp_detectionSuccessProb_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) measurable_const measurable_const
    (fun _ ↦ le_rfl), paperCor2Literal_def]
  simp only [Nat.sub_self, pow_zero, mul_one, pow_one, neg_one_mul,
    intervalIntegral.integral_same, neg_zero, Real.exp_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  rw [show (1 / (2 * Real.pi)) * (1 * (2 * Real.pi)) = 1 by field_simp, mul_one,
    Real.exp_lt_exp, neg_lt_neg_iff]
  have hβ_pos : 0 < betaPrime 1 1 1 1 := by rw [betaPrime_def]; positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_one_sub_cf_nonneg (by norm_num) (by norm_num) hβ_pos.le le_rfl zero_le_one)
    (intervalIntegrable_one_sub_cf_nonneg (by norm_num) (by norm_num) hβ_pos.le zero_le_one
      (by norm_num))]
  linarith [intervalIntegral_one_sub_cf_pos (p := 1 / 2) (β_SF' := betaPrime 1 1 1 1) (R := 1)
    (by norm_num) (by norm_num) hβ_pos one_pos]

private lemma sin_ge_half_of_Icc {θ : ℝ} (h1 : Real.pi / 6 ≤ θ) (h2 : θ ≤ 5 * Real.pi / 6) :
    (1 / 2 : ℝ) ≤ Real.sin θ := by
  have hp := Real.pi_pos
  rcases le_or_gt θ (Real.pi / 2) with hle | _
  · rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ h1
  · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)

private lemma blcp_line_exp_integrable {p β' α r₀ b_seg : ℝ} (hp0 : 0 < p) (hβ : 0 ≤ β')
    (hb0 : 0 ≤ b_seg) :
    let g : ℝ → ℝ → ℝ := fun r θ ↦ Real.exp (- ∫ v in (0 : ℝ)..b_seg,
      (1 - condSuccessFactor p β' α (blcpInterferingDist r₀ r θ v)))
    (∀ r θ, g r θ ≤ 1) ∧ (∀ r a b : ℝ, a ≤ b → IntervalIntegrable (g r) volume a b) ∧
      IntervalIntegrable (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g r θ) volume 0 1 := by
  intro g
  have hle : ∀ r θ, g r θ ≤ 1 := fun r θ ↦ Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <|
    intervalIntegral.integral_nonneg hb0 fun _ _ ↦
      sub_nonneg.mpr (condSuccessFactor_le_one hp0.le hβ (blcpInterferingDist_nonneg r₀ r θ _))
  have hsm : StronglyMeasurable (uncurry g) := by
    rw [show uncurry g = fun q : ℝ × ℝ ↦ Real.exp (∫ v in (0 : ℝ)..b_seg,
        ((condSuccessFactor p β' α (blcpInterferingDist r₀ q.1 q.2 v)) ^ (1 : ℝ) - 1)) from
      funext fun _ ↦ congr_arg Real.exp <| (intervalIntegral.integral_neg).symm.trans
        (intervalIntegral.integral_congr fun _ _ ↦ by simp)]
    exact Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_intervalIntegral_rpow_sub
      measurable_const measurable_const (fun _ ↦ hb0) 1)
  refine ⟨hle, fun r a b hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun _ _ ↦
        (Real.norm_of_nonneg (Real.exp_pos _).le).le.trans (hle _ _))),
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_⟩
  have hF : Measurable fun z : ℝ × ℝ ↦ if 0 < z.2 ∧ z.2 ≤ 2 * Real.pi then g z.1 z.2 else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hsm.measurable measurable_const
  have heq : (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g r θ) =
      fun r ↦ ∫ θ, if 0 < θ ∧ θ ≤ 2 * Real.pi then g r θ else 0 := funext fun r ↦ by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_indicator measurableSet_Ioc]
    congr 1 with θ; by_cases h : 0 < θ ∧ θ ≤ 2 * Real.pi <;> simp [g, h]
  refine (integrableOn_const (C := 2 * Real.pi) (hs := measure_Icc_lt_top.ne)).mono'
    (heq ▸ hF.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun r _ ↦ ?_))
  simpa only [Real.norm_eq_abs, sub_zero, one_mul, abs_of_pos Real.two_pi_pos] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := g r) (a := 0) (b := 2 * Real.pi)
      (C := 1) fun θ _ ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).le.trans (hle r θ)

/-- Outer-exponent discrepancy in `eq:cor_2`: for `n_B = 2` (`R = R_B = 1/2`), `paperCor2Literal`
(exponent `2`) is strictly less than `blcpDetectionSuccessProb` (exponent `2 - 1 = 1`). -/
theorem cor2_literal_exponent_discrepancy :
    paperCor2Literal 2 1 1 (1 / 2) 1000 1 (1 / 2) 1 (1 / 2) 0 (fun _ ↦ 0) (fun _ ↦ 10) <
      blcpDetectionSuccessProb 2 1 1 (1 / 2) 1000 1 (1 / 2) 1 (1 / 2) 0
        (fun _ ↦ 0) (fun _ ↦ 10) := by
  let β' : ℝ := betaPrime 1000 1 (1 / 2) 1
  have hβ'_lb : (2000 : ℝ) ≤ β' := by
    dsimp [β']; rw [betaPrime_def, show (-2 * (1 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]; norm_num; linarith [Real.two_le_pi]
  have hβ'0 : 0 ≤ β' := by linarith
  rw [blcp_detectionSuccessProb_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) measurable_const measurable_const
    (fun _ ↦ by norm_num), paperCor2Literal_def]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, mul_one, neg_one_mul,
    intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul]
  let E : ℝ := Real.exp (- ∫ v in (0 : ℝ)..(1 / 2 : ℝ), (1 - condSuccessFactor (1 / 2) β' 1 v))
  let g_s : ℝ → ℝ → ℝ := fun r θ ↦ Real.exp (- ∫ v in (0 : ℝ)..10,
    (1 - condSuccessFactor (1 / 2) β' 1 (blcpInterferingDist 0 r θ v)))
  let S : ℝ := (1 / (2 * Real.pi)) * (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), g_s r θ)
  let hi_v : ∀ r θ a b : ℝ, a ≤ b → IntervalIntegrable
      (fun v ↦ 1 - condSuccessFactor (1 / 2) β' 1 (blcpInterferingDist 0 r θ v)) volume a b :=
    fun r θ a b hab ↦ intervalIntegrable_one_sub_cf_blcp (by norm_num) (by norm_num) hβ'0 hab
  have hE_lb : (3 / 4 : ℝ) ≤ E := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (intervalIntegrable_one_sub_cf_nonneg (p := 1 / 2) (β_SF' := β') (α := 1)
        (by norm_num) (by norm_num) hβ'0 le_rfl (by norm_num))
      (intervalIntegrable_const (c := (1 / 2 : ℝ))) fun v hv ↦ by
        linarith [sub_le_condSuccessFactor (p := 1 / 2) (β_SF' := β') (α := 1) (w := v)
          (by norm_num) hβ'0 hv.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))] :
      (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))).trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨hle, hi, houter_int⟩ := blcp_line_exp_integrable (p := 1 / 2) (β' := β') (α := 1)
    (r₀ := 0) (b_seg := 10) (by norm_num) hβ'0 (by norm_num)
  have h_int_le : ∀ r a b : ℝ, a ≤ b → ∫ θ in a..b, g_s r θ ≤ b - a := fun r a b hab ↦ by
    have hm := intervalIntegral.integral_mono_on hab (hi r a b hab)
      (intervalIntegrable_const (c := (1 : ℝ))) fun _ _ ↦ hle r _
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hm
  have hS_pos : 0 < S := by
    have ho := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c := 2 * Real.pi * Real.exp (-10 : ℝ))) houter_int fun r _ ↦ by
        have hm := intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (intervalIntegrable_const (c := Real.exp (-10 : ℝ)))
          (hi r 0 (2 * Real.pi) Real.two_pi_pos.le) fun θ _ ↦ Real.exp_le_exp.mpr <| by
            have h1 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 10)
              (hi_v r θ 0 10 (by norm_num)) (intervalIntegrable_const (c := (1 : ℝ))) fun v _ ↦
                sub_le_self _ (condSuccessFactor_nonneg (by norm_num) (by norm_num) hβ'0
                  (blcpInterferingDist_nonneg ..))
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1; linarith
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at ho
    exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) ho)
  have hS_ub : S ≤ 11 / 15 := by
    have hgood : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (Real.pi / 6) (5 * Real.pi / 6),
        g_s r θ ≤ 1 / 5 := fun r hr θ hθ ↦ by
      have hsin := sin_ge_half_of_Icc hθ.1 hθ.2
      have hcf_pt : ∀ v ∈ Icc (1 : ℝ) 10, (49 / 100 : ℝ) ≤
          1 - condSuccessFactor (1 / 2) β' 1 (blcpInterferingDist 0 r θ v) := fun v hv ↦ by
        have hw_pos : 0 < blcpInterferingDist 0 r θ v := by
          rw [blcpInterferingDist_def]; exact Real.sqrt_pos.mpr
            (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (by nlinarith [hv.1]) 2))
        have hw_ub : blcpInterferingDist 0 r θ v ≤ 16 := by
          have hrs : r / Real.sin θ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith [hr.2])
          have h0 : 0 ≤ v := zero_le_one.trans hv.1
          rw [blcpInterferingDist_def, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          nlinarith [div_nonneg hr.1 (by linarith : 0 ≤ Real.sin θ),
            (mul_le_of_le_one_right h0 (Real.abs_cos_le_one θ)).trans hv.2,
            (mul_le_of_le_one_right h0 (Real.sin_le_one θ)).trans hv.2,
            mul_nonneg h0 (abs_nonneg (Real.cos θ)), mul_nonneg h0 (by linarith : 0 ≤ Real.sin θ)]
        rw [condSuccessFactor_def, Real.rpow_neg_one]
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)
          (by nlinarith [(le_inv_of_le_inv₀ hw_pos (hw_ub.trans (by norm_num)) :
            (1 / 16 : ℝ) ≤ _)] : (100 : ℝ) ≤ 1 + β' * (blcpInterferingDist 0 r θ v)⁻¹)]
      have h1_nn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun v _ ↦
        sub_nonneg.mpr (condSuccessFactor_le_one (p := 1 / 2) (β_SF' := β') (α := 1)
          (by norm_num) hβ'0 (blcpInterferingDist_nonneg 0 r θ v))
      have h2_lb := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 10)
        (intervalIntegrable_const (c := (49 / 100 : ℝ))) (hi_v r θ 1 10 (by norm_num)) hcf_pt
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2_lb
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hi_v r θ 0 1 zero_le_one) (hi_v r θ 1 10 (by norm_num))
      trans Real.exp (-(4 : ℝ))
      · exact Real.exp_le_exp.mpr (by linarith)
      · rw [Real.exp_neg, show (1 / 5 : ℝ) = 5⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
    have houter_ub := intervalIntegral.integral_mono_on zero_le_one houter_int
      (intervalIntegrable_const (c := 22 / 15 * Real.pi)) fun r hr ↦ by
        have hi2 := hi r (Real.pi / 6) (5 * Real.pi / 6) (by linarith [Real.pi_pos])
        have hi3 := hi r (5 * Real.pi / 6) (2 * Real.pi) (by linarith [Real.pi_pos])
        have h2 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hi2
          (intervalIntegrable_const (c := (1 / 5 : ℝ))) (hgood r hr)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h2
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi r 0 (Real.pi / 6) (by positivity)) (hi2.trans hi3),
          ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
        linarith [h_int_le r 0 (Real.pi / 6) (by positivity),
          h_int_le r (5 * Real.pi / 6) (2 * Real.pi) (by linarith [Real.pi_pos])]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at houter_ub
    exact (mul_le_mul_of_nonneg_left houter_ub (by positivity)).trans_eq (by field_simp; ring)
  change S ^ 2 < E * S; nlinarith

/-- Discrepancy witness for `eq:eq_md2` (`main.tex:560–561`): dropping outer parentheses around
`p f_i + (1 - p)` turns `∏ j, (p f_j + (1 - p))` into `(∏ j, p f_j) + (1 - p)`. -/
def paperEqMd2Literal {m : ℕ} (p β_SF' α : ℝ) (w : Fin m → ℝ) : ℝ :=
  (∏ j : Fin m, p / (1 + β_SF' * (w j) ^ (-α))) + (1 - p)

/-- Defining equation for `paperEqMd2Literal`. -/
theorem paperEqMd2Literal_def {m : ℕ} (p β_SF' α : ℝ) (w : Fin m → ℝ) :
    paperEqMd2Literal p β_SF' α w =
      (∏ j : Fin m, p / (1 + β_SF' * (w j) ^ (-α))) + (1 - p) := (rfl)

/-- Explicit `Fin 2` discrepancy witness for `eq:eq_md2` (`main.tex:560–561`). -/
theorem eq_md2_literal_parens_discrepancy :
    condSuccessProbFinite (1 / 2) 2 1 ![1, 1] < paperEqMd2Literal (1 / 2) 2 1 ![1, 1] := by
  rw [condSuccessProbFinite_def, paperEqMd2Literal_def]
  simp only [Fin.prod_univ_two, condSuccessFactor_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.one_rpow]; norm_num

/-- Discrepancy witness between `main.tex:319` (`P γ h w^{-α}`, missing `4π`) and
`main.tex:323, 330` (`4π γ P h w^{-α}`, formalized as `singleInterfererPower`). -/
theorem main_tex_319_vs_323_four_pi
    {P γ h w α : ℝ} (hP : 0 < P) (hγ : 0 < γ) (hh : 0 < h) (hw : 0 < w) :
    P * γ * h * w ^ (-α) < singleInterfererPower P γ h w α := by
  rw [singleInterfererPower_def, show 4 * Real.pi * γ * P * h * w ^ (-α) =
    (4 * Real.pi) * (P * γ * h * w ^ (-α)) by ring]
  exact lt_mul_of_one_lt_left (mul_pos (mul_pos (mul_pos hP hγ) hh) (Real.rpow_pos_of_pos hw _))
    (by linarith [Real.two_le_pi])

private lemma ego_second_moment_lt_first_moment :
    Real.exp (- (1 : ℝ) * (∫ v in (0 : ℝ)..1, (1 - (condSuccessFactor (1 / 2) 1 1 v) ^ (2 : ℝ))))
      < Real.exp (- (1 : ℝ) *
        (∫ v in (0 : ℝ)..1, (1 - (condSuccessFactor (1 / 2) 1 1 v) ^ (1 : ℝ)))) := by
  rw [Real.exp_lt_exp]; simp only [neg_mul, one_mul, neg_lt_neg_iff]
  let cf : ℝ → ℝ := condSuccessFactor (1 / 2) 1 1
  have hi : ∀ s : ℝ, IntervalIntegrable (fun v ↦ 1 - cf v ^ s) volume 0 1 := fun s ↦
    (intervalIntegrable_condSuccessFactor_rpow_sub (p := 1 / 2) (β_SF' := 1) (α := 1) (r₀ := 0)
      (r := 0) (θ := 0) (by norm_num) (by norm_num) zero_le_one zero_le_one s).neg.congr
      fun v hv ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hv; simp [blcpInterferingDist_def, hv.1.le, cf]
  have hdiff : IntervalIntegrable (fun v ↦ cf v - cf v ^ (2 : ℝ)) volume 0 1 :=
    ((hi 2).sub (hi 1)).congr fun v _ ↦ by simp only [Real.rpow_one]; ring
  have hi_l := hdiff.mono_set (uIcc_subset_uIcc_left (x := 1 / 2) ⟨by norm_num, by norm_num⟩)
  have hi_r := hdiff.mono_set (uIcc_subset_uIcc_right (x := 1 / 2) ⟨by norm_num, by norm_num⟩)
  rw [← sub_pos, ← intervalIntegral.integral_sub (hi 2) (hi 1),
    show (fun v ↦ (1 - cf v ^ (2 : ℝ)) - (1 - cf v ^ (1 : ℝ))) =
      fun v ↦ cf v - cf v ^ (2 : ℝ) by ext v; simp only [Real.rpow_one]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r]
  have h1 : 0 ≤ ∫ v in (0 : ℝ)..(1 / 2 : ℝ), (cf v - cf v ^ (2 : ℝ)) :=
    intervalIntegral.integral_nonneg (by norm_num) fun v hv ↦ by
      rw [Real.rpow_two]; nlinarith [condSuccessFactor_nonneg (p := 1 / 2) (β_SF' := 1) (α := 1)
        (by norm_num) (by norm_num) zero_le_one hv.1, condSuccessFactor_le_one (p := 1 / 2)
        (β_SF' := 1) (α := 1) (by norm_num) zero_le_one hv.1]
  have h2 := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (intervalIntegrable_const (c := (1 / 8 : ℝ))) hi_r fun v hv ↦ by
      have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
      have hup : cf v ≤ 3 / 4 := by
        dsimp [cf]; rw [condSuccessFactor_def, Real.rpow_neg_one]
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          (by linarith [(one_le_inv₀ hv0).mpr hv.2] : (2 : ℝ) ≤ 1 + 1 * v⁻¹)]
      rw [Real.rpow_two]; nlinarith [sub_le_condSuccessFactor (p := 1 / 2) (β_SF' := 1) (α := 1)
        (w := v) (by norm_num) zero_le_one hv0.le]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2; linarith

/-- Discrepancy witness for `main.tex:582` (PLCP proof display omits outer exponent `b`). -/
theorem plcp_proof_display_missing_b_discrepancy :
    ∫ ω, (plcpCondSuccessProb (1 / 2) 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) ω) ^ (2 : ℝ)
        ∂(plcpProb 1 0 1) <
      ∫ ω, plcpCondSuccessProb (1 / 2) 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) ω ∂(plcpProb 1 0 1) := by
  have hm := fun b : ℝ ↦ plcp_real_moment_eq_of_bounded_support (lamV := 1) (lamL := 0)
    (p := 1 / 2) (β_SF' := 1) (α := 1) (R_P := 1) (C := 0) (R_max := 0) (a_P := fun _ ↦ 0)
    (b_P := fun _ ↦ 0) (by norm_num) (by norm_num) zero_le_one zero_le_one le_rfl one_pos
    measurable_const measurable_const (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ _ ↦ rfl) b
  have hm1 := hm 1; simp only [Real.rpow_one] at hm1
  rw [hm 2, hm1, plcpMomentExpr_ofReal (by norm_num) (by norm_num) zero_le_one one_pos 2,
    plcpMomentExpr_ofReal (by norm_num) (by norm_num) zero_le_one one_pos 1]
  simpa only [Complex.ofReal_re, zero_mul, sub_zero, Real.rpow_one] using
    ego_second_moment_lt_first_moment

/-- Discrepancy witness for `main.tex:605` (BLCP proof display omits outer exponent `b`). -/
theorem blcp_proof_display_missing_b_discrepancy :
    ∫ ω, (blcpCondSuccessProb 1 (1 / 2) 1 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) ω) ^ (2 : ℝ)
        ∂(blcpProb 1 1 1 1) <
      ∫ ω, blcpCondSuccessProb 1 (1 / 2) 1 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) ω
        ∂(blcpProb 1 1 1 1) := by
  have hm := fun b : ℝ ↦ blcp_real_moment_eq_of_bounded (n_B := 1) (lamV := 1) (R_g := 1)
    (p := 1 / 2) (β_SF' := 1) (α := 1) (R_B := 1) (r₀ := 0) (C := 0) (a_B := fun _ ↦ 0)
    (b_B := fun _ ↦ 0) (by norm_num) (by norm_num) zero_le_one zero_le_one one_pos one_pos
    measurable_const measurable_const (fun _ ↦ le_rfl) (fun _ _ ↦ by norm_num) b
  have hm1 := hm 1; simp only [Real.rpow_one] at hm1
  rw [hm 2, hm1, blcpMomentExpr_ofReal (by norm_num) (by norm_num) zero_le_one one_pos 2,
    blcpMomentExpr_ofReal (by norm_num) (by norm_num) zero_le_one one_pos 1]
  simpa only [Complex.ofReal_re, Nat.sub_self, pow_zero, mul_one, Real.rpow_one] using
    ego_second_moment_lt_first_moment

end Papers.arxiv_2412_00441

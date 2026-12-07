module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v2), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18252.PLCPModel
public import Papers.arxiv_2411_18252.SignalDetection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Literal Equation (8) Divergence Analysis and Active-Cone Repair (`arXiv:2411.18252`)

Literal Equation (8) and Appendix C moment formulas for the conditional detection probability
$P_{\mathrm{d}}$ from Lemma 3 and Appendix C of Gourab Ghatak (`arXiv:2411.18252v2`),
rigorous integrability and divergence analysis across path-loss exponents $\alpha$ and street
orientations $\theta$, and the $2 < \alpha$ active-cone repair, proved under standard Lean axioms.

## Formalization Notes

* **Ego-street moment factor (`1 < α` vs `α ≤ 1`)**: `egoStreetMomentFactor` converges for
  `1 < α` (`integrableOn_one_sub_egoStreetKernel_of_one_lt`) and equals the `l`-th moment of the
  unbounded 1D PPP (`integral_unboundedEgoPPP_pow_eq_egoStreetMomentFactor`). For `0 ≤ α ≤ 1`
  (`0 < γ`, `0 < R`, `1 ≤ l`), it diverges (`not_integrableOn_one_sub_egoStreetKernel_of_le_one`),
  collapsing `egoStreetMomentFactor` to `1` (`egoStreetMomentFactor_eq_one_of_le_one`).
* **PLCP moment factor (`0 < α ≤ 2` and `(0, 2π)` singularities)**: On `Ω/2 < θ < Ω`, for
  `0 < α ≤ 2` the radial integrand diverges (`not_integrableOn_one_sub_singleStreetPGFL_of_le_two`,
  `benchmark_eq8_radial_diverges`). For all `0 < α`, the `(0, 2π) × (0, ∞)` integral diverges near
  `θ = 2π` (`lintegral_plcp_theta_eq_top_of_pos`, `not_integrableOn_plcp_prod_of_pos`); for
  `0 < α ≤ 2` the inner Bochner `x`-integral collapses to `0` on `(0, 2π)`
  (`integral_one_sub_singleStreetPGFL_eq_zero_of_le_two`), while for `2 < α` the outer `θ`-integral
  is non-integrable (`not_integrableOn_plcp_theta_of_two_lt`). Thus `plcpStreetMomentFactor` equals
  `1` for all `0 < α` (`plcpStreetMomentFactor_eq_one_of_pos`).
* **Active-cone repair (`2 < α`)**: Restricting `θ` to `(Ω / 2, Ω)` (`plcpActiveConeMomentFactor`)
  gives 1D and 2D integrability (`integrableOn_one_sub_singleStreetPGFL_of_two_lt`,
  `integrableOn_one_sub_singleStreetPGFL_prod_of_two_lt`) and values strictly in `(0, 1)`
  (`plcpActiveConeMomentFactor_pos_and_lt_one`, `benchmark_activeCone_alpha_three`).
-/

public section

namespace Papers.arxiv_2411_18252

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Literal Equation (8) and Appendix C Moment Formulas -/

/-- The 1D ego-street PPP moment factor from Equation (8) (`\label{lem:moments}`, line 340). -/
noncomputable def egoStreetMomentFactor (lam_v δ γ R α : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-lam_v * δ * ∫ z in Set.Ioi (0 : ℝ), (1 - (egoStreetKernel γ R α z) ^ l))

theorem egoStreetMomentFactor_def (lam_v δ γ R α : ℝ) (l : ℕ) :
    egoStreetMomentFactor lam_v δ γ R α l = Real.exp (-lam_v * δ *
      ∫ z in Set.Ioi (0 : ℝ), (1 - (egoStreetKernel γ R α z) ^ l)) := by rfl

@[simp, grind =] theorem egoStreetMomentFactor_apply (lam_v δ γ R α : ℝ) (l : ℕ) :
    egoStreetMomentFactor lam_v δ γ R α l = Real.exp (-lam_v * δ *
      ∫ z in Set.Ioi (0 : ℝ), (1 - (egoStreetKernel γ R α z) ^ l)) := by rfl

/-- The conditional PGFL along an intersecting street at distance $x$ and normal angle $\theta$. -/
noncomputable def singleStreetPGFL (lam_v δ γ R α Ω x θ : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-δ * lam_v *
    ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      (1 - (intersectingStreetKernel γ R α x z θ) ^ l))

theorem singleStreetPGFL_def (lam_v δ γ R α Ω x θ : ℝ) (l : ℕ) :
    singleStreetPGFL lam_v δ γ R α Ω x θ l = Real.exp (-δ * lam_v *
      ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l)) := by rfl

@[simp, grind =] theorem singleStreetPGFL_apply (lam_v δ γ R α Ω x θ : ℝ) (l : ℕ) :
    singleStreetPGFL lam_v δ γ R α Ω x θ l = Real.exp (-δ * lam_v *
      ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l)) := by rfl

/-- The literal PLCP intersecting-street moment factor from Equation (8) over $(0, 2\pi) \times
(0, \infty)$. -/
noncomputable def plcpStreetMomentFactor (μ_L lam_v δ γ R α Ω : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-μ_L * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
    ∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l))

theorem plcpStreetMomentFactor_def (μ_L lam_v δ γ R α Ω : ℝ) (l : ℕ) :
    plcpStreetMomentFactor μ_L lam_v δ γ R α Ω l = Real.exp (-μ_L *
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) := by rfl

@[simp, grind =] theorem plcpStreetMomentFactor_apply (μ_L lam_v δ γ R α Ω : ℝ) (l : ℕ) :
    plcpStreetMomentFactor μ_L lam_v δ γ R α Ω l = Real.exp (-μ_L *
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) := by rfl

/-- The literal Equation (8) $l$-th conditional detection probability moment
$\zeta(l) = \mathbb{E}[P_{\mathrm{d}}^l]$ from Lemma 3. -/
noncomputable def condDetectionMoment (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) : ℝ :=
  noiseMomentFactor γ ξ_0 R α l * egoStreetMomentFactor lam_v δ γ R α l *
    plcpStreetMomentFactor (2 * lam_L) lam_v δ γ R α Ω l

theorem condDetectionMoment_def (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) :
    condDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l =
      noiseMomentFactor γ ξ_0 R α l * egoStreetMomentFactor lam_v δ γ R α l *
        plcpStreetMomentFactor (2 * lam_L) lam_v δ γ R α Ω l := by rfl

@[simp, grind =] theorem condDetectionMoment_apply (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) :
    condDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l =
      noiseMomentFactor γ ξ_0 R α l * egoStreetMomentFactor lam_v δ γ R α l *
        plcpStreetMomentFactor (2 * lam_L) lam_v δ γ R α Ω l := by rfl

/-- The Appendix C variant of Equation (8), carrying $\lambda_L$ instead of $2\lambda_L$. -/
noncomputable def condDetectionMomentAppendixC (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) : ℝ :=
  noiseMomentFactor γ ξ_0 R α l * egoStreetMomentFactor lam_v δ γ R α l *
    plcpStreetMomentFactor lam_L lam_v δ γ R α Ω l

theorem condDetectionMomentAppendixC_def (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) :
    condDetectionMomentAppendixC lam_L lam_v δ γ ξ_0 R α Ω l =
      noiseMomentFactor γ ξ_0 R α l * egoStreetMomentFactor lam_v δ γ R α l *
        plcpStreetMomentFactor lam_L lam_v δ γ R α Ω l := by rfl

@[simp, grind =]
theorem condDetectionMomentAppendixC_apply (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) :
    condDetectionMomentAppendixC lam_L lam_v δ γ ξ_0 R α Ω l =
      noiseMomentFactor γ ξ_0 R α l * egoStreetMomentFactor lam_v δ γ R α l *
        plcpStreetMomentFactor lam_L lam_v δ γ R α Ω l := by rfl

theorem condDetectionMoment_eq_appendixC_two_mul (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) (l : ℕ) :
    condDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω l =
      condDetectionMomentAppendixC (2 * lam_L) lam_v δ γ ξ_0 R α Ω l := by rfl

theorem egoStreetMomentFactor_zero (lam_v δ γ R α : ℝ) :
    egoStreetMomentFactor lam_v δ γ R α 0 = 1 := by simp

theorem singleStreetPGFL_zero (lam_v δ γ R α Ω x θ : ℝ) :
    singleStreetPGFL lam_v δ γ R α Ω x θ 0 = 1 := by simp

theorem plcpStreetMomentFactor_zero (μ_L lam_v δ γ R α Ω : ℝ) :
    plcpStreetMomentFactor μ_L lam_v δ γ R α Ω 0 = 1 := by simp

theorem condDetectionMoment_zero (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) :
    condDetectionMoment lam_L lam_v δ γ ξ_0 R α Ω 0 = 1 := by simp

theorem condDetectionMomentAppendixC_zero (lam_L lam_v δ γ ξ_0 R α Ω : ℝ) :
    condDetectionMomentAppendixC lam_L lam_v δ γ ξ_0 R α Ω 0 = 1 := by simp

private lemma egoStreetKernel_pos_and_le_one_of_nonneg {γ R α d : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hd : 0 ≤ d) :
    0 < egoStreetKernel γ R α d ∧ egoStreetKernel γ R α d ≤ 1 := by
  rw [egoStreetKernel_apply]
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hterm : 0 ≤ γ * d ^ (-α) := mul_nonneg hγ (Real.rpow_nonneg hd _)
  exact ⟨div_pos hRpow (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

private lemma one_sub_egoStreetKernel_pow_nonneg {γ R α d : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hd : 0 ≤ d) (l : ℕ) :
    0 ≤ 1 - (egoStreetKernel γ R α d) ^ l := by
  obtain ⟨h0, h1⟩ := egoStreetKernel_pos_and_le_one_of_nonneg (α := α) hγ hR hd
  exact sub_nonneg.mpr (pow_le_one₀ h0.le h1)

private lemma fin_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma integrableOn_one_sub_intersectingStreetKernel_Ioo
    {γ R α x θ Ω : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    IntegrableOn (fun z ↦ 1 - (intersectingStreetKernel γ R α x z θ) ^ l)
      (Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω)) := by
  have hm : Measurable (fun z ↦ 1 - (intersectingStreetKernel γ R α x z θ) ^ l) := by
    simp only [intersectingStreetKernel_def, intersectingStreetDist_def,
      intersectingStreetDistSq_def]
    have hw : Measurable fun z : ℝ ↦ Real.sqrt (x ^ 2 + z ^ 2 + 2 * x * z * Real.cos θ) :=
      Real.continuous_sqrt.measurable.comp (((measurable_const.add (measurable_id.pow_const 2)).add
        ((measurable_const.mul measurable_id).mul measurable_const)))
    exact measurable_const.sub ((measurable_const.div
      (measurable_const.add (measurable_const.mul (hw.pow_const (-α))))).pow_const l)
  have := fin_Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω)
  refine Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun z ↦ ?_)
  rw [intersectingStreetKernel_eq_egoStreetKernel]
  have h0 := (egoStreetKernel_pos_and_le_one_of_nonneg (α := α) hγ hR
    (intersectingStreetDist_nonneg x z θ)).1.le
  exact ⟨one_sub_egoStreetKernel_pow_nonneg hγ hR (intersectingStreetDist_nonneg x z θ) l,
    by linarith [pow_nonneg h0 l]⟩

/-- For $\lambda_v \ge 0$, $\delta \ge 0$, $\gamma \ge 0$, and $R > 0$, `singleStreetPGFL`
lies in $(0, 1]$. -/
theorem singleStreetPGFL_pos_and_le_one {lam_v δ γ R α Ω x θ : ℝ}
    (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    0 < singleStreetPGFL lam_v δ γ R α Ω x θ l ∧
      singleStreetPGFL lam_v δ γ R α Ω x θ l ≤ 1 := by
  have hint := integrableOn_one_sub_intersectingStreetKernel_Ioo (x := x) (θ := θ) (Ω := Ω)
    (α := α) hγ hR l
  have hnn : ∀ᵐ z ∂(volume.restrict (Set.Ioo (minInterferenceDist x θ Ω)
      (maxInterferenceDist x θ Ω))),
      0 ≤ 1 - (intersectingStreetKernel γ R α x z θ) ^ l :=
    ae_of_all _ fun z ↦ by
      rw [intersectingStreetKernel_eq_egoStreetKernel]
      exact one_sub_egoStreetKernel_pow_nonneg (α := α) hγ hR
        (intersectingStreetDist_nonneg x z θ) l
  have hI_eq : (∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l)) =
      (∫⁻ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        ENNReal.ofReal (1 - (intersectingStreetKernel γ R α x z θ) ^ l)).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  have hI_nn : 0 ≤ ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      (1 - (intersectingStreetKernel γ R α x z θ) ^ l) := by
    rw [hI_eq]; exact ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · rw [singleStreetPGFL_apply, hI_eq]; exact Real.exp_pos _
  · rw [singleStreetPGFL_apply, Real.exp_le_one_iff, neg_mul, neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg hδ hlam) hI_nn

/-- For $\lambda_v \ge 0$, $\delta \ge 0$, $\gamma \ge 0$, and $R > 0$,
`singleStreetPGFL lam_v δ γ R α Ω x θ l ≤ 1`. -/
theorem singleStreetPGFL_le_one {lam_v δ γ R α Ω x θ : ℝ}
    (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    singleStreetPGFL lam_v δ γ R α Ω x θ l ≤ 1 :=
  (singleStreetPGFL_pos_and_le_one hlam hδ hγ hR l).2

/-! ### 2. Ego-Street Integrability (`1 < α`), 1D Unbounded PPP Moment, and `α ≤ 1` Divergence -/

private lemma fin_Ioc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma rpow_sq_neg_half {y α : ℝ} (hy : 0 < y) : (y ^ 2) ^ (-α / 2) = y ^ (-α) := by
  rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]; congr 1; ring

private lemma one_sub_pow_le_nat_mul_one_sub {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ l : ℕ, 1 - t ^ l ≤ (l : ℝ) * (1 - t)
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_le_nat_mul_one_sub ht₀ ht₁ n
    have htn : t ^ n ≤ 1 := pow_le_one₀ ht₀ ht₁
    have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    push_cast; nlinarith [show 1 - t ^ (n + 1) = (1 - t ^ n) + t ^ n * (1 - t) by
      rw [pow_succ]; ring]

private lemma one_sub_le_one_sub_pow {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {l : ℕ} (hl : 1 ≤ l) :
    1 - t ≤ 1 - t ^ l := by linarith [(pow_le_pow_of_le_one ht₀ ht₁ hl).trans_eq (pow_one t)]

private lemma one_sub_egoStreetKernel_eq {γ R α d : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) (hd : 0 ≤ d) :
    1 - egoStreetKernel γ R α d = γ * d ^ (-α) / (R ^ (-2 * α) + γ * d ^ (-α)) := by
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd _
  rw [egoStreetKernel_apply]; field_simp [(by positivity : R ^ (-2 * α) + γ * d ^ (-α) ≠ 0)]; ring

private lemma one_sub_egoStreetKernel_le {γ R α d : ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) (hd : 0 ≤ d) :
    1 - egoStreetKernel γ R α d ≤ γ * R ^ (2 * α) * d ^ (-α) := by
  rw [one_sub_egoStreetKernel_eq hγ hR hd]
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hdpow : 0 ≤ d ^ (-α) := Real.rpow_nonneg hd _
  refine (div_le_div_of_nonneg_left (mul_nonneg hγ hdpow) hRpow
    (by linarith [mul_nonneg hγ hdpow])).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg hR.le]; ring_nf

private lemma one_sub_egoStreetKernel_pow_le {γ R α d B : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hd : 0 < d) (l : ℕ) (hB : d ^ (-α) ≤ B) :
    1 - (egoStreetKernel γ R α d) ^ l ≤ (l : ℝ) * γ * R ^ (2 * α) * B := by
  obtain ⟨hT₀, hT₁⟩ := egoStreetKernel_pos_and_le_one hγ hR hd
  calc 1 - (egoStreetKernel γ R α d) ^ l
      ≤ (l : ℝ) * (1 - egoStreetKernel γ R α d) := one_sub_pow_le_nat_mul_one_sub hT₀.le hT₁ l
    _ ≤ (l : ℝ) * (γ * R ^ (2 * α) * d ^ (-α)) :=
        mul_le_mul_of_nonneg_left (one_sub_egoStreetKernel_le hγ hR hd.le) (Nat.cast_nonneg l)
    _ ≤ (l : ℝ) * γ * R ^ (2 * α) * B := by
        have h : (l : ℝ) * (γ * R ^ (2 * α) * d ^ (-α)) ≤ (l : ℝ) * (γ * R ^ (2 * α) * B) := by
          gcongr
        exact h.trans_eq (by ring)

private lemma measurable_egoStreetKernel (γ R α : ℝ) : Measurable (egoStreetKernel γ R α) := by
  have heq : egoStreetKernel γ R α = fun z ↦ R ^ (-2 * α) / (R ^ (-2 * α) + γ * z ^ (-α)) := by
    ext z; rw [egoStreetKernel_apply]
  rw [heq]; exact measurable_const.div
    (measurable_const.add (measurable_const.mul (measurable_id.pow_const _)))

/-- For $\gamma \ge 0$, $R > 0$, and $\alpha > 1$, the ego-street integrand
$z \mapsto 1 - \mathcal{T}_z^l$ is integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_egoStreetKernel_of_one_lt {γ R α : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hα : 1 < α) (l : ℕ) :
    IntegrableOn (fun z ↦ 1 - (egoStreetKernel γ R α z) ^ l) (Set.Ioi (0 : ℝ)) := by
  have hm : Measurable (fun z ↦ 1 - (egoStreetKernel γ R α z) ^ l) :=
    measurable_const.sub ((measurable_egoStreetKernel γ R α).pow_const l)
  have h1 : IntegrableOn (fun z ↦ 1 - (egoStreetKernel γ R α z) ^ l) (Set.Ioc 0 1) := by
    have := fin_Ioc 0 1
    refine Integrable.of_mem_Icc 0 1 hm.aemeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
    have h0 := (egoStreetKernel_pos_and_le_one_of_nonneg (α := α) hγ hR hz.1.le).1.le
    exact ⟨one_sub_egoStreetKernel_pow_nonneg hγ hR hz.1.le l, by linarith [pow_nonneg h0 l]⟩
  have h2 : IntegrableOn (fun z ↦ 1 - (egoStreetKernel γ R α z) ^ l) (Set.Ioi 1) := by
    have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul
      ((l : ℝ) * γ * R ^ (2 * α))
    refine hdom.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ ?_)
    have hz₀ : 0 < z := lt_trans zero_lt_one hz
    rw [Real.norm_of_nonneg (one_sub_egoStreetKernel_pow_nonneg hγ hR hz₀.le l)]
    exact one_sub_egoStreetKernel_pow_le hγ hR hz₀ l le_rfl
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2

/-- For $\lambda_v \ge 0$, $\delta \ge 0$, $\gamma \ge 0$, $R > 0$, and $\alpha > 1$, the 1D
ego-street moment factor lies in $(0, 1]$. -/
theorem egoStreetMomentFactor_pos_and_le_one {lam_v δ γ R α : ℝ}
    (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (hα : 1 < α) (l : ℕ) :
    0 < egoStreetMomentFactor lam_v δ γ R α l ∧ egoStreetMomentFactor lam_v δ γ R α l ≤ 1 := by
  have hint := integrableOn_one_sub_egoStreetKernel_of_one_lt hγ hR hα l
  have hnn : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ 1 - (egoStreetKernel γ R α z) ^ l :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      one_sub_egoStreetKernel_pow_nonneg hγ hR hz.le l
  have hI_eq : (∫ z in Set.Ioi (0 : ℝ), (1 - (egoStreetKernel γ R α z) ^ l)) =
      (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - (egoStreetKernel γ R α z) ^ l)).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  have hI_nn : 0 ≤ ∫ z in Set.Ioi (0 : ℝ), (1 - (egoStreetKernel γ R α z) ^ l) := by
    rw [hI_eq]; exact ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · rw [egoStreetMomentFactor_apply, hI_eq]; exact Real.exp_pos _
  · rw [egoStreetMomentFactor_apply, Real.exp_le_one_iff, neg_mul, neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg hlam hδ) hI_nn

/-- Strictly guarded positivity of the 1D ego-street moment factor for $\alpha > 1$, $\gamma \ge 0$,
and $R > 0$. -/
theorem egoStreetMomentFactor_pos {lam_v δ γ R α : ℝ}
    (hα : 1 < α) (hγ : 0 ≤ γ) (hR : 0 < R) (l : ℕ) :
    0 < egoStreetMomentFactor lam_v δ γ R α l := by
  have hint := integrableOn_one_sub_egoStreetKernel_of_one_lt hγ hR hα l
  have hnn : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ 1 - (egoStreetKernel γ R α z) ^ l :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      one_sub_egoStreetKernel_pow_nonneg hγ hR hz.le l
  rw [egoStreetMomentFactor_apply, ← ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact Real.exp_pos _

/-- For $\lambda_v \ge 0$, $\delta \ge 0$, $\gamma \ge 0$, $R > 0$, and $\alpha > 1$,
`egoStreetMomentFactor lam_v δ γ R α l ≤ 1`. -/
theorem egoStreetMomentFactor_le_one {lam_v δ γ R α : ℝ}
    (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (hα : 1 < α) (l : ℕ) :
    egoStreetMomentFactor lam_v δ γ R α l ≤ 1 :=
  (egoStreetMomentFactor_pos_and_le_one hlam hδ hγ hR hα l).2

/-- For $\lambda_v \ge 0$, $\delta \ge 0$, $\gamma \ge 0$, $R > 0$, and $\alpha > 1$, the $l$-th
moment of the unbounded 1D ego-street PPP equals `egoStreetMomentFactor lam_v δ γ R α l`. -/
theorem integral_unboundedEgoPPP_pow_eq_egoStreetMomentFactor {lam_v δ γ R α : ℝ}
    (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R) (hα : 1 < α) (l : ℕ) :
    (∫ ω, (ENNReal.expNeg (∫⁻ z,
          shotNoiseTest (fun x ↦ if 0 < x then egoStreetKernel γ R α x else 1) 1 z ∂ω) :
        ℝ≥0∞).toReal ^ l ∂unboundedEgoPPPMeasure lam_v δ) =
      egoStreetMomentFactor lam_v δ γ R α l := by
  let K : ℝ → ℝ := fun x ↦ if 0 < x then egoStreetKernel γ R α x else 1
  have hK_meas : Measurable K :=
    Measurable.ite measurableSet_Ioi (measurable_egoStreetKernel γ R α) measurable_const
  have hpow : ∀ ω : Measure ℝ,
      (ENNReal.expNeg (∫⁻ z, shotNoiseTest K 1 z ∂ω) : ℝ≥0∞).toReal ^ l =
        (ENNReal.expNeg (∫⁻ z, shotNoiseTest K l z ∂ω) : ℝ≥0∞).toReal := fun ω ↦ by
    rw [← ENNReal.toReal_pow, ← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast, mul_comm,
      ← lintegral_const_mul (l : ℝ≥0∞) (measurable_shotNoiseTest hK_meas 1)]
    congr 3; exact lintegral_congr fun z ↦ (shotNoiseTest_eq_natCast_mul K l z).symm
  change (∫ ω, (ENNReal.expNeg (∫⁻ z, shotNoiseTest K 1 z ∂ω) : ℝ≥0∞).toReal ^ l
      ∂unboundedEgoPPPMeasure lam_v δ) = egoStreetMomentFactor lam_v δ γ R α l
  simp_rw [hpow]
  let G : Measure ℝ → ℝ≥0∞ := fun ω ↦ (ENNReal.expNeg (∫⁻ z, shotNoiseTest K l z ∂ω) : ℝ≥0∞)
  have hG_le : ∀ ω, G ω ≤ 1 := fun ω ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  have hG_int : Integrable (fun ω ↦ (G ω).toReal) (unboundedEgoPPPMeasure lam_v δ) :=
    Integrable.of_mem_Icc 0 1 (Measure.measurable_expNeg_lintegral measurable_id
      (measurable_shotNoiseTest hK_meas l)).ennreal_toReal.aemeasurable (ae_of_all _ fun ω ↦
      ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_mono ENNReal.one_ne_top (hG_le ω)).trans_eq ENNReal.toReal_one⟩)
  have h_eq_lint : (∫ ω, (G ω).toReal ∂unboundedEgoPPPMeasure lam_v δ) =
      (∫⁻ ω, G ω ∂unboundedEgoPPPMeasure lam_v δ).toReal := by
    have h := ofReal_integral_eq_lintegral_ofReal hG_int
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    simp_rw [fun ω ↦ ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hG_le ω))] at h
    rw [← h, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  have hlap : (∫⁻ ω, G ω ∂unboundedEgoPPPMeasure lam_v δ) =
      (ENNReal.expNeg (ENNReal.ofReal (δ * lam_v) * ∫⁻ z in Set.Ioi (0 : ℝ),
        1 - (ENNReal.expNeg (shotNoiseTest K l z) : ℝ≥0∞)) : ℝ≥0∞) := by
    rw [← Measure.laplaceFunctional_def]
    exact laplaceFunctional_unboundedEgoPPPMeasure lam_v δ (measurable_shotNoiseTest hK_meas l)
  have hnn : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ 1 - (egoStreetKernel γ R α z) ^ l :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
      one_sub_egoStreetKernel_pow_nonneg hγ hR hz.le l
  have hset_eq : (∫⁻ z in Set.Ioi (0 : ℝ), 1 - (ENNReal.expNeg (shotNoiseTest K l z) : ℝ≥0∞)) =
      ENNReal.ofReal (∫ z in Set.Ioi (0 : ℝ), (1 - (egoStreetKernel γ R α z) ^ l)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      obtain ⟨hT₀, hT₁⟩ := egoStreetKernel_pos_and_le_one hγ hR hz
      have hKz : K z = egoStreetKernel γ R α z := ite_eq_left_iff.mpr fun hneg ↦ absurd hz hneg
      rw [one_sub_expNeg_shotNoiseTest_eq K l z (hKz ▸ hT₀) (hKz ▸ hT₁), hKz],
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_one_sub_egoStreetKernel_of_one_lt hγ hR hα l) hnn]
  have hprod_nn : 0 ≤ δ * lam_v * ∫ z in Set.Ioi (0 : ℝ), (1 - (egoStreetKernel γ R α z) ^ l) :=
    mul_nonneg (mul_nonneg hδ hlam) (integral_nonneg_of_ae hnn)
  rw [h_eq_lint, hlap, hset_eq, ← ENNReal.ofReal_mul (mul_nonneg hδ hlam),
    ENNReal.ofReal_eq_coe_nnreal hprod_nn, ENNReal.expNeg_coe]
  simp only [ENNReal.coe_toReal, NNReal.coe_mk, Real.toNNReal_of_nonneg (Real.exp_pos _).le,
    egoStreetMomentFactor_apply]
  congr 1; ring

/-- Divergence of the 1D ego-street integral for $0 \le \alpha \le 1$, $\gamma > 0$, $R > 0$, and
$l \ge 1$. -/
theorem not_integrableOn_one_sub_egoStreetKernel_of_le_one {γ R α : ℝ} {l : ℕ}
    (hγ : 0 < γ) (hR : 0 < R) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hl : 1 ≤ l) :
    ¬ IntegrableOn (fun z ↦ 1 - (egoStreetKernel γ R α z) ^ l) (Set.Ioi (0 : ℝ)) := by
  intro hint
  let c : ℝ := γ / (R ^ (-2 * α) + γ)
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hc : 0 < c := div_pos hγ (by linarith)
  have hdom : IntegrableOn (fun z : ℝ ↦ c * z ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) := by
    refine (hint.mono_set (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))).mono'
      (measurable_const.mul (measurable_id.pow_const (-1 : ℝ))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ ?_)
    have hz₀ : 0 < z := lt_trans zero_lt_one hz
    obtain ⟨hT₀, hT₁⟩ := egoStreetKernel_pos_and_le_one hγ.le hR hz₀
    have hpow_le_one : z ^ (-α) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz.le (neg_nonpos.mpr hα₀)
    have hrpow_ge : z ^ (-1 : ℝ) ≤ z ^ (-α) := Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hz₀.le _))]
    calc c * z ^ (-1 : ℝ) = (γ * z ^ (-1 : ℝ)) / (R ^ (-2 * α) + γ) := by ring
      _ ≤ (γ * z ^ (-α)) / (R ^ (-2 * α) + γ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge hγ.le) (by linarith)
      _ ≤ (γ * z ^ (-α)) / (R ^ (-2 * α) + γ * z ^ (-α)) :=
          div_le_div_of_nonneg_left (mul_nonneg hγ.le (Real.rpow_nonneg hz₀.le _))
            (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hpow_le_one hγ.le])
      _ = 1 - egoStreetKernel γ R α z := (one_sub_egoStreetKernel_eq hγ.le hR hz₀.le).symm
      _ ≤ 1 - (egoStreetKernel γ R α z) ^ l := one_sub_le_one_sub_pow hT₀.le hT₁ hl
  have hinv : IntegrableOn (fun z : ℝ ↦ z ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) := by
    have heq : (fun z : ℝ ↦ z ^ (-1 : ℝ)) = fun z : ℝ ↦ c⁻¹ * (c * z ^ (-1 : ℝ)) := by
      ext z; field_simp [hc.ne']
    rw [heq]; exact hdom.const_mul c⁻¹
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := (1 : ℝ)) (s := (-1 : ℝ)) le_rfl hinv

/-- For $0 \le \alpha \le 1$, $\gamma > 0$, $R > 0$, and $l \ge 1$, `egoStreetMomentFactor`
collapses to $1$ via `integral_undef`. -/
theorem egoStreetMomentFactor_eq_one_of_le_one {lam_v δ γ R α : ℝ} {l : ℕ}
    (hγ : 0 < γ) (hR : 0 < R) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hl : 1 ≤ l) :
    egoStreetMomentFactor lam_v δ γ R α l = 1 := by
  rw [egoStreetMomentFactor_apply, MeasureTheory.integral_undef
    (not_integrableOn_one_sub_egoStreetKernel_of_le_one hγ hR hα₀ hα₁ hl)]; simp

/-! ### 3. PLCP Equation (8) Divergence Disproofs -/

private lemma measurable_singleStreetPGFL_prod (lam_v δ γ R α Ω : ℝ) (l : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l) := by
  let hθ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) := measurable_fst.comp measurable_fst
  let hx : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) := measurable_snd.comp measurable_fst
  let hz : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ q.2) := measurable_snd
  have hmin : Measurable fun q : (ℝ × ℝ) × ℝ ↦ minInterferenceDist q.1.2 q.1.1 Ω := by
    simp only [minInterferenceDist_def]
    exact (hx.mul (Real.measurable_sin.comp (hθ.sub measurable_const))).div_const _
  have hmax : Measurable fun q : (ℝ × ℝ) × ℝ ↦ maxInterferenceDist q.1.2 q.1.1 Ω := by
    simp only [maxInterferenceDist_def]
    exact (hx.mul measurable_const).div (Real.measurable_sin.comp (hθ.sub measurable_const))
  have hw : Measurable fun q : (ℝ × ℝ) × ℝ ↦ intersectingStreetDist q.1.2 q.2 q.1.1 := by
    simp only [intersectingStreetDist_def, intersectingStreetDistSq_def]
    exact Real.continuous_sqrt.measurable.comp (((hx.pow_const 2).add (hz.pow_const 2)).add
      (((measurable_const.mul hx).mul hz).mul (Real.measurable_cos.comp hθ)))
  have hK : Measurable fun q : (ℝ × ℝ) × ℝ ↦ intersectingStreetKernel γ R α q.1.2 q.2 q.1.1 := by
    simp only [intersectingStreetKernel_def]
    exact measurable_const.div (measurable_const.add (measurable_const.mul (hw.pow_const (-α))))
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if minInterferenceDist q.1.2 q.1.1 Ω < q.2 ∧ q.2 < maxInterferenceDist q.1.2 q.1.1 Ω then
      1 - (intersectingStreetKernel γ R α q.1.2 q.2 q.1.1) ^ l
    else 0
  have hG : StronglyMeasurable G := (Measurable.ite
    ((measurableSet_lt hmin hz).inter (measurableSet_lt hz hmax))
    (measurable_const.sub (hK.pow_const l)) measurable_const).stronglyMeasurable
  have heq : (fun p : ℝ × ℝ ↦ singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l) =
      fun p : ℝ × ℝ ↦ Real.exp (-δ * lam_v * ∫ z : ℝ, G (p, z)) := by
    ext p; rw [singleStreetPGFL_apply, ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 2; exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [G, Set.indicator,
      Set.mem_Ioo])
  rw [heq]; exact Real.continuous_exp.measurable.comp
    (measurable_const.mul hG.integral_prod_right'.measurable)

private lemma measurable_singleStreetPGFL_radial (lam_v δ γ R α Ω θ : ℝ) (l : ℕ) :
    Measurable (fun x : ℝ ↦ singleStreetPGFL lam_v δ γ R α Ω x θ l) :=
  (measurable_singleStreetPGFL_prod lam_v δ γ R α Ω l).comp (measurable_const.prodMk measurable_id)

private lemma one_sub_exp_neg_ge_of_le {u c : ℝ} (hcu : c ≤ u) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    c / 2 ≤ 1 - Real.exp (-u) := by
  have hpos : 0 < c + 1 := by linarith
  have h1 : Real.exp (-u) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg c] at h1
  have hinv : Real.exp (-u) ≤ (c + 1)⁻¹ := h1.trans (inv_anti₀ hpos (Real.add_one_le_exp c))
  have hhalf : (c + 1)⁻¹ ≤ 1 - c / 2 := by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
  linarith

private lemma one_sub_exp_neg_le {u : ℝ} : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

private lemma intersectingStreetDistSq_eq_cos_sin (x z θ : ℝ) :
    intersectingStreetDistSq x z θ = (z + x * Real.cos θ) ^ 2 + (x * Real.sin θ) ^ 2 := by
  rw [intersectingStreetDistSq_apply]; linear_combination -x ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma integral_Ioo_ge_of_const_lower {γ R α x θ Ω c : ℝ} {l : ℕ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hab : minInterferenceDist x θ Ω ≤ maxInterferenceDist x θ Ω)
    (hc : ∀ z ∈ Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      c ≤ 1 - (intersectingStreetKernel γ R α x z θ) ^ l) :
    (maxInterferenceDist x θ Ω - minInterferenceDist x θ Ω) * c ≤
      ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l) := by
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c)
      (Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  refine le_trans ?_ (setIntegral_mono_on hconst_int
    (integrableOn_one_sub_intersectingStreetKernel_Ioo hγ hR l) measurableSet_Ioo hc)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_Ioo_le_of_const_upper {γ R α x θ Ω M : ℝ} {l : ℕ}
    (hγ : 0 ≤ γ) (hR : 0 < R)
    (hM : ∀ z ∈ Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      1 - (intersectingStreetKernel γ R α x z θ) ^ l ≤ M) :
    (∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l)) ≤
      volume.real (Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω)) * M := by
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M)
      (Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on
    (integrableOn_one_sub_intersectingStreetKernel_Ioo hγ hR l) hconst_int measurableSet_Ioo hM

private lemma one_sub_intersectingStreetKernel_pow_ge
    {γ R α x z θ B : ℝ} {l : ℕ} (hγ : 0 < γ) (hR : 0 < R) (hα₀ : 0 ≤ α)
    (hw_pos : 0 < intersectingStreetDist x z θ) (hw_le : intersectingStreetDist x z θ ≤ B)
    (hl : 1 ≤ l) :
    γ * B ^ (-α) / (R ^ (-2 * α) + γ * B ^ (-α)) ≤
      1 - (intersectingStreetKernel γ R α x z θ) ^ l := by
  rw [intersectingStreetKernel_eq_egoStreetKernel]
  obtain ⟨hT₀, hT₁⟩ := egoStreetKernel_pos_and_le_one (α := α) hγ.le hR hw_pos
  have hB : 0 < B := lt_of_lt_of_le hw_pos hw_le
  have hr := Real.rpow_le_rpow_of_nonpos hw_pos hw_le (neg_nonpos.mpr hα₀)
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hden : 0 < R ^ (-2 * α) + γ * B ^ (-α) := by positivity
  have h1 : R ^ (-2 * α) / (R ^ (-2 * α) + γ * intersectingStreetDist x z θ ^ (-α)) ≤
      R ^ (-2 * α) / (R ^ (-2 * α) + γ * B ^ (-α)) :=
    div_le_div_of_nonneg_left hRpow.le hden (by linarith [mul_le_mul_of_nonneg_left hr hγ.le])
  have heq : γ * B ^ (-α) / (R ^ (-2 * α) + γ * B ^ (-α)) =
      1 - R ^ (-2 * α) / (R ^ (-2 * α) + γ * B ^ (-α)) := by
    field_simp [hden.ne']; ring
  exact (by rw [egoStreetKernel_apply, heq]; linarith :
    _ ≤ 1 - egoStreetKernel γ R α (intersectingStreetDist x z θ)).trans
    (one_sub_le_one_sub_pow hT₀.le hT₁ hl)

private lemma not_integrableOn_one_sub_singleStreetPGFL_of_le_two_aux
    {lam_v δ γ R α Ω θ : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2)
    (hθ_sin : Real.sin θ ≠ 0)
    (hθ_cone : (0 < Real.sin (θ - Ω / 2) ∧ Real.sin (θ - Ω / 2) < Real.sin (Ω / 2)) ∨
      Real.sin (θ - Ω / 2) < -Real.sin (Ω / 2))
    (hl : 1 ≤ l) :
    ¬ IntegrableOn (fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) (Set.Ioi (0 : ℝ)) := by
  have hpi := Real.pi_pos
  have hsinΩ : 0 < Real.sin (Ω / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let c₁ : ℝ := Real.sin (θ - Ω / 2) / Real.sin (Ω / 2)
  let c₂ : ℝ := Real.sin (Ω / 2) / Real.sin (θ - Ω / 2)
  have hc_lt : c₁ < c₂ := by
    rcases hθ_cone with ⟨hpos, hlt⟩ | hneg
    · exact ((div_lt_one hsinΩ).mpr hlt).trans ((one_lt_div hpos).mpr hlt)
    · have hsin_neg : Real.sin (θ - Ω / 2) < 0 := lt_trans hneg (neg_lt_zero.mpr hsinΩ)
      have h1 : Real.sin (θ - Ω / 2) / Real.sin (Ω / 2) < -1 :=
        (div_lt_iff₀ hsinΩ).mpr (by linarith)
      have h2 : -1 < Real.sin (Ω / 2) / Real.sin (θ - Ω / 2) :=
        (lt_div_iff_of_neg hsin_neg).mpr (by linarith)
      linarith
  let Cw : ℝ := 1 + max |c₁| |c₂|
  have hCw_pos : 0 < Cw := by positivity
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  let C₀ : ℝ := γ * Cw ^ (-α) / (R ^ (-2 * α) + γ)
  have hC₀ : 0 < C₀ := by positivity
  let A : ℝ := δ * lam_v * (c₂ - c₁) * C₀
  have hA : 0 < A := mul_pos (mul_pos (mul_pos hδ hlam) (sub_pos.mpr hc_lt)) hC₀
  let x₀ : ℝ := max 1 (max ((|Real.sin θ|)⁻¹) A)
  intro hint
  have hdom : IntegrableOn (fun x : ℝ ↦ (A / 2) * x ^ (-1 : ℝ)) (Set.Ioi x₀) := by
    refine (hint.mono_set (Set.Ioi_subset_Ioi (le_trans zero_le_one (le_max_left 1 _)))).mono' ?_ ?_
    · exact (measurable_const.mul (measurable_id.pow_const (-1 : ℝ))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have hx_gt_one : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
      have hx_sin : 1 ≤ x * |Real.sin θ| := (inv_le_iff_one_le_mul₀ (abs_pos.mpr hθ_sin)).mp
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx.le))
      have hx_A : A ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx.le)
      have ha_eq : minInterferenceDist x θ Ω = c₁ * x := by rw [minInterferenceDist_apply]; ring
      have hb_eq : maxInterferenceDist x θ Ω = c₂ * x := by rw [maxInterferenceDist_apply]; ring
      have hz_lower : ∀ z ∈ Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
          C₀ * x ^ (-α) ≤ 1 - (intersectingStreetKernel γ R α x z θ) ^ l := fun z hz ↦ by
        rw [ha_eq, hb_eq] at hz
        have hw_pos := intersectingStreetDist_pos_of_pos_of_sin_ne_zero z hx_pos hθ_sin
        have hw_ge_one : 1 ≤ intersectingStreetDist x z θ := by
          rw [intersectingStreetDist_apply, ← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
          rw [intersectingStreetDistSq_eq_cos_sin]
          have hsq : (1 : ℝ) ≤ (x * Real.sin θ) ^ 2 := by
            simpa [mul_pow, sq_abs] using sq_le_sq' (by linarith only [hx_sin]) hx_sin
          linarith only [sq_nonneg (z + x * Real.cos θ), hsq]
        have hw_le : intersectingStreetDist x z θ ≤ Cw * x := by
          have h1 : -(max |c₁| |c₂| * x) ≤ z := by
            have hc : -max |c₁| |c₂| ≤ c₁ := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le c₁)
            linarith only [hz.1, mul_le_mul_of_nonneg_right hc hx_pos.le]
          have h2 : z ≤ max |c₁| |c₂| * x := by
            have hc : c₂ ≤ max |c₁| |c₂| := (le_abs_self c₂).trans (le_max_right _ _)
            linarith only [hz.2, mul_le_mul_of_nonneg_right hc hx_pos.le]
          have habs_z : |z| ≤ max |c₁| |c₂| * x := abs_le.mpr ⟨h1, h2⟩
          rw [intersectingStreetDist_apply]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hcos : z * Real.cos θ ≤ |z| := (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg z) (Real.abs_cos_le_one θ)
          have hsqz : z ^ 2 ≤ (max |c₁| |c₂| * x) ^ 2 := by
            rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg _) habs_z 2
          have h2x := mul_le_mul_of_nonneg_left (le_trans hcos habs_z) (by positivity : 0 ≤ 2 * x)
          rw [intersectingStreetDistSq_apply]
          linarith only [hsqz, h2x, show Cw ^ 2 * x ^ 2 =
            x ^ 2 + (max |c₁| |c₂| * x) ^ 2 + 2 * x * (max |c₁| |c₂| * x) by
            simp only [Cw]; ring]
        have hB_le : (Cw * x) ^ (-α) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (hw_ge_one.trans hw_le)
            (neg_nonpos.mpr hα₀.le)
        have hker := one_sub_intersectingStreetKernel_pow_ge hγ hR hα₀.le hw_pos hw_le hl
        have hc0 : C₀ * x ^ (-α) = γ * (Cw * x) ^ (-α) / (R ^ (-2 * α) + γ) := by
          rw [Real.mul_rpow hCw_pos.le hx_pos.le]; simp only [C₀]; ring
        refine le_trans ?_ hker
        rw [hc0]
        exact div_le_div_of_nonneg_left (mul_nonneg hγ.le (Real.rpow_nonneg (by positivity) _))
          (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hB_le hγ.le])
      have hab : minInterferenceDist x θ Ω ≤ maxInterferenceDist x θ Ω := by
        rw [ha_eq, hb_eq]; exact mul_le_mul_of_nonneg_right hc_lt.le hx_pos.le
      have hmono_z := integral_Ioo_ge_of_const_lower hγ.le hR hab hz_lower
      have hx_rpow_one : x * x ^ (-α) = x ^ (1 - α) := by
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]; ring_nf
      have hu_ge : A * x ^ (-1 : ℝ) ≤ δ * lam_v *
          ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
            (1 - (intersectingStreetKernel γ R α x z θ) ^ l) := by
        calc A * x ^ (-1 : ℝ) ≤ A * x ^ (1 - α) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hx_gt_one.le (by linarith)) hA.le
          _ = δ * lam_v * ((maxInterferenceDist x θ Ω -
            minInterferenceDist x θ Ω) * (C₀ * x ^ (-α))) := by
              rw [ha_eq, hb_eq]; simp only [A]; rw [show (c₂ * x - c₁ * x) * (C₀ * x ^ (-α)) =
                (c₂ - c₁) * C₀ * (x * x ^ (-α)) by ring, hx_rpow_one]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmono_z (mul_pos hδ hlam).le
      have hAx_le_one : A * x ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hx_pos]; exact hx_A
      have hlow := one_sub_exp_neg_ge_of_le hu_ge
        (mul_nonneg hA.le (Real.rpow_nonneg hx_pos.le _)) hAx_le_one
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx_pos.le _)),
        singleStreetPGFL_apply, neg_mul, neg_mul]
      linarith
  have hinv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi x₀) := by
    have heq : (fun x : ℝ ↦ x ^ (-1 : ℝ)) = fun x : ℝ ↦ (A / 2)⁻¹ * ((A / 2) * x ^ (-1 : ℝ)) := by
      ext x; field_simp [hA.ne']
    rw [heq]; exact hdom.const_mul (A / 2)⁻¹
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := x₀) (s := (-1 : ℝ)) le_rfl hinv

/-- For $0 < \alpha \le 2$ and $\theta \in (\Omega / 2, \Omega)$, the radial Equation (8) integrand
$x \mapsto 1 - \mathrm{PGFL}_{\mathrm{street}}(x, \theta)$ fails to be integrable on $(0, \infty)$.
-/
theorem not_integrableOn_one_sub_singleStreetPGFL_of_le_two
    {lam_v δ γ R α Ω θ : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2)
    (hθ_low : Ω / 2 < θ) (hθ_high : θ < Ω) (hl : 1 ≤ l) :
    ¬ IntegrableOn (fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) (Set.Ioi (0 : ℝ)) := by
  have hpi := Real.pi_pos
  exact not_integrableOn_one_sub_singleStreetPGFL_of_le_two_aux hlam hδ hγ hR hα₀ hα₂ hΩ₀ hΩ_pi
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Or.inl (sin_apexAngle_pos_and_lt_sin_half_beamwidth hΩ_pi.le hθ_low hθ_high)) hl

/-- Equivalent `ℝ≥0∞` radial divergence on $(0, \infty)$ for $0 < \alpha \le 2$ and
$\theta \in (\Omega / 2, \Omega)$. -/
theorem lintegral_one_sub_singleStreetPGFL_eq_top_of_le_two
    {lam_v δ γ R α Ω θ : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2)
    (hθ_low : Ω / 2 < θ) (hθ_high : θ < Ω) (hl : 1 ≤ l) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) =
      ⊤ := by
  by_contra hne
  have hm : Measurable fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l :=
    (measurable_const (a := (1 : ℝ))).sub (measurable_singleStreetPGFL_radial lam_v δ γ R α Ω θ l)
  have hfin : HasFiniteIntegral (fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (lt_top_iff_ne_top.mpr hne)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr
      (singleStreetPGFL_le_one hlam.le hδ.le hγ.le hR l))]
  exact not_integrableOn_one_sub_singleStreetPGFL_of_le_two hlam hδ hγ hR hα₀ hα₂ hΩ₀ hΩ_pi
    hθ_low hθ_high hl ⟨hm.aestronglyMeasurable, hfin⟩

/-- Concrete Section V benchmark divergence at $\alpha = 2$, $R = 15$, $\Omega = \pi / 18$,
$\theta = \pi / 24$, $\lambda_v = 0.05$, $\delta = 0.5$, $\gamma = 1$, $l = 6$. -/
theorem benchmark_eq8_radial_diverges :
    ¬ IntegrableOn
        (fun x ↦ 1 - singleStreetPGFL (5 / 100) (1 / 2) 1 15 2 (Real.pi / 18) x (Real.pi / 24) 6)
        (Set.Ioi (0 : ℝ)) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        (1 - singleStreetPGFL (5 / 100) (1 / 2) 1 15 2 (Real.pi / 18) x (Real.pi / 24) 6)) = 0 := by
  have hpi := Real.pi_pos
  have hnot := not_integrableOn_one_sub_singleStreetPGFL_of_le_two
    (lam_v := 5 / 100) (δ := 1 / 2) (γ := 1) (R := 15) (α := 2) (Ω := Real.pi / 18)
    (θ := Real.pi / 24) (l := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num)
  exact ⟨hnot, MeasureTheory.integral_undef hnot⟩

/-- When $0 < \alpha \le 2$, for every $\theta \in (0, 2\pi)$ the inner Bochner radial integral
`∫ x in Set.Ioi 0, (1 - singleStreetPGFL ... x θ l)` collapses to $0$. -/
theorem integral_one_sub_singleStreetPGFL_eq_zero_of_le_two
    {lam_v δ γ R α Ω : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hl : 1 ≤ l) :
    ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      (∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) = 0 := by
  intro θ hθ
  have hpi := Real.pi_pos
  have hsinΩ : 0 < Real.sin (Ω / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let s : ℝ := Real.sin (θ - Ω / 2)
  let s₀ : ℝ := Real.sin (Ω / 2)
  by_cases hcone : (0 < s ∧ s < s₀) ∨ s < -s₀
  · have hθ_ne_pi : θ ≠ Real.pi := by
      intro hEq; subst hEq
      have hs : s = s₀ := by simp [s, s₀, Real.sin_pi_sub]
      rcases hcone with ⟨_, hlt⟩ | hneg <;> linarith
    have hθ_sin : Real.sin θ ≠ 0 := by
      rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
      · exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hlt).ne'
      · exact absurd rfl hθ_ne_pi
      · rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        exact (neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2]))).ne
    exact MeasureTheory.integral_undef
      (not_integrableOn_one_sub_singleStreetPGFL_of_le_two_aux hlam hδ hγ hR hα₀ hα₂ hΩ₀ hΩ_pi
        hθ_sin hcone hl)
  · refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hba : maxInterferenceDist x θ Ω ≤ minInterferenceDist x θ Ω := by
      rw [minInterferenceDist_apply, maxInterferenceDist_apply]
      rcases lt_trichotomy s 0 with hs_neg | hs_zero | hs_pos
      · have hs_ge : -s₀ ≤ s := by by_contra hlt; exact hcone (Or.inr (lt_of_not_ge hlt))
        have h1 : -1 ≤ s / s₀ := (le_div_iff₀ hsinΩ).mpr (by linarith)
        have h2 : s₀ / s ≤ -1 := (div_le_iff_of_neg hs_neg).mpr (by linarith)
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (le_trans h2 h1) (hx : 0 < x).le
      · simp [s, hs_zero]
      · have hs_ge : s₀ ≤ s := by by_contra hlt; exact hcone (Or.inl ⟨hs_pos, lt_of_not_ge hlt⟩)
        have h1 : 1 ≤ s / s₀ := (one_le_div hsinΩ).mpr hs_ge
        have h2 : s₀ / s ≤ 1 := (div_le_one hs_pos).mpr hs_ge
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (le_trans h2 h1) (hx : 0 < x).le
    rw [singleStreetPGFL_apply, Set.Ioo_eq_empty_of_le hba]; simp

private lemma one_sub_cos_le_half_sq (ε : ℝ) : 1 - Real.cos ε ≤ ε ^ 2 / 2 := by
  have h1 := Real.cos_sq_add_sin_sq (ε / 2)
  have h2 := Real.cos_two_mul (ε / 2)
  rw [show 2 * (ε / 2) = ε by ring] at h2
  have hsin : Real.sin (ε / 2) ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (ε / 2)), ← sq_abs (ε / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma plcp_near_two_pi_radial_lower_bound
    {lam_v δ γ R α Ω : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hl : 1 ≤ l) :
    ∃ c₁ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) (Ω / 2),
      ENNReal.ofReal (c₁ / ε) ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 - singleStreetPGFL lam_v δ γ R α Ω x (2 * Real.pi - ε) l) := by
  have hpi := Real.pi_pos
  let s₀ : ℝ := Real.sin (Ω / 2)
  have hs₀ : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs₀_le : s₀ ≤ 1 := Real.sin_le_one _
  have hcosΩ : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let Cw : ℝ := Real.sqrt (1 / s₀ ^ 2 + 1 / s₀)
  have hCw : 0 < Cw := Real.sqrt_pos.mpr (by positivity)
  let cT : ℝ := γ * (Cw * R) ^ (-α) / (R ^ (-2 * α) + γ * (Cw * R) ^ (-α))
  have hcT : 0 < cT := by positivity
  let clen : ℝ := 2 * s₀ * Real.cos Ω / Real.pi * R
  have hclen : 0 < clen := by positivity
  have hprod_pos : 0 < δ * lam_v * clen * cT := by positivity
  let c₀ : ℝ := 1 - Real.exp (-δ * lam_v * clen * cT)
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let c₁ : ℝ := c₀ * R / 2
  refine ⟨c₁, by positivity, fun ε hε ↦ ?_⟩
  have hε₀ : 0 < ε := hε.1; have hε_hi : ε < Ω / 2 := hε.2
  let θ : ℝ := 2 * Real.pi - ε; let s₁ : ℝ := Real.sin (ε + Ω / 2)
  have hs₁_lt : s₁ < 1 := by
    simpa [Real.sin_pi_div_two] using Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith) le_rfl (by linarith : ε + Ω / 2 < Real.pi / 2)
  have hs₀_lt_s₁ : s₀ < s₁ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_pos : 0 < s₁ := lt_trans hs₀ hs₀_lt_s₁
  have hsin_eq : Real.sin (θ - Ω / 2) = -s₁ := by
    rw [show θ - Ω / 2 = 2 * Real.pi - (ε + Ω / 2) by simp only [θ]; ring, Real.sin_two_pi_sub]
  have hs₁_sub_s₀_ge : 2 * Real.cos Ω / Real.pi * ε ≤ s₁ - s₀ := by
    rw [show s₁ - s₀ = 2 * Real.sin (ε / 2) * Real.cos ((ε + Ω) / 2) by
      simpa [show (ε + Ω / 2 - Ω / 2) / 2 = ε / 2 by ring,
        show (ε + Ω / 2 + Ω / 2) / 2 = (ε + Ω) / 2 by ring] using
        Real.sin_sub_sin (ε + Ω / 2) (Ω / 2)]
    have hjor : ε / Real.pi ≤ Real.sin (ε / 2) :=
      (by ring_nf : ε / Real.pi = 2 / Real.pi * (ε / 2)) ▸
        Real.mul_le_sin (by linarith) (by linarith : ε / 2 ≤ Real.pi / 2)
    have hcos_ge := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ (ε + Ω) / 2)
      (by linarith : Ω ≤ Real.pi) (by linarith)
    exact (by ring : 2 * Real.cos Ω / Real.pi * ε = 2 * (ε / Real.pi) * Real.cos Ω) ▸
      mul_le_mul (mul_le_mul_of_nonneg_left hjor (by norm_num)) hcos_ge hcosΩ.le
        (mul_nonneg (by norm_num)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < ε / 2) (by linarith)).le)
  have hs₁_sub_s₀_le : s₁ - s₀ ≤ ε := by
    have habs := Real.abs_sin_sub_sin_le (ε + Ω / 2) (Ω / 2)
    rwa [abs_of_pos (sub_pos.mpr hs₀_lt_s₁), show ε + Ω / 2 - Ω / 2 = ε by ring, abs_of_pos hε₀]
      at habs
  have hpoint : ∀ x ∈ Set.Ioo (R / (2 * ε)) (R / ε),
      c₀ ≤ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l := fun x hx ↦ by
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have hxε_gt : R / 2 < x * ε :=
      lt_of_eq_of_lt (by field_simp [hε₀.ne']) (mul_lt_mul_of_pos_right hx.1 hε₀)
    have hxε_lt : x * ε < R := (lt_div_iff₀ hε₀).mp hx.2
    have ha_eq : minInterferenceDist x θ Ω = -x * (s₁ / s₀) := by
      rw [minInterferenceDist_apply, hsin_eq]; ring
    have hb_eq : maxInterferenceDist x θ Ω = -x * (s₀ / s₁) := by
      rw [maxInterferenceDist_apply, hsin_eq]; ring
    have hab : minInterferenceDist x θ Ω < maxInterferenceDist x θ Ω := by
      rw [ha_eq, hb_eq, neg_mul, neg_mul, neg_lt_neg_iff]
      have hss : s₀ / s₁ < s₁ / s₀ := ((div_lt_one hsin_pos).mpr hs₀_lt_s₁).trans
        ((one_lt_div hs₀).mpr hs₀_lt_s₁)
      exact mul_lt_mul_of_pos_left hss hx_pos
    have hlen : clen ≤ maxInterferenceDist x θ Ω - minInterferenceDist x θ Ω := by
      rw [ha_eq, hb_eq, show -x * (s₀ / s₁) - (-x * (s₁ / s₀)) =
          x * (s₁ - s₀) * (s₁ + s₀) / (s₀ * s₁) by field_simp [hs₀.ne', hsin_pos.ne']; ring]
      have h1 : 2 * Real.cos Ω / Real.pi * (x * ε) ≤ x * (s₁ - s₀) := by
        calc 2 * Real.cos Ω / Real.pi * (x * ε) = x * (2 * Real.cos Ω / Real.pi * ε) := by ring
          _ ≤ x * (s₁ - s₀) := mul_le_mul_of_nonneg_left hs₁_sub_s₀_ge hx_pos.le
      have hnum : clen ≤ x * (s₁ - s₀) * (s₁ + s₀) := by
        calc clen = 2 * s₀ * (2 * Real.cos Ω / Real.pi * (R / 2)) := by simp only [clen]; ring
          _ ≤ 2 * s₀ * (2 * Real.cos Ω / Real.pi * (x * ε)) := by gcongr
          _ ≤ (s₁ + s₀) * (x * (s₁ - s₀)) :=
            mul_le_mul (by linarith) h1 (by positivity) (by linarith)
          _ = x * (s₁ - s₀) * (s₁ + s₀) := by ring
      have hden : s₀ * s₁ ≤ 1 := (mul_le_mul hs₀_le hs₁_lt.le hsin_pos.le zero_le_one).trans_eq
        (one_mul 1)
      exact hnum.trans ((le_div_iff₀ (mul_pos hs₀ hsin_pos)).mpr (mul_le_of_le_one_right
        (by positivity) hden))
    have hz_lower : ∀ z ∈ Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        cT ≤ 1 - (intersectingStreetKernel γ R α x z θ) ^ l := fun z hz ↦ by
      rw [ha_eq, hb_eq] at hz
      have hxz_bound : |x + z| ≤ x * ε / s₀ := abs_le.mpr ⟨by
        have h1 : -(x * ε / s₀) ≤ x + (-x * (s₁ / s₀)) := by
          rw [show x + -x * (s₁ / s₀) = -(x * (s₁ - s₀) / s₀) by field_simp [hs₀.ne']; ring,
            neg_le_neg_iff]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs₁_sub_s₀_le hx_pos.le) hs₀.le
        linarith [hz.1], by
        have h2 : x + (-x * (s₀ / s₁)) ≤ x * ε / s₀ := by
          rw [show x + -x * (s₀ / s₁) = x * (s₁ - s₀) / s₁ by field_simp [hsin_pos.ne']; ring]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs₁_sub_s₀_le hx_pos.le)
            hsin_pos.le).trans (div_le_div_of_nonneg_left (by positivity) hs₀ hs₀_lt_s₁.le)
        linarith [hz.2]⟩
      have hnegz_le : -z ≤ x / s₀ := by
        have h1 : x * (s₁ / s₀) ≤ x * (1 / s₀) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs₁_lt.le hs₀.le) hx_pos.le
        linarith [hz.1, show x * (1 / s₀) = x / s₀ by ring]
      have hwsq_le : intersectingStreetDistSq x z θ ≤ (Cw * R) ^ 2 := by
        rw [intersectingStreetDistSq_apply, Real.cos_two_pi_sub, show x ^ 2 + z ^ 2 +
            2 * x * z * Real.cos ε = (x + z) ^ 2 + 2 * x * (-z) * (1 - Real.cos ε) by ring]
        have hsq1 : (x + z) ^ 2 ≤ (x * ε / s₀) ^ 2 := by
          rw [← sq_abs (x + z)]; exact pow_le_pow_left₀ (abs_nonneg _) hxz_bound 2
        have hterm2 : 2 * x * (-z) * (1 - Real.cos ε) ≤ (x * ε) ^ 2 / s₀ := by
          calc 2 * x * (-z) * (1 - Real.cos ε) ≤ 2 * x * (x / s₀) * (ε ^ 2 / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hnegz_le (by positivity))
                  (one_sub_cos_le_half_sq ε) (by linarith [Real.cos_le_one ε]) (by positivity)
            _ = (x * ε) ^ 2 / s₀ := by ring
        have hsum : (x * ε / s₀) ^ 2 + (x * ε) ^ 2 / s₀ = (1 / s₀ ^ 2 + 1 / s₀) * (x * ε) ^ 2 :=
          by field_simp [hs₀.ne']
        have hCw_sq : Cw ^ 2 = 1 / s₀ ^ 2 + 1 / s₀ := Real.sq_sqrt (by positivity)
        calc (x + z) ^ 2 + 2 * x * (-z) * (1 - Real.cos ε)
            ≤ (1 / s₀ ^ 2 + 1 / s₀) * (x * ε) ^ 2 := by linarith
          _ ≤ (1 / s₀ ^ 2 + 1 / s₀) * R ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxε_lt.le 2)
                (by positivity)
          _ = (Cw * R) ^ 2 := by rw [mul_pow, hCw_sq]
      have hw_le : intersectingStreetDist x z θ ≤ Cw * R :=
        (intersectingStreetDist_apply _ _ _).symm ▸ Real.sqrt_le_iff.mpr ⟨by positivity, hwsq_le⟩
      have hθ_sin : Real.sin θ ≠ 0 := by
        rw [show θ = 2 * Real.pi - ε by rfl, Real.sin_two_pi_sub]
        exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hε₀ (by linarith)).ne'
      exact one_sub_intersectingStreetKernel_pow_ge hγ hR hα₀.le
        (intersectingStreetDist_pos_of_pos_of_sin_ne_zero z hx_pos hθ_sin) hw_le hl
    have hz_ge : clen * cT ≤ ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l) :=
      le_trans (mul_le_mul_of_nonneg_right hlen hcT.le)
        (integral_Ioo_ge_of_const_lower hγ.le hR hab.le hz_lower)
    have hexp_le : singleStreetPGFL lam_v δ γ R α Ω x θ l ≤ Real.exp (-δ * lam_v * clen * cT) := by
      rw [singleStreetPGFL_apply, Real.exp_le_exp, show -δ * lam_v * ∫ z in Set.Ioo
        (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l) =
        -(δ * lam_v * ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l)) by ring,
        show -δ * lam_v * clen * cT = -(δ * lam_v * (clen * cT)) by ring, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hz_ge (mul_pos hδ hlam).le
    linarith only [hexp_le]
  calc ENNReal.ofReal (c₁ / ε)
      = ENNReal.ofReal c₀ * ENNReal.ofReal (R / (2 * ε)) := by
        rw [← ENNReal.ofReal_mul hc₀.le]; congr 1; simp only [c₁]; ring
    _ = ∫⁻ _ in Set.Ioo (R / (2 * ε)) (R / ε), ENNReal.ofReal c₀ := by
        rw [setLIntegral_const, Real.volume_Ioo,
          show R / ε - R / (2 * ε) = R / (2 * ε) by field_simp [hε₀.ne']; ring]
    _ ≤ ∫⁻ x in Set.Ioo (R / (2 * ε)) (R / ε),
          ENNReal.ofReal (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun x hx ↦
          ENNReal.ofReal_le_ofReal (hpoint x hx))
    _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) :=
        lintegral_mono_set fun x hx ↦ lt_trans (by positivity) hx.1

private lemma lintegral_Ioo_two_pi_sub_eq_top {Ω c₁ : ℝ} (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2)
    (hc₁ : 0 < c₁) {F : ℝ → ℝ≥0∞}
    (hF : ∀ ε ∈ Set.Ioo (0 : ℝ) (Ω / 2), ENNReal.ofReal (c₁ / ε) ≤ F (2 * Real.pi - ε)) :
    (∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), F θ) = ⊤ := by
  have hpi := Real.pi_pos
  let I : ℕ → Set ℝ := fun n ↦
    Set.Ioo (2 * Real.pi - (Ω / 2) / 2 ^ n) (2 * Real.pi - (Ω / 2) / 2 ^ (n + 1))
  have hI_sub : ∀ n, I n ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun n θ hθ ↦ by
    have hdiv : (Ω / 2) / 2 ^ n ≤ Ω / 2 := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    have hdiv2 : 0 < (Ω / 2) / 2 ^ (n + 1) := div_pos (by linarith) (by positivity)
    exact ⟨by linarith [hθ.1, hdiv], by linarith [hθ.2, hdiv2]⟩
  have hI_disj : Pairwise (Function.onFun Disjoint I) := fun m n hmn ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro θ hθm hθn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have := div_le_div_of_nonneg_left (by linarith : 0 ≤ Ω / 2)
        (by positivity : (0 : ℝ) < 2 ^ (m + 1)) (pow_le_pow_right₀ (by norm_num) hlt)
      linarith [hθm.2, hθn.1]
    · have := div_le_div_of_nonneg_left (by linarith : 0 ≤ Ω / 2)
        (by positivity : (0 : ℝ) < 2 ^ (n + 1)) (pow_le_pow_right₀ (by norm_num) hlt)
      linarith [hθn.2, hθm.1]
  have hI_term : ∀ n : ℕ, ENNReal.ofReal (c₁ / 2) ≤ ∫⁻ θ in I n, F θ := fun n ↦ by
    have hlow : ∀ θ ∈ I n, ENNReal.ofReal (c₁ * 2 ^ n / (Ω / 2)) ≤ F θ := fun θ hθ ↦ by
      let ε := 2 * Real.pi - θ
      have hε_gt : (Ω / 2) / 2 ^ (n + 1) < ε := by simp only [ε]; linarith [hθ.2]
      have hε_lt : ε < (Ω / 2) / 2 ^ n := by simp only [ε]; linarith [hθ.1]
      have hε_mem : ε ∈ Set.Ioo (0 : ℝ) (Ω / 2) :=
        ⟨lt_trans (by positivity) hε_gt,
          lt_of_lt_of_le hε_lt (div_le_self (by linarith) (one_le_pow₀ (by norm_num)))⟩
      have hle := hF ε hε_mem
      rw [show 2 * Real.pi - ε = θ by simp only [ε]; ring] at hle
      have hmono : c₁ * 2 ^ n / (Ω / 2) ≤ c₁ / ε := by
        rw [show c₁ * 2 ^ n / (Ω / 2) = c₁ / ((Ω / 2) / 2 ^ n) by field_simp]
        exact div_le_div_of_nonneg_left hc₁.le (lt_trans (by positivity) hε_gt) hε_lt.le
      exact (ENNReal.ofReal_le_ofReal hmono).trans hle
    calc ENNReal.ofReal (c₁ / 2)
        = ENNReal.ofReal (c₁ * 2 ^ n / (Ω / 2)) * ENNReal.ofReal ((Ω / 2) / 2 ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
      _ = ∫⁻ _ in I n, ENNReal.ofReal (c₁ * 2 ^ n / (Ω / 2)) := by
          rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
      _ ≤ ∫⁻ θ in I n, F θ := setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hlow)
  exact top_unique <| calc (⊤ : ℝ≥0∞)
      = ∑' _ : ℕ, ENNReal.ofReal (c₁ / 2) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)).symm
    _ ≤ ∑' n : ℕ, ∫⁻ θ in I n, F θ := tsum_le_tsum hI_term
    _ = ∫⁻ θ in ⋃ n, I n, F θ := by
        rw [Measure.restrict_iUnion hI_disj (fun _ ↦ measurableSet_Ioo), lintegral_sum_measure]
    _ ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), F θ := lintegral_mono_set (Set.iUnion_subset hI_sub)

/-- For every $\alpha > 0$, the literal `(0, 2π) × (0, ∞)` PLCP `ℝ≥0∞` integral diverges near
`θ = 2π`. -/
theorem lintegral_plcp_theta_eq_top_of_pos
    {lam_v δ γ R α Ω : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hl : 1 ≤ l) :
    (∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) = ⊤ := by
  obtain ⟨c₁, hc₁, hlow⟩ := plcp_near_two_pi_radial_lower_bound hlam hδ hγ hR hα₀ hΩ₀ hΩ_pi hl
  exact lintegral_Ioo_two_pi_sub_eq_top hΩ₀ hΩ_pi hc₁ hlow

/-- For every $\alpha > 0$, the literal 2D PLCP integrand fails to be `IntegrableOn`
`(0, 2π) × (0, ∞)`. -/
theorem not_integrableOn_plcp_prod_of_pos
    {lam_v δ γ R α Ω : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hl : 1 ≤ l) :
    ¬ IntegrableOn (fun p : ℝ × ℝ ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l)
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi (0 : ℝ)) := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [HasFiniteIntegral, Measure.volume_eq_prod, ← Measure.prod_restrict] at hfin
  have hm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (1 - singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const (a := (1 : ℝ))).sub (measurable_singleStreetPGFL_prod lam_v δ γ R α Ω l))
  have hcongr : (∫⁻ p : ℝ × ℝ, ‖1 - singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l‖ₑ
        ∂(volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioi (0 : ℝ)))) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) := by
    rw [← lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr
      (singleStreetPGFL_le_one hlam.le hδ.le hγ.le hR l))]
  rw [hcongr, lintegral_plcp_theta_eq_top_of_pos hlam hδ hγ hR hα₀ hΩ₀ hΩ_pi hl] at hfin
  exact lt_irrefl ⊤ hfin

private lemma one_sub_singleStreetPGFL_le_rpow_of_sin_ne_zero
    {lam_v δ γ R α Ω θ x : ℝ} (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hθ_sin : Real.sin θ ≠ 0) (hx : 0 < x) (l : ℕ) :
    1 - singleStreetPGFL lam_v δ γ R α Ω x θ l ≤
      δ * lam_v * |maxInterferenceDist 1 θ Ω - minInterferenceDist 1 θ Ω| *
        ((l : ℝ) * γ * R ^ (2 * α) * |Real.sin θ| ^ (-α)) * x ^ (1 - α) := by
  let M : ℝ := (l : ℝ) * γ * R ^ (2 * α) * |Real.sin θ| ^ (-α) * x ^ (-α)
  have hz_bound : ∀ z ∈ Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      1 - (intersectingStreetKernel γ R α x z θ) ^ l ≤ M := fun z _ ↦ by
    have hw_pos := intersectingStreetDist_pos_of_pos_of_sin_ne_zero z hx hθ_sin
    have hw_ge : |Real.sin θ| * x ≤ intersectingStreetDist x z θ := by
      rw [intersectingStreetDist_apply, ← Real.sqrt_sq (mul_nonneg (abs_nonneg _) hx.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [intersectingStreetDistSq_eq_cos_sin]
      have : (|Real.sin θ| * x) ^ 2 = (x * Real.sin θ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      linarith only [sq_nonneg (z + x * Real.cos θ), this]
    have hw_rpow : intersectingStreetDist x z θ ^ (-α) ≤ |Real.sin θ| ^ (-α) * x ^ (-α) := by
      rw [← Real.mul_rpow (abs_nonneg _) hx.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (abs_pos.mpr hθ_sin) hx) hw_ge
        (neg_nonpos.mpr hα₀.le)
    rw [intersectingStreetKernel_eq_egoStreetKernel]
    exact (one_sub_egoStreetKernel_pow_le hγ hR hw_pos l hw_rpow).trans_eq (by simp only [M]; ring)
  have hvol_le : (volume.real (Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω))) ≤
      |maxInterferenceDist 1 θ Ω - minInterferenceDist 1 θ Ω| * x := by
    rw [Measure.real_def, Real.volume_Ioo]
    by_cases hlt : minInterferenceDist x θ Ω ≤ maxInterferenceDist x θ Ω
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hlt), minInterferenceDist_apply,
        maxInterferenceDist_apply, minInterferenceDist_apply, maxInterferenceDist_apply]
      rw [show x * Real.sin (Ω / 2) / Real.sin (θ - Ω / 2) -
          x * Real.sin (θ - Ω / 2) / Real.sin (Ω / 2) =
          (1 * Real.sin (Ω / 2) / Real.sin (θ - Ω / 2) -
          1 * Real.sin (θ - Ω / 2) / Real.sin (Ω / 2)) * x by ring]
      exact le_trans (le_abs_self _) (by rw [abs_mul, abs_of_pos hx])
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge hlt)), ENNReal.toReal_zero]
      positivity
  have hx_rpow : x ^ (-α) * x = x ^ (1 - α) := by
    conv_lhs => rhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; ring_nf
  have hint_le : (∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l)) ≤
      |maxInterferenceDist 1 θ Ω - minInterferenceDist 1 θ Ω| *
        ((l : ℝ) * γ * R ^ (2 * α) * |Real.sin θ| ^ (-α)) * x ^ (1 - α) := by
    calc _ ≤ (volume.real (Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω))) * M :=
            integral_Ioo_le_of_const_upper hγ hR hz_bound
      _ ≤ (|maxInterferenceDist 1 θ Ω - minInterferenceDist 1 θ Ω| * x) * M :=
          mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ = _ := by rw [← hx_rpow]; simp only [M]; ring
  have h1 := one_sub_exp_neg_le (u := δ * lam_v *
    ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      (1 - (intersectingStreetKernel γ R α x z θ) ^ l))
  have h2 := mul_le_mul_of_nonneg_left hint_le (mul_nonneg hδ hlam)
  rw [singleStreetPGFL_apply, neg_mul, neg_mul]
  linarith [show δ * lam_v * (|maxInterferenceDist 1 θ Ω - minInterferenceDist 1 θ Ω| *
      ((l : ℝ) * γ * R ^ (2 * α) * |Real.sin θ| ^ (-α)) * x ^ (1 - α)) =
      δ * lam_v * |maxInterferenceDist 1 θ Ω - minInterferenceDist 1 θ Ω| *
      ((l : ℝ) * γ * R ^ (2 * α) * |Real.sin θ| ^ (-α)) * x ^ (1 - α) by ring]

private lemma integrableOn_one_sub_singleStreetPGFL_of_two_lt_of_sin_ne_zero
    {lam_v δ γ R α Ω θ : ℝ} (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R)
    (hα : 2 < α) (hθ_sin : Real.sin θ ≠ 0) (l : ℕ) :
    IntegrableOn (fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) (Set.Ioi (0 : ℝ)) := by
  have hm : Measurable fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l :=
    (measurable_const (a := (1 : ℝ))).sub (measurable_singleStreetPGFL_radial lam_v δ γ R α Ω θ l)
  have h1 : IntegrableOn (fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) (Set.Ioc 0 1) := by
    have := fin_Ioc 0 1
    exact Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun x ↦
      ⟨sub_nonneg.mpr (singleStreetPGFL_le_one hlam hδ hγ hR l),
        by linarith [(singleStreetPGFL_pos_and_le_one (α := α) (Ω := Ω) (x := x) (θ := θ)
          hlam hδ hγ hR l).1]⟩)
  let C : ℝ := δ * lam_v * |maxInterferenceDist 1 θ Ω - minInterferenceDist 1 θ Ω| *
    ((l : ℝ) * γ * R ^ (2 * α) * |Real.sin θ| ^ (-α))
  have h2 : IntegrableOn (fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) (Set.Ioi 1) := by
    have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α < -1) zero_lt_one).const_mul C
    refine hdom.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (singleStreetPGFL_le_one hlam hδ hγ hR l))]
    exact one_sub_singleStreetPGFL_le_rpow_of_sin_ne_zero hlam hδ hγ hR (by linarith) hθ_sin
      (lt_trans zero_lt_one hx) l
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2

/-- When $2 < \alpha$, the outer Bochner `θ`-integral fails to be `IntegrableOn`
`Set.Ioo 0 (2 * Real.pi)` due to the $(2\pi -
  \theta)^{-1}$ singularity as $\theta \uparrow 2\pi$. -/
theorem not_integrableOn_plcp_theta_of_two_lt
    {lam_v δ γ R α Ω : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα : 2 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hl : 1 ≤ l) :
    ¬ IntegrableOn (fun θ ↦ ∫ x in Set.Ioi (0 : ℝ),
      (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  obtain ⟨c₁, hc₁, hlow⟩ :=
    plcp_near_two_pi_radial_lower_bound (α := α) hlam hδ hγ hR (by linarith) hΩ₀ hΩ_pi hl
  have htop : (∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
      (∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l))) = ⊤ := by
    refine lintegral_Ioo_two_pi_sub_eq_top hΩ₀ hΩ_pi hc₁ fun ε hε ↦ ?_
    have hθ_sin : Real.sin (2 * Real.pi - ε) ≠ 0 := by
      rw [Real.sin_two_pi_sub]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2])).ne'
    have hrad := integrableOn_one_sub_singleStreetPGFL_of_two_lt_of_sin_ne_zero (Ω := Ω)
      hlam.le hδ.le hγ.le hR hα hθ_sin l
    rw [ofReal_integral_eq_lintegral_ofReal hrad (ae_of_all _ fun _ ↦
      sub_nonneg.mpr (singleStreetPGFL_le_one hlam.le hδ.le hγ.le hR l))]
    exact hlow ε hε
  have hlin_eq : (∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ‖∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)‖ₑ) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
        (∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) := by
    refine lintegral_congr fun θ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      sub_nonneg.mpr (singleStreetPGFL_le_one hlam.le hδ.le hγ.le hR (α := α) (Ω := Ω) l))]
  rw [HasFiniteIntegral, hlin_eq, htop] at hfin; exact lt_irrefl ⊤ hfin

/-- For every $\alpha > 0$, `plcpStreetMomentFactor` collapses to $1$. -/
theorem plcpStreetMomentFactor_eq_one_of_pos
    {μ_L lam_v δ γ R α Ω : ℝ} {l : ℕ}
    (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα₀ : 0 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hl : 1 ≤ l) :
    plcpStreetMomentFactor μ_L lam_v δ γ R α Ω l = 1 := by
  rw [plcpStreetMomentFactor_apply]
  by_cases hα₂ : α ≤ 2
  · rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      (integral_one_sub_singleStreetPGFL_eq_zero_of_le_two hlam hδ hγ hR hα₀ hα₂ hΩ₀ hΩ_pi hl)]
    simp
  · rw [MeasureTheory.integral_undef (not_integrableOn_plcp_theta_of_two_lt hlam hδ hγ hR
      (lt_of_not_ge hα₂) hΩ₀ hΩ_pi hl)]; simp

/-! ### 4. Active-Cone Repair (`2 < α`) -/

/-- Repaired PLCP moment factor integrating the street orientation over the active interference
cone $(\Omega / 2, \Omega)$ where $0 < a < x < b$ and $\cos\theta > 0$. -/
noncomputable def plcpActiveConeMomentFactor (μ_L lam_v δ γ R α Ω : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-μ_L * ∫ θ in Set.Ioo (Ω / 2) Ω,
    ∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l))

theorem plcpActiveConeMomentFactor_def (μ_L lam_v δ γ R α Ω : ℝ) (l : ℕ) :
    plcpActiveConeMomentFactor μ_L lam_v δ γ R α Ω l = Real.exp (-μ_L * ∫ θ in Set.Ioo (Ω / 2) Ω,
      ∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) := by rfl

@[simp, grind =] theorem plcpActiveConeMomentFactor_apply (μ_L lam_v δ γ R α Ω : ℝ) (l : ℕ) :
    plcpActiveConeMomentFactor μ_L lam_v δ γ R α Ω l = Real.exp (-μ_L * ∫ θ in Set.Ioo (Ω / 2) Ω,
      ∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) := by rfl

theorem plcpActiveConeMomentFactor_zero (μ_L lam_v δ γ R α Ω : ℝ) :
    plcpActiveConeMomentFactor μ_L lam_v δ γ R α Ω 0 = 1 := by simp

private lemma one_sub_singleStreetPGFL_uniform_bound_of_two_lt
    {lam_v δ γ R α Ω θ x : ℝ} (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R)
    (hα : 2 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hθ_low : Ω / 2 < θ) (hθ_high : θ < Ω)
    (hx : 0 < x) (l : ℕ) :
    1 - singleStreetPGFL lam_v δ γ R α Ω x θ l ≤
      δ * lam_v * ((l : ℝ) * γ * R ^ (2 * α) * (1 + 1 / (α - 1))) * x ^ (1 - α) := by
  have hpi := Real.pi_pos
  have hθ₀ : 0 < θ := lt_trans (half_pos hΩ₀) hθ_low
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨ha₀, _, _, _⟩ := active_interference_dist_chain hx hΩ_pi.le hθ_low hθ_high
  let Ck : ℝ := (l : ℝ) * γ * R ^ (2 * α)
  have hCk_nn : 0 ≤ Ck := by positivity
  have hz_bound : ∀ z ∈ Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      1 - (intersectingStreetKernel γ R α x z θ) ^ l ≤ Ck * (x ^ 2 + z ^ 2) ^ (-α / 2) :=
      fun z hz ↦ by
    have hz₀ : 0 < z := lt_trans ha₀ hz.1
    have hw_pos := intersectingStreetDist_pos_of_pos_of_sin_ne_zero z hx
      (Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith : θ < Real.pi)).ne'
    have hw_rpow : intersectingStreetDist x z θ ^ (-α) ≤ (x ^ 2 + z ^ 2) ^ (-α / 2) := by
      have hwsq : x ^ 2 + z ^ 2 ≤ intersectingStreetDistSq x z θ := by
        rw [intersectingStreetDistSq_apply]; linarith only [mul_pos (mul_pos hx hz₀) hcosθ]
      have h1 : intersectingStreetDist x z θ ^ (-α) = intersectingStreetDistSq x z θ ^ (-α / 2) :=
        by rw [intersectingStreetDist_apply, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (intersectingStreetDistSq_nonneg x z θ)]; congr 1; ring
      exact h1 ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hwsq (by linarith)
    rw [intersectingStreetKernel_eq_egoStreetKernel]
    exact one_sub_egoStreetKernel_pow_le hγ hR hw_pos l hw_rpow
  have hm_g : Measurable (fun z : ℝ ↦ (x ^ 2 + z ^ 2) ^ (-α / 2)) :=
    (measurable_const.add (measurable_id.pow_const 2)).pow_const (-α / 2)
  have hg1 : IntegrableOn (fun z : ℝ ↦ (x ^ 2 + z ^ 2) ^ (-α / 2)) (Set.Ioc 0 x) := by
    have := fin_Ioc 0 x
    refine Integrable.of_mem_Icc 0 (x ^ (-α)) hm_g.aemeasurable (ae_of_all _ fun z ↦
      ⟨Real.rpow_nonneg (by positivity) _, (Real.rpow_le_rpow_of_nonpos (pow_pos hx 2)
        (by linarith only [sq_nonneg z]) (by linarith)).trans_eq (rpow_sq_neg_half hx)⟩)
  have hg2 : IntegrableOn (fun z : ℝ ↦ (x ^ 2 + z ^ 2) ^ (-α / 2)) (Set.Ioi x) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hx).mono'
      hm_g.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ ?_)
    have hz_pos : 0 < z := lt_trans hx hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact (Real.rpow_le_rpow_of_nonpos (pow_pos hz_pos 2)
      (by linarith only [sq_nonneg x]) (by linarith)).trans_eq (rpow_sq_neg_half hz_pos)
  have hg_union : IntegrableOn (fun z : ℝ ↦ Ck * (x ^ 2 + z ^ 2) ^ (-α / 2))
      (Set.Ioc 0 x ∪ Set.Ioi x) := (hg1.union hg2).const_mul Ck
  have hsub : Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω) ⊆
      Set.Ioc 0 x ∪ Set.Ioi x := fun z hz ↦ by
    by_cases hzx : z ≤ x; exacts [Or.inl ⟨lt_trans ha₀ hz.1, hzx⟩, Or.inr (lt_of_not_ge hzx)]
  have hmono1 := setIntegral_mono_on (integrableOn_one_sub_intersectingStreetKernel_Ioo hγ hR l)
    (hg_union.mono_set hsub) measurableSet_Ioo hz_bound
  have hmono2 := setIntegral_mono_set hg_union (ae_of_all _ fun z ↦
    mul_nonneg hCk_nn (Real.rpow_nonneg (by positivity) _)) (ae_of_all _ fun _ hz ↦ hsub hz)
  have hx_rpow_one : x * x ^ (-α) = x ^ (1 - α) := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; ring_nf
  have hint1 : (∫ z in Set.Ioc 0 x, (x ^ 2 + z ^ 2) ^ (-α / 2)) ≤ x ^ (1 - α) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ x ^ (-α)) (Set.Ioc 0 x) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine (setIntegral_mono_on hg1 hconst measurableSet_Ioc fun z _ ↦
      (Real.rpow_le_rpow_of_nonpos (pow_pos hx 2) (by linarith only [sq_nonneg z])
        (by linarith)).trans_eq (rpow_sq_neg_half hx)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hx.le, hx_rpow_one]
  have hint2 : (∫ z in Set.Ioi x, (x ^ 2 + z ^ 2) ^ (-α / 2)) ≤ x ^ (1 - α) / (α - 1) := by
    refine (setIntegral_mono_on hg2 (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hx)
      measurableSet_Ioi fun z hz ↦ (Real.rpow_le_rpow_of_nonpos (pow_pos (lt_trans hx hz) 2)
        (by linarith only [sq_nonneg x]) (by linarith)).trans_eq
        (rpow_sq_neg_half (lt_trans hx hz))).trans_eq ?_
    rw [integral_Ioi_rpow_of_lt (by linarith : -α < -1) hx,
      show -α + 1 = -(α - 1) by ring, neg_div_neg_eq, show 1 - α = -(α - 1) by ring]
  have hunion_eq : (∫ z in Set.Ioc 0 x ∪ Set.Ioi x, Ck * (x ^ 2 + z ^ 2) ^ (-α / 2)) =
      Ck * ((∫ z in Set.Ioc 0 x, (x ^ 2 + z ^ 2) ^ (-α / 2)) +
        ∫ z in Set.Ioi x, (x ^ 2 + z ^ 2) ^ (-α / 2)) := by
    rw [MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg1.const_mul Ck) (hg2.const_mul Ck), integral_const_mul, integral_const_mul, mul_add]
  have hint_le : (∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
        (1 - (intersectingStreetKernel γ R α x z θ) ^ l)) ≤
      Ck * (1 + 1 / (α - 1)) * x ^ (1 - α) := by
    have hsum : (∫ z in Set.Ioc 0 x, (x ^ 2 + z ^ 2) ^ (-α / 2)) +
        ∫ z in Set.Ioi x, (x ^ 2 + z ^ 2) ^ (-α / 2) ≤ (1 + 1 / (α - 1)) * x ^ (1 - α) := by
      linarith [show (1 + 1 / (α - 1)) * x ^ (1 - α) = x ^ (1 - α) + x ^ (1 - α) / (α - 1) by ring]
    calc _ ≤ ∫ z in Set.Ioc 0 x ∪ Set.Ioi x, Ck * (x ^ 2 + z ^ 2) ^ (-α / 2) := hmono1.trans hmono2
      _ = Ck * ((∫ z in Set.Ioc 0 x, (x ^ 2 + z ^ 2) ^ (-α / 2)) +
            ∫ z in Set.Ioi x, (x ^ 2 + z ^ 2) ^ (-α / 2)) := hunion_eq
      _ ≤ Ck * ((1 + 1 / (α - 1)) * x ^ (1 - α)) := mul_le_mul_of_nonneg_left hsum hCk_nn
      _ = _ := by ring
  have h1 := one_sub_exp_neg_le (u := δ * lam_v *
    ∫ z in Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
      (1 - (intersectingStreetKernel γ R α x z θ) ^ l))
  have h2 := mul_le_mul_of_nonneg_left hint_le (mul_nonneg hδ hlam)
  rw [singleStreetPGFL_apply, neg_mul, neg_mul]; simp only [Ck] at h2; linarith

/-- For $2 < \alpha$ and $0 < \Omega < \pi / 2$, the 2D active-cone integrand
$(\theta, x) \mapsto 1 - \mathrm{PGFL}_{\mathrm{street}}(x, \theta)$ is jointly integrable on
$(\Omega / 2, \Omega) \times (0, \infty)$. -/
theorem integrableOn_one_sub_singleStreetPGFL_prod_of_two_lt
    {lam_v δ γ R α Ω : ℝ} (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R)
    (hα : 2 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (l : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l)
      (Set.Ioo (Ω / 2) Ω ×ˢ Set.Ioi (0 : ℝ)) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l :=
    (measurable_const (a := (1 : ℝ))).sub (measurable_singleStreetPGFL_prod lam_v δ γ R α Ω l)
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l)
      (Set.Ioo (Ω / 2) Ω ×ˢ Set.Ioc 0 1) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (Ω / 2) Ω ×ˢ Set.Ioc (0 : ℝ) 1)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    refine Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun p ↦
      ⟨sub_nonneg.mpr (singleStreetPGFL_le_one hlam hδ hγ hR l),
        by linarith [(singleStreetPGFL_pos_and_le_one (α := α) (Ω := Ω) (x := p.2) (θ := p.1)
          hlam hδ hγ hR l).1]⟩)
  let C : ℝ := δ * lam_v * ((l : ℝ) * γ * R ^ (2 * α) * (1 + 1 / (α - 1)))
  have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω p.2 p.1 l)
      (Set.Ioo (Ω / 2) Ω ×ˢ Set.Ioi 1) := by
    have := fin_Ioo (Ω / 2) Ω
    have hx_int := (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α < -1) zero_lt_one).const_mul C
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ C * p.2 ^ (1 - α))
        (Set.Ioo (Ω / 2) Ω ×ˢ Set.Ioi 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hx_int.comp_snd (volume.restrict (Set.Ioo (Ω / 2) Ω))
    refine hdom.mono' hm.aestronglyMeasurable (ae_restrict_of_forall_mem
        (measurableSet_Ioo.prod measurableSet_Ioi) fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (singleStreetPGFL_le_one hlam hδ hγ hR
      (α := α) (Ω := Ω) (x := p.2) (θ := p.1) l))]
    exact one_sub_singleStreetPGFL_uniform_bound_of_two_lt hlam hδ hγ hR hα hΩ₀ hΩ_pi
      hp.1.1 hp.1.2 (lt_trans zero_lt_one hp.2) l
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), Set.prod_union]; exact h1.union h2

/-- For $2 < \alpha$ and $\theta \in (\Omega / 2, \Omega)$, the radial integrand
$x \mapsto 1 - \mathrm{PGFL}_{\mathrm{street}}(x, \theta)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_one_sub_singleStreetPGFL_of_two_lt
    {lam_v δ γ R α Ω θ : ℝ} (hlam : 0 ≤ lam_v) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hR : 0 < R)
    (hα : 2 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2)
    (hθ_low : Ω / 2 < θ) (hθ_high : θ < Ω) (l : ℕ) :
    IntegrableOn (fun x ↦ 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) (Set.Ioi (0 : ℝ)) := by
  have hpi := Real.pi_pos
  exact integrableOn_one_sub_singleStreetPGFL_of_two_lt_of_sin_ne_zero hlam hδ hγ hR hα
    (Real.sin_pos_of_pos_of_lt_pi (lt_trans (half_pos hΩ₀) hθ_low) (by linarith)).ne' l

/-- For $2 < \alpha$ and positive parameters, `plcpActiveConeMomentFactor` lies in $(0, 1)$. -/
theorem plcpActiveConeMomentFactor_pos_and_lt_one
    {μ_L lam_v δ γ R α Ω : ℝ} {l : ℕ}
    (hμ : 0 < μ_L) (hlam : 0 < lam_v) (hδ : 0 < δ) (hγ : 0 < γ) (hR : 0 < R)
    (hα : 2 < α) (hΩ₀ : 0 < Ω) (hΩ_pi : Ω < Real.pi / 2) (hl : 1 ≤ l) :
    0 < plcpActiveConeMomentFactor μ_L lam_v δ γ R α Ω l ∧
      plcpActiveConeMomentFactor μ_L lam_v δ γ R α Ω l < 1 := by
  have hpi := Real.pi_pos
  have h2d := integrableOn_one_sub_singleStreetPGFL_prod_of_two_lt
    hlam.le hδ.le hγ.le hR hα hΩ₀ hΩ_pi l
  have houter_int : IntegrableOn (fun θ ↦ ∫ x in Set.Ioi (0 : ℝ),
      (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) (Set.Ioo (Ω / 2) Ω) := by
    rw [IntegrableOn]; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2d
    exact h2d.integral_prod_left
  have hinner_pos : ∀ θ ∈ Set.Ioo (Ω / 2) Ω, 0 < ∫ x in Set.Ioi (0 : ℝ),
      (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l) := fun θ hθ ↦ by
    have hrad := integrableOn_one_sub_singleStreetPGFL_of_two_lt
      hlam.le hδ.le hγ.le hR hα hΩ₀ hΩ_pi hθ.1 hθ.2 l
    have hpoint : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < 1 - singleStreetPGFL lam_v δ γ R α Ω x θ l :=
        fun x hx ↦ by
      obtain ⟨_, _, _, hab⟩ := active_interference_dist_chain hx hΩ_pi.le hθ.1 hθ.2
      have hθ_sin := (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hθ.1] : 0 < θ) (by linarith [hθ.2] : θ < Real.pi)).ne'
      have hz_pos : ∀ z ∈ Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω),
          0 < 1 - (intersectingStreetKernel γ R α x z θ) ^ l := fun z _ ↦ by
        have hw_pos := intersectingStreetDist_pos_of_pos_of_sin_ne_zero z hx hθ_sin
        rw [intersectingStreetKernel_eq_egoStreetKernel]
        obtain ⟨hT₀, _⟩ := egoStreetKernel_pos_and_le_one (α := α) hγ.le hR hw_pos
        have hT_lt : egoStreetKernel γ R α (intersectingStreetDist x z θ) < 1 := by
          rw [egoStreetKernel_apply, div_lt_one (by positivity)]
          linarith [mul_pos hγ (Real.rpow_pos_of_pos hw_pos (-α))]
        exact sub_pos.mpr (pow_lt_one₀ hT₀.le hT_lt (Nat.ne_of_gt hl))
      have hvol_z :
          0 < volume (Set.Ioo (minInterferenceDist x θ Ω) (maxInterferenceDist x θ Ω)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      have hI_z_pos := (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ by
        rw [intersectingStreetKernel_eq_egoStreetKernel]
        exact one_sub_egoStreetKernel_pow_nonneg hγ.le hR (intersectingStreetDist_nonneg x z θ) l)
        (integrableOn_one_sub_intersectingStreetKernel_Ioo (x := x) (θ := θ) (Ω := Ω)
          (α := α) hγ.le hR l)).mpr (lt_of_lt_of_le hvol_z (measure_mono fun z hz ↦
        ⟨(hz_pos z hz).ne', hz⟩))
      rw [singleStreetPGFL_apply, sub_pos, Real.exp_lt_one_iff, neg_mul, neg_mul, neg_lt_zero]
      exact mul_pos (mul_pos hδ hlam) hI_z_pos
    exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦
      sub_nonneg.mpr (singleStreetPGFL_le_one hlam.le hδ.le hγ.le hR l)) hrad).mpr
      (lt_of_lt_of_le (by rw [Real.volume_Ioi]; norm_num)
        (measure_mono fun x hx ↦ ⟨(hpoint x hx).ne', hx⟩))
  have hvol_θ : 0 < volume (Set.Ioo (Ω / 2) Ω) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hI_θ_pos := (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun θ ↦
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      sub_nonneg.mpr (singleStreetPGFL_le_one hlam.le hδ.le hγ.le hR l)) houter_int).mpr
    (lt_of_lt_of_le hvol_θ (measure_mono fun θ hθ ↦ ⟨(hinner_pos θ hθ).ne', hθ⟩))
  have hI_θ_eq : (∫ θ in Set.Ioo (Ω / 2) Ω,
        ∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l)) =
      (∫⁻ θ in Set.Ioo (Ω / 2) Ω, ENNReal.ofReal
        (∫ x in Set.Ioi (0 : ℝ), (1 - singleStreetPGFL lam_v δ γ R α Ω x θ l))).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal houter_int (ae_of_all _ fun _ ↦
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        sub_nonneg.mpr (singleStreetPGFL_le_one hlam.le hδ.le hγ.le hR l)),
      ENNReal.toReal_ofReal hI_θ_pos.le]
  exact ⟨by rw [plcpActiveConeMomentFactor_apply, hI_θ_eq]; exact Real.exp_pos _,
    by rw [plcpActiveConeMomentFactor_apply, Real.exp_lt_one_iff, neg_mul, neg_lt_zero]
       exact mul_pos hμ hI_θ_pos⟩

/-- Concrete benchmark witness for the active-cone repair at $\alpha = 3$, $\mu_L = 0.008$,
$\lambda_v = 0.05$, $\delta = 0.5$, $\gamma = 1$, $R = 15$, $\Omega = \pi / 18$, $l = 6$. -/
theorem benchmark_activeCone_alpha_three :
    0 < plcpActiveConeMomentFactor (8 / 1000) (5 / 100) (1 / 2) 1 15 3 (Real.pi / 18) 6 ∧
      plcpActiveConeMomentFactor (8 / 1000) (5 / 100) (1 / 2) 1 15 3 (Real.pi / 18) 6 < 1 := by
  have hpi := Real.pi_pos
  exact plcpActiveConeMomentFactor_pos_and_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num)

end Papers.arxiv_2411_18252

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v2), https://arxiv.org/abs/2409.17031v2, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import Papers.arxiv_2409_17031.Horizons
public import Papers.arxiv_2409_17031.PhotonSphereAndOrbits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# EHT Observational Shadow Constraints on the Monopole Black Hole Parameters

Formalization of Section 4 (`sec:EHTconst.`) of `arXiv:2409.17031v2`: observational shadow diameter
formula `d_sh = D θ_* / (γ M_⊙)`, dimensionless theoretical shadow ratio
`d_sh^theo / M = 2 b_p / M`, Event Horizon Telescope (EHT) `1σ` and `2σ` shadow bands for M87*
(`11 ± 1.5`) and Sgr A* (`9.5 ± 1.4`), exact zero-coupling (`α = 0`) shadow formula and
`δ`-monotonicity, strict anti-monotonicity of the shadow diameter in the nonminimal coupling `α`
(`Δ > 0`), EHT band compatibility in the Schwarzschild and `δ → 1` limits, and exclusion of
`typicalMonopoleParams` (`δ = 0.7`, `α = 0.2`) and `(δ = 0.7, α = 0)`.

## Main declarations

- `observedShadowDiameter`, `MonopoleBHParams.theoShadowRatio`, `m87OneSigmaBand`,
  `m87TwoSigmaBand`, `sgrAOneSigmaBand`, `sgrATwoSigmaBand`: observational diameter relation and
  EHT `1σ`/`2σ` shadow bands.
- `MonopoleBHParams.theoShadowRatio_schwarzschild_mem_bands`: Schwarzschild shadow diameter
  `6 √3` lies strictly inside both M87* and Sgr A* `1σ` bands.
- `MonopoleBHParams.theoShadowRatio_of_coupling_mul_deficit_zero`,
  `MonopoleBHParams.theoShadowRatio_strictAnti_delta_of_coupling_zero`,
  `zeroCouplingShadow_delta_seven_tenths_not_mem`,
  `zeroCouplingShadow_delta_ninetySeven_mem`: exact `α = 0` shadow formula `6 √3 / (δ √δ)`,
  strict `δ`-monotonicity, exclusion of `δ = 0.7`, and `1σ` compatibility at `δ = 0.97`.
- `MonopoleBHParams.three_halves_mass_lt_photonSphereRadius`,
  `MonopoleBHParams.lapseB_lt_of_coupling_lt`,
  `MonopoleBHParams.criticalImpactParam_lt_of_coupling_lt`,
  `MonopoleBHParams.theoShadowRatio_strictAnti_coupling_of_delta_gt`: unconditional lower bound
  `3 M / 2 < r_p` and strict `α`-monotonicity of potential barrier, `b_p`, and `d_sh^theo / M`.
- `typicalMonopoleParams_shadow_gt_bands`,
  `exists_delta_lt_one_theoShadowRatio_mem_ehtBands`,
  `exists_monopoleParams_arbitrary_coupling_mem_ehtBands`: benchmark exclusion and proof that for
  any coupling bound `A > 0`, taking `δ` close to `1` places `d_sh^theo / M` inside both `1σ`
  EHT bands.

## Source correspondence

Formalized from `arXiv:2409.17031v2` (`Article_main.tex`, Section 4 `sec:EHTconst.`,
Eq. (686) and surrounding analysis).
-/

public section

namespace Papers.arxiv_2409_17031

noncomputable section

/-- Observed black hole shadow diameter `d_sh = D θ_* / (γ M_⊙)` in mass units (Eq. (686)). -/
def observedShadowDiameter (D thetaStar gamma MSun : ℝ) : ℝ :=
  D * thetaStar / (gamma * MSun)

theorem observedShadowDiameter_def :
    observedShadowDiameter = fun D thetaStar gamma MSun ↦ D * thetaStar / (gamma * MSun) := by
  rfl

@[simp] theorem observedShadowDiameter_apply (D thetaStar gamma MSun : ℝ) :
    observedShadowDiameter D thetaStar gamma MSun = D * thetaStar / (gamma * MSun) := by rfl

theorem observedShadowDiameter_pos {D thetaStar gamma MSun : ℝ} (hD : 0 < D) (hθ : 0 < thetaStar)
    (hγ : 0 < gamma) (hM : 0 < MSun) : 0 < observedShadowDiameter D thetaStar gamma MSun := by
  rw [observedShadowDiameter_apply]; positivity

/-- EHT `1σ` observational interval for M87*: `d_sh / M ∈ 11 ± 1.5 = [9.5, 12.5]`. -/
def m87OneSigmaBand : Set ℝ := Set.Icc ((11 : ℝ) - 3 / 2) ((11 : ℝ) + 3 / 2)

theorem m87OneSigmaBand_def :
    m87OneSigmaBand = Set.Icc ((11 : ℝ) - 3 / 2) ((11 : ℝ) + 3 / 2) := by rfl

@[simp] theorem mem_m87OneSigmaBand_iff (x : ℝ) :
    x ∈ m87OneSigmaBand ↔ (19 / 2 : ℝ) ≤ x ∧ x ≤ 25 / 2 := by
  rw [m87OneSigmaBand_def, Set.mem_Icc]; norm_num

/-- EHT `2σ` observational interval for M87*: `d_sh / M ∈ 11 ± 3.0 = [8.0, 14.0]`. -/
def m87TwoSigmaBand : Set ℝ := Set.Icc ((11 : ℝ) - 3) ((11 : ℝ) + 3)

theorem m87TwoSigmaBand_def :
    m87TwoSigmaBand = Set.Icc ((11 : ℝ) - 3) ((11 : ℝ) + 3) := by rfl

@[simp] theorem mem_m87TwoSigmaBand_iff (x : ℝ) :
    x ∈ m87TwoSigmaBand ↔ (8 : ℝ) ≤ x ∧ x ≤ 14 := by
  rw [m87TwoSigmaBand_def, Set.mem_Icc]; norm_num

/-- EHT `1σ` observational interval for Sgr A*: `d_sh / M ∈ 9.5 ± 1.4 = [8.1, 10.9]`. -/
def sgrAOneSigmaBand : Set ℝ := Set.Icc ((19 / 2 : ℝ) - 7 / 5) ((19 / 2 : ℝ) + 7 / 5)

theorem sgrAOneSigmaBand_def :
    sgrAOneSigmaBand = Set.Icc ((19 / 2 : ℝ) - 7 / 5) ((19 / 2 : ℝ) + 7 / 5) := by rfl

@[simp] theorem mem_sgrAOneSigmaBand_iff (x : ℝ) :
    x ∈ sgrAOneSigmaBand ↔ (81 / 10 : ℝ) ≤ x ∧ x ≤ 109 / 10 := by
  rw [sgrAOneSigmaBand_def, Set.mem_Icc]; norm_num

/-- EHT `2σ` observational interval for Sgr A*: `d_sh / M ∈ 9.5 ± 2.8 = [6.7, 12.3]`. -/
def sgrATwoSigmaBand : Set ℝ := Set.Icc ((19 / 2 : ℝ) - 14 / 5) ((19 / 2 : ℝ) + 14 / 5)

theorem sgrATwoSigmaBand_def :
    sgrATwoSigmaBand = Set.Icc ((19 / 2 : ℝ) - 14 / 5) ((19 / 2 : ℝ) + 14 / 5) := by rfl

@[simp] theorem mem_sgrATwoSigmaBand_iff (x : ℝ) :
    x ∈ sgrATwoSigmaBand ↔ (67 / 10 : ℝ) ≤ x ∧ x ≤ 123 / 10 := by
  rw [sgrATwoSigmaBand_def, Set.mem_Icc]; norm_num

theorem m87OneSigmaBand_subset_twoSigma : m87OneSigmaBand ⊆ m87TwoSigmaBand := fun _ hx ↦ by
  simp only [mem_m87OneSigmaBand_iff, mem_m87TwoSigmaBand_iff] at hx ⊢
  exact ⟨by linarith, by linarith⟩

theorem sgrAOneSigmaBand_subset_twoSigma : sgrAOneSigmaBand ⊆ sgrATwoSigmaBand := fun _ hx ↦ by
  simp only [mem_sgrAOneSigmaBand_iff, mem_sgrATwoSigmaBand_iff] at hx ⊢
  exact ⟨by linarith, by linarith⟩

namespace MonopoleBHParams

/-- Dimensionless theoretical shadow diameter `d_sh^theo / M = 2 b_p / M`. -/
def theoShadowRatio (p : MonopoleBHParams) : ℝ := p.theoShadowDiameter / p.mass

theorem theoShadowRatio_def :
    MonopoleBHParams.theoShadowRatio = fun p ↦ p.theoShadowDiameter / p.mass := by rfl

@[simp] theorem theoShadowRatio_apply (p : MonopoleBHParams) :
    p.theoShadowRatio = p.theoShadowDiameter / p.mass := by rfl

theorem theoShadowRatio_pos (p : MonopoleBHParams) : 0 < p.theoShadowRatio :=
  div_pos p.theoShadowDiameter_pos p.mass_pos

theorem theoShadowRatio_eq (p : MonopoleBHParams) :
    p.theoShadowRatio = 2 * p.criticalImpactParam / p.mass := by
  rw [theoShadowRatio_apply, p.theoShadowDiameter_apply]

theorem theoShadowRatio_eq_div_sqrt_lapseB (p : MonopoleBHParams) :
    p.theoShadowRatio =
      2 * (p.photonSphereRadius / p.mass) / Real.sqrt (p.lapseB p.photonSphereRadius) := by
  rw [p.theoShadowRatio_eq, p.criticalImpactParam_eq_div_sqrt_lapseB]; ring

/-- Schwarzschild limit `d_sh^theo / M = 6 √3` when `deficit = 0`. -/
theorem theoShadowRatio_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) :
    p.theoShadowRatio = 6 * Real.sqrt 3 := by
  rw [theoShadowRatio_apply, p.theoShadowDiameter_of_deficit_zero hΔ,
    mul_div_cancel_right₀ _ p.mass_pos.ne']

/-- Schwarzschild shadow ratio `6 √3 ≈ 10.392` lies inside both M87* and Sgr A* `1σ` bands. -/
theorem theoShadowRatio_schwarzschild_mem_bands (p : MonopoleBHParams) (hΔ : p.deficit = 0) :
    p.theoShadowRatio ∈ m87OneSigmaBand ∧ p.theoShadowRatio ∈ sgrAOneSigmaBand := by
  rw [p.theoShadowRatio_of_deficit_zero hΔ, mem_m87OneSigmaBand_iff, mem_sgrAOneSigmaBand_iff]
  have hsq : (6 * Real.sqrt 3) ^ 2 = 108 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 < 6 * Real.sqrt 3 := by positivity
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Exact zero-coupling (`α = 0` or `Δ = 0`) critical impact parameter `3 √3 M / (δ √δ)`. -/
theorem criticalImpactParam_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.criticalImpactParam = 3 * Real.sqrt 3 * p.mass / (p.delta * Real.sqrt p.delta) := by
  have hrp : p.photonSphereRadius = 3 * p.mass / p.delta := by
    rw [p.photonSphereRadius_of_coupling_mul_deficit_zero h0, p.schwarzschildRadius_apply]; ring
  have hB : p.lapseB p.photonSphereRadius = p.delta / 3 := by
    rw [hrp, p.lapseB_apply, p.schwarzschildRadius_apply,
      show 20 * p.coupling * p.deficit = 20 * (p.coupling * p.deficit) by ring,
      show 30 * p.coupling * p.deficit * p.mass = 30 * (p.coupling * p.deficit) * p.mass by ring,
      h0]
    field_simp [p.mass_pos.ne', p.delta_ne_zero]; ring
  rw [p.criticalImpactParam_eq_div_sqrt_lapseB, hB, hrp, Real.sqrt_div p.delta_pos.le]
  have hs3 : (Real.sqrt 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsδ : Real.sqrt p.delta ≠ 0 := (Real.sqrt_pos.mpr p.delta_pos).ne'
  field_simp [p.delta_ne_zero, hs3, hsδ]

/-- Exact zero-coupling (`α = 0` or `Δ = 0`) shadow ratio `6 √3 / (δ √δ)`. -/
theorem theoShadowRatio_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.theoShadowRatio = 6 * Real.sqrt 3 / (p.delta * Real.sqrt p.delta) := by
  rw [p.theoShadowRatio_eq, p.criticalImpactParam_of_coupling_mul_deficit_zero h0]
  field_simp [p.mass_pos.ne', p.delta_ne_zero, (Real.sqrt_pos.mpr p.delta_pos).ne']; ring

/-- Exact zero-coupling (`α = 0`) shadow ratio in `rpow` form `6 √3 δ^(-3/2)`. -/
theorem theoShadowRatio_rpow_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.theoShadowRatio = 6 * Real.sqrt 3 * p.delta ^ (-(3 / 2 : ℝ)) := by
  rw [p.theoShadowRatio_of_coupling_mul_deficit_zero h0, Real.rpow_neg p.delta_pos.le,
    show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add p.delta_pos,
    Real.rpow_one, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]

/-- For `α = 0`, `theoShadowRatio` decreases strictly as `δ` increases toward `1`. -/
theorem theoShadowRatio_strictAnti_delta_of_coupling_zero {p₁ p₂ : MonopoleBHParams}
    (hα₁ : p₁.coupling = 0) (hα₂ : p₂.coupling = 0) (hδ : p₁.delta < p₂.delta) :
    p₂.theoShadowRatio < p₁.theoShadowRatio := by
  rw [p₁.theoShadowRatio_of_coupling_mul_deficit_zero (by rw [hα₁, zero_mul]),
    p₂.theoShadowRatio_of_coupling_mul_deficit_zero (by rw [hα₂, zero_mul])]
  have hsδ : Real.sqrt p₁.delta < Real.sqrt p₂.delta := Real.sqrt_lt_sqrt p₁.delta_pos.le hδ
  have hden : p₁.delta * Real.sqrt p₁.delta < p₂.delta * Real.sqrt p₂.delta :=
    mul_lt_mul'' hδ hsδ p₁.delta_pos.le (Real.sqrt_nonneg _)
  exact div_lt_div_of_pos_left (by positivity)
    (mul_pos p₁.delta_pos (Real.sqrt_pos.mpr p₁.delta_pos)) hden

/-- At `δ = 0.7` (`Δ = 0.3`) and `α = 0`, `d_sh^theo / M > 14`, outside both EHT `2σ` bands. -/
theorem zeroCouplingShadow_delta_seven_tenths_not_mem (p : MonopoleBHParams)
    (hΔ : p.deficit = 3 / 10) (hα : p.coupling = 0) :
    14 < p.theoShadowRatio ∧ p.theoShadowRatio ∉ m87TwoSigmaBand ∧
      p.theoShadowRatio ∉ sgrATwoSigmaBand := by
  have hδ : p.delta = 7 / 10 := by rw [p.delta_apply, hΔ]; norm_num
  have hsq : p.theoShadowRatio ^ 2 = 108000 / 343 := by
    rw [p.theoShadowRatio_of_coupling_mul_deficit_zero (by rw [hα, zero_mul]), hδ, div_pow, mul_pow,
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have h14 : 14 < p.theoShadowRatio := by nlinarith [p.theoShadowRatio_pos]
  refine ⟨h14, ?_, ?_⟩
  · simp only [mem_m87TwoSigmaBand_iff, not_and, not_le]; exact fun _ ↦ h14
  · simp only [mem_sgrATwoSigmaBand_iff, not_and, not_le]; exact fun _ ↦ by linarith

/-- At `δ = 0.97` (`Δ = 0.03`) and `α = 0`, `d_sh^theo / M ∈ [9.5, 10.9]`, inside both
`1σ` bands. -/
theorem zeroCouplingShadow_delta_ninetySeven_mem (p : MonopoleBHParams)
    (hΔ : p.deficit = 3 / 100) (hα : p.coupling = 0) :
    p.theoShadowRatio ∈ m87OneSigmaBand ∧ p.theoShadowRatio ∈ sgrAOneSigmaBand := by
  have hδ : p.delta = 97 / 100 := by rw [p.delta_apply, hΔ]; norm_num
  have hsq : p.theoShadowRatio ^ 2 = 108000000 / 912673 := by
    rw [p.theoShadowRatio_of_coupling_mul_deficit_zero (by rw [hα, zero_mul]), hδ, div_pow, mul_pow,
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos := p.theoShadowRatio_pos
  rw [mem_m87OneSigmaBand_iff, mem_sgrAOneSigmaBand_iff]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Unconditional lower bound `3 M / 2 < r_p` for all `MonopoleBHParams`. -/
theorem three_halves_mass_lt_photonSphereRadius (p : MonopoleBHParams) :
    3 * p.mass / 2 < p.photonSphereRadius := by
  have hM := p.mass_pos
  rcases lt_trichotomy (p.coupling * p.deficit) 0 with hneg | hzero | hpos
  · have heval : p.photonCubic.toPoly.eval (3 * p.schwarzschildRadius / (2 * p.delta)) =
        (p.coupling * p.deficit) * p.schwarzschildRadius * (120 / p.delta - 75) := by
      rw [p.photonCubic_toPoly_eval]; have hδ := p.delta_ne_zero; field_simp; ring
    have h120 : 0 < 120 / p.delta - 75 := by
      rw [sub_pos, lt_div_iff₀ p.delta_pos]; linarith [p.delta_le_one]
    have hlt := p.lt_photonSphereRadius_of_photonCubic_eval_neg (by
      rw [heval]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg p.schwarzschildRadius_pos)
        h120)
    have hle : 3 * p.mass / 2 < 3 * p.schwarzschildRadius / (2 * p.delta) := by
      rw [p.schwarzschildRadius_apply,
        show 3 * (2 * p.mass) / (2 * p.delta) = 3 * p.mass / p.delta by ring]
      exact (by linarith : 3 * p.mass / 2 < 3 * p.mass).trans_le
        ((le_div_iff₀ p.delta_pos).mpr (mul_le_of_le_one_right (by positivity) p.delta_le_one))
    exact hle.trans hlt
  · rw [p.photonSphereRadius_of_coupling_mul_deficit_zero hzero, p.schwarzschildRadius_apply,
      show 3 * (2 * p.mass) / (2 * p.delta) = 3 * p.mass / p.delta by ring]
    exact (by linarith : 3 * p.mass / 2 < 3 * p.mass).trans_le
      ((le_div_iff₀ p.delta_pos).mpr (mul_le_of_le_one_right (by positivity) p.delta_le_one))
  · refine p.lt_photonSphereRadius_of_photonCubic_eval_neg ?_
    rw [p.photonCubic_toPoly_eval, p.schwarzschildRadius_apply]
    have h1 : 2 * p.delta * (3 * p.mass / 2) ^ 3 - 3 * (2 * p.mass) * (3 * p.mass / 2) ^ 2 +
        80 * p.coupling * p.deficit * (3 * p.mass / 2) -
        75 * p.coupling * p.deficit * (2 * p.mass) =
        (27 / 4 * (p.delta - 2) * p.mass ^ 3) - 30 * (p.coupling * p.deficit) * p.mass := by ring
    rw [h1]
    have h2 : 27 / 4 * (p.delta - 2) * p.mass ^ 3 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith [p.delta_le_one]))
        (pow_pos p.mass_pos 3)
    have h3 : 0 < 30 * (p.coupling * p.deficit) * p.mass := mul_pos (mul_pos (by norm_num) hpos)
      p.mass_pos
    linarith

/-- For fixed `M` and `Δ > 0` and any radius `r > 3 M / 2`, both `lapseB r` and
`nullEffectivePotential r` increase strictly with the nonminimal coupling `α`. -/
theorem lapseB_lt_of_coupling_lt {p₁ p₂ : MonopoleBHParams} (hM : p₁.mass = p₂.mass)
    (hΔ : p₁.deficit = p₂.deficit) (hΔ_pos : 0 < p₁.deficit) (hα : p₁.coupling < p₂.coupling)
    {r : ℝ} (hr : 3 * p₁.mass / 2 < r) :
    p₁.lapseB r < p₂.lapseB r ∧ p₁.nullEffectivePotential r < p₂.nullEffectivePotential r := by
  have hM₁ := p₁.mass_pos
  have hr0 : 0 < r := (by positivity : 0 < 3 * p₁.mass / 2).trans hr
  have hdiff : p₂.lapseB r - p₁.lapseB r =
      10 * (p₂.coupling - p₁.coupling) * p₁.deficit * (2 * r - 3 * p₁.mass) / r ^ 3 := by
    rw [p₁.lapseB_apply, p₂.lapseB_apply, p₁.delta_apply, p₂.delta_apply,
      p₁.schwarzschildRadius_apply, p₂.schwarzschildRadius_apply, ← hM, ← hΔ]
    field_simp [hr0.ne']; ring
  have hpos : 0 < p₂.lapseB r - p₁.lapseB r := by
    rw [hdiff]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hα)) hΔ_pos)
      (by linarith)) (pow_pos hr0 3)
  have hB : p₁.lapseB r < p₂.lapseB r := sub_pos.mp hpos
  refine ⟨hB, ?_⟩
  rw [p₁.nullEffectivePotential_apply, p₂.nullEffectivePotential_apply]
  exact div_lt_div_of_pos_right hB (sq_pos_of_pos hr0)

private lemma outerRedshiftRadius_lt_photonSphereRadius_of_coupling_lt {p₁ p₂ : MonopoleBHParams}
    (hM : p₁.mass = p₂.mass) (hΔ : p₁.deficit = p₂.deficit) (hΔ_pos : 0 < p₁.deficit)
    (hα : p₁.coupling < p₂.coupling)
    (hregB₂ : p₂.redshiftCubic.discr < 0 ∨ p₂.coupling ≤ 0) :
    p₂.outerRedshiftRadius < p₁.photonSphereRadius := by
  have hM₁ := p₁.mass_pos
  have hrp₁ := p₁.three_halves_mass_lt_photonSphereRadius
  have hB₁_pos : 0 < p₁.lapseB p₁.photonSphereRadius := p₁.lapseB_photonSphereRadius_pos
  have hB₂_pos : 0 < p₂.lapseB p₁.photonSphereRadius :=
    hB₁_pos.trans (lapseB_lt_of_coupling_lt hM hΔ hΔ_pos hα hrp₁).1
  rcases hregB₂ with hdiscB | hα₂
  · exact (p₂.lapseB_pos_iff_of_discr_neg hdiscB p₁.photonSphereRadius_pos).mp hB₂_pos
  · have hr₅₂_gt : 3 * p₁.mass / 2 < p₂.outerRedshiftRadius := by
      have hrsδ : 3 * p₁.mass / 2 < p₂.schwarzschildRadius / p₂.delta := by
        rw [p₂.schwarzschildRadius_apply, ← hM]
        have h1 : 3 * p₁.mass / 2 < 2 * p₁.mass := by linarith
        exact h1.trans_le ((le_div_iff₀ p₂.delta_pos).mpr
          (mul_le_of_le_one_right (by positivity) p₂.delta_le_one))
      rcases lt_or_ge (p₂.coupling * p₂.deficit) 0 with hneg | hnn
      · have hev : p₂.redshiftCubic.toPoly.eval (p₂.schwarzschildRadius / p₂.delta) =
            (p₂.coupling * p₂.deficit) * p₂.schwarzschildRadius * (20 / p₂.delta - 15) := by
          rw [p₂.redshiftCubic_toPoly_eval (div_pos p₂.schwarzschildRadius_pos p₂.delta_pos).ne',
            p₂.lapseB_apply, p₂.schwarzschildRadius_apply]
          have hδ := p₂.delta_ne_zero; have hm2 := p₂.mass_pos.ne'; field_simp; ring
        have h20 : 0 < 20 / p₂.delta - 15 := by
          rw [sub_pos, lt_div_iff₀ p₂.delta_pos]; linarith [p₂.delta_le_one]
        have hlt_eval : p₂.redshiftCubic.toPoly.eval (p₂.schwarzschildRadius / p₂.delta) < 0 := by
          rw [hev]
          exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg p₂.schwarzschildRadius_pos) h20
        have hneg_r5 : p₂.outerRedshiftRadius < p₂.schwarzschildRadius / p₂.delta → False := by
          intro hgt
          have hrsδ_pos := div_pos p₂.schwarzschildRadius_pos p₂.delta_pos
          have hpos : 0 < (p₂.schwarzschildRadius / p₂.delta) ^ 3 *
              p₂.lapseB (p₂.schwarzschildRadius / p₂.delta) :=
            mul_pos (pow_pos hrsδ_pos 3) (p₂.lapseB_pos_of_gt_outerRedshiftRadius hgt)
          rw [← p₂.redshiftCubic_toPoly_eval hrsδ_pos.ne'] at hpos
          linarith
        by_cases hgt : p₂.schwarzschildRadius / p₂.delta < p₂.outerRedshiftRadius
        · exact hrsδ.trans hgt
        · exfalso; push Not at hgt
          rcases hgt.eq_or_lt with heq | hlt
          · have hev0 := p₂.redshiftCubic_eval_outerRedshiftRadius
            rw [heq] at hev0; linarith
          · exact hneg_r5 hlt
      · have h0 : p₂.coupling * p₂.deficit = 0 :=
          le_antisymm (mul_nonpos_of_nonpos_of_nonneg hα₂ p₂.deficit_nonneg) hnn
        rwa [p₂.outerRedshiftRadius_of_coupling_mul_deficit_zero h0]
    have hr₅₂_le : p₂.outerRedshiftRadius ≤ p₁.outerRedshiftRadius := by
      by_contra! hlt
      have hB1 : 0 < p₁.lapseB p₂.outerRedshiftRadius :=
        p₁.lapseB_pos_of_gt_outerRedshiftRadius hlt
      have hBlt := (lapseB_lt_of_coupling_lt hM hΔ hΔ_pos hα hr₅₂_gt).1
      rw [p₂.lapseB_outerRedshiftRadius_eq_zero] at hBlt; linarith
    exact hr₅₂_le.trans_lt (lt_photonSphereRadius_of_lapseB_root p₁ p₁.outerRedshiftRadius_pos
      p₁.lapseB_outerRedshiftRadius_eq_zero fun _ hr ↦ p₁.lapseB_pos_of_gt_outerRedshiftRadius hr)

/-- Strict anti-monotonicity of `criticalImpactParam`, `theoShadowDiameter`, and `theoShadowRatio`
with respect to `α` (`p₁.coupling < p₂.coupling`) when `Δ > 0`, under single-root or nonpositive
coupling conditions on `p₂`. -/
theorem criticalImpactParam_lt_of_coupling_lt {p₁ p₂ : MonopoleBHParams}
    (hM : p₁.mass = p₂.mass) (hΔ : p₁.deficit = p₂.deficit) (hΔ_pos : 0 < p₁.deficit)
    (hα : p₁.coupling < p₂.coupling)
    (hregP₂ : p₂.photonCubic.discr < 0 ∨ p₂.coupling ≤ 0)
    (hregB₂ : p₂.redshiftCubic.discr < 0 ∨ p₂.coupling ≤ 0) :
    p₂.criticalImpactParam < p₁.criticalImpactParam ∧
      p₂.theoShadowDiameter < p₁.theoShadowDiameter ∧
      p₂.theoShadowRatio < p₁.theoShadowRatio := by
  have hrp₁ := p₁.three_halves_mass_lt_photonSphereRadius
  have hV_lt := (lapseB_lt_of_coupling_lt hM hΔ hΔ_pos hα hrp₁).2
  have h5_lt := outerRedshiftRadius_lt_photonSphereRadius_of_coupling_lt hM hΔ hΔ_pos hα hregB₂
  have hmono₂ : StrictMonoOn p₂.nullEffectivePotential
      (Set.Icc p₂.outerRedshiftRadius p₂.photonSphereRadius) :=
    hregP₂.elim
      (fun h ↦ p₂.strictMonoOn_nullEffectivePotential_of_discr_neg h p₂.outerRedshiftRadius_pos)
      (fun h ↦ p₂.strictMonoOn_nullEffectivePotential_of_coupling_nonpos h
        p₂.outerRedshiftRadius_pos p₂.lapseB_outerRedshiftRadius_eq_zero
        fun _ hr ↦ p₂.lapseB_pos_of_gt_outerRedshiftRadius hr)
  have hV_le : p₂.nullEffectivePotential p₁.photonSphereRadius ≤
      p₂.nullEffectivePotential p₂.photonSphereRadius :=
    p₂.nullEffectivePotential_le_photonSphere hmono₂ h5_lt.le
  have hV_strict : p₁.nullEffectivePotential p₁.photonSphereRadius <
      p₂.nullEffectivePotential p₂.photonSphereRadius := hV_lt.trans_le hV_le
  have hbp : p₂.criticalImpactParam < p₁.criticalImpactParam := by
    rw [p₁.criticalImpactParam_eq_inv_sqrt_nullEffectivePotential,
      p₂.criticalImpactParam_eq_inv_sqrt_nullEffectivePotential]
    exact one_div_lt_one_div_of_lt
      (Real.sqrt_pos.mpr p₁.nullEffectivePotential_photonSphereRadius_pos)
      (Real.sqrt_lt_sqrt p₁.nullEffectivePotential_photonSphereRadius_pos.le hV_strict)
  refine ⟨hbp, ?_, ?_⟩
  · rw [p₁.theoShadowDiameter_apply, p₂.theoShadowDiameter_apply]; linarith
  · rw [p₁.theoShadowRatio_apply, p₂.theoShadowRatio_apply, p₁.theoShadowDiameter_apply,
      p₂.theoShadowDiameter_apply, ← hM]
    exact div_lt_div_of_pos_right (by linarith) p₁.mass_pos

/-- Unconditional strict anti-monotonicity of shadow diameter in `α` whenever `8 / 45 < δ` and
`0 < Δ` (automatically covering the entire EHT observational domain `δ ≳ 0.5`). -/
theorem theoShadowRatio_strictAnti_coupling_of_delta_gt {p₁ p₂ : MonopoleBHParams}
    (hδ : 8 / 45 < p₁.delta) (hM : p₁.mass = p₂.mass) (hΔ : p₁.deficit = p₂.deficit)
    (hΔ_pos : 0 < p₁.deficit) (hα : p₁.coupling < p₂.coupling) :
    p₂.theoShadowRatio < p₁.theoShadowRatio := by
  have hδ₂ : 8 / 45 < p₂.delta := by rw [p₂.delta_apply, ← hΔ, ← p₁.delta_apply]; exact hδ
  have hΔ₂_pos : 0 < p₂.deficit := hΔ ▸ hΔ_pos
  have hregP₂ : p₂.photonCubic.discr < 0 ∨ p₂.coupling ≤ 0 := by
    by_cases hc : p₂.coupling ≤ 0
    · exact Or.inr hc
    · exact Or.inl (p₂.photonCubic_discr_neg_of_delta_gt hδ₂ hΔ₂_pos (not_le.mp hc))
  have hregB₂ : p₂.redshiftCubic.discr < 0 ∨ p₂.coupling ≤ 0 := by
    by_cases hc : p₂.coupling ≤ 0
    · exact Or.inr hc
    · exact Or.inl (p₂.redshiftCubic_discr_neg_of_delta_gt (by linarith : 4 / 27 < p₂.delta)
        hΔ₂_pos (not_le.mp hc))
  exact (criticalImpactParam_lt_of_coupling_lt hM hΔ hΔ_pos hα hregP₂ hregB₂).2.2

/-- Benchmark exclusion: on `typicalMonopoleParams` (`M = 1`, `Δ = 0.3`, `δ = 0.7`, `α = 0.2`),
`16 < d_sh^theo / M < 16.2`, placing it outside both M87* and Sgr A* `2σ` EHT bands. -/
theorem typicalMonopoleParams_shadow_gt_bands :
    16 < typicalMonopoleParams.theoShadowRatio ∧
      typicalMonopoleParams.theoShadowRatio < 81 / 5 ∧
      typicalMonopoleParams.theoShadowRatio ∉ m87TwoSigmaBand ∧
      typicalMonopoleParams.theoShadowRatio ∉ sgrATwoSigmaBand := by
  have hsp := typicalMonopoleParams_photonSphere_spec
  have hsh : typicalMonopoleParams.theoShadowRatio =
      2 * typicalMonopoleParams.criticalImpactParam := by
    rw [theoShadowRatio_eq, typicalMonopoleParams_mass, div_one]
  rw [hsh]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · simp only [mem_m87TwoSigmaBand_iff, not_and, not_le]; exact fun _ ↦ by linarith
  · simp only [mem_sgrATwoSigmaBand_iff, not_and, not_le]; exact fun _ ↦ by linarith

/-- Asymptotic `δ → 1` theorem (Section 4): for any coupling amplitude bound `A > 0`, there exists
`δ₀ < 1` such that every monopole black hole with `δ₀ < δ` and `|α| ≤ A M^2` has shadow diameter
`d_sh^theo / M` inside both M87* and Sgr A* `1σ` EHT bands. -/
theorem exists_delta_lt_one_theoShadowRatio_mem_ehtBands {A : ℝ} (hA : 0 < A) :
    ∃ δ₀ < (1 : ℝ), 0 < δ₀ ∧ ∀ p : MonopoleBHParams,
      δ₀ < p.delta → |p.coupling| ≤ A * p.mass ^ 2 →
      p.theoShadowRatio ∈ m87OneSigmaBand ∧ p.theoShadowRatio ∈ sgrAOneSigmaBand := by
  refine ⟨max (999 / 1000 : ℝ) (1 - 1 / (1000 * A)), max_lt (by norm_num) (by
    rw [sub_lt_self_iff]; positivity), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro p hδ hα
  have hδ_hi : 999 / 1000 < p.delta := (le_max_left _ _).trans_lt hδ
  have hδ_bnd : 1 - 1 / (1000 * A) < p.delta := (le_max_right _ _).trans_lt hδ
  have hk_abs : |p.coupling * p.deficit| ≤ p.mass ^ 2 / 1000 := by
    have hdef_lt : p.deficit < 1 / (1000 * A) := by rw [← p.one_sub_delta]; linarith
    calc |p.coupling * p.deficit|
        = |p.coupling| * p.deficit := by rw [abs_mul, abs_of_nonneg p.deficit_nonneg]
      _ ≤ (A * p.mass ^ 2) * (1 / (1000 * A)) :=
          mul_le_mul hα hdef_lt.le p.deficit_nonneg (by positivity)
      _ = p.mass ^ 2 / 1000 := by field_simp [hA.ne']
  obtain ⟨hk_lo, hk_hi⟩ := abs_le.mp hk_abs
  set M := p.mass; have hM : 0 < M := p.mass_pos
  have hrp_lo : 297 / 100 * M < p.photonSphereRadius := by
    refine p.lt_photonSphereRadius_of_photonCubic_eval_neg ?_
    rw [p.photonCubic_toPoly_eval, p.schwarzschildRadius_apply]
    have hid : 2 * p.delta * (297 / 100 * M) ^ 3 - 3 * (2 * M) * (297 / 100 * M) ^ 2 +
        80 * p.coupling * p.deficit * (297 / 100 * M) -
        75 * p.coupling * p.deficit * (2 * M) =
        M ^ 3 * (2 * p.delta * (297 / 100) ^ 3 - 6 * (297 / 100) ^ 2) +
          (p.coupling * p.deficit) * M * (80 * (297 / 100) - 150) := by ring
    rw [hid]
    have h1 : 2 * p.delta * (297 / 100 : ℝ) ^ 3 - 6 * (297 / 100) ^ 2 ≤
        2 * (297 / 100 : ℝ) ^ 3 - 6 * (297 / 100) ^ 2 := by linarith [p.delta_le_one]
    have h2 : M ^ 3 * (2 * p.delta * (297 / 100) ^ 3 - 6 * (297 / 100) ^ 2) ≤
        M ^ 3 * (2 * (297 / 100) ^ 3 - 6 * (297 / 100) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hM.le 3)
    have h3 : (p.coupling * p.deficit) * M * (80 * (297 / 100) - 150) ≤
        (M ^ 2 / 1000) * M * (80 * (297 / 100) - 150) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_hi hM.le) (by norm_num)
    have hsum : M ^ 3 * (2 * (297 / 100 : ℝ) ^ 3 - 6 * (297 / 100) ^ 2) +
        (M ^ 2 / 1000) * M * (80 * (297 / 100) - 150) = M ^ 3 * (-441654 / 1000000) := by ring
    have hneg : M ^ 3 * (-441654 / 1000000 : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hM 3) (by norm_num)
    linarith
  have heval_pos : ∀ r : ℝ, 303 / 100 * M ≤ r → 0 < p.photonCubic.toPoly.eval r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hr3 : 3 * M < r := by linarith
    rw [p.photonCubic_toPoly_eval, p.schwarzschildRadius_apply]
    have hdr : 1 / 20 * M < 2 * p.delta * r - 6 * M := by
      have hδr : 1998 / 1000 * r < 2 * p.delta * r :=
        mul_lt_mul_of_pos_right (by linarith) hr0
      linarith
    have h1 : (150 / 1000 : ℝ) * M ^ 2 * r < r ^ 2 * (2 * p.delta * r - 6 * M) := by
      have hsq : 3 * M * r < r ^ 2 := by
        rw [sq]; exact mul_lt_mul_of_pos_right hr3 hr0
      calc (150 / 1000 : ℝ) * M ^ 2 * r = (3 * M * r) * (1 / 20 * M) := by ring
        _ < r ^ 2 * (1 / 20 * M) := mul_lt_mul_of_pos_right hsq (by positivity)
        _ < r ^ 2 * (2 * p.delta * r - 6 * M) := mul_lt_mul_of_pos_left hdr (sq_pos_of_pos hr0)
    have h2 : -(130 / 1000 : ℝ) * M ^ 2 * r <
        80 * (p.coupling * p.deficit) * r - 150 * (p.coupling * p.deficit) * M := by
      have ha : -(80 / 1000 : ℝ) * M ^ 2 * r ≤ 80 * (p.coupling * p.deficit) * r := by
        have h' := mul_le_mul_of_nonneg_right hk_lo (mul_nonneg (by norm_num) hr0.le : 0 ≤ 80 * r)
        linarith
      have hb : -(50 / 1000 : ℝ) * M ^ 2 * r < -150 * (p.coupling * p.deficit) * M := by
        have hm3 : -(150 / 1000 : ℝ) * M ^ 3 ≤ -150 * (p.coupling * p.deficit) * M := by
          have h' := mul_le_mul_of_nonneg_right (neg_le_neg hk_hi)
            (mul_nonneg (by norm_num) hM.le : 0 ≤ 150 * M)
          linarith
        have hmr : -(50 / 1000 : ℝ) * M ^ 2 * r < -(150 / 1000 : ℝ) * M ^ 3 := by
          have h' := mul_lt_mul_of_pos_left hr3
            (mul_pos (by norm_num : (0 : ℝ) < 50 / 1000) (sq_pos_of_pos hM))
          linarith
        exact hmr.trans_le hm3
      linarith
    have hsum : 2 * p.delta * r ^ 3 - 3 * (2 * M) * r ^ 2 +
        80 * p.coupling * p.deficit * r - 75 * p.coupling * p.deficit * (2 * M) =
        r ^ 2 * (2 * p.delta * r - 6 * M) +
          (80 * (p.coupling * p.deficit) * r - 150 * (p.coupling * p.deficit) * M) := by ring
    have hMr : 0 < M ^ 2 * r := mul_pos (sq_pos_of_pos hM) hr0
    rw [hsum]; linarith
  have hrp_hi : p.photonSphereRadius < 303 / 100 * M := by
    by_contra! hle
    exact (heval_pos p.photonSphereRadius hle).ne' p.photonCubic_eval_photonSphereRadius
  set t : ℝ := p.photonSphereRadius / M
  have ht_lo : (297 / 100 : ℝ) < t := (lt_div_iff₀ hM).mpr hrp_lo
  have ht_hi : t < (303 / 100 : ℝ) := (div_lt_iff₀ hM).mpr hrp_hi
  have ht_pos : 0 < t := by linarith
  have hB_eq : p.lapseB p.photonSphereRadius =
      p.delta - 2 / t + 10 * (p.coupling * p.deficit / M ^ 2) * (2 * t - 3) / t ^ 3 := by
    rw [p.lapseB_apply, p.schwarzschildRadius_apply]
    have hrp_eq : p.photonSphereRadius = t * M := (div_eq_iff hM.ne').mp rfl
    rw [hrp_eq]; field_simp [hM.ne', ht_pos.ne']; ring
  set η : ℝ := p.coupling * p.deficit / M ^ 2
  have hη_abs : |η| ≤ 1 / 1000 := by
    dsimp only [η]; rw [abs_div, abs_of_pos (sq_pos_of_pos hM)]
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr (by linarith)
  have hη_num : |10 * η * (2 * t - 3)| ≤ 31 / 1000 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by linarith : 0 < 2 * t - 3)]
    calc 10 * |η| * (2 * t - 3) ≤ 10 * (1 / 1000) * (306 / 100) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hη_abs (by norm_num)) (by linarith)
            (by linarith) (by norm_num)
      _ ≤ 31 / 1000 := by norm_num
  obtain ⟨hη_lo, hη_hi⟩ := abs_le.mp hη_num
  have ht3 : (297 / 100 : ℝ) ^ 3 < t ^ 3 :=
    pow_lt_pow_left₀ ht_lo (by norm_num) (by norm_num)
  have hB_lo : (63 / 200 : ℝ) < p.lapseB p.photonSphereRadius := by
    rw [hB_eq]
    have h2t : 2 / t < 200 / 297 := (div_lt_iff₀ ht_pos).mpr (by linarith)
    have hη_div : -(31 / 1000 : ℝ) / (297 / 100) ^ 3 < 10 * η * (2 * t - 3) / t ^ 3 := by
      have h1 : -(31 / 1000 : ℝ) / t ^ 3 ≤ 10 * η * (2 * t - 3) / t ^ 3 :=
        div_le_div_of_nonneg_right hη_lo (pow_nonneg ht_pos.le 3)
      have h2 : -(31 / 1000 : ℝ) / (297 / 100) ^ 3 < -(31 / 1000 : ℝ) / t ^ 3 := by
        rw [neg_div, neg_div, neg_lt_neg_iff]
        exact div_lt_div_of_pos_left (by norm_num) (by positivity) ht3
      exact h2.trans_le h1
    linarith [hδ_hi]
  have hB_hi : p.lapseB p.photonSphereRadius < (7 / 20 : ℝ) := by
    rw [hB_eq]
    have h2t : (200 / 303 : ℝ) < 2 / t := (lt_div_iff₀ ht_pos).mpr (by linarith)
    have hη_div : 10 * η * (2 * t - 3) / t ^ 3 < (31 / 1000 : ℝ) / (297 / 100) ^ 3 := by
      have h1 : 10 * η * (2 * t - 3) / t ^ 3 ≤ (31 / 1000 : ℝ) / t ^ 3 :=
        div_le_div_of_nonneg_right hη_hi (pow_nonneg ht_pos.le 3)
      have h2 : (31 / 1000 : ℝ) / t ^ 3 < (31 / 1000 : ℝ) / (297 / 100) ^ 3 :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) ht3
      exact h1.trans_lt h2
    linarith [p.delta_le_one]
  have hsq : p.theoShadowRatio ^ 2 = 4 * t ^ 2 / p.lapseB p.photonSphereRadius := by
    rw [p.theoShadowRatio_eq_div_sqrt_lapseB, div_pow, mul_pow,
      Real.sq_sqrt p.lapseB_photonSphereRadius_pos.le]
    dsimp only [t]; ring
  have hB_pos := p.lapseB_photonSphereRadius_pos
  have hsq_lo : (361 / 4 : ℝ) < p.theoShadowRatio ^ 2 := by
    have ht2 : (297 / 100 : ℝ) ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht_lo (by norm_num) (by norm_num)
    rw [hsq, lt_div_iff₀ hB_pos]
    calc (361 / 4 : ℝ) * p.lapseB p.photonSphereRadius < (361 / 4 : ℝ) * (7 / 20) :=
          mul_lt_mul_of_pos_left hB_hi (by norm_num)
      _ < 4 * (297 / 100 : ℝ) ^ 2 := by norm_num
      _ < 4 * t ^ 2 := mul_lt_mul_of_pos_left ht2 (by norm_num)
  have hsq_hi : p.theoShadowRatio ^ 2 < (11881 / 100 : ℝ) := by
    have ht2 : t ^ 2 < (303 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ ht_hi ht_pos.le (by norm_num)
    rw [hsq, div_lt_iff₀ hB_pos]
    calc 4 * t ^ 2 < 4 * (303 / 100 : ℝ) ^ 2 := mul_lt_mul_of_pos_left ht2 (by norm_num)
      _ < (11881 / 100 : ℝ) * (63 / 200) := by norm_num
      _ < (11881 / 100 : ℝ) * p.lapseB p.photonSphereRadius :=
          mul_lt_mul_of_pos_left hB_lo (by norm_num)
  have hpos := p.theoShadowRatio_pos
  have h_lo_19 : (19 / 2 : ℝ) < p.theoShadowRatio :=
    lt_of_pow_lt_pow_left₀ 2 hpos.le (by linarith : (19 / 2 : ℝ) ^ 2 < p.theoShadowRatio ^ 2)
  have h_hi_109 : p.theoShadowRatio < (109 / 10 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      (by linarith : p.theoShadowRatio ^ 2 < (109 / 10 : ℝ) ^ 2)
  rw [mem_m87OneSigmaBand_iff, mem_sgrAOneSigmaBand_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Non-vacuity witness for the `δ → 1` regime: for arbitrary mass `M > 0` and arbitrary coupling
`α : ℝ` (positive or negative), there exists a genuine monopole deficit `Δ ∈ (0, 1)` such that
the black hole satisfies both M87* and Sgr A* `1σ` EHT bounds. -/
theorem exists_monopoleParams_arbitrary_coupling_mem_ehtBands {M : ℝ} (hM : 0 < M) (α : ℝ) :
    ∃ p : MonopoleBHParams, p.mass = M ∧ p.coupling = α ∧ 0 < p.deficit ∧
      p.theoShadowRatio ∈ m87OneSigmaBand ∧ p.theoShadowRatio ∈ sgrAOneSigmaBand := by
  let A : ℝ := |α| / M ^ 2 + 1
  have hA : 0 < A := by positivity
  obtain ⟨δ₀, hδ₀_lt, _, hmem⟩ := exists_delta_lt_one_theoShadowRatio_mem_ehtBands hA
  let δ : ℝ := (max δ₀ 0 + 1) / 2
  have hδ_gt : δ₀ < δ := by dsimp only [δ]; linarith [le_max_left δ₀ 0, le_max_right δ₀ 0]
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [le_max_right δ₀ 0]
  have hδ_lt : δ < 1 := by dsimp only [δ]; linarith [max_lt hδ₀_lt zero_lt_one]
  refine ⟨⟨M, 1 - δ, α, hM, sub_nonneg.mpr hδ_lt.le, by linarith⟩, rfl, rfl,
    sub_pos.mpr hδ_lt, ?_⟩
  refine hmem _ (by simp only [delta_apply]; linarith) ?_
  have h1 : |α| / M ^ 2 ≤ A := by dsimp only [A]; linarith
  exact (div_le_iff₀ (sq_pos_of_pos hM)).mp h1

end MonopoleBHParams

end

end Papers.arxiv_2409_17031

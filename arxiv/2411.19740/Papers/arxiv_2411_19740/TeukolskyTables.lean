module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v1), https://arxiv.org/abs/2411.19740v1, DOI:
   https://doi.org/10.1007/s10714-025-03364-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SpinTeukolsky.RadialSeparation
public import Papers.arxiv_2411_19740.ConfluentHeun
public import Papers.arxiv_2411_19740.KerrGeometry
public import Papers.arxiv_2411_19740.KerrTeukolsky

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Boyer–Lindquist Characteristic Exponents and Confluent Heun Tables 1 and 2

This module formalizes the second half of Section 3.2 of Minucci and Panosso Macedo (2024,
`arXiv:2411.19740v1`, `HypHeunC.tex` `L587–L807`), covering:
- The Boyer–Lindquist characteristic exponents `ϱ_{C_f}, ϱ_{C_p}, ϱ_{H_p}, ϱ_{H_f}, ς^±, η^±`
  and boundary mode classes `in`, `out`, `up`, `down`.
- The eight homotopic transformations `(μ_c^±, μ_h^±, ν^±)` on `z(r) = (r - r_c) / (r_h - r_c)`.
- Exact verification of all eight rows of Table 1 (`table1CanonicalCoeffs`) and Table 2
  (`table2CharExps`).

## Main declarations

* `Papers.arxiv_2411_19740.kerr_complex_rates_setup`,
  `Papers.arxiv_2411_19740.blRhoCf`, `Papers.arxiv_2411_19740.blRhoCp`,
  `Papers.arxiv_2411_19740.blRhoHp`, `Papers.arxiv_2411_19740.blRhoHf`,
  `Papers.arxiv_2411_19740.blSigmaExp`, `Papers.arxiv_2411_19740.blEtaExp`,
  `Papers.arxiv_2411_19740.IsBLInMode`, `Papers.arxiv_2411_19740.IsBLOutMode`,
  `Papers.arxiv_2411_19740.IsBLUpMode`, `Papers.arxiv_2411_19740.IsBLDownMode`,
  `Papers.arxiv_2411_19740.blCharExps_eq_generic`.
* `Papers.arxiv_2411_19740.HeunConfig`, `Papers.arxiv_2411_19740.heunZOfR`,
  `Papers.arxiv_2411_19740.heunMuC`, `Papers.arxiv_2411_19740.heunMuH`,
  `Papers.arxiv_2411_19740.heunNu`, `Papers.arxiv_2411_19740.table1CanonicalCoeffs`,
  `Papers.arxiv_2411_19740.teukolskyCanonical_eq_table1`,
  `Papers.arxiv_2411_19740.table2CharExps`,
  `Papers.arxiv_2411_19740.teukolskyCharExps_eq_table2`,
  `Papers.arxiv_2411_19740.kerrTeukolsky_nonvacuity_witness`.

## Source correspondence

* `HypHeunC.tex` Section 3.2 (`L587–L807`):
  - `eq:BL_coeff_C`–`eq:R_in_and_out_BL` (`L590–L612`): `blRhoCf`–`blEtaExp`,
    `IsBLInMode`–`IsBLDownMode`, `blCharExps_eq_generic`.
  - `eq:z_of_r_BH`–`eq:nu`, Table 1 (`L698–L769`) & Table 2 (`L730–L804`):
    `HeunConfig`, `heunZOfR`, `heunMuC`, `heunMuH`, `heunNu`, `table1CanonicalCoeffs`,
    `teukolskyCanonical_eq_table1`, `table2CharExps`, `teukolskyCharExps_eq_table2`.
-/

public section

namespace Papers.arxiv_2411_19740

open PaperLib.SpinTeukolsky

/-! ### Complexified Sub-Extremal Rate Identities -/

/-- Complexified Kerr horizon, angular-velocity, and surface-gravity identities in terms of
`(r_h, κ)` when `0 < M`, `|a| < M`, and `a ≠ 0`. -/
theorem kerr_complex_rates_setup {M a : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0) :
    let rh := outerHorizonRadius M a
    let κ := kerrSpinRatio M a
    (rh : ℂ) ≠ 0 ∧ (κ : ℂ) ≠ 0 ∧ (1 - (κ : ℂ) ^ 2 ≠ 0) ∧ (1 + (κ : ℂ) ^ 2 ≠ 0) ∧
      ((a : ℂ) = κ * rh) ∧ (2 * (M : ℂ) = rh * (1 + κ ^ 2)) ∧
      ((innerHorizonRadius M a : ℂ) = rh * κ ^ 2) ∧
      ((innerAngularVelocity M a : ℂ) = 1 / ((rh : ℂ) * κ * (1 + κ ^ 2))) ∧
      ((horizonAngularVelocity M a : ℂ) = (κ : ℂ) / (rh * (1 + κ ^ 2))) ∧
      ((innerSurfaceGravity M a : ℂ) = -(1 - (κ : ℂ) ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2))) ∧
      ((outerSurfaceGravity M a : ℂ) =
        (1 - (κ : ℂ) ^ 2) / (2 * rh * (1 + κ ^ 2))) := by
  intro rh κ
  obtain ⟨hrh0, h1κ, hκ2, ha_eq, h2M, hrc_eq⟩ := kerr_complex_κ_setup hM ha
  have hκ0 : (κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero ha0 (outerHorizonRadius_pos hM a).ne')
  refine ⟨hrh0, hκ0, h1κ, hκ2, ha_eq, h2M, hrc_eq, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast innerAngularVelocity_eq_kappa hM ha ha0
  · exact_mod_cast horizonAngularVelocity_eq_kappa hM ha
  · exact_mod_cast (innerSurfaceGravity_eq_kappa hM ha ha0).2
  · exact_mod_cast (outerSurfaceGravity_eq_kappa hM ha).2

/-! ### Characteristic Exponents in Boyer–Lindquist Coordinates -/

/-- Boyer–Lindquist characteristic exponent `ϱ_{C_f} = -i ω/(2 κ_c) + i m Ω_c/(2 κ_c) - s`
(`eq:BL_coeff_C`, `L590`). -/
noncomputable def blRhoCf (M a s m : ℝ) (ω : ℂ) : ℂ :=
  -Complex.I * ω / (2 * (innerSurfaceGravity M a : ℂ)) +
    Complex.I * m * (innerAngularVelocity M a : ℂ) / (2 * (innerSurfaceGravity M a : ℂ)) - s

/-- Boyer–Lindquist characteristic exponent `ϱ_{C_p} = i ω/(2 κ_c) - i m Ω_c/(2 κ_c)`
(`eq:BL_coeff_C`, `L590`). -/
noncomputable def blRhoCp (M a m : ℝ) (ω : ℂ) : ℂ :=
  Complex.I * ω / (2 * (innerSurfaceGravity M a : ℂ)) -
    Complex.I * m * (innerAngularVelocity M a : ℂ) / (2 * (innerSurfaceGravity M a : ℂ))

/-- Boyer–Lindquist characteristic exponent `ϱ_{H_p} = i ω/(2 κ_h) - i m Ω_h/(2 κ_h)`
(`eq:BL_coeff_H`, `L592`). -/
noncomputable def blRhoHp (M a m : ℝ) (ω : ℂ) : ℂ :=
  Complex.I * ω / (2 * (outerSurfaceGravity M a : ℂ)) -
    Complex.I * m * (horizonAngularVelocity M a : ℂ) /
      (2 * (outerSurfaceGravity M a : ℂ))

/-- Boyer–Lindquist characteristic exponent `ϱ_{H_f} = -i ω/(2 κ_h) + i m Ω_h/(2 κ_h) - s`
(`eq:BL_coeff_H`, `L592`). -/
noncomputable def blRhoHf (M a s m : ℝ) (ω : ℂ) : ℂ :=
  -Complex.I * ω / (2 * (outerSurfaceGravity M a : ℂ)) +
    Complex.I * m * (horizonAngularVelocity M a : ℂ) /
      (2 * (outerSurfaceGravity M a : ℂ)) - s

/-- Boyer–Lindquist asymptotic exponential rate `ς^± = ± i ω` (`eq:BL_coeff_infty`, `L594`). -/
noncomputable def blSigmaExp (ω : ℂ) (sgn : Bool) : ℂ := signVal sgn * Complex.I * ω

/-- Boyer–Lindquist asymptotic algebraic exponent `η^+ = 1 - 2 M ω i + 2 s`, `η^- = 1 + 2 M ω i`
(`eq:BL_coeff_infty`, `L594`). -/
noncomputable def blEtaExp (M s : ℝ) (ω : ℂ) (sgn : Bool) : ℂ :=
  if sgn then 1 - 2 * (M : ℂ) * ω * Complex.I + 2 * s else 1 + 2 * (M : ℂ) * ω * Complex.I

@[simp, grind =] theorem blRhoCf_apply (M a s m : ℝ) (ω : ℂ) :
    blRhoCf M a s m ω = -Complex.I * ω / (2 * (innerSurfaceGravity M a : ℂ)) +
      Complex.I * m * (innerAngularVelocity M a : ℂ) / (2 * (innerSurfaceGravity M a : ℂ)) - s := by
  unfold blRhoCf; rfl
@[simp, grind =] theorem blRhoCp_apply (M a m : ℝ) (ω : ℂ) :
    blRhoCp M a m ω = Complex.I * ω / (2 * (innerSurfaceGravity M a : ℂ)) -
      Complex.I * m * (innerAngularVelocity M a : ℂ) / (2 * (innerSurfaceGravity M a : ℂ)) := by
  unfold blRhoCp; rfl
@[simp, grind =] theorem blRhoHp_apply (M a m : ℝ) (ω : ℂ) :
    blRhoHp M a m ω = Complex.I * ω / (2 * (outerSurfaceGravity M a : ℂ)) -
      Complex.I * m * (horizonAngularVelocity M a : ℂ) /
        (2 * (outerSurfaceGravity M a : ℂ)) := by
  unfold blRhoHp; rfl
@[simp, grind =] theorem blRhoHf_apply (M a s m : ℝ) (ω : ℂ) :
    blRhoHf M a s m ω = -Complex.I * ω / (2 * (outerSurfaceGravity M a : ℂ)) +
      Complex.I * m * (horizonAngularVelocity M a : ℂ) /
        (2 * (outerSurfaceGravity M a : ℂ)) - s := by
  unfold blRhoHf; rfl
@[simp, grind =] theorem blSigmaExp_true (ω : ℂ) : blSigmaExp ω true = Complex.I * ω := by
  unfold blSigmaExp; simp only [signVal_true, one_mul]
@[simp, grind =] theorem blSigmaExp_false (ω : ℂ) : blSigmaExp ω false = -(Complex.I * ω) := by
  unfold blSigmaExp; simp only [signVal_false]; ring
@[simp, grind =] theorem blEtaExp_true (M s : ℝ) (ω : ℂ) :
    blEtaExp M s ω true = 1 - 2 * (M : ℂ) * ω * Complex.I + 2 * s := by
  unfold blEtaExp; rfl
@[simp, grind =] theorem blEtaExp_false (M s : ℝ) (ω : ℂ) :
    blEtaExp M s ω false = 1 + 2 * (M : ℂ) * ω * Complex.I := by
  unfold blEtaExp; rfl

/-- Boundary mode classifications (`in`, `out`, `up`, `down`, `eq:R_in_and_out_BL`, `L612`) via
vanishing of the asymptotic amplitude tuple `(K_{H_p}, K_{H_f}, K_{∞^-}, K_{∞^+})`. -/
def IsBLInMode (kHp _kHf _kInfM _kInfP : ℂ) : Prop := kHp = 0
/-- Outgoing-horizon mode (`K_{H_f} = 0`). -/
def IsBLOutMode (_kHp kHf _kInfM _kInfP : ℂ) : Prop := kHf = 0
/-- Upgoing-infinity mode (`K_{∞^-} = 0`). -/
def IsBLUpMode (_kHp _kHf kInfM _kInfP : ℂ) : Prop := kInfM = 0
/-- Downgoing-infinity mode (`K_{∞^+} = 0`). -/
def IsBLDownMode (_kHp _kHf _kInfM kInfP : ℂ) : Prop := kInfP = 0

@[simp, grind =] theorem isBLInMode_iff (a b c d : ℂ) : IsBLInMode a b c d ↔ a = 0 := by
  unfold IsBLInMode; exact Iff.rfl
@[simp, grind =] theorem isBLOutMode_iff (a b c d : ℂ) : IsBLOutMode a b c d ↔ b = 0 := by
  unfold IsBLOutMode; exact Iff.rfl
@[simp, grind =] theorem isBLUpMode_iff (a b c d : ℂ) : IsBLUpMode a b c d ↔ c = 0 := by
  unfold IsBLUpMode; exact Iff.rfl
@[simp, grind =] theorem isBLDownMode_iff (a b c d : ℂ) : IsBLDownMode a b c d ↔ d = 0 := by
  unfold IsBLDownMode; exact Iff.rfl

private lemma bl_rB_sq_alg {κ rh s m ω Omc κc : ℂ}
    (hrh0 : rh ≠ 0) (hκ0 : κ ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (hoc : Omc = 1 / (rh * κ * (1 + κ ^ 2)))
    (hkc : κc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2))) :
    (s / 2 + Complex.I * (ω - m * Omc) / (2 * κc)) ^ 2 =
      ((1 - (1 + s)) / 2) ^ 2 -
        (m ^ 2 * κ ^ 2 / (1 - κ ^ 2) ^ 2 -
          2 * rh * ω * m * κ ^ 3 * (1 + κ ^ 2) / (1 - κ ^ 2) ^ 2 +
          (rh * ω * κ ^ 2 * (1 + κ ^ 2) / (1 - κ ^ 2)) ^ 2 -
          (Complex.I * s / (1 - κ ^ 2)) * (m * κ - rh * ω * κ ^ 2 * (1 + κ ^ 2))) := by
  rw [hoc, hkc]
  field_simp [hrh0, hκ0, h1κ, hκ2]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma bl_rB1_sq_alg {κ rh s m ω Omh κh : ℂ}
    (hrh0 : rh ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (hoh : Omh = κ / (rh * (1 + κ ^ 2)))
    (hkh : κh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2))) :
    (s / 2 + Complex.I * (ω - m * Omh) / (2 * κh)) ^ 2 =
      ((1 - (1 + s)) / 2) ^ 2 -
        (m ^ 2 * κ ^ 2 / (1 - κ ^ 2) ^ 2 -
          2 * rh * ω * m * κ * (1 + κ ^ 2) / (1 - κ ^ 2) ^ 2 +
          (rh * ω * (1 + κ ^ 2) / (1 - κ ^ 2)) ^ 2 +
          (Complex.I * s / (1 - κ ^ 2)) * (m * κ - rh * ω * (1 + κ ^ 2))) := by
  rw [hoh, hkh]
  field_simp [hrh0, h1κ, hκ2]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma bl_eta_alg {κ rh s m ω Alm : ℂ}
    (hrh0 : rh ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hω : ω ≠ 0) :
    (1 + s + (1 + s)) / 2 +
        (1 / (rh * (1 - κ ^ 2)) *
            (Alm - 2 * Complex.I * s * κ ^ 2 * rh * ω +
              (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
              (1 + 4 * κ ^ 2 + 5 * κ ^ 4 - 2 * κ ^ 6) *
                (κ ^ 2 * rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2)) +
          -1 / (rh * (1 - κ ^ 2)) *
            (Alm - 2 * Complex.I * s * rh * ω +
              (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
              (-2 + 5 * κ ^ 2 + 4 * κ ^ 4 + κ ^ 6) *
                (rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2))) /
          (2 * Complex.I * ω) =
      1 - 2 * (rh * (1 + κ ^ 2) / 2) * ω * Complex.I + 2 * s := by
  field_simp [hrh0, h1κ, hω, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exact match between the Boyer–Lindquist characteristic exponents (`eq:BL_coeff_C`–
`eq:BL_coeff_infty`, `L590–L594`) and the generic CHE exponent formulas (`rhoExp`, `sigmaExp`,
`etaExp`) for `teukolskyCheCoeffs`. -/
theorem blCharExps_eq_generic {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    {ω Alm : ℂ} (hω : ω ≠ 0) :
    let rh := outerHorizonRadius M a
    let κ := kerrSpinRatio M a
    let p := teukolskyCheCoeffs rh κ s m ω Alm
    let rB0 : ℂ := s / 2 + Complex.I * (ω - m * innerAngularVelocity M a) /
      (2 * innerSurfaceGravity M a)
    let rB1 : ℂ := s / 2 + Complex.I * (ω - m * horizonAngularVelocity M a) /
      (2 * outerSurfaceGravity M a)
    let rE : ℂ := 2 * Complex.I * ω
    (rB0 ^ 2 = ((1 - p.A₀) / 2) ^ 2 - p.B₀ ∧
      rB1 ^ 2 = ((1 - p.A₁) / 2) ^ 2 - p.B₁ ∧
      rE ^ 2 = p.E ^ 2 - 4 * p.D) ∧
      (rhoExp p.A₀ rB0 true = blRhoCp M a m ω ∧
        rhoExp p.A₀ rB0 false = blRhoCf M a s m ω ∧
        rhoExp p.A₁ rB1 true = blRhoHp M a m ω ∧
        rhoExp p.A₁ rB1 false = blRhoHf M a s m ω ∧
        sigmaExp p.E rE true = blSigmaExp ω true ∧
        sigmaExp p.E rE false = blSigmaExp ω false ∧
        etaExp p rE true = blEtaExp M s ω true ∧
        etaExp p rE false = blEtaExp M s ω false) := by
  intro rh κ p rB0 rB1 rE
  obtain ⟨hrh0, hκ0, h1κ, hκ2, _, h2M, _, hocC, hohC, hkcC, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  have hrB0 : rB0 ^ 2 = ((1 - p.A₀) / 2) ^ 2 - p.B₀ := by
    simpa only [rB0, p, teukolskyCheCoeffs_A₀, teukolskyCheCoeffs_B₀, teukolskyCheB_false]
      using bl_rB_sq_alg hrh0 hκ0 h1κ hκ2 hocC hkcC
  have hrB1 : rB1 ^ 2 = ((1 - p.A₁) / 2) ^ 2 - p.B₁ := by
    simpa only [rB1, p, teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_B₁, teukolskyCheB_true]
      using bl_rB1_sq_alg hrh0 h1κ hκ2 hohC hkhC
  have hrE : rE ^ 2 = p.E ^ 2 - 4 * p.D := by
    dsimp only [rE, p]
    simp only [teukolskyCheCoeffs_E, teukolskyCheCoeffs_D]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h_etaP : etaExp p rE true = blEtaExp M s ω true := by
    have hM_eq : (M : ℂ) = (rh : ℂ) * (1 + κ ^ 2) / 2 := by
      linear_combination (1 / 2 : ℂ) * h2M
    rw [etaExp_def, blEtaExp_true, hM_eq]
    simp only [p, rE, teukolskyCheCoeffs_A₀, teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_C₀,
      teukolskyCheCoeffs_C₁, teukolskyCheCoeffs_E, teukolskyCheC_false, teukolskyCheC_true,
      signVal_true, one_mul, zero_mul, zero_div, sub_zero]
    exact bl_eta_alg (s := (s : ℂ)) (m := (m : ℂ)) (ω := ω) (Alm := Alm) hrh0 h1κ hω
  have h_etaM : etaExp p rE false = blEtaExp M s ω false := by
    have hsum : etaExp p rE true + etaExp p rE false = 1 + (s : ℂ) + (1 + (s : ℂ)) := by
      rw [etaExp_def, etaExp_def, signVal_true, signVal_false]
      simp only [p, teukolskyCheCoeffs_A₀, teukolskyCheCoeffs_A₁]
      ring
    have hsum2 : blEtaExp M s ω true + blEtaExp M s ω false = 1 + (s : ℂ) + (1 + (s : ℂ)) := by
      simp only [blEtaExp_true, blEtaExp_false]
      ring
    linear_combination hsum - h_etaP - hsum2
  refine ⟨⟨hrB0, hrB1, hrE⟩, ?_, ?_, ?_, ?_, ?_, ?_, h_etaP, h_etaM⟩
  · simp only [rhoExp_def, blRhoCp_apply, rB0, p, teukolskyCheCoeffs_A₀, signVal_true, one_mul]
    ring
  · simp only [rhoExp_def, blRhoCf_apply, rB0, p, teukolskyCheCoeffs_A₀, signVal_false]
    ring
  · simp only [rhoExp_def, blRhoHp_apply, rB1, p, teukolskyCheCoeffs_A₁, signVal_true, one_mul]
    ring
  · simp only [rhoExp_def, blRhoHf_apply, rB1, p, teukolskyCheCoeffs_A₁, signVal_false]
    ring
  · simp only [sigmaExp_def, blSigmaExp_true, rE, p, teukolskyCheCoeffs_E, signVal_true, one_mul]
    ring
  · simp only [sigmaExp_def, blSigmaExp_false, rE, p, teukolskyCheCoeffs_E, signVal_false]
    ring

/-! ### Eight Homotopic Configurations, Table 1, and Table 2 -/

/-- The eight `(μ_c, μ_h, ν)` sign configurations mapping the radial Teukolsky ODE to the
canonical confluent Heun equation (Tables 1–3, `L748–L804`, `L1087–L1108`). -/
inductive HeunConfig : Type
  /-- Configuration `(--+)`: `μ_c^-, μ_h^-, ν^+` (outgoing Kerr coordinates). -/
  | mmp
  /-- Configuration `(++-)`: `μ_c^+, μ_h^+, ν^-` (ingoing Kerr coordinates). -/
  | ppm
  /-- Configuration `(---)`: `μ_c^-, μ_h^-, ν^-`. -/
  | mmm
  /-- Configuration `(+++)`: `μ_c^+, μ_h^+, ν^+`. -/
  | ppp
  /-- Configuration `(-++)`: `μ_c^-, μ_h^+, ν^+`. -/
  | mpp
  /-- Configuration `(+--)`: `μ_c^+, μ_h^-, ν^-`. -/
  | pmm
  /-- Configuration `(-+-)`: `μ_c^-, μ_h^+, ν^-`. -/
  | mpm
  /-- Configuration `(+-+)`: `μ_c^+, μ_h^-, ν^+`. -/
  | pmp
  deriving DecidableEq, Repr

/-- Boolean choice of `μ_c` superscript (`true` for `+`, `false` for `-`). -/
@[expose] def HeunConfig.isMuCPlus : HeunConfig → Bool
  | .ppm | .ppp | .pmm | .pmp => true
  | .mmp | .mmm | .mpp | .mpm => false

/-- Boolean choice of `μ_h` superscript (`true` for `+`, `false` for `-`). -/
@[expose] def HeunConfig.isMuHPlus : HeunConfig → Bool
  | .ppm | .ppp | .mpp | .mpm => true
  | .mmp | .mmm | .pmm | .pmp => false

/-- Boolean choice of `ν` superscript (`true` for `+`, `false` for `-`). -/
@[expose] def HeunConfig.isNuPlus : HeunConfig → Bool
  | .mmp | .ppp | .mpp | .pmp => true
  | .ppm | .mmm | .pmm | .mpm => false

/-- Radial affine map `z(r) = (r - r_c) / (r_h - r_c)` (`eq:z_of_r_BH`, `L698`). -/
noncomputable def heunZOfR (M a r : ℝ) : ℝ :=
  (r - innerHorizonRadius M a) /
    (outerHorizonRadius M a - innerHorizonRadius M a)

theorem heunZOfR_def (M a : ℝ) :
    heunZOfR M a = fun r ↦ (r - innerHorizonRadius M a) /
      (outerHorizonRadius M a - innerHorizonRadius M a) := by
  unfold heunZOfR; rfl

@[simp, grind =] theorem heunZOfR_apply (M a r : ℝ) :
    heunZOfR M a r = (r - innerHorizonRadius M a) /
      (outerHorizonRadius M a - innerHorizonRadius M a) := by
  unfold heunZOfR; rfl

/-- Homotopic exponent `μ_c^±` (`eq:mu_c`, `L709`). -/
noncomputable def heunMuC (M a s m : ℝ) (ω : ℂ) (plus : Bool) : ℂ :=
  if plus then -s - (Complex.I * ω - Complex.I * m * innerAngularVelocity M a) /
    (2 * (innerSurfaceGravity M a : ℂ))
  else (Complex.I * ω - Complex.I * m * innerAngularVelocity M a) /
    (2 * (innerSurfaceGravity M a : ℂ))

/-- Homotopic exponent `μ_h^±` (`eq:mu_h`, `L711`). -/
noncomputable def heunMuH (M a s m : ℝ) (ω : ℂ) (plus : Bool) : ℂ :=
  if plus then -s - (Complex.I * ω - Complex.I * m * horizonAngularVelocity M a) /
    (2 * (outerSurfaceGravity M a : ℂ))
  else (Complex.I * ω - Complex.I * m * horizonAngularVelocity M a) /
    (2 * (outerSurfaceGravity M a : ℂ))

/-- Homotopic exponential parameter `ν^± = ± i r_h ω (1 - κ^2)` (`eq:nu`, `L713`). -/
noncomputable def heunNu (rh κ : ℝ) (ω : ℂ) (plus : Bool) : ℂ :=
  signVal plus * Complex.I * rh * ω * (1 - (κ : ℂ) ^ 2)

@[simp, grind =] theorem heunMuC_true (M a s m : ℝ) (ω : ℂ) :
    heunMuC M a s m ω true = -s - (Complex.I * ω - Complex.I * m * innerAngularVelocity M a) /
      (2 * (innerSurfaceGravity M a : ℂ)) := by
  unfold heunMuC; rfl
@[simp, grind =] theorem heunMuC_false (M a s m : ℝ) (ω : ℂ) :
    heunMuC M a s m ω false = (Complex.I * ω - Complex.I * m * innerAngularVelocity M a) /
      (2 * (innerSurfaceGravity M a : ℂ)) := by
  unfold heunMuC; rfl
@[simp, grind =] theorem heunMuH_true (M a s m : ℝ) (ω : ℂ) :
    heunMuH M a s m ω true =
      -s - (Complex.I * ω - Complex.I * m * horizonAngularVelocity M a) /
        (2 * (outerSurfaceGravity M a : ℂ)) := by
  unfold heunMuH; rfl
@[simp, grind =] theorem heunMuH_false (M a s m : ℝ) (ω : ℂ) :
    heunMuH M a s m ω false =
      (Complex.I * ω - Complex.I * m * horizonAngularVelocity M a) /
        (2 * (outerSurfaceGravity M a : ℂ)) := by
  unfold heunMuH; rfl
@[simp, grind =] theorem heunNu_true (rh κ : ℝ) (ω : ℂ) :
    heunNu rh κ ω true = Complex.I * rh * ω * (1 - (κ : ℂ) ^ 2) := by
  unfold heunNu; simp only [signVal_true, one_mul]
@[simp, grind =] theorem heunNu_false (rh κ : ℝ) (ω : ℂ) :
    heunNu rh κ ω false = -(Complex.I * rh * ω * (1 - (κ : ℂ) ^ 2)) := by
  unfold heunNu; simp only [signVal_false]; ring

/-- Exact printed Table 1 canonical CHE coefficients `(γ, δ, ε, α)` (`L748–L769`) with accessory
parameter `q` from `(shomotopicCoeffs ...).C₀`. -/
noncomputable def table1CanonicalCoeffs (cfg : HeunConfig) (M a s m : ℝ) (ω Alm : ℂ) :
    CanonicalCheCoeffs :=
  let rh := outerHorizonRadius M a
  let κ := kerrSpinRatio M a
  let Omh : ℂ := (horizonAngularVelocity M a : ℂ)
  let Omc : ℂ := (innerAngularVelocity M a : ℂ)
  let kh : ℂ := (outerSurfaceGravity M a : ℂ)
  let kc : ℂ := (innerSurfaceGravity M a : ℂ)
  let γ := if cfg.isMuCPlus then 1 - Complex.I * (ω - m * Omc) / kc - s
    else 1 + Complex.I * (ω - m * Omc) / kc + s
  let δ := if cfg.isMuHPlus then 1 - Complex.I * (ω - m * Omh) / kh - s
    else 1 + Complex.I * (ω - m * Omh) / kh + s
  let ε := (if cfg.isNuPlus then 1 else -1) * (4 * Complex.I * kh * a * ω / Omh)
  let α := match cfg with
    | .mmp => 4 * a * ω * Complex.I * kh * (2 * s + 1) / Omh
    | .ppm => 4 * a * ω * Complex.I * kh * (2 * s - 1) / Omh
    | .mmm => 4 * a * kh * ω / (rh * Omh ^ 2) * (2 * a * ω - Complex.I * rh * Omh)
    | .ppp => 4 * a * kh * ω / (rh * Omh ^ 2) * (2 * a * ω + Complex.I * rh * Omh)
    | .mpp => -4 * a * ω * (m - (ω + Complex.I * kh * (s + 1)) / Omh)
    | .pmm => -4 * a * ω * (m - (ω + Complex.I * kh * (s - 1)) / Omh)
    | .mpm => 4 * a * ω * (m - (ω + Complex.I * kc * (s - 1)) / Omc)
    | .pmp => 4 * a * ω * (m - (ω + Complex.I * kc * (s + 1)) / Omc)
  let q := (shomotopicCoeffs (teukolskyCheCoeffs rh κ s m ω Alm)
    (heunMuC M a s m ω cfg.isMuCPlus) (heunMuH M a s m ω cfg.isMuHPlus)
    (heunNu rh κ ω cfg.isNuPlus)).C₀
  ⟨γ, δ, ε, α, q⟩

@[simp, grind =] theorem table1CanonicalCoeffs_q (cfg : HeunConfig) (M a s m : ℝ) (ω Alm : ℂ) :
    (table1CanonicalCoeffs cfg M a s m ω Alm).q =
      (shomotopicCoeffs (teukolskyCheCoeffs (outerHorizonRadius M a) (kerrSpinRatio M a)
        s m ω Alm) (heunMuC M a s m ω cfg.isMuCPlus) (heunMuH M a s m ω cfg.isMuHPlus)
        (heunNu (outerHorizonRadius M a) (kerrSpinRatio M a) ω cfg.isNuPlus)).C₀ := by
  unfold table1CanonicalCoeffs; rfl

@[simp, grind =] theorem table1CanonicalCoeffs_epsilon (cfg : HeunConfig) (M a s m : ℝ)
    (ω Alm : ℂ) :
    (table1CanonicalCoeffs cfg M a s m ω Alm).epsilon =
      (if cfg.isNuPlus then 1 else -1) *
        (4 * Complex.I * (outerSurfaceGravity M a : ℂ) * a * ω /
          (horizonAngularVelocity M a : ℂ)) := by
  unfold table1CanonicalCoeffs; rfl

private lemma table1_eps_alg {a rh κ Omh kh : ℂ}
    (hrh0 : rh ≠ 0) (hκ0 : κ ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (ha : a = κ * rh) (hoh : Omh = κ / (rh * (1 + κ ^ 2)))
    (hkh : kh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2))) :
    2 * (Complex.I * rh * (1 - κ ^ 2)) = 4 * Complex.I * kh * a / Omh := by
  rw [ha, hoh, hkh]; field_simp [hrh0, hκ0, hκ2]; ring

private lemma table1_alpha_sum_alg {rh κ s m ω Alm sumC : ℂ}
    (hrh0 : rh ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0)
    (h : sumC =
      (1 / (rh * (1 - κ ^ 2)) *
          (Alm - 2 * Complex.I * s * κ ^ 2 * rh * ω +
            (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
            (1 + 4 * κ ^ 2 + 5 * κ ^ 4 - 2 * κ ^ 6) *
              (κ ^ 2 * rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2)) +
        -1 / (rh * (1 - κ ^ 2)) *
          (Alm - 2 * Complex.I * s * rh * ω +
            (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
            (-2 + 5 * κ ^ 2 + 4 * κ ^ 4 + κ ^ 6) *
              (rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2))) *
        (rh - rh * κ ^ 2)) :
    sumC = (2 * Complex.I * s * ω + 2 * rh * (1 + κ ^ 2) * ω ^ 2) *
      rh * (1 - κ ^ 2) := by
  rw [h]; field_simp [hrh0, h1κ]; ring

private lemma table1_alpha_alg (cfg : HeunConfig) {a rh κ s m ω Omc Omh kc kh : ℂ}
    (hrh0 : rh ≠ 0) (hκ0 : κ ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (ha : a = κ * rh) (hoc : Omc = 1 / (rh * κ * (1 + κ ^ 2)))
    (hoh : Omh = κ / (rh * (1 + κ ^ 2)))
    (hkc : kc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)))
    (hkh : kh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2))) :
    (2 * Complex.I * s * ω + 2 * rh * (1 + κ ^ 2) * ω ^ 2) * rh * (1 - κ ^ 2) +
      ((if cfg.isNuPlus then (1 : ℂ) else -1) * Complex.I * rh * ω * (1 - κ ^ 2)) *
        ((1 + s) + (1 + s) +
          2 * (if cfg.isMuCPlus then -s - (Complex.I * ω - Complex.I * m * Omc) / (2 * kc)
            else (Complex.I * ω - Complex.I * m * Omc) / (2 * kc)) +
          2 * (if cfg.isMuHPlus then -s - (Complex.I * ω - Complex.I * m * Omh) / (2 * kh)
            else (Complex.I * ω - Complex.I * m * Omh) / (2 * kh))) =
      match cfg with
      | .mmp => 4 * a * ω * Complex.I * kh * (2 * s + 1) / Omh
      | .ppm => 4 * a * ω * Complex.I * kh * (2 * s - 1) / Omh
      | .mmm => 4 * a * kh * ω / (rh * Omh ^ 2) * (2 * a * ω - Complex.I * rh * Omh)
      | .ppp => 4 * a * kh * ω / (rh * Omh ^ 2) * (2 * a * ω + Complex.I * rh * Omh)
      | .mpp => -4 * a * ω * (m - (ω + Complex.I * kh * (s + 1)) / Omh)
      | .pmm => -4 * a * ω * (m - (ω + Complex.I * kh * (s - 1)) / Omh)
      | .mpm => 4 * a * ω * (m - (ω + Complex.I * kc * (s - 1)) / Omc)
      | .pmp => 4 * a * ω * (m - (ω + Complex.I * kc * (s + 1)) / Omc) := by
  cases cfg <;>
    dsimp only [HeunConfig.isMuCPlus, HeunConfig.isMuHPlus, HeunConfig.isNuPlus] <;>
    rw [ha, hoc, hoh, hkc, hkh]
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [↓reduceIte, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring

/-- Full verification of Table 1 (`L748–L769`) across all 8 configurations `cfg : HeunConfig`:
the homotopic transformation yields canonical CHE coefficients `canonicalOfHomotopic` identically
equal to `table1CanonicalCoeffs cfg`, and eliminates `B₀^{(z)} = B₁^{(z)} = D^{(z)} = 0`. -/
theorem teukolskyCanonical_eq_table1 (cfg : HeunConfig) {M a s m : ℝ} (hM : 0 < M)
    (ha : |a| < M) (ha0 : a ≠ 0) (ω Alm : ℂ) :
    let rh := outerHorizonRadius M a
    let κ := kerrSpinRatio M a
    let p := teukolskyCheCoeffs rh κ s m ω Alm
    let q := shomotopicCoeffs p (heunMuC M a s m ω cfg.isMuCPlus)
      (heunMuH M a s m ω cfg.isMuHPlus) (heunNu rh κ ω cfg.isNuPlus)
    q.B₀ = 0 ∧ q.B₁ = 0 ∧ q.D = 0 ∧
      canonicalOfHomotopic q = table1CanonicalCoeffs cfg M a s m ω Alm := by
  intro rh κ p q
  obtain ⟨hrh0, hκ0, h1κ, hκ2, ha_eq, _, _, hocC, hohC, hkcC, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  set rB0 : ℂ := s / 2 + Complex.I * (ω - m * innerAngularVelocity M a) /
    (2 * innerSurfaceGravity M a)
  set rB1 : ℂ := s / 2 + Complex.I * (ω - m * horizonAngularVelocity M a) /
    (2 * outerSurfaceGravity M a)
  set rE : ℂ := 2 * Complex.I * ω
  have hB0_sq : rB0 ^ 2 = ((1 - p.A₀) / 2) ^ 2 - p.B₀ := by
    simpa only [rB0, p, teukolskyCheCoeffs_A₀, teukolskyCheCoeffs_B₀, teukolskyCheB_false]
      using bl_rB_sq_alg hrh0 hκ0 h1κ hκ2 hocC hkcC
  have hB1_sq : rB1 ^ 2 = ((1 - p.A₁) / 2) ^ 2 - p.B₁ := by
    simpa only [rB1, p, teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_B₁, teukolskyCheB_true]
      using bl_rB1_sq_alg hrh0 h1κ hκ2 hohC hkhC
  have hE_sq : rE ^ 2 = p.E ^ 2 - 4 * p.D := by
    dsimp only [rE, p]; simp only [teukolskyCheCoeffs_E, teukolskyCheCoeffs_D]
    ring_nf; rw [Complex.I_sq]; ring
  have hmuC_eq : heunMuC M a s m ω cfg.isMuCPlus =
      homotopicMu p.A₀ rB0 (!cfg.isMuCPlus) := by
    change heunMuC M a s m ω cfg.isMuCPlus = rhoExp p.A₀ rB0 (!cfg.isMuCPlus)
    cases cfg.isMuCPlus <;>
      simp only [Bool.not_false, Bool.not_true, heunMuC_false, heunMuC_true,
        rhoExp_def, p, teukolskyCheCoeffs_A₀, rB0, signVal_true, signVal_false, one_mul] <;>
      ring
  have hmuH_eq : heunMuH M a s m ω cfg.isMuHPlus =
      homotopicMu p.A₁ rB1 (!cfg.isMuHPlus) := by
    change heunMuH M a s m ω cfg.isMuHPlus = rhoExp p.A₁ rB1 (!cfg.isMuHPlus)
    cases cfg.isMuHPlus <;>
      simp only [Bool.not_false, Bool.not_true, heunMuH_false, heunMuH_true,
        rhoExp_def, p, teukolskyCheCoeffs_A₁, rB1, signVal_true, signVal_false, one_mul] <;>
      ring
  have hnu_eq : heunNu rh κ ω cfg.isNuPlus =
      homotopicNu p.y₀ p.y₁ p.E rE cfg.isNuPlus := by
    change heunNu rh κ ω cfg.isNuPlus = (p.y₁ - p.y₀) * sigmaExp p.E rE cfg.isNuPlus
    cases cfg.isNuPlus <;>
      simp only [heunNu_false, heunNu_true, sigmaExp_def, p,
        teukolskyCheCoeffs_y₀, teukolskyCheCoeffs_y₁, teukolskyCheCoeffs_E, rE,
        signVal_true, signVal_false, one_mul] <;>
      ring
  have hBD := shomotopic_elim_B_D p hB0_sq hB1_sq hE_sq (!cfg.isMuCPlus) (!cfg.isMuHPlus)
    cfg.isNuPlus
  rw [← hmuC_eq, ← hmuH_eq, ← hnu_eq] at hBD
  refine ⟨hBD.1, hBD.2.1, hBD.2.2, ?_⟩
  have hgam : q.A₀ = (table1CanonicalCoeffs cfg M a s m ω Alm).gamma := by
    dsimp only [q, table1CanonicalCoeffs]
    cases cfg.isMuCPlus <;>
      simp only [Bool.false_eq_true, ↓reduceIte, shomotopicCoeffs_A₀, p, teukolskyCheCoeffs_A₀,
        heunMuC_false, heunMuC_true] <;> ring
  have hdel : q.A₁ = (table1CanonicalCoeffs cfg M a s m ω Alm).delta := by
    dsimp only [q, table1CanonicalCoeffs]
    cases cfg.isMuHPlus <;>
      simp only [Bool.false_eq_true, ↓reduceIte, shomotopicCoeffs_A₁, p, teukolskyCheCoeffs_A₁,
        heunMuH_false, heunMuH_true] <;> ring
  have heps : q.E = (table1CanonicalCoeffs cfg M a s m ω Alm).epsilon := by
    have he1 := table1_eps_alg hrh0 hκ0 hκ2 ha_eq hohC hkhC
    dsimp only [q, table1CanonicalCoeffs]
    cases cfg.isNuPlus <;>
      simp only [Bool.false_eq_true, ↓reduceIte, shomotopicCoeffs_E, p, teukolskyCheCoeffs_E,
        zero_mul, zero_add, heunNu_false, heunNu_true]
    · linear_combination -ω * he1
    · linear_combination ω * he1
  have hCsum : (p.C₀ + p.C₁) * (p.y₁ - p.y₀) =
      (2 * Complex.I * s * ω + 2 * rh * (1 + (κ : ℂ) ^ 2) * ω ^ 2) *
        rh * (1 - (κ : ℂ) ^ 2) := by
    refine table1_alpha_sum_alg (m := (m : ℂ)) (Alm := Alm) hrh0 h1κ ?_
    simp only [p, teukolskyCheCoeffs_C₀, teukolskyCheCoeffs_C₁, teukolskyCheCoeffs_y₀,
      teukolskyCheCoeffs_y₁, teukolskyCheC_false, teukolskyCheC_true]
  have halp : q.C₀ + q.C₁ = (table1CanonicalCoeffs cfg M a s m ω Alm).alpha := by
    dsimp only [q]
    rw [shomotopicCoeffs_C₀_add_C₁]
    simp only [teukolskyCheCoeffs_E, mul_zero, add_zero, teukolskyCheCoeffs_A₀,
      teukolskyCheCoeffs_A₁, p] at hCsum ⊢
    dsimp only [rh, κ] at hCsum ⊢
    rw [hCsum]
    have hsv : signVal cfg.isNuPlus = if cfg.isNuPlus then (1 : ℂ) else -1 := by
      cases cfg.isNuPlus <;>
        simp only [signVal_true, signVal_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [table1CanonicalCoeffs, heunMuC, heunMuH, heunNu]
    rw [hsv]
    exact table1_alpha_alg cfg (s := (s : ℂ)) (m := (m : ℂ)) (ω := ω)
      hrh0 hκ0 h1κ hκ2 ha_eq hocC hohC hkcC hkhC
  ext <;> simp only [canonicalOfHomotopic_gamma, canonicalOfHomotopic_delta,
    canonicalOfHomotopic_epsilon, canonicalOfHomotopic_alpha, canonicalOfHomotopic_q]
  · exact hgam
  · exact hdel
  · exact heps
  · exact halp
  · rfl

/-- Exact printed Table 2 entries (`L783–L804`): tuple
`(ρ̃_{H_p}, ρ̃_{H_f}, η̃_{∞^-}, η̃_{∞^+}, ς̃_{∞^-}, ς̃_{∞^+})` across all 8 configurations. -/
noncomputable def table2CharExps (cfg : HeunConfig) (M a s m : ℝ) (ω : ℂ) :
    ℂ × ℂ × ℂ × ℂ × ℂ × ℂ :=
  let Omh : ℂ := (horizonAngularVelocity M a : ℂ)
  let Omc : ℂ := (innerAngularVelocity M a : ℂ)
  let kh : ℂ := (outerSurfaceGravity M a : ℂ)
  let kc : ℂ := (innerSurfaceGravity M a : ℂ)
  let rHp : ℂ := if cfg.isMuHPlus then Complex.I * ω / kh - Complex.I * m * Omh / kh + s else 0
  let rHf : ℂ := if cfg.isMuHPlus then 0 else -Complex.I * ω / kh + Complex.I * m * Omh / kh - s
  let sM : ℂ := if cfg.isNuPlus then -2 * Complex.I * ω else 0
  let sP : ℂ := if cfg.isNuPlus then 0 else 2 * Complex.I * ω
  match cfg with
  | .mmp | .mmm => (rHp, rHf, 1 + 4 * Complex.I * M * ω, 1 + 2 * s, sM, sP)
  | .ppm | .ppp => (rHp, rHf, 1 - 2 * s, 1 - 4 * Complex.I * M * ω, sM, sP)
  | .mpp | .mpm =>
    (rHp, rHf, 1 - s + (Complex.I * ω - Complex.I * m * Omc) / kc,
      1 + s - (Complex.I * ω - Complex.I * m * Omh) / kh, sM, sP)
  | .pmm | .pmp =>
    (rHp, rHf, 1 - s + (Complex.I * ω - Complex.I * m * Omh) / kh,
      1 + s - (Complex.I * ω - Complex.I * m * Omc) / kc, sM, sP)

/-- Full verification of Table 2 (`L783–L804`) via eq. `eq:CharcCoeff_Change` (`L730`): shifting
the Boyer–Lindquist exponents `ϱ, η, ς` by `(μ_c, μ_h, ν)` produces all 6 columns of Table 2
for every `cfg : HeunConfig`. -/
theorem teukolskyCharExps_eq_table2 (cfg : HeunConfig) {M a s m : ℝ} (hM : 0 < M)
    (ha : |a| < M) (ha0 : a ≠ 0) (ω : ℂ) :
    let rh := outerHorizonRadius M a
    let rc := innerHorizonRadius M a
    let κ := kerrSpinRatio M a
    let μc := heunMuC M a s m ω cfg.isMuCPlus
    let μh := heunMuH M a s m ω cfg.isMuHPlus
    let ν := heunNu rh κ ω cfg.isNuPlus
    (blRhoHp M a m ω - μh,
      blRhoHf M a s m ω - μh,
      blEtaExp M s ω false + μc + μh,
      blEtaExp M s ω true + μc + μh,
      blSigmaExp ω false - ν / ((rh : ℂ) - rc),
      blSigmaExp ω true - ν / ((rh : ℂ) - rc)) =
    table2CharExps cfg M a s m ω := by
  intro rh rc κ μc μh ν
  obtain ⟨hrh0, hκ0, h1κ, hκ2, _, h2M, hrc_eq, hocC, hohC, hkcC, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  have hM_eq : (M : ℂ) = (rh : ℂ) * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
  have hdiff : (rh : ℂ) - rc = (rh : ℂ) * (1 - κ ^ 2) := by rw [hrc_eq]; ring
  have hdiff_ne : (rh : ℂ) - rc ≠ 0 := by rw [hdiff]; exact mul_ne_zero hrh0 h1κ
  dsimp only [μc, μh, ν, table2CharExps]
  have hrHp : blRhoHp M a m ω - heunMuH M a s m ω cfg.isMuHPlus =
      if cfg.isMuHPlus then Complex.I * ω / (outerSurfaceGravity M a : ℂ) -
        Complex.I * m * horizonAngularVelocity M a / outerSurfaceGravity M a + s
      else 0 := by
    cases cfg.isMuHPlus <;>
      simp only [Bool.false_eq_true, ↓reduceIte, blRhoHp_apply, heunMuH_false, heunMuH_true] <;>
      ring
  have hrHf : blRhoHf M a s m ω - heunMuH M a s m ω cfg.isMuHPlus =
      if cfg.isMuHPlus then 0 else -Complex.I * ω / (outerSurfaceGravity M a : ℂ) +
        Complex.I * m * horizonAngularVelocity M a / outerSurfaceGravity M a -
          s := by
    cases cfg.isMuHPlus <;>
      simp only [Bool.false_eq_true, ↓reduceIte, blRhoHf_apply, heunMuH_false, heunMuH_true] <;>
      ring
  have hsM : blSigmaExp ω false - heunNu rh κ ω cfg.isNuPlus / ((rh : ℂ) - rc) =
      if cfg.isNuPlus then -2 * Complex.I * ω else 0 := by
    cases cfg.isNuPlus <;>
      simp only [Bool.false_eq_true, ↓reduceIte, blSigmaExp_false, heunNu_false, heunNu_true] <;>
      · field_simp [hdiff_ne]; rw [hdiff]; ring
  have hsP : blSigmaExp ω true - heunNu rh κ ω cfg.isNuPlus / ((rh : ℂ) - rc) =
      if cfg.isNuPlus then 0 else 2 * Complex.I * ω := by
    cases cfg.isNuPlus <;>
      simp only [Bool.false_eq_true, ↓reduceIte, blSigmaExp_true, heunNu_false, heunNu_true] <;>
      · field_simp [hdiff_ne]; rw [hdiff]; ring
  cases cfg <;>
    dsimp only [HeunConfig.isMuHPlus] at hrHp hrHf <;>
    dsimp only [HeunConfig.isNuPlus] at hsM hsP <;>
    dsimp only [HeunConfig.isMuCPlus, HeunConfig.isMuHPlus, HeunConfig.isNuPlus] <;>
    refine Prod.ext hrHp (Prod.ext hrHf (Prod.ext ?_ (Prod.ext ?_ (Prod.ext hsM hsP)))) <;>
    · simp only [blEtaExp_false, blEtaExp_true, heunMuC_false, heunMuC_true,
        heunMuH_false, heunMuH_true]
      rw [hM_eq, hocC, hohC, hkcC, hkhC]
      field_simp [hrh0, hκ0, h1κ, hκ2]
      ring

/-- Intended-domain non-vacuity witness for `TeukolskyTables`: on rotating sub-extremal Kerr
`M = 5, a = 3` (`r_h = 9, r_c = 1, κ = 1/3`) with `s = -2, m = 2, ω = 1/3, A_{lm} = 5`, all eight
configurations satisfy Table 1 and Table 2 simultaneously. -/
theorem kerrTeukolsky_nonvacuity_witness :
    let M : ℝ := 5
    let a : ℝ := 3
    let s : ℝ := -2
    let m : ℝ := 2
    let ω : ℂ := 1 / 3
    let Alm : ℂ := 5
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧ ω ≠ 0 ∧
      (∀ cfg : HeunConfig,
        let q := shomotopicCoeffs
          (teukolskyCheCoeffs (outerHorizonRadius M a) (kerrSpinRatio M a) s m ω Alm)
          (heunMuC M a s m ω cfg.isMuCPlus) (heunMuH M a s m ω cfg.isMuHPlus)
          (heunNu (outerHorizonRadius M a) (kerrSpinRatio M a) ω cfg.isNuPlus)
        q.B₀ = 0 ∧ q.B₁ = 0 ∧ q.D = 0 ∧
          canonicalOfHomotopic q = table1CanonicalCoeffs cfg M a s m ω Alm) := by
  intro M a s m ω Alm
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun cfg ↦ ?_⟩
  exact teukolskyCanonical_eq_table1 cfg (by norm_num) (by norm_num) (by norm_num) ω Alm

end Papers.arxiv_2411_19740

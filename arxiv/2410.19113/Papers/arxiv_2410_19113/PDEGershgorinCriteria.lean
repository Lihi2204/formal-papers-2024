module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C Bronski, Vera Mikyoung Hur, Sarah E
   Simpson, "Bounds on unstable spectrum for dispersive Hamiltonian PDEs", arXiv:2410.19113 (v1),
   https://arxiv.org/abs/2410.19113. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19113.AsymptoticDisjointness
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Basic.Real.Basic

/-!
# PDE-Specific Gershgorin Disk Criteria (gKdV, Kawahara, Benjamin–Ono, and BBM)

This module specializes the general Gershgorin disk separation and power-law threshold theory from
`Papers.«arxiv-2410.19113».AsymptoticDisjointness` to the four concrete Hamiltonian dispersive PDEs
studied in Section 3 of Bronski, Hur, and Simpson (`arXiv:2410.19113v1`), proved in Lean with
standard axioms:

1. **gKdV** (`ω(ξ) = ξ³`): explicit asymptotic threshold `gKdVKStar`, asymptotic disk disjointness,
   global periodic (`μ = 0`) disjointness, repaired full Floquet (`μ ∈ (-1/2, 1/2]`) global
   disjointness, and a concrete counterexample at `μ = 1/2` when the antiperiodic guard fails.
2. **Kawahara** (`ω(ξ) = ξ⁵ - α ξ³`): explicit adjacent disk disjointness and existence of
   symmetric tail thresholds `kSub ≤ 0 ≤ kStar` for all `μ ∈ (-1/2, 1/2]`.
3. **Benjamin–Ono** (`ω(ξ) = sign(ξ) ξ²`): asymptotic overlap of all sufficiently large adjacent
   Gershgorin disks for the periodic traveling-wave potential `benjaminOnoPotential c T`.
4. **BBM** (`bbmGershgorinDisk`): global small-potential disjointness, large-mode adjacent
   disjointness for both positive and negative `k`, and asymptotic tail disjointness for all
   `μ ∈ (-1/2, 1/2]`.

## Main declarations

* `gKdVKStar`, `gKdVKStar_eq_powerDispersionKStar`, `disjoint_gershgorinDisk_gKdV`,
  `gKdV_periodic_all_disjoint`, `gKdV_floquet_all_disjoint`, `counterexample_gKdV_eq33_half`:
  gKdV disk disjointness results and `μ = 1/2` overlap counterexample.
* `kawahara_disjoint_succ_of_lt`, `kawahara_asymptotic_disjoint`: Kawahara adjacent and
  asymptotic disk disjointness.
* `benjaminOno_disks_overlap_eventually`: asymptotic overlap of Benjamin–Ono traveling-wave disks.
* `bbm_all_disjoint_of_lt`, `bbm_disjoint_succ_of_gt`, `bbm_disjoint_succ_of_lt`,
  `bbm_asymptotic_disjoint`: BBM global, adjacent, and asymptotic disk disjointness.

## Source correspondence

* `main.tex`, Section 3.1, Lemma `Lemma:KdVdisjointcondition` &
  eqs. `(3.2)`–`(3.3)` (lines 287–317): `gKdVKStar`, `disjoint_gershgorinDisk_gKdV`,
  `gKdV_periodic_all_disjoint`, `gKdV_floquet_all_disjoint`, `counterexample_gKdV_eq33_half`.
* `main.tex`, Section 3.2, Lemma `Lemma:Kawaharadisjointcondition`
  & eq. `(3.9)` (lines 429–445): `kawahara_disjoint_succ_of_lt`, `kawahara_asymptotic_disjoint`.
* `main.tex`, Section 3.2 Remark (lines 527–540):
  `benjaminOno_disks_overlap_eventually`.
* `main.tex`, Section 3.3, Lemma `lemma: BBMsuff` & eqs.
  `(3.12)`–`(3.13)` (lines 579–611): `bbm_all_disjoint_of_lt`, `bbm_disjoint_succ_of_gt`,
  `bbm_disjoint_succ_of_lt`, `bbm_asymptotic_disjoint`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2410_19113

/-! ## Section 3: PDE-Specific Disk Criteria (gKdV, Kawahara, Benjamin–Ono, BBM) -/

section PDESpecificCriteria

/-! ### Section 3.1: The gKdV Equation (`ω(ξ) = ξ³`) -/

/-- Explicit asymptotic disjointness threshold `k*` for the linearized gKdV equation (`ω(ξ) = ξ³`),
rationalized from `powerDispersionKStar 3 c T qNorm`. -/
def gKdVKStar (c T qNorm : ℝ) : ℝ :=
  (T / (2 * Real.pi)) *
    max (2 * Real.pi / T)
      (max (2 * max 1 (qNorm - c)) (4 * T * (2 * qNorm + max (-c) 0) / (3 * Real.pi))) +
    1 / 2

/-- Definitional formula for `gKdVKStar`. -/
theorem gKdVKStar_def (c T qNorm : ℝ) :
    gKdVKStar c T qNorm =
      (T / (2 * Real.pi)) *
        max (2 * Real.pi / T)
          (max (2 * max 1 (qNorm - c)) (4 * T * (2 * qNorm + max (-c) 0) / (3 * Real.pi))) +
        1 / 2 := by rfl

/-- Identification of `gKdVKStar c T qNorm` with `powerDispersionKStar 3 c T qNorm` (`0 < T`). -/
theorem gKdVKStar_eq_powerDispersionKStar {c T qNorm : ℝ} (hT : 0 < T) :
    gKdVKStar c T qNorm = powerDispersionKStar 3 c T qNorm := by
  rw [gKdVKStar_def, powerDispersionKStar_def, show (1 : ℝ) / ((3 : ℝ) - 2) = 1 by norm_num,
    Real.rpow_one]
  congr 4; field_simp [hT.ne', Real.pi_ne_zero]

/-- **gKdV asymptotic disk disjointness**: for `0 < T`, `0 ≤ qNorm`, `μ ∈ (-1/2, 1/2]`, and
`|k| > gKdVKStar c T qNorm`, `D_k(μ)` is disjoint from `D_{k'}(μ)` for all `k' ≠ k`. -/
theorem disjoint_gershgorinDisk_gKdV {c T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm) :
    ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ, gKdVKStar c T qNorm < |(k : ℝ)| →
      ∀ k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk (fun ξ ↦ ξ ^ 3) c T μ qNorm k)
        (gershgorinDisk (fun ξ ↦ ξ ^ 3) c T μ qNorm k') := by
  intro μ hμ k hk k' hne; rw [gKdVKStar_eq_powerDispersionKStar hT] at hk
  have hω : (fun ξ : ℝ ↦ ξ ^ 3) = fun ξ : ℝ ↦ Real.sign ξ * |ξ| ^ (3 : ℝ) := funext fun ξ ↦ by
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt, Real.rpow_ofNat]; ring
    · simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt, Real.rpow_ofNat, one_mul]
  rw [hω]; exact disjoint_gershgorinDisk_powerDispersion (by norm_num) hT hq μ hμ k hk k' hne

private theorem gKdV_succ_of_same_sign {c T μ qNorm : ℝ} (hT : 0 < T)
    (hcond : qNorm ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2) {m : ℤ}
    (hsame : |(m : ℝ) + 1 + μ| + |(m : ℝ) + μ| = 2 * |(m : ℝ) + 1 / 2 + μ|) :
    generalDiskUpper (fun ξ ↦ ξ ^ 3 + c * ξ) id T μ qNorm m <
      generalDiskLower (fun ξ ↦ ξ ^ 3 + c * ξ) id T μ qNorm (m + 1) := by
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  let u := |(m : ℝ) + 1 / 2 + μ|; have hu_sq : u ^ 2 = ((m : ℝ) + 1 / 2 + μ) ^ 2 := sq_abs _
  have hquad : 0 < 3 * Δ ^ 2 * u ^ 2 - 2 * qNorm * u + (c + Δ ^ 2 / 4) := by
    rw [show 3 * Δ ^ 2 * u ^ 2 - 2 * qNorm * u + (c + Δ ^ 2 / 4) =
        3 * Δ ^ 2 * (u - qNorm / (3 * Δ ^ 2)) ^ 2 +
          (3 * c * Δ ^ 2 - qNorm ^ 2) / (3 * Δ ^ 2) + Δ ^ 2 / 4 by
      field_simp [hΔ.ne']; ring]
    have h2 : 0 ≤ 3 * Δ ^ 2 * (u - qNorm / (3 * Δ ^ 2)) ^ 2 := by positivity
    have h3 : 0 < (3 * c * Δ ^ 2 - qNorm ^ 2) / (3 * Δ ^ 2) :=
      div_pos (sub_pos.mpr hcond) (by positivity)
    linarith [show 0 < Δ ^ 2 / 4 by positivity]
  have hmul := mul_lt_mul_of_pos_left hquad hΔ; rw [mul_zero] at hmul
  rw [generalDiskUpper_def, generalDiskLower_def, generalGershgorinRadius_def,
    generalGershgorinRadius_def, id_eq, id_eq, floquetWaveNumber_def, floquetWaveNumber_def,
    abs_mul, abs_mul, abs_of_pos hΔ, show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
  have hr_eq : (Δ * |(m : ℝ) + 1 + μ|) * qNorm + (Δ * |(m : ℝ) + μ|) * qNorm =
      Δ * (2 * qNorm * u) := by
    calc (Δ * |(m : ℝ) + 1 + μ|) * qNorm + (Δ * |(m : ℝ) + μ|) * qNorm
        = Δ * (|(m : ℝ) + 1 + μ| + |(m : ℝ) + μ|) * qNorm := by ring
      _ = Δ * (2 * qNorm * u) := by rw [hsame]; ring
  have hc_eq : ((Δ * ((m : ℝ) + 1 + μ)) ^ 3 + c * (Δ * ((m : ℝ) + 1 + μ))) -
      ((Δ * ((m : ℝ) + μ)) ^ 3 + c * (Δ * ((m : ℝ) + μ))) =
      Δ * (3 * Δ ^ 2 * u ^ 2 + (c + Δ ^ 2 / 4)) := by rw [hu_sq]; ring
  change (Δ * ((m : ℝ) + μ)) ^ 3 + c * (Δ * ((m : ℝ) + μ)) + (Δ * |(m : ℝ) + μ|) * qNorm <
    (Δ * ((m : ℝ) + 1 + μ)) ^ 3 + c * (Δ * ((m : ℝ) + 1 + μ)) - (Δ * |(m : ℝ) + 1 + μ|) * qNorm
  linarith

/-- **Periodic (`μ = 0`) global gKdV disjointness**: if `0 < T`, `0 ≤ qNorm`, and
`qNorm ^ 2 < 3 * c * (2 * π / T) ^ 2`, then ALL gKdV Gershgorin disks at `μ = 0` are mutually
disjoint. -/
theorem gKdV_periodic_all_disjoint {c T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm)
    (hcond : qNorm ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2) :
    ∀ k k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk (fun ξ ↦ ξ ^ 3) c T 0 qNorm k)
        (gershgorinDisk (fun ξ ↦ ξ ^ 3) c T 0 qNorm k') := by
  intro k k' hne; simp only [gershgorinDisk_eq_generalGershgorinDisk]
  refine disjoint_generalGershgorinDisk_of_forall_succ _ id T 0 hq (fun m ↦ ?_) k k' hne
  refine gKdV_succ_of_same_sign hT hcond ?_; simp only [add_zero]
  rcases le_or_gt (0 : ℤ) m with hm | hm
  · have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hm', abs_of_nonneg (by linarith)]; ring
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

/-- **Full Floquet (`μ ∈ (-1/2, 1/2]`) global gKdV disjointness**: if `0 < T`, `0 ≤ qNorm`,
`qNorm ^ 2 < 3 * c * (2 * π / T) ^ 2`, and `qNorm < c + (π / T) ^ 2`, then ALL gKdV Gershgorin
disks are mutually disjoint for every `μ ∈ (-1/2, 1/2]`. -/
theorem gKdV_floquet_all_disjoint {c T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm)
    (hcond : qNorm ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2)
    (hguard : qNorm < c + (Real.pi / T) ^ 2) :
    ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk (fun ξ ↦ ξ ^ 3) c T μ qNorm k)
        (gershgorinDisk (fun ξ ↦ ξ ^ 3) c T μ qNorm k') := by
  intro μ hμ k k' hne; simp only [gershgorinDisk_eq_generalGershgorinDisk]
  refine disjoint_generalGershgorinDisk_of_forall_succ _ id T μ hq (fun m ↦ ?_) k k' hne
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have hstraddle : ∀ m : ℤ, |(m : ℝ) + 1 + μ| + |(m : ℝ) + μ| = 1 →
      generalDiskUpper (fun ξ ↦ ξ ^ 3 + c * ξ) id T μ qNorm m <
        generalDiskLower (fun ξ ↦ ξ ^ 3 + c * ξ) id T μ qNorm (m + 1) := by
    intro m h1
    rw [generalDiskUpper_def, generalDiskLower_def, generalGershgorinRadius_def,
      generalGershgorinRadius_def, id_eq, id_eq, floquetWaveNumber_def, floquetWaveNumber_def,
      abs_mul, abs_mul, abs_of_pos hΔ, show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    have hr : (Δ * |(m : ℝ) + μ|) * qNorm + (Δ * |(m : ℝ) + 1 + μ|) * qNorm = Δ * qNorm := by
      calc (Δ * |(m : ℝ) + μ|) * qNorm + (Δ * |(m : ℝ) + 1 + μ|) * qNorm
          = Δ * (|(m : ℝ) + 1 + μ| + |(m : ℝ) + μ|) * qNorm := by ring
        _ = Δ * qNorm := by rw [h1, mul_one]
    have hcenter : ((Δ * ((m : ℝ) + 1 + μ)) ^ 3 + c * (Δ * ((m : ℝ) + 1 + μ))) -
        ((Δ * ((m : ℝ) + μ)) ^ 3 + c * (Δ * ((m : ℝ) + μ))) =
        Δ * (3 * Δ ^ 2 * ((m : ℝ) + 1 / 2 + μ) ^ 2 + (c + (Real.pi / T) ^ 2)) := by
      rw [← show Δ ^ 2 / 4 = (Real.pi / T) ^ 2 by dsimp [Δ]; ring]; ring
    have hgap := mul_lt_mul_of_pos_left
      (by nlinarith [sq_nonneg ((m : ℝ) + 1 / 2 + μ)] :
        qNorm < 3 * Δ ^ 2 * ((m : ℝ) + 1 / 2 + μ) ^ 2 + (c + (Real.pi / T) ^ 2)) hΔ
    change (Δ * ((m : ℝ) + μ)) ^ 3 + c * (Δ * ((m : ℝ) + μ)) + (Δ * |(m : ℝ) + μ|) * qNorm <
      (Δ * ((m : ℝ) + 1 + μ)) ^ 3 + c * (Δ * ((m : ℝ) + 1 + μ)) - (Δ * |(m : ℝ) + 1 + μ|) * qNorm
    linarith
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · by_cases hm1 : m = -1
    · subst hm1; by_cases hμ0 : μ ≤ 0
      · refine gKdV_succ_of_same_sign hT hcond ?_; push_cast
        rw [show (-1 : ℝ) + 1 + μ = μ by ring, show (-1 : ℝ) + 1 / 2 + μ = -(1 / 2 - μ) by ring,
          abs_of_nonpos hμ0, abs_of_nonpos (by linarith : (-1 : ℝ) + μ ≤ 0),
          abs_of_nonpos (by linarith : -(1 / 2 - μ) ≤ 0)]; ring
      · refine hstraddle (-1) ?_; push_cast
        rw [show (-1 : ℝ) + 1 + μ = μ by ring, abs_of_pos (not_le.mp hμ0),
          abs_of_neg (by linarith [hμ.2] : (-1 : ℝ) + μ < 0)]; ring
    · refine gKdV_succ_of_same_sign hT hcond ?_
      have hm2 : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
      rw [abs_of_nonpos (by linarith [hμ.2]), abs_of_nonpos (by linarith [hμ.2]),
        abs_of_nonpos (by linarith [hμ.2])]; ring
  · by_cases hμ0 : 0 ≤ μ
    · refine gKdV_succ_of_same_sign hT hcond ?_; push_cast; simp only [zero_add]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg hμ0, abs_of_nonneg (by linarith)]; ring
    · refine hstraddle 0 ?_; push_cast; simp only [zero_add]
      rw [abs_of_pos (by linarith [hμ.1]), abs_of_neg (not_le.mp hμ0)]; ring
  · refine gKdV_succ_of_same_sign hT hcond ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    rw [abs_of_nonneg (by linarith [hμ.1]), abs_of_nonneg (by linarith [hμ.1]),
      abs_of_nonneg (by linarith [hμ.1])]; ring

/-- **Counterexample to unguarded global gKdV disjointness at `μ = 1/2`**: for `T = 2π`, `c = 1`,
and `qNorm = 8/5`, we have `qNorm² = 64/25 < 3 = 3 c (2π/T)²`, yet
`(0 : ℂ) ∈ D_{-1}(1/2) ∩ D_0(1/2)`. -/
theorem counterexample_gKdV_eq33_half :
    let T : ℝ := 2 * Real.pi
    let c : ℝ := 1
    let qNorm : ℝ := 8 / 5
    qNorm ^ 2 < 3 * c * (2 * Real.pi / T) ^ 2 ∧
      (0 : ℂ) ∈ gershgorinDisk (fun ξ ↦ ξ ^ 3) c T (1 / 2) qNorm (-1) ∩
        gershgorinDisk (fun ξ ↦ ξ ^ 3) c T (1 / 2) qNorm 0 := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · rw [div_self (by positivity : 2 * Real.pi ≠ 0)]; norm_num
  · rw [mem_gershgorinDisk_iff, gershgorinCenter_def, floquetWaveNumber_def, Int.cast_neg,
      Int.cast_one]
    have hxi : 2 * Real.pi / (2 * Real.pi) * ((-1 : ℝ) + 1 / 2) = -1 / 2 := by
      rw [div_self (by positivity : 2 * Real.pi ≠ 0)]; norm_num
    rw [hxi, zero_sub, norm_neg]
    have hcenter : ‖Complex.I * (((-1 / 2 : ℝ) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((1 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ)‖ = 5 / 8 := by
      rw [show Complex.I * (((-1 / 2 : ℝ) ^ 3 : ℝ) : ℂ) +
          Complex.I * ((1 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) =
          Complex.I * ((-5 / 8 : ℝ) : ℂ) by push_cast; norm_num; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      norm_num
    rw [hcenter]; norm_num
  · rw [mem_gershgorinDisk_iff, gershgorinCenter_def, floquetWaveNumber_def, Int.cast_zero]
    have hxi : 2 * Real.pi / (2 * Real.pi) * ((0 : ℝ) + 1 / 2) = 1 / 2 := by
      rw [div_self (by positivity : 2 * Real.pi ≠ 0)]; norm_num
    rw [hxi, zero_sub, norm_neg]
    have hcenter : ‖Complex.I * (((1 / 2 : ℝ) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((1 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)‖ = 5 / 8 := by
      rw [show Complex.I * (((1 / 2 : ℝ) ^ 3 : ℝ) : ℂ) +
          Complex.I * ((1 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          Complex.I * ((5 / 8 : ℝ) : ℂ) by push_cast; norm_num; ring,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      norm_num
    rw [hcenter]; norm_num

/-! ### Section 3.2: The Kawahara Equation (`ω(ξ) = ξ⁵ - α ξ³`) and Benjamin–Ono Remark -/

/-- **Kawahara adjacent disk disjointness**: the explicit degree-5 separation condition implies
`D_k(μ)` and `D_{k+1}(μ)` are disjoint for `ω(ξ) = ξ⁵ - α ξ³` with effective speed `q₀` (`0 < T`,
`0 ≤ qNorm`). -/
theorem kawahara_disjoint_succ_of_lt {α q₀ T μ qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm) (k : ℤ)
    (hsep : (2 * Real.pi / T) * (|(k : ℝ) + 1 + μ| + |(k : ℝ) + μ|) * qNorm <
      |((2 * Real.pi / T) * ((k : ℝ) + 1 + μ)) ^ 5 -
        α * ((2 * Real.pi / T) * ((k : ℝ) + 1 + μ)) ^ 3 -
        ((2 * Real.pi / T) * ((k : ℝ) + μ)) ^ 5 +
        α * ((2 * Real.pi / T) * ((k : ℝ) + μ)) ^ 3 + (2 * Real.pi / T) * q₀|) :
    Disjoint (gershgorinDisk (fun ξ ↦ ξ ^ 5 - α * ξ ^ 3) q₀ T μ qNorm k)
      (gershgorinDisk (fun ξ ↦ ξ ^ 5 - α * ξ ^ 3) q₀ T μ qNorm (k + 1)) := by
  refine disjoint_gershgorinDisk_succ_of_lt (fun ξ ↦ ξ ^ 5 - α * ξ ^ 3) q₀ T μ hq k ?_
  rw [floquetWaveNumber_def, floquetWaveNumber_def, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi / T),
    show ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
  have h1 : (2 * Real.pi / T * |(k : ℝ) + 1 + μ| + 2 * Real.pi / T * |(k : ℝ) + μ|) * qNorm =
      (2 * Real.pi / T) * (|(k : ℝ) + 1 + μ| + |(k : ℝ) + μ|) * qNorm := by ring
  have h2 : (2 * Real.pi / T * ((k : ℝ) + 1 + μ)) ^ 5 -
      α * (2 * Real.pi / T * ((k : ℝ) + 1 + μ)) ^ 3 +
      q₀ * (2 * Real.pi / T * ((k : ℝ) + 1 + μ)) -
      ((2 * Real.pi / T * ((k : ℝ) + μ)) ^ 5 - α * (2 * Real.pi / T * ((k : ℝ) + μ)) ^ 3) -
      q₀ * (2 * Real.pi / T * ((k : ℝ) + μ)) =
      (2 * Real.pi / T * ((k : ℝ) + 1 + μ)) ^ 5 -
        α * (2 * Real.pi / T * ((k : ℝ) + 1 + μ)) ^ 3 -
        (2 * Real.pi / T * ((k : ℝ) + μ)) ^ 5 +
        α * (2 * Real.pi / T * ((k : ℝ) + μ)) ^ 3 +
        2 * Real.pi / T * q₀ := by ring
  rw [h1, h2]; exact hsep

/-- **Kawahara asymptotic disk disjointness**: for any `α q₀ : ℝ`, `0 < T`, and `0 ≤ qNorm`, there
exist `kSub ≤ 0 ≤ kStar` such that for all `μ ∈ (-1/2, 1/2]` and all `k > kStar` or `k < kSub`,
the Kawahara Gershgorin disk `D_k(μ)` is disjoint from `D_{k'}(μ)` for every `k' ≠ k`. -/
theorem kawahara_asymptotic_disjoint {α q₀ T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm) :
    ∃ kStar kSub : ℤ, kSub ≤ 0 ∧ 0 ≤ kStar ∧
      ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ, (k > kStar ∨ k < kSub) → ∀ k' : ℤ, k' ≠ k →
      Disjoint (gershgorinDisk (fun ξ ↦ ξ ^ 5 - α * ξ ^ 3) q₀ T μ qNorm k)
        (gershgorinDisk (fun ξ ↦ ξ ^ 5 - α * ξ ^ 3) q₀ T μ qNorm k') := by
  let Δ := 2 * Real.pi / T; let M := max 1 (|α| + |qNorm - q₀| + 1)
  let Ξ := max Δ (max (2 * M) (3 * |α| + |q₀| + 2 * qNorm / Δ + 1))
  have hΔ : 0 < Δ := by positivity
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_bd : |α| + |qNorm - q₀| + 1 ≤ M := le_max_right _ _
  let K : ℤ := Nat.ceil ((T / (2 * Real.pi)) * Ξ + 1 / 2)
  refine ⟨K, -K, by omega, by omega, fun μ hμ k hk k' hne ↦ ?_⟩
  rw [disjoint_gershgorinDisk_iff _ q₀ T μ hq k k']
  have hk_abs : (T / (2 * Real.pi)) * Ξ + 1 / 2 < |(k : ℝ)| := by
    have hK_le : (T / (2 * Real.pi)) * Ξ + 1 / 2 ≤ (K : ℝ) := by
      dsimp [K]; exact Nat.le_ceil _
    have hk_gt : (K : ℝ) < |(k : ℝ)| := hk.elim
      (fun h ↦ (Int.cast_lt.mpr h).trans_le (le_abs_self _))
      (fun h ↦
        (show (K : ℝ) < -(k : ℝ) by exact_mod_cast (by omega : K < -k)).trans_le (neg_le_abs _))
    exact hK_le.trans_lt hk_gt
  have hkΞ := floquet_gt_threshold_of_kStar hT hμ hk_abs
  have hsep := floquet_sep_ge_delta hT (μ := μ) hne
  let γ : ℝ → ℝ := fun ξ ↦ (ξ ^ 5 - α * ξ ^ 3) + q₀ * ξ
  have h_pos_case : ∀ x y : ℝ, Ξ < x → Δ ≤ |x - y| → (|x| + |y|) * qNorm < |γ x - γ y| := by
    intro x y hx hxy_sep
    have hxΔ : Δ < x := (le_max_left _ _).trans_lt hx
    have hxM : 2 * M < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
    have hx0 : 0 < x := hΔ.trans hxΔ
    have hpair_pos : ∀ a b : ℝ, Ξ < a → 0 ≤ b → b ≤ a - Δ → (a + b) * qNorm < γ a - γ b := by
      intro a b ha hb0 hba
      have haP : 3 * |α| + |q₀| + 2 * qNorm / Δ + 1 < a :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ha
      have haΔ : Δ < a := (le_max_left _ _).trans_lt ha
      have ha0 : 0 < a := hΔ.trans haΔ
      have ha1 : 1 ≤ a := by
        linarith [abs_nonneg α, abs_nonneg q₀, show 0 ≤ 2 * qNorm / Δ by positivity]
      have ha_sq1 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
      have ha_cb1 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
      have ha_le3 : a ≤ a ^ 3 := by
        have hm := le_mul_of_one_le_right ha0.le ha_sq1
        linarith [show a * a ^ 2 = a ^ 3 by ring]
      have ha2_le3 : a ^ 2 ≤ a ^ 3 := by
        have hm := le_mul_of_one_le_right (sq_nonneg a) ha1
        linarith [show a ^ 2 * a = a ^ 3 by ring]
      have h3 : 3 * |α| * a ^ 2 ≤ 3 * |α| * a ^ 3 :=
        mul_le_mul_of_nonneg_left ha2_le3 (by positivity)
      have hq0 : |q₀| ≤ |q₀| * a ^ 3 := le_mul_of_one_le_right (abs_nonneg _) ha_cb1
      have hqn : (2 * qNorm / Δ) * a ≤ (2 * qNorm / Δ) * a ^ 3 :=
        mul_le_mul_of_nonneg_left ha_le3 (by positivity)
      have hcub : (3 * |α| + |q₀| + 2 * qNorm / Δ + 1) * a ^ 3 < a * a ^ 3 :=
        mul_lt_mul_of_pos_right haP (pow_pos ha0 3)
      have ha4_pos : 0 < a ^ 4 - 3 * |α| * a ^ 2 - |q₀| - (2 * qNorm / Δ) * a := by
        rw [show a * a ^ 3 = a ^ 4 by ring] at hcub; linarith
      have hpoly5 : a ^ 4 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 := by
        linarith [show 0 ≤ a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 by positivity]
      have hpoly3 : a ^ 2 + a * b + b ^ 2 ≤ 3 * a ^ 2 := by nlinarith
      have hα_bd : -(3 * |α| * a ^ 2) ≤ -α * (a ^ 2 + a * b + b ^ 2) := by
        have h1 : |α * (a ^ 2 + a * b + b ^ 2)| ≤ 3 * |α| * a ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + a * b + b ^ 2),
            show 3 * |α| * a ^ 2 = |α| * (3 * a ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left hpoly3 (abs_nonneg α)
        have hle := (abs_le.mp h1).2
        linarith
      have h_fact : γ a - γ b = (a - b) *
          ((a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) -
            α * (a ^ 2 + a * b + b ^ 2) + q₀) := by dsimp [γ]; ring
      have h1 : (a - b) * (a ^ 4 - 3 * |α| * a ^ 2 - |q₀|) ≤ γ a - γ b := by
        rw [h_fact]; exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le q₀]) (by linarith)
      have h2 : 2 * b * qNorm ≤ 2 * a * qNorm := by nlinarith
      have h3' : 2 * a * qNorm ≤ (a - b) * ((2 * qNorm / Δ) * a) := by
        have heq : Δ * ((2 * qNorm / Δ) * a) = 2 * a * qNorm := by field_simp [hΔ.ne']
        have hle := mul_le_mul_of_nonneg_right (by linarith : Δ ≤ a - b)
          (by positivity : 0 ≤ 2 * qNorm / Δ * a)
        linarith
      have h5 : 0 < (a - b) * (a ^ 4 - 3 * |α| * a ^ 2 - |q₀| - (2 * qNorm / Δ) * a) :=
        mul_pos (by linarith) ha4_pos
      have h7 : (a - b) * qNorm ≤ (a - b) * ((2 * qNorm / Δ) * a) := by
        have heq : (2 * qNorm / Δ) * (Δ / 2) = qNorm := by field_simp [hΔ.ne']
        have hm := mul_le_mul_of_nonneg_left (by linarith : Δ / 2 ≤ a)
          (by positivity : 0 ≤ 2 * qNorm / Δ)
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    rcases le_or_gt 0 y with hy0 | hy_neg
    · have h_alt : y ≤ x - Δ ∨ x + Δ ≤ y := by
        rw [le_abs] at hxy_sep
        rcases hxy_sep with h | h
        · left; linarith
        · right; linarith
      rcases h_alt with hyx | hxy
      · rw [abs_of_pos hx0, abs_of_nonneg hy0]
        exact (hpair_pos x y hx hy0 hyx).trans_le (le_abs_self _)
      · have hy_pos : 0 < y := hx0.trans (by linarith)
        rw [abs_of_pos hx0, abs_of_pos hy_pos, abs_sub_comm, add_comm x y]
        exact (hpair_pos y x (hx.trans (by linarith)) hx0.le (by linarith)).trans_le (le_abs_self _)
    · let z := -y; have hz_pos : 0 < z := neg_pos.mpr hy_neg
      have hx_low : 2 * M ^ 4 < γ x - x * qNorm := by
        have hx_gt2 : 2 ≤ x := by linarith
        have hx_sq : 4 * M ≤ x ^ 2 := by
          have := mul_le_mul hx_gt2 hxM.le (by positivity) hx0.le
          linarith [show x * x = x ^ 2 by ring]
        have hx_4 : 4 * M ≤ x ^ 4 := by
          have hx1 : 1 ≤ x := by linarith
          have hx2_1 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
          have := le_mul_of_one_le_right (sq_nonneg x) hx2_1
          linarith [show x ^ 2 * x ^ 2 = x ^ 4 by ring]
        have hx3_nonneg : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
        have h4α : 4 * |α| ≤ x ^ 2 := by linarith [abs_nonneg (qNorm - q₀)]
        have hα1 : |α| * x ^ 3 ≤ 1 / 4 * x ^ 5 := by
          have := mul_le_mul_of_nonneg_right h4α hx3_nonneg
          linarith [show x ^ 2 * x ^ 3 = x ^ 5 by ring]
        have h4q : 4 * |qNorm - q₀| ≤ x ^ 4 := by linarith [abs_nonneg α]
        have hq1 : |qNorm - q₀| * x ≤ 1 / 4 * x ^ 5 := by
          have := mul_le_mul_of_nonneg_right h4q hx0.le
          linarith [show x ^ 4 * x = x ^ 5 by ring]
        have hα_bd := mul_le_mul_of_nonneg_right (le_abs_self α) hx3_nonneg
        have hq_bd := mul_le_mul_of_nonneg_right (le_abs_self (qNorm - q₀)) hx0.le
        have h3 : 1 / 2 * x ^ 5 ≤ γ x - x * qNorm := by dsimp [γ]; linarith
        have hM5 : (2 * M) ^ 5 < x ^ 5 := pow_lt_pow_left₀ hxM (by positivity) (by norm_num)
        have h5 : 2 * M ^ 4 ≤ 16 * M ^ 5 := by
          have := mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ 2 * M ^ 4)
          linarith [show 2 * M ^ 4 * M = 2 * M ^ 5 by ring, show 0 ≤ M ^ 5 by positivity]
        linarith
      have hz_high : -γ z + z * qNorm ≤ 2 * M ^ 4 := by
        have hM4 : 0 ≤ 2 * M ^ 4 := by positivity
        rcases le_or_gt M z with hMz | hzM
        · have hz1 : 1 ≤ z := hM1.trans hMz
          have hz2 : M ≤ z ^ 2 := by
            have := mul_le_mul hMz hz1 (by positivity) hz_pos.le
            linarith [show z * z = z ^ 2 by ring]
          have hz3_nonneg : 0 ≤ z ^ 3 := pow_nonneg hz_pos.le 3
          have h_sum : (|α| + |qNorm - q₀|) * z ^ 3 ≤ z ^ 5 := by
            have := mul_le_mul_of_nonneg_right (by linarith : |α| + |qNorm - q₀| ≤ z ^ 2) hz3_nonneg
            linarith [show z ^ 2 * z ^ 3 = z ^ 5 by ring]
          have hz_le3 : z ≤ z ^ 3 := by
            have hm := le_mul_of_one_le_right hz_pos.le (one_le_pow₀ hz1 : (1 : ℝ) ≤ z ^ 2)
            linarith [show z * z ^ 2 = z ^ 3 by ring]
          have h1 := mul_le_mul_of_nonneg_right (le_abs_self α) hz3_nonneg
          have h2 := mul_le_mul_of_nonneg_right (le_abs_self (qNorm - q₀)) hz_pos.le
          have h3 := mul_le_mul_of_nonneg_left hz_le3 (abs_nonneg (qNorm - q₀))
          dsimp [γ]; linarith
        · have hα_le_M : α ≤ M := (le_abs_self α).trans (by linarith [abs_nonneg (qNorm - q₀)])
          have hq_le_M : qNorm - q₀ ≤ M :=
            (le_abs_self (qNorm - q₀)).trans (by linarith [abs_nonneg α])
          have hz3 : α * z ^ 3 ≤ M * z ^ 3 :=
            mul_le_mul_of_nonneg_right hα_le_M (pow_nonneg hz_pos.le 3)
          have hz1 : (qNorm - q₀) * z ≤ M * z :=
            mul_le_mul_of_nonneg_right hq_le_M hz_pos.le
          have hM0 : 0 ≤ M := by linarith
          have h_cb : M * z ^ 3 ≤ M ^ 4 := by
            have := pow_le_pow_left₀ hz_pos.le hzM.le 3
            nlinarith
          have h_lin : M * z ≤ M ^ 4 := by
            have hM_le_M3 : M ≤ M ^ 3 := by
              have hm := le_mul_of_one_le_right hM0 (one_le_pow₀ hM1 : (1 : ℝ) ≤ M ^ 2)
              linarith [show M * M ^ 2 = M ^ 3 by ring]
            have hz_le_M3 : z ≤ M ^ 3 := hzM.le.trans hM_le_M3
            nlinarith
          have hz5 : 0 ≤ z ^ 5 := pow_nonneg hz_pos.le 5
          dsimp [γ]; linarith
      rw [abs_of_pos hx0, abs_of_neg hy_neg, show γ y = -γ z by dsimp [γ, z]; ring]
      exact (by linarith : (x + z) * qNorm < γ x - (-γ z)).trans_le (le_abs_self _)
  rcases le_or_gt 0 (floquetWaveNumber T μ k) with hk_nonneg | hk_neg
  · exact h_pos_case _ _ (by rwa [abs_of_nonneg hk_nonneg] at hkΞ) hsep
  · have hb := h_pos_case (-floquetWaveNumber T μ k) (-floquetWaveNumber T μ k')
      (by rwa [abs_of_neg hk_neg] at hkΞ)
      (by simpa only [neg_sub_neg, abs_sub_comm] using hsep)
    have h_odd (ξ : ℝ) : γ (-ξ) = -γ ξ := by dsimp [γ]; ring
    rw [h_odd, h_odd, neg_sub_neg, abs_sub_comm, abs_neg, abs_neg] at hb; exact hb

/-- **Benjamin–Ono asymptotic disk overlap**: for `0 < T`, `0 < c`, `2π < c T`, and any `μ : ℝ`,
all sufficiently large adjacent Benjamin–Ono Gershgorin disks (`k` and `k + 1`) overlap. -/
theorem benjaminOno_disks_overlap_eventually {T : ℝ} [hT : Fact (0 < T)] {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) (μ : ℝ) :
    ∃ K₀ : ℕ, ∀ k : ℤ, (K₀ : ℝ) ≤ |(k : ℝ)| →
      (gershgorinDisk (fun ξ ↦ Real.sign ξ * ξ ^ 2) c T μ
          (potentialL1Norm (benjaminOnoPotential c T)) k ∩
        gershgorinDisk (fun ξ ↦ Real.sign ξ * ξ ^ 2) c T μ
          (potentialL1Norm (benjaminOnoPotential c T)) (k + 1)).Nonempty := by
  have hT_pos : 0 < T := hT.out
  let qNorm := potentialL1Norm (benjaminOnoPotential c T)
  have hq_nonneg : 0 ≤ qNorm := potentialL1Norm_nonneg (benjaminOnoPotential c T)
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have h_one_lt : 1 < T * qNorm / (4 * Real.pi) := by
    have h := one_lt_benjaminOno_wienerNorm_div_four_pi (T := T) hc hcT
    have hfn : (potentialComplex (benjaminOnoPotential c T) : AddCircle T → ℂ) =
        fun x ↦ ((benjaminOnoPotential c T) x : ℂ) := funext (potentialComplex_apply _)
    have hq_eq : qNorm = AddCircle.wienerNorm (fun x ↦ ((benjaminOnoPotential c T) x : ℂ)) := by
      dsimp [qNorm]; rw [potentialL1Norm_def, hfn]
    rw [← hq_eq] at h; exact h
  have h_gap : 0 < qNorm - Δ := by
    have h1 : 4 * Real.pi / T < qNorm := by
      have hm := mul_lt_mul_of_pos_left h_one_lt (by positivity : 0 < 4 * Real.pi / T)
      have heq2 : 4 * Real.pi / T * (T * qNorm / (4 * Real.pi)) = qNorm := by
        field_simp [hT_pos.ne', Real.pi_ne_zero]
      linarith
    have h2 : Δ < 4 * Real.pi / T := by
      have hpos : 0 < 2 * Real.pi / T := by positivity
      have h4 : 4 * Real.pi / T = 2 * (2 * Real.pi / T) := by ring
      dsimp [Δ]; linarith
    linarith
  let K₀ : ℕ := Nat.ceil (|μ| + 2 + c / (qNorm - Δ))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [← Set.not_disjoint_iff_nonempty_inter,
    disjoint_gershgorinDisk_iff _ c T μ hq_nonneg k (k + 1)]
  push Not
  have hk_bound : |μ| + 2 + c / (qNorm - Δ) ≤ |(k : ℝ)| := (Nat.le_ceil _).trans hk
  rcases le_or_gt 0 k with hk0 | hk0
  · have hk0' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hk_pos : |μ| + 2 + c / (qNorm - Δ) ≤ (k : ℝ) := by
      rwa [abs_of_nonneg hk0'] at hk_bound
    have hpos_m : 0 < 2 * (k : ℝ) + 2 * μ + 1 := by
      linarith [neg_abs_le μ, abs_nonneg μ, div_nonneg hc.le h_gap.le]
    have hξk : 0 < floquetWaveNumber T μ k := by
      rw [floquetWaveNumber_def]
      exact mul_pos hΔ (by linarith [neg_abs_le μ, abs_nonneg μ, div_nonneg hc.le h_gap.le])
    have hξk1 : 0 < floquetWaveNumber T μ (k + 1) :=
      hξk.trans (floquetWaveNumber_strictMono hT_pos μ (by omega : k < k + 1))
    rw [abs_of_pos hξk, abs_of_pos hξk1, Real.sign_of_pos hξk, Real.sign_of_pos hξk1,
      one_mul, one_mul, floquetWaveNumber_def, floquetWaveNumber_def,
      show ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    have hcd : c < (2 * (k : ℝ) + 2 * μ + 1) * (qNorm - Δ) := by
      have hm := mul_lt_mul_of_pos_right
        (by linarith [neg_abs_le μ, abs_nonneg μ] : c / (qNorm - Δ) < 2 * (k : ℝ) + 2 * μ + 1)
        h_gap
      rwa [div_mul_cancel₀ _ h_gap.ne'] at hm
    have hmul := mul_lt_mul_of_pos_left hcd hΔ
    have h_pos_diff : 0 < (Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ)) -
        ((Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) := by
      rw [show (Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ)) -
          ((Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) =
          Δ * (Δ * (2 * (k : ℝ) + 2 * μ + 1) + c) by ring]
      positivity
    have h_abs_eq : |((Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) -
        ((Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ)))| =
        Δ * (Δ * (2 * (k : ℝ) + 2 * μ + 1) + c) := by
      rw [abs_sub_comm, abs_of_pos h_pos_diff]; ring
    change |((Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) -
        ((Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ)))| ≤
      (Δ * ((k : ℝ) + μ) + Δ * ((k : ℝ) + 1 + μ)) * qNorm
    rw [h_abs_eq]; linarith
  · have hk_neg : |μ| + 2 + c / (qNorm - Δ) ≤ -(k : ℝ) := by
      rwa [abs_of_neg (Int.cast_lt_zero.mpr hk0)] at hk_bound
    have hneg_pos : 0 < -(2 * (k : ℝ) + 2 * μ + 1) := by
      linarith [le_abs_self μ, abs_nonneg μ, div_nonneg hc.le h_gap.le]
    have hξk1 : floquetWaveNumber T μ (k + 1) < 0 := by
      rw [floquetWaveNumber_def]; push_cast
      exact mul_neg_of_pos_of_neg hΔ
        (by linarith [le_abs_self μ, abs_nonneg μ, div_nonneg hc.le h_gap.le])
    have hξk : floquetWaveNumber T μ k < 0 :=
      (floquetWaveNumber_strictMono hT_pos μ (by omega : k < k + 1)).trans hξk1
    rw [abs_of_neg hξk, abs_of_neg hξk1, Real.sign_of_neg hξk, Real.sign_of_neg hξk1,
      neg_one_mul, neg_one_mul, floquetWaveNumber_def, floquetWaveNumber_def,
      show ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    have hcd : c < (-(2 * (k : ℝ) + 2 * μ + 1)) * (qNorm - Δ) := by
      have hm := mul_lt_mul_of_pos_right
        (by linarith [le_abs_self μ, abs_nonneg μ] : c / (qNorm - Δ) < -(2 * (k : ℝ) + 2 * μ + 1))
        h_gap
      rwa [div_mul_cancel₀ _ h_gap.ne'] at hm
    have hmul := mul_lt_mul_of_pos_left hcd hΔ
    have h_pos_diff : 0 < (-(Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ))) -
        (-(Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) := by
      rw [show (-(Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ))) -
          (-(Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) =
          Δ * (Δ * (-(2 * (k : ℝ) + 2 * μ + 1)) + c) by ring]
      positivity
    have h_abs_eq : |(-(Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) -
        (-(Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ)))| =
        Δ * (Δ * (-(2 * (k : ℝ) + 2 * μ + 1)) + c) := by
      rw [abs_sub_comm, abs_of_pos h_pos_diff]; ring
    change |(-(Δ * ((k : ℝ) + μ)) ^ 2 + c * (Δ * ((k : ℝ) + μ))) -
        (-(Δ * ((k : ℝ) + 1 + μ)) ^ 2 + c * (Δ * ((k : ℝ) + 1 + μ)))| ≤
      (-(Δ * ((k : ℝ) + μ)) + -(Δ * ((k : ℝ) + 1 + μ))) * qNorm
    rw [h_abs_eq]; linarith

/-! ### Section 3.3: The BBM Equation (`bbmGershgorinDisk`) -/

private theorem abs_div_one_add_sq_le_half (ξ : ℝ) : |ξ| / (1 + ξ ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity : 0 < 1 + ξ ^ 2)]; nlinarith [sq_nonneg (1 - |ξ|), sq_abs ξ]

private theorem abs_div_one_add_sq_lt_inv_abs {ξ : ℝ} (hξ : ξ ≠ 0) :
    |ξ| / (1 + ξ ^ 2) < 1 / |ξ| := by
  rw [div_lt_div_iff₀ (by positivity : 0 < 1 + ξ ^ 2) (abs_pos.mpr hξ), one_mul, ← sq, sq_abs]
  linarith

/-- **BBM global small-potential disjointness**: if `0 < T`, `0 ≤ qNorm`, and
`qNorm < 2 * π * |c| / T`, then all BBM Gershgorin disks are pairwise disjoint for every `μ : ℝ`.
-/
theorem bbm_all_disjoint_of_lt {c T qNorm : ℝ} (hT : 0 < T) (hq : 0 ≤ qNorm)
    (hcond : qNorm < 2 * Real.pi * |c| / T) :
    ∀ μ : ℝ, ∀ k k' : ℤ, k' ≠ k →
      Disjoint (bbmGershgorinDisk c T μ qNorm k) (bbmGershgorinDisk c T μ qNorm k') := by
  intro μ k k' hne
  rw [bbmGershgorinDisk_eq_generalGershgorinDisk, bbmGershgorinDisk_eq_generalGershgorinDisk,
    disjoint_generalGershgorinDisk_iff _ _ T μ hq k k']
  simp only [generalGershgorinRadius_def, abs_div]
  rw [abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ k ^ 2),
    abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ k' ^ 2)]
  have h1 := mul_le_mul_of_nonneg_right (abs_div_one_add_sq_le_half (floquetWaveNumber T μ k)) hq
  have h2 := mul_le_mul_of_nonneg_right (abs_div_one_add_sq_le_half (floquetWaveNumber T μ k')) hq
  have hsep : 2 * Real.pi * |c| / T ≤
      |c * floquetWaveNumber T μ k - c * floquetWaveNumber T μ k'| := by
    rw [show c * floquetWaveNumber T μ k - c * floquetWaveNumber T μ k' =
        c * (floquetWaveNumber T μ k - floquetWaveNumber T μ k') by ring, abs_mul]
    have hm := mul_le_mul_of_nonneg_left (floquet_sep_ge_delta hT (μ := μ) hne) (abs_nonneg c)
    linarith [show |c| * (2 * Real.pi / T) = 2 * Real.pi * |c| / T by ring]
  linarith

private theorem bbm_disjoint_succ_core {c T μ qNorm : ℝ} (hT : 0 < T) (hc : c ≠ 0) (hq : 0 ≤ qNorm)
    (hnot : ¬ (qNorm < 2 * Real.pi * |c| / T)) {k : ℤ}
    (h1 : T ^ 2 / (2 * Real.pi ^ 2 * |c|) * qNorm < |floquetWaveNumber T μ k| / (2 * Real.pi / T) ∧
      |floquetWaveNumber T μ k| ≤ |floquetWaveNumber T μ (k + 1)|) :
    Disjoint (bbmGershgorinDisk c T μ qNorm k) (bbmGershgorinDisk c T μ qNorm (k + 1)) := by
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  let b := T * qNorm / (Real.pi * |c|)
  have hb_ge2 : 2 ≤ b := by
    dsimp [b]; rw [le_div_iff₀ (by positivity : 0 < Real.pi * |c|)]
    have hm := mul_le_mul_of_nonneg_left (not_lt.mp hnot) hT.le
    have hsimp : T * (2 * Real.pi * |c| / T) = 2 * (Real.pi * |c|) := by
      field_simp [hT.ne']
    linarith
  let x := |floquetWaveNumber T μ k|; let y := |floquetWaveNumber T μ (k + 1)|
  have hbx : b < x := by
    have hm := mul_lt_mul_of_pos_left h1.1 hΔ
    have heq1 : Δ * (T ^ 2 / (2 * Real.pi ^ 2 * |c|) * qNorm) = b := by
      dsimp [Δ, b]; field_simp [hT.ne', Real.pi_ne_zero, hc_abs.ne']
    have heq2 : Δ * (|floquetWaveNumber T μ k| / Δ) = x := mul_div_cancel₀ x hΔ.ne'
    dsimp [Δ] at heq1 heq2; linarith
  have h_dec : y / (1 + y ^ 2) ≤ x / (1 + x ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy1 : 1 < x * y := by nlinarith [h1.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr hxy1.le)]
  have h2x_lt : 2 * (x / (1 + x ^ 2)) * qNorm < 2 * Real.pi * |c| / T := by
    have hmul := mul_lt_mul_of_pos_right (by nlinarith : b * x < 1 + x ^ 2)
      (by positivity : 0 < 1 / (1 + x ^ 2))
    rw [mul_one_div, mul_one_div, div_self (by positivity : 1 + x ^ 2 ≠ 0)] at hmul
    have hm2 := mul_lt_mul_of_pos_left hmul (by positivity : 0 < 2 * Real.pi * |c| / T)
    have heq : 2 * Real.pi * |c| / T * (b * x / (1 + x ^ 2)) = 2 * (x / (1 + x ^ 2)) * qNorm := by
      dsimp [b]; field_simp [hT.ne', Real.pi_ne_zero, hc_abs.ne']
    linarith
  rw [bbmGershgorinDisk_eq_generalGershgorinDisk, bbmGershgorinDisk_eq_generalGershgorinDisk,
    disjoint_generalGershgorinDisk_iff _ _ T μ hq k (k + 1)]
  simp only [generalGershgorinRadius_def, abs_div]
  rw [abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ k ^ 2),
    abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ (k + 1) ^ 2)]
  have hr_sum : (x / (1 + x ^ 2)) * qNorm + (y / (1 + y ^ 2)) * qNorm ≤
      2 * (x / (1 + x ^ 2)) * qNorm := by nlinarith [mul_le_mul_of_nonneg_right h_dec hq]
  have hcenter : |c * floquetWaveNumber T μ k - c * floquetWaveNumber T μ (k + 1)| =
      2 * Real.pi * |c| / T := by
    rw [show c * floquetWaveNumber T μ k - c * floquetWaveNumber T μ (k + 1) =
        -(c * (2 * Real.pi / T)) by rw [floquetWaveNumber_succ]; ring, abs_neg, abs_mul,
      abs_of_pos hΔ]
    ring
  rw [hcenter, ← sq_abs (floquetWaveNumber T μ k), ← sq_abs (floquetWaveNumber T μ (k + 1))]
  exact hr_sum.trans_lt h2x_lt

/-- **BBM positive-mode adjacent disjointness**: when `¬ (qNorm < 2π |c| / T)` and
`T² / (2π² |c|) * qNorm < k + μ`, `D_k(μ)` and `D_{k+1}(μ)` are disjoint (`0 < T`, `c ≠ 0`). -/
theorem bbm_disjoint_succ_of_gt {c T μ qNorm : ℝ} (hT : 0 < T) (hc : c ≠ 0) (hq : 0 ≤ qNorm)
    (hnot : ¬ (qNorm < 2 * Real.pi * |c| / T)) {k : ℤ}
    (hcond : T ^ 2 / (2 * Real.pi ^ 2 * |c|) * qNorm < (k : ℝ) + μ) :
    Disjoint (bbmGershgorinDisk c T μ qNorm k) (bbmGershgorinDisk c T μ qNorm (k + 1)) := by
  have hΔ : 0 < 2 * Real.pi / T := by positivity
  have hpos : 0 < (k : ℝ) + μ := lt_of_le_of_lt (by positivity) hcond
  refine bbm_disjoint_succ_core hT hc hq hnot ⟨?_, ?_⟩
  · rw [floquetWaveNumber_def, abs_mul, abs_of_pos hΔ, mul_div_cancel_left₀ _ hΔ.ne',
      abs_of_pos hpos]; exact hcond
  · rw [floquetWaveNumber_def, floquetWaveNumber_def, abs_mul, abs_mul, abs_of_pos hΔ]; push_cast
    rw [abs_of_pos hpos, abs_of_pos (by linarith)]; nlinarith

/-- **BBM negative-mode adjacent disjointness**: when `¬ (qNorm < 2π |c| / T)` and
`k + 1 + μ < -(T² / (2π² |c|) * qNorm)`, `D_k(μ)` and `D_{k+1}(μ)` are disjoint (`0 < T`,
`c ≠ 0`). -/
theorem bbm_disjoint_succ_of_lt {c T μ qNorm : ℝ} (hT : 0 < T) (hc : c ≠ 0) (hq : 0 ≤ qNorm)
    (hnot : ¬ (qNorm < 2 * Real.pi * |c| / T)) {k : ℤ}
    (hcond : (k : ℝ) + 1 + μ < -(T ^ 2 / (2 * Real.pi ^ 2 * |c|) * qNorm)) :
    Disjoint (bbmGershgorinDisk c T μ qNorm k) (bbmGershgorinDisk c T μ qNorm (k + 1)) := by
  have hΔ : 0 < 2 * Real.pi / T := by positivity
  have hnonneg : 0 ≤ T ^ 2 / (2 * Real.pi ^ 2 * |c|) * qNorm := by positivity
  have hneg : (k : ℝ) + 1 + μ < 0 := by linarith
  have hξ1 : floquetWaveNumber T (-μ) (-1 - k) = -floquetWaveNumber T μ (k + 1) := by
    rw [floquetWaveNumber_def, floquetWaveNumber_def]; push_cast; ring
  have hξ2 : floquetWaveNumber T (-μ) (-1 - k + 1) = -floquetWaveNumber T μ k := by
    rw [floquetWaveNumber_def, floquetWaveNumber_def]; push_cast; ring
  have hsym := bbm_disjoint_succ_core (c := c) (T := T) (μ := -μ) hT hc hq hnot (k := -1 - k) <| by
    rw [hξ1, hξ2, abs_neg, abs_neg]; refine ⟨?_, ?_⟩
    · rw [floquetWaveNumber_def, abs_mul, abs_of_pos hΔ, mul_div_cancel_left₀ _ hΔ.ne']; push_cast
      rw [abs_of_neg hneg]; linarith
    · rw [floquetWaveNumber_def, floquetWaveNumber_def, abs_mul, abs_mul, abs_of_pos hΔ]; push_cast
      rw [abs_of_neg hneg, abs_of_neg (by linarith)]; nlinarith
  rw [bbmGershgorinDisk_eq_generalGershgorinDisk, bbmGershgorinDisk_eq_generalGershgorinDisk,
    disjoint_generalGershgorinDisk_iff _ _ T (-μ) hq (-1 - k) (-1 - k + 1)] at hsym
  rw [bbmGershgorinDisk_eq_generalGershgorinDisk, bbmGershgorinDisk_eq_generalGershgorinDisk,
    disjoint_generalGershgorinDisk_iff _ _ T μ hq k (k + 1)]
  simp only [generalGershgorinRadius_def, abs_div] at hsym ⊢
  rw [hξ1, hξ2, abs_neg, abs_neg, neg_sq, neg_sq] at hsym
  rw [abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ (k + 1) ^ 2),
    abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ k ^ 2)] at hsym ⊢
  rw [add_comm]
  have h_eq : |c * floquetWaveNumber T μ k - c * floquetWaveNumber T μ (k + 1)| =
      |c * -floquetWaveNumber T μ (k + 1) - c * -floquetWaveNumber T μ k| := by
    congr 1; ring
  rw [h_eq]; exact hsym

/-- **BBM asymptotic tail disjointness**: for any `0 < T`, `c ≠ 0`, and `0 ≤ qNorm`, there exist
`kSub ≤ 0 ≤ kStar` such that for all `μ ∈ (-1/2, 1/2]` and all `k > kStar` or `k < kSub`,
`bbmGershgorinDisk c T μ qNorm k` is disjoint from `bbmGershgorinDisk c T μ qNorm k'` for every
`k' ≠ k`. -/
theorem bbm_asymptotic_disjoint {c T qNorm : ℝ} (hT : 0 < T) (hc : c ≠ 0) (hq : 0 ≤ qNorm) :
    ∃ kStar kSub : ℤ, kSub ≤ 0 ∧ 0 ≤ kStar ∧
      ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ k : ℤ, (k > kStar ∨ k < kSub) → ∀ k' : ℤ, k' ≠ k →
      Disjoint (bbmGershgorinDisk c T μ qNorm k) (bbmGershgorinDisk c T μ qNorm k') := by
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  let Δ := 2 * Real.pi / T; have hΔ : 0 < Δ := by positivity
  let b := T * qNorm / (Real.pi * |c|)
  let K₀ : ℕ := Nat.ceil ((T / (2 * Real.pi)) * (b + 1) + 1 / 2) + 1
  let K₁ : ℕ := K₀ + Nat.ceil (qNorm * T / (2 * Real.pi * |c|)) + 1
  refine ⟨(K₁ : ℤ), -(K₁ : ℤ), by omega, by omega, fun μ hμ k hk k' hne ↦ ?_⟩
  rw [bbmGershgorinDisk_eq_generalGershgorinDisk, bbmGershgorinDisk_eq_generalGershgorinDisk,
    disjoint_generalGershgorinDisk_iff _ _ T μ hq k k']
  simp only [generalGershgorinRadius_def, abs_div]
  rw [abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ k ^ 2),
    abs_of_pos (by positivity : 0 < 1 + floquetWaveNumber T μ k' ^ 2)]
  have hr_small : ∀ m : ℤ, (K₀ : ℝ) ≤ |(m : ℝ)| →
      (|floquetWaveNumber T μ m| / (1 + floquetWaveNumber T μ m ^ 2)) * qNorm <
        Real.pi * |c| / T := by
    intro m hm
    have hm_gt : (T / (2 * Real.pi)) * (b + 1) + 1 / 2 < |(m : ℝ)| := by
      have hceil := Nat.le_ceil ((T / (2 * Real.pi)) * (b + 1) + 1 / 2)
      have hK₀ : (Nat.ceil ((T / (2 * Real.pi)) * (b + 1) + 1 / 2) : ℝ) < (K₀ : ℝ) := by
        dsimp [K₀]; push_cast; linarith
      linarith
    have hξm := floquet_gt_threshold_of_kStar hT hμ hm_gt
    have hξ_pos : 0 < |floquetWaveNumber T μ m| := by
      have : 0 ≤ b := by dsimp [b]; positivity
      linarith
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · rw [mul_zero]; positivity
    · have hinv := mul_lt_mul_of_pos_right
        (abs_div_one_add_sq_lt_inv_abs (abs_pos.mp hξ_pos)) hq_pos
      have hb_pos : 0 < b := by dsimp [b]; positivity
      have h1 : qNorm / |floquetWaveNumber T μ m| < qNorm / b :=
        div_lt_div_of_pos_left hq_pos hb_pos (by linarith)
      have heq : qNorm / b = Real.pi * |c| / T := by
        dsimp [b]; field_simp [hT.ne', Real.pi_ne_zero, hc_abs.ne']
      have hdiv : 1 / |floquetWaveNumber T μ m| * qNorm = qNorm / |floquetWaveNumber T μ m| := by
        ring
      linarith
  have hk_abs : (K₁ : ℝ) + 1 ≤ |(k : ℝ)| := hk.elim
    (fun h ↦ le_trans (by exact_mod_cast (by omega : K₁ + 1 ≤ k)) (le_abs_self _))
    (fun h ↦ le_trans (by exact_mod_cast (by omega : (K₁ : ℤ) + 1 ≤ -k)) (neg_le_abs _))
  have hk_K₀ : (K₀ : ℝ) ≤ |(k : ℝ)| :=
    (by dsimp [K₁]; push_cast; linarith : (K₀ : ℝ) ≤ (K₁ : ℝ) + 1).trans hk_abs
  have hcenter : |c * floquetWaveNumber T μ k - c * floquetWaveNumber T μ k'| =
      (2 * Real.pi * |c| / T) * |(k : ℝ) - k'| := by
    rw [show c * floquetWaveNumber T μ k - c * floquetWaveNumber T μ k' =
        (c * (2 * Real.pi / T)) * ((k : ℝ) - k') by
      rw [floquetWaveNumber_def, floquetWaveNumber_def]; ring, abs_mul, abs_mul, abs_of_pos hΔ]
    ring
  rw [hcenter]
  by_cases hk' : (K₀ : ℝ) ≤ |(k' : ℝ)|
  · have hr1 := hr_small k hk_K₀; have hr2 := hr_small k' hk'
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne.symm)
    have hmul := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * Real.pi * |c| / T) h1
    linarith [show (Real.pi * |c| / T) + (Real.pi * |c| / T) = 2 * Real.pi * |c| / T by ring]
  · have hk'_lt : |(k' : ℝ)| < (K₀ : ℝ) := not_le.mp hk'
    have hr1 := mul_le_mul_of_nonneg_right (abs_div_one_add_sq_le_half (floquetWaveNumber T μ k)) hq
    have hr2 :=
      mul_le_mul_of_nonneg_right (abs_div_one_add_sq_le_half (floquetWaveNumber T μ k')) hq
    have hdiff_gt : qNorm * T / (2 * Real.pi * |c|) < |(k : ℝ) - k'| := by
      have htri := abs_sub_abs_le_abs_sub (k : ℝ) (k' : ℝ)
      have hceil := Nat.le_ceil (qNorm * T / (2 * Real.pi * |c|))
      have hK1 : (K₁ : ℝ) + 1 - K₀ = (Nat.ceil (qNorm * T / (2 * Real.pi * |c|)) : ℝ) + 2 := by
        dsimp [K₁]; push_cast; ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hdiff_gt (by positivity : 0 < 2 * Real.pi * |c| / T)
    have heq : 2 * Real.pi * |c| / T * (qNorm * T / (2 * Real.pi * |c|)) = qNorm := by
      field_simp [hT.ne', Real.pi_ne_zero, hc_abs.ne']
    linarith

end PDESpecificCriteria

end Papers.arxiv_2410_19113

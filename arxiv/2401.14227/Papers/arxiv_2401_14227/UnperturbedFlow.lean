module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrina Agaoglou, Michal Feckan, Michal
   Pospisil, Vassilis M. Rothos, Alexander F. Vakakis, "Periodically Forced Nonlinear
   Oscillatory Acoustic Vacuum", arXiv:2401.14227 (v1), https://arxiv.org/abs/2401.14227v1, DOI:
   https://doi.org/10.3390/axioms7040069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14227/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_14227.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unperturbed Flow and Action-Angle Coordinates

Formalizes Section 3 of `arXiv:2401.14227v1` under standard Lean axioms: the action-angle
coordinate map `(aaTheta, aaDelta)` on `(0, 1) × ℝ`, its smoothness and pushforward to the
two-mode vector field, the integrability and exact periodic solutions of the rescaled slow system,
the quadrature and period integral formulas, and the resonant periodic orbit family of the
unperturbed two-mode system.

## Main declarations

* `aaTheta_mem_Ioo`, `aaDelta_mem_Ioo`, `cos_two_mul_aaTheta`, `sin_two_mul_aaTheta`,
  `sin_aaDelta`, `cos_aaDelta`, `firstIntegral_aa`: algebraic and range properties of the
  action-angle map.
* `contDiffOn_aaTheta`, `contDiffOn_aaDelta`, `hasDerivWithinAt_aaTheta_comp`,
  `hasDerivWithinAt_aaDelta_comp`, `hasDerivAt_aaTheta_comp`, `hasDerivAt_aaDelta_comp`:
  analyticity and chain-rule derivatives of action-angle coordinates.
* `dPhi_dTheta`, `dPhi_dDelta`, `hasDerivWithinAt_twoMode_of_aa`, `hasDerivAt_twoMode_of_aa`:
  pushforward from action-angle ODEs to the perturbed two-mode system.
* `hasDerivAt_firstIntegral_of_slowEq`, `timeRescale_eq29a_iff_eq32`, `hasDerivAt_slowSolution`,
  `slowTheta_zero`, `slowDelta_zero`, `firstIntegral_slowSolution`, `slowTheta_periodic`,
  `slowDelta_periodic`, `slowTheta_half_period`, `slowDelta_half_period`: slow system exact flow.
* `integral_tau2_eq`, `period_integral_eq`: quadrature and period integral identities.
* `unpert_general_solution_isPeriodic`, `unpertOrbit_isNonautPeriodicODESol`,
  `firstIntegral_unpertOrbit`, `unpertTheta_mem_Ioo`, `unpertDelta_mem_Ioo`,
  `unpertTheta_symm`, `unpertDelta_symm`: resonant periodic unperturbed orbits.

## Source correspondence

* `P7.tex` (`arXiv:2401.14227v1`), Section 3 (`eq.29a`, `eq.32`,
  `sol1`, `eq.34c`, and the quadrature / period integrals).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14227

open Real Set MeasureTheory
open scoped ContDiff

/-! ### Private Algebraic Helpers for Action-Angle Coordinates -/

private lemma one_sub_sq_pos {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) : 0 < 1 - I ^ 2 := by
  nlinarith [hI.1, hI.2]

private lemma sqrt_one_sub_sq_pos {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sqrt (1 - I ^ 2) :=
  Real.sqrt_pos.mpr (one_sub_sq_pos hI)

private lemma sqrt_one_sub_sq_lt_one {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - I ^ 2) < 1 := by
  have h1 : 1 - I ^ 2 < 1 := by nlinarith [hI.1]
  calc
    Real.sqrt (1 - I ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (one_sub_sq_pos hI).le h1
    _ = 1 := Real.sqrt_one

private lemma aaArg_mem_Ioo {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    Real.sqrt (1 - I ^ 2) * Real.cos φ ∈ Ioo (-1 : ℝ) 1 := by
  have hs0 : 0 < Real.sqrt (1 - I ^ 2) := sqrt_one_sub_sq_pos hI
  have hs1 : Real.sqrt (1 - I ^ 2) < 1 := sqrt_one_sub_sq_lt_one hI
  have hcos : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have habs : |Real.sqrt (1 - I ^ 2) * Real.cos φ| < 1 := by
    rw [abs_mul, abs_of_pos hs0]
    nlinarith [abs_nonneg (Real.cos φ)]
  exact abs_lt.mp habs

private lemma aaDenomSq_pos {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    0 < I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2 := by
  have h1 : 0 < 1 - I ^ 2 := one_sub_sq_pos hI
  have h2 : 0 < I ^ 2 := sq_pos_of_pos hI.1
  have h3 : 0 ≤ Real.sin φ ^ 2 := sq_nonneg _
  nlinarith

private lemma aaDenom_pos {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    0 < Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) :=
  Real.sqrt_pos.mpr (aaDenomSq_pos hI φ)

private lemma one_sub_aaArg_sq {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    1 - (Real.sqrt (1 - I ^ 2) * Real.cos φ) ^ 2 =
      I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2 := by
  have hsq : Real.sqrt (1 - I ^ 2) ^ 2 = 1 - I ^ 2 :=
    Real.sq_sqrt (one_sub_sq_pos hI).le
  have hcs : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  calc
    1 - (Real.sqrt (1 - I ^ 2) * Real.cos φ) ^ 2
        = 1 - Real.sqrt (1 - I ^ 2) ^ 2 * Real.cos φ ^ 2 := by ring
    _ = 1 - (1 - I ^ 2) * (1 - Real.sin φ ^ 2) := by rw [hsq, hcs]
    _ = I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2 := by ring

private lemma aaDenomSq_eq_cos_sin {I : ℝ} (φ : ℝ) :
    I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2 = I ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by
  have hcs : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
  rw [hcs]
  ring

private lemma one_add_tanArg_sq {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    1 + ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ) ^ 2 =
      (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) / I ^ 2 := by
  have hI0 : I ≠ 0 := hI.1.ne'
  have hsq : Real.sqrt (1 - I ^ 2) ^ 2 = 1 - I ^ 2 :=
    Real.sq_sqrt (one_sub_sq_pos hI).le
  rw [mul_pow, div_pow, hsq]
  field_simp [hI0]

private lemma sqrt_one_add_tanArg_sq {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    Real.sqrt (1 + ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ) ^ 2) =
      Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) / I := by
  rw [one_add_tanArg_sq hI φ, Real.sqrt_div (aaDenomSq_pos hI φ).le,
    Real.sqrt_sq hI.1.le]

/-! ### Action-Angle Coordinate Map `(aaTheta, aaDelta)` on `(0, 1) × ℝ` -/

/-- For `I ∈ (0, 1)` and any angle `φ`, the action-angle coordinate `aaTheta I φ` lies strictly
inside `(0, π / 2)`. -/
theorem aaTheta_mem_Ioo {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    aaTheta I φ ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  rw [aaTheta_def]
  have harg := aaArg_mem_Ioo hI φ
  have hpos : 0 < Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ) :=
    Real.arccos_pos.mpr harg.2
  have hlt : Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ) < Real.pi :=
    Real.arccos_lt_pi.mpr harg.1
  constructor <;> linarith

/-- Positivity of `sin (aaTheta I φ)` for `I ∈ (0, 1)`. -/
theorem sin_aaTheta_pos {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    0 < Real.sin (aaTheta I φ) := by
  have h := aaTheta_mem_Ioo hI φ
  exact Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos])

/-- Positivity of `cos (aaTheta I φ)` for `I ∈ (0, 1)`. -/
theorem cos_aaTheta_pos {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    0 < Real.cos (aaTheta I φ) := by
  have h := aaTheta_mem_Ioo hI φ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩

/-- For any `I, φ : ℝ`, the action-angle coordinate `aaDelta I φ` lies strictly inside `(0, π)`. -/
theorem aaDelta_mem_Ioo (I φ : ℝ) : aaDelta I φ ∈ Ioo (0 : ℝ) Real.pi := by
  rw [aaDelta_def]
  have h1 := Real.neg_pi_div_two_lt_arctan ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ)
  have h2 := Real.arctan_lt_pi_div_two ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ)
  constructor <;> linarith

/-- Positivity of `sin (aaDelta I φ)`. -/
theorem sin_aaDelta_pos (I φ : ℝ) : 0 < Real.sin (aaDelta I φ) :=
  Real.sin_pos_of_mem_Ioo (aaDelta_mem_Ioo I φ)

/-- Double-angle cosine identity `cos (2 * aaTheta I φ) = √(1 - I²) cos φ`. -/
theorem cos_two_mul_aaTheta {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    Real.cos (2 * aaTheta I φ) = Real.sqrt (1 - I ^ 2) * Real.cos φ := by
  rw [aaTheta_def]
  have hmul : 2 * ((1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ)) =
      Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ) := by ring
  rw [hmul]
  have harg := aaArg_mem_Ioo hI φ
  exact Real.cos_arccos harg.1.le harg.2.le

/-- Double-angle sine identity `sin (2 * aaTheta I φ) = √(I² + (1 - I²) sin² φ)`. -/
theorem sin_two_mul_aaTheta {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    Real.sin (2 * aaTheta I φ) = Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) := by
  rw [aaTheta_def]
  have hmul : 2 * ((1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ)) =
      Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ) := by ring
  rw [hmul, Real.sin_arccos, one_sub_aaArg_sq hI φ]

/-- Sine identity `sin (aaDelta I φ) = I / √(I² + (1 - I²) sin² φ)`. -/
theorem sin_aaDelta {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    Real.sin (aaDelta I φ) = I / Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) := by
  rw [aaDelta_def, add_comm (Real.pi / 2), Real.sin_add_pi_div_two, Real.cos_arctan,
    sqrt_one_add_tanArg_sq hI φ]
  have hI0 : I ≠ 0 := hI.1.ne'
  have hD0 : Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) ≠ 0 :=
    (aaDenom_pos hI φ).ne'
  field_simp [hI0, hD0]

/-- Cosine identity `cos (aaDelta I φ) = -√(1 - I²) sin φ / √(I² + (1 - I²) sin² φ)`. -/
theorem cos_aaDelta {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    Real.cos (aaDelta I φ) =
      -(Real.sqrt (1 - I ^ 2) * Real.sin φ) /
        Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) := by
  rw [aaDelta_def, add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_arctan,
    sqrt_one_add_tanArg_sq hI φ]
  have hI0 : I ≠ 0 := hI.1.ne'
  have hD0 : Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) ≠ 0 :=
    (aaDenom_pos hI φ).ne'
  field_simp [hI0, hD0]

/-- The action-angle coordinate map lies on the level set `firstIntegral θ Δ = I`. -/
theorem firstIntegral_aa {I : ℝ} (hI : I ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    firstIntegral (aaTheta I φ) (aaDelta I φ) = I := by
  rw [firstIntegral_def, sin_two_mul_aaTheta hI φ, sin_aaDelta hI φ]
  have hD0 : Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2) ≠ 0 :=
    (aaDenom_pos hI φ).ne'
  field_simp [hD0]

/-- `2π`-periodicity of `aaTheta` in the angle variable `φ`. -/
theorem aaTheta_add_two_pi (I φ : ℝ) : aaTheta I (φ + 2 * Real.pi) = aaTheta I φ := by
  rw [aaTheta_def, aaTheta_def, Real.cos_add_two_pi]

/-- `2π`-periodicity of `aaDelta` in the angle variable `φ`. -/
theorem aaDelta_add_two_pi (I φ : ℝ) : aaDelta I (φ + 2 * Real.pi) = aaDelta I φ := by
  rw [aaDelta_def, aaDelta_def, Real.sin_add_two_pi]

/-- Even symmetry of `aaTheta` in the angle variable `φ`. -/
theorem aaTheta_neg (I φ : ℝ) : aaTheta I (-φ) = aaTheta I φ := by
  rw [aaTheta_def, aaTheta_def, Real.cos_neg]

/-- Reflection symmetry of `aaDelta` under `φ ↦ -φ`. -/
theorem aaDelta_neg (I φ : ℝ) : aaDelta I (-φ) = Real.pi - aaDelta I φ := by
  rw [aaDelta_def, aaDelta_def, Real.sin_neg, mul_neg, Real.arctan_neg]
  ring

/-- Half-period reflection symmetry of `aaTheta` under `φ ↦ φ + π`. -/
theorem aaTheta_add_pi (I φ : ℝ) : aaTheta I (φ + Real.pi) = Real.pi / 2 - aaTheta I φ := by
  rw [aaTheta_def, aaTheta_def, Real.cos_add_pi, mul_neg, Real.arccos_neg]
  ring

/-- Half-period reflection symmetry of `aaDelta` under `φ ↦ φ + π`. -/
theorem aaDelta_add_pi (I φ : ℝ) : aaDelta I (φ + Real.pi) = Real.pi - aaDelta I φ := by
  rw [aaDelta_def, aaDelta_def, Real.sin_add_pi, mul_neg, Real.arctan_neg]
  ring

/-- Real-analyticity (`ContDiffOn ℝ ⊤`) of `aaTheta` on `(0, 1) × ℝ`. -/
theorem contDiffOn_aaTheta :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (fun p : ℝ × ℝ ↦ aaTheta p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  intro p hp
  have hI : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ 1 - q.1 ^ 2) p :=
    contDiffAt_const.sub (contDiffAt_fst.pow 2)
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1 ^ 2)) p :=
    (Real.contDiffAt_sqrt (one_sub_sq_pos hI).ne').comp p h1
  have hcos : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ Real.cos q.2) p :=
    Real.contDiff_cos.contDiffAt.comp p contDiffAt_snd
  have hmul : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1 ^ 2) * Real.cos q.2) p := hsqrt.mul hcos
  have harg := aaArg_mem_Ioo hI p.2
  have harccos :=
    (Real.contDiffAt_arccos (n := (⊤ : ℕ∞ω)) harg.1.ne' harg.2.ne).comp p hmul
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ aaTheta q.1 q.2) p := by
    have hsmul := harccos.const_smul (1 / 2 : ℝ)
    simpa only [aaTheta_def, Function.comp_apply, smul_eq_mul] using hsmul
  exact hfull.contDiffWithinAt

/-- Real-analyticity (`ContDiffOn ℝ ⊤`) of `aaDelta` on `(0, 1) × ℝ`. -/
theorem contDiffOn_aaDelta :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (fun p : ℝ × ℝ ↦ aaDelta p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  intro p hp
  have hI : p.1 ∈ Ioo (0 : ℝ) 1 := hp.1
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ 1 - q.1 ^ 2) p :=
    contDiffAt_const.sub (contDiffAt_fst.pow 2)
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1 ^ 2)) p :=
    (Real.contDiffAt_sqrt (one_sub_sq_pos hI).ne').comp p h1
  have hdiv : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1 ^ 2) / q.1) p :=
    hsqrt.div contDiffAt_fst hI.1.ne'
  have hsin : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ Real.sin q.2) p :=
    Real.contDiff_sin.contDiffAt.comp p contDiffAt_snd
  have harctan : ContDiffAt ℝ (⊤ : ℕ∞ω)
      (fun q : ℝ × ℝ ↦ Real.arctan ((Real.sqrt (1 - q.1 ^ 2) / q.1) * Real.sin q.2)) p :=
    Real.contDiff_arctan.contDiffAt.comp p (hdiv.mul hsin)
  have hfull : ContDiffAt ℝ (⊤ : ℕ∞ω) (fun q : ℝ × ℝ ↦ aaDelta q.1 q.2) p := by
    simpa only [aaDelta_def] using contDiffAt_const.add harctan
  exact hfull.contDiffWithinAt

/-- Chain-rule derivative within a set `S` for `t ↦ aaTheta (I t) (φ t)`. -/
theorem hasDerivWithinAt_aaTheta_comp {I φ : ℝ → ℝ} {S : Set ℝ} {t I' φ' : ℝ}
    (hI_mem : I t ∈ Ioo (0 : ℝ) 1) (hI : HasDerivWithinAt I I' S t)
    (hφ : HasDerivWithinAt φ φ' S t) :
    HasDerivWithinAt (fun s ↦ aaTheta (I s) (φ s))
      ((I t * Real.cos (φ t) /
          (2 * Real.sqrt (1 - I t ^ 2) *
            Real.sqrt (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2))) * I' +
        (Real.sqrt (1 - I t ^ 2) * Real.sin (φ t) /
          (2 * Real.sqrt (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2))) * φ') S t := by
  have hs_pos : 0 < Real.sqrt (1 - I t ^ 2) := sqrt_one_sub_sq_pos hI_mem
  have hD_pos : 0 < Real.sqrt (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2) :=
    aaDenom_pos hI_mem (φ t)
  have h1 : HasDerivWithinAt (fun s ↦ 1 - I s ^ 2) (0 - (2 * I t ^ (2 - 1)) * I') S t :=
    (hasDerivWithinAt_const t S (1 : ℝ)).sub (hI.pow 2)
  have hsqrt : HasDerivWithinAt (fun s ↦ Real.sqrt (1 - I s ^ 2))
      ((0 - (2 * I t ^ (2 - 1)) * I') / (2 * Real.sqrt (1 - I t ^ 2))) S t :=
    h1.sqrt (one_sub_sq_pos hI_mem).ne'
  have hcos : HasDerivWithinAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ t) * φ') S t :=
    hφ.cos
  have hmul : HasDerivWithinAt (fun s ↦ Real.sqrt (1 - I s ^ 2) * Real.cos (φ s))
      (((0 - (2 * I t ^ (2 - 1)) * I') / (2 * Real.sqrt (1 - I t ^ 2))) * Real.cos (φ t) +
        Real.sqrt (1 - I t ^ 2) * (-Real.sin (φ t) * φ')) S t :=
    hsqrt.mul hcos
  have harg := aaArg_mem_Ioo hI_mem (φ t)
  have harccos :=
    (Real.hasDerivAt_arccos harg.1.ne' harg.2.ne).comp_hasDerivWithinAt t hmul
  have hfull := harccos.const_mul (1 / 2 : ℝ)
  have hsimp : (fun s ↦ aaTheta (I s) (φ s)) =
      fun s ↦ (1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - I s ^ 2) * Real.cos (φ s)) := by
    ext s; exact aaTheta_def (I s) (φ s)
  rw [hsimp]
  refine hfull.congr_deriv ?_
  rw [one_sub_aaArg_sq hI_mem (φ t)]
  have hs0 : Real.sqrt (1 - I t ^ 2) ≠ 0 := hs_pos.ne'
  have hD0 : Real.sqrt (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2) ≠ 0 := hD_pos.ne'
  field_simp [hs0, hD0]
  ring

/-- Chain-rule derivative for `t ↦ aaTheta (I t) (φ t)`. -/
theorem hasDerivAt_aaTheta_comp {I φ : ℝ → ℝ} {t I' φ' : ℝ}
    (hI_mem : I t ∈ Ioo (0 : ℝ) 1) (hI : HasDerivAt I I' t)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ aaTheta (I s) (φ s))
      ((I t * Real.cos (φ t) /
          (2 * Real.sqrt (1 - I t ^ 2) *
            Real.sqrt (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2))) * I' +
        (Real.sqrt (1 - I t ^ 2) * Real.sin (φ t) /
          (2 * Real.sqrt (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2))) * φ') t := by
  rw [← hasDerivWithinAt_univ] at hI hφ ⊢
  exact hasDerivWithinAt_aaTheta_comp hI_mem hI hφ

/-- Chain-rule derivative within a set `S` for `t ↦ aaDelta (I t) (φ t)`. -/
theorem hasDerivWithinAt_aaDelta_comp {I φ : ℝ → ℝ} {S : Set ℝ} {t I' φ' : ℝ}
    (hI_mem : I t ∈ Ioo (0 : ℝ) 1) (hI : HasDerivWithinAt I I' S t)
    (hφ : HasDerivWithinAt φ φ' S t) :
    HasDerivWithinAt (fun s ↦ aaDelta (I s) (φ s))
      ((-Real.sin (φ t) /
          (Real.sqrt (1 - I t ^ 2) * (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2))) * I' +
        (I t * Real.sqrt (1 - I t ^ 2) * Real.cos (φ t) /
          (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2)) * φ') S t := by
  have hs_pos : 0 < Real.sqrt (1 - I t ^ 2) := sqrt_one_sub_sq_pos hI_mem
  have hI0 : I t ≠ 0 := hI_mem.1.ne'
  have hs0 : Real.sqrt (1 - I t ^ 2) ≠ 0 := hs_pos.ne'
  have hD2_0 : I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2 ≠ 0 :=
    (aaDenomSq_pos hI_mem (φ t)).ne'
  have h1 : HasDerivWithinAt (fun s ↦ 1 - I s ^ 2) (0 - (2 * I t ^ (2 - 1)) * I') S t :=
    (hasDerivWithinAt_const t S (1 : ℝ)).sub (hI.pow 2)
  have hsqrt : HasDerivWithinAt (fun s ↦ Real.sqrt (1 - I s ^ 2))
      ((0 - (2 * I t ^ (2 - 1)) * I') / (2 * Real.sqrt (1 - I t ^ 2))) S t :=
    h1.sqrt (one_sub_sq_pos hI_mem).ne'
  have hdiv : HasDerivWithinAt (fun s ↦ Real.sqrt (1 - I s ^ 2) / I s)
      ((((0 - (2 * I t ^ (2 - 1)) * I') / (2 * Real.sqrt (1 - I t ^ 2))) * I t -
        Real.sqrt (1 - I t ^ 2) * I') / I t ^ 2) S t :=
    hsqrt.div hI hI0
  have hsin : HasDerivWithinAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * φ') S t :=
    hφ.sin
  have hmul : HasDerivWithinAt (fun s ↦ (Real.sqrt (1 - I s ^ 2) / I s) * Real.sin (φ s))
      (((((0 - (2 * I t ^ (2 - 1)) * I') / (2 * Real.sqrt (1 - I t ^ 2))) * I t -
          Real.sqrt (1 - I t ^ 2) * I') / I t ^ 2) * Real.sin (φ t) +
        (Real.sqrt (1 - I t ^ 2) / I t) * (Real.cos (φ t) * φ')) S t :=
    hdiv.mul hsin
  have harctan := (Real.hasDerivAt_arctan
    ((Real.sqrt (1 - I t ^ 2) / I t) * Real.sin (φ t))).comp_hasDerivWithinAt t hmul
  have hfull := (hasDerivWithinAt_const t S (Real.pi / 2)).add harctan
  have hsimp : (fun s ↦ aaDelta (I s) (φ s)) =
      fun s ↦ Real.pi / 2 + Real.arctan ((Real.sqrt (1 - I s ^ 2) / I s) * Real.sin (φ s)) := by
    ext s; exact aaDelta_def (I s) (φ s)
  rw [hsimp]
  refine hfull.congr_deriv ?_
  rw [one_add_tanArg_sq hI_mem (φ t)]
  have hsq : Real.sqrt (1 - I t ^ 2) ^ 2 = 1 - I t ^ 2 :=
    Real.sq_sqrt (one_sub_sq_pos hI_mem).le
  field_simp [hI0, hs0, hD2_0]
  simp only [Nat.reduceSub, pow_one, hsq]
  ring

/-- Chain-rule derivative for `t ↦ aaDelta (I t) (φ t)`. -/
theorem hasDerivAt_aaDelta_comp {I φ : ℝ → ℝ} {t I' φ' : ℝ}
    (hI_mem : I t ∈ Ioo (0 : ℝ) 1) (hI : HasDerivAt I I' t)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ aaDelta (I s) (φ s))
      ((-Real.sin (φ t) /
          (Real.sqrt (1 - I t ^ 2) * (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2))) * I' +
        (I t * Real.sqrt (1 - I t ^ 2) * Real.cos (φ t) /
          (I t ^ 2 + (1 - I t ^ 2) * Real.sin (φ t) ^ 2)) * φ') t := by
  rw [← hasDerivWithinAt_univ] at hI hφ ⊢
  exact hasDerivWithinAt_aaDelta_comp hI_mem hI hφ

/-! ### Action-Angle Pushforward to the Perturbed Two-Mode System -/

/-- Inverse-Jacobian coefficient `∂φ/∂θ` expressed in action-angle coordinates `(I, φ)`. -/
def dPhi_dTheta (I φ : ℝ) : ℝ :=
  2 * Real.sin φ /
    (Real.sqrt (1 - I ^ 2) * Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2))

theorem dPhi_dTheta_def (I φ : ℝ) :
    dPhi_dTheta I φ =
      2 * Real.sin φ /
        (Real.sqrt (1 - I ^ 2) * Real.sqrt (I ^ 2 + (1 - I ^ 2) * Real.sin φ ^ 2)) := by rfl

/-- Inverse-Jacobian coefficient `∂φ/∂Δ` expressed in action-angle coordinates `(I, φ)`. -/
def dPhi_dDelta (I φ : ℝ) : ℝ :=
  I * Real.cos φ / Real.sqrt (1 - I ^ 2)

theorem dPhi_dDelta_def (I φ : ℝ) :
    dPhi_dDelta I φ = I * Real.cos φ / Real.sqrt (1 - I ^ 2) := by rfl

/-- Pushforward of the action-angle ODE system to the perturbed two-mode ODE on a set `S`. -/
theorem hasDerivWithinAt_twoMode_of_aa {k : ℕ} {P μ₁ μ₂ β₁ ε : ℝ}
    {I φ ρ : ℝ → ℝ} {S : Set ℝ} {τ : ℝ}
    (hI_mem : I τ ∈ Ioo (0 : ℝ) 1)
    (hI : HasDerivWithinAt I
      (ε * (ρ τ)⁻¹ *
        (dFirstIntegral_dTheta (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) *
            g1 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ +
          dFirstIntegral_dDelta (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) *
            g2 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ)) S τ)
    (hφ : HasDerivWithinAt φ
      (I τ * (ρ τ) ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) +
        ε * (ρ τ)⁻¹ *
          (dPhi_dTheta (I τ) (φ τ) *
              g1 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ +
            dPhi_dDelta (I τ) (φ τ) *
              g2 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ)) S τ)
    (hρ : HasDerivWithinAt ρ
      (ε * g3 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ) S τ) :
    HasDerivWithinAt (fun s ↦ (aaTheta (I s) (φ s), aaDelta (I s) (φ s), ρ s))
      (twoModeVectorField k P μ₁ μ₂ β₁ ε τ
        (aaTheta (I τ) (φ τ), aaDelta (I τ) (φ τ), ρ τ)) S τ := by
  set θ := aaTheta (I τ) (φ τ)
  set Δ := aaDelta (I τ) (φ τ)
  set G1 := g1 k P μ₁ μ₂ β₁ θ Δ τ
  set G2 := g2 k P μ₁ μ₂ β₁ θ Δ τ
  set s := Real.sqrt (1 - I τ ^ 2)
  set D2 := I τ ^ 2 + (1 - I τ ^ 2) * Real.sin (φ τ) ^ 2
  set D := Real.sqrt D2
  have hs0 : s ≠ 0 := (sqrt_one_sub_sq_pos hI_mem).ne'
  have hD0 : D ≠ 0 := (aaDenom_pos hI_mem (φ τ)).ne'
  have hD2_0 : D2 ≠ 0 := (aaDenomSq_pos hI_mem (φ τ)).ne'
  have hD_sq : D ^ 2 = D2 := Real.sq_sqrt (aaDenomSq_pos hI_mem (φ τ)).le
  have hD2_cs : D2 = I τ ^ 2 * Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2 :=
    aaDenomSq_eq_cos_sin (φ τ)
  have hcos2θ : Real.cos (2 * θ) = s * Real.cos (φ τ) := cos_two_mul_aaTheta hI_mem (φ τ)
  have hsin2θ : Real.sin (2 * θ) = D := sin_two_mul_aaTheta hI_mem (φ τ)
  have hsinΔ : Real.sin Δ = I τ / D := sin_aaDelta hI_mem (φ τ)
  have hcosΔ : Real.cos Δ = -(s * Real.sin (φ τ)) / D := cos_aaDelta hI_mem (φ τ)
  have hdI_dθ : dFirstIntegral_dTheta θ Δ = 2 * I τ * s * Real.cos (φ τ) / D := by
    rw [dFirstIntegral_dTheta_def, hcos2θ, hsinΔ]; ring
  have hdI_dΔ : dFirstIntegral_dDelta θ Δ = -(s * Real.sin (φ τ)) := by
    rw [dFirstIntegral_dDelta_def, hsin2θ, hcosΔ]
    field_simp [hD0]
  have hθ_deriv : HasDerivWithinAt (fun u ↦ aaTheta (I u) (φ u))
      (-(ρ τ ^ 2 / (16 * (k : ℝ) ^ 3 * P ^ 3)) * Real.sin (2 * θ) * Real.sin (2 * Δ) +
        ε * (ρ τ)⁻¹ * G1) S τ := by
    refine (hasDerivWithinAt_aaTheta_comp hI_mem hI hφ).congr_deriv ?_
    rw [hdI_dθ, hdI_dΔ, dPhi_dTheta_def, dPhi_dDelta_def, hsin2θ, Real.sin_two_mul,
      hsinΔ, hcosΔ]
    change (I τ * Real.cos (φ τ) / (2 * s * D)) *
        (ε * (ρ τ)⁻¹ * (2 * I τ * s * Real.cos (φ τ) / D * G1 + -(s * Real.sin (φ τ)) * G2)) +
      (s * Real.sin (φ τ) / (2 * D)) *
        (I τ * ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) +
          ε * (ρ τ)⁻¹ * (2 * Real.sin (φ τ) / (s * D) * G1 + I τ * Real.cos (φ τ) / s * G2)) =
      -(ρ τ ^ 2 / (16 * (k : ℝ) ^ 3 * P ^ 3)) * D * (2 * (I τ / D) * (-(s * Real.sin (φ τ)) / D)) +
        ε * (ρ τ)⁻¹ * G1
    have hdrift : (s * Real.sin (φ τ) / (2 * D)) * (I τ * ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) =
        -(ρ τ ^ 2 / (16 * (k : ℝ) ^ 3 * P ^ 3)) * D *
          (2 * (I τ / D) * (-(s * Real.sin (φ τ)) / D)) := by
      field_simp [hD0]
      ring
    have hpert :
        (I τ * Real.cos (φ τ) / (2 * s * D)) *
          (ε * (ρ τ)⁻¹ * (2 * I τ * s * Real.cos (φ τ) / D * G1 + -(s * Real.sin (φ τ)) * G2)) +
        (s * Real.sin (φ τ) / (2 * D)) *
          (ε * (ρ τ)⁻¹ * (2 * Real.sin (φ τ) / (s * D) * G1 + I τ * Real.cos (φ τ) / s * G2)) =
        ε * (ρ τ)⁻¹ * G1 := by
      have hcoef1 : (I τ * Real.cos (φ τ) / (2 * s * D)) * (2 * I τ * s * Real.cos (φ τ) / D) +
          (s * Real.sin (φ τ) / (2 * D)) * (2 * Real.sin (φ τ) / (s * D)) = 1 := by
        field_simp [hs0, hD0]
        nlinarith [hD_sq, hD2_cs]
      have hcoef2 : (I τ * Real.cos (φ τ) / (2 * s * D)) * (-(s * Real.sin (φ τ))) +
          (s * Real.sin (φ τ) / (2 * D)) * (I τ * Real.cos (φ τ) / s) = 0 := by
        field_simp [hs0, hD0]
        ring
      calc
        _ = ε * (ρ τ)⁻¹ * (((I τ * Real.cos (φ τ) / (2 * s * D)) *
              (2 * I τ * s * Real.cos (φ τ) / D) +
            (s * Real.sin (φ τ) / (2 * D)) * (2 * Real.sin (φ τ) / (s * D))) * G1 +
            ((I τ * Real.cos (φ τ) / (2 * s * D)) * (-(s * Real.sin (φ τ))) +
            (s * Real.sin (φ τ) / (2 * D)) * (I τ * Real.cos (φ τ) / s)) * G2) := by ring
        _ = ε * (ρ τ)⁻¹ * (1 * G1 + 0 * G2) := by rw [hcoef1, hcoef2]
        _ = ε * (ρ τ)⁻¹ * G1 := by ring
    linarith
  have hΔ_deriv : HasDerivWithinAt (fun u ↦ aaDelta (I u) (φ u))
      ((ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) * Real.cos (2 * θ) * Real.sin Δ ^ 2 +
        ε * (ρ τ)⁻¹ * G2) S τ := by
    refine (hasDerivWithinAt_aaDelta_comp hI_mem hI hφ).congr_deriv ?_
    rw [hdI_dθ, hdI_dΔ, dPhi_dTheta_def, dPhi_dDelta_def, hcos2θ, hsinΔ]
    change (-Real.sin (φ τ) / (s * D2)) *
        (ε * (ρ τ)⁻¹ * (2 * I τ * s * Real.cos (φ τ) / D * G1 + -(s * Real.sin (φ τ)) * G2)) +
      (I τ * s * Real.cos (φ τ) / D2) *
        (I τ * ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) +
          ε * (ρ τ)⁻¹ * (2 * Real.sin (φ τ) / (s * D) * G1 + I τ * Real.cos (φ τ) / s * G2)) =
      (ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) * (s * Real.cos (φ τ)) * (I τ / D) ^ 2 +
        ε * (ρ τ)⁻¹ * G2
    have hdrift : (I τ * s * Real.cos (φ τ) / D2) * (I τ * ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) =
        (ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) * (s * Real.cos (φ τ)) * (I τ / D) ^ 2 := by
      rw [div_pow, hD_sq]
      ring
    have hpert :
        (-Real.sin (φ τ) / (s * D2)) *
          (ε * (ρ τ)⁻¹ * (2 * I τ * s * Real.cos (φ τ) / D * G1 + -(s * Real.sin (φ τ)) * G2)) +
        (I τ * s * Real.cos (φ τ) / D2) *
          (ε * (ρ τ)⁻¹ * (2 * Real.sin (φ τ) / (s * D) * G1 + I τ * Real.cos (φ τ) / s * G2)) =
        ε * (ρ τ)⁻¹ * G2 := by
      have hcoef1 : (-Real.sin (φ τ) / (s * D2)) * (2 * I τ * s * Real.cos (φ τ) / D) +
          (I τ * s * Real.cos (φ τ) / D2) * (2 * Real.sin (φ τ) / (s * D)) = 0 := by
        field_simp [hs0, hD0, hD2_0]
        ring
      have hcoef2 : (-Real.sin (φ τ) / (s * D2)) * (-(s * Real.sin (φ τ))) +
          (I τ * s * Real.cos (φ τ) / D2) * (I τ * Real.cos (φ τ) / s) = 1 := by
        field_simp [hs0, hD2_0]
        nlinarith [hD2_cs]
      calc
        _ = ε * (ρ τ)⁻¹ * (((-Real.sin (φ τ) / (s * D2)) *
              (2 * I τ * s * Real.cos (φ τ) / D) +
            (I τ * s * Real.cos (φ τ) / D2) * (2 * Real.sin (φ τ) / (s * D))) * G1 +
            ((-Real.sin (φ τ) / (s * D2)) * (-(s * Real.sin (φ τ))) +
            (I τ * s * Real.cos (φ τ) / D2) * (I τ * Real.cos (φ τ) / s)) * G2) := by ring
        _ = ε * (ρ τ)⁻¹ * (0 * G1 + 1 * G2) := by rw [hcoef1, hcoef2]
        _ = ε * (ρ τ)⁻¹ * G2 := by ring
    linarith
  rw [twoModeVectorField_def]
  exact hθ_deriv.prodMk (hΔ_deriv.prodMk hρ)

/-- Pushforward of the action-angle ODE system to the perturbed two-mode ODE at a point `τ`. -/
theorem hasDerivAt_twoMode_of_aa {k : ℕ} {P μ₁ μ₂ β₁ ε : ℝ}
    {I φ ρ : ℝ → ℝ} {τ : ℝ}
    (hI_mem : I τ ∈ Ioo (0 : ℝ) 1)
    (hI : HasDerivAt I
      (ε * (ρ τ)⁻¹ *
        (dFirstIntegral_dTheta (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) *
            g1 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ +
          dFirstIntegral_dDelta (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) *
            g2 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ)) τ)
    (hφ : HasDerivAt φ
      (I τ * (ρ τ) ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) +
        ε * (ρ τ)⁻¹ *
          (dPhi_dTheta (I τ) (φ τ) *
              g1 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ +
            dPhi_dDelta (I τ) (φ τ) *
              g2 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ)) τ)
    (hρ : HasDerivAt ρ
      (ε * g3 k P μ₁ μ₂ β₁ (aaTheta (I τ) (φ τ)) (aaDelta (I τ) (φ τ)) τ) τ) :
    HasDerivAt (fun s ↦ (aaTheta (I s) (φ s), aaDelta (I s) (φ s), ρ s))
      (twoModeVectorField k P μ₁ μ₂ β₁ ε τ
        (aaTheta (I τ) (φ τ), aaDelta (I τ) (φ τ), ρ τ)) τ := by
  rw [← hasDerivWithinAt_univ] at hI hφ hρ ⊢
  exact hasDerivWithinAt_twoMode_of_aa hI_mem hI hφ hρ

/-! ### Unperturbed Slow System and Exact Solution -/

/-- The function `firstIntegral θ Δ = sin(2θ) sin(Δ)` is conserved along every solution of the
unperturbed slow system. -/
theorem hasDerivAt_firstIntegral_of_slowEq {θ Δ : ℝ → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (unpertSlowField (θ t, Δ t)).1 t)
    (hΔ : HasDerivAt Δ (unpertSlowField (θ t, Δ t)).2 t) :
    HasDerivAt (fun s ↦ firstIntegral (θ s) (Δ s)) 0 t := by
  have h2θ : HasDerivAt (fun s ↦ Real.sin (2 * θ s))
      (Real.cos (2 * θ t) * (2 * (unpertSlowField (θ t, Δ t)).1)) t :=
    (hθ.const_mul 2).sin
  have hsinΔ : HasDerivAt (fun s ↦ Real.sin (Δ s))
      (Real.cos (Δ t) * (unpertSlowField (θ t, Δ t)).2) t :=
    hΔ.sin
  have hprod := h2θ.mul hsinΔ
  have hfun : (fun s ↦ firstIntegral (θ s) (Δ s)) =
      fun s ↦ Real.sin (2 * θ s) * Real.sin (Δ s) := by
    ext s; exact firstIntegral_def (θ s) (Δ s)
  rw [hfun]
  refine hprod.congr_deriv ?_
  rw [unpertSlowField_def]
  simp only [Real.sin_two_mul]
  ring

/-- Time rescaling `τ₂ = (ρ² / (8 k³ P³)) τ` converts the unperturbed two-mode ODE with constant
`ρ` into the autonomous slow system. -/
theorem timeRescale_eq29a_iff_eq32 {k : ℕ} {P μ₁ μ₂ β₁ ρ : ℝ}
    (hk : 0 < k) (hP : P ≠ 0) (hρ : ρ ≠ 0)
    (θ Δ : ℝ → ℝ) (τ : ℝ) :
    let c := ρ ^ 2 / (8 * (k : ℝ) ^ 3 * P ^ 3)
    HasDerivAt (fun s ↦ (θ (c * s), Δ (c * s), ρ))
      (twoModeVectorField k P μ₁ μ₂ β₁ 0 τ (θ (c * τ), Δ (c * τ), ρ)) τ ↔
    HasDerivAt (fun s ↦ (θ s, Δ s))
      (unpertSlowField (θ (c * τ), Δ (c * τ))) (c * τ) := by
  intro c
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hc0 : c ≠ 0 := by
    change ρ ^ 2 / (8 * (k : ℝ) ^ 3 * P ^ 3) ≠ 0
    positivity
  have hvec : twoModeVectorField k P μ₁ μ₂ β₁ 0 τ (θ (c * τ), Δ (c * τ), ρ) =
      (c * (unpertSlowField (θ (c * τ), Δ (c * τ))).1,
       c * (unpertSlowField (θ (c * τ), Δ (c * τ))).2, 0) := by
    rw [twoModeVectorField_def, unpertSlowField_def]
    simp only [zero_mul, add_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change -(ρ ^ 2 / (16 * (k : ℝ) ^ 3 * P ^ 3)) *
          Real.sin (2 * θ (c * τ)) * Real.sin (2 * Δ (c * τ)) =
        (ρ ^ 2 / (8 * (k : ℝ) ^ 3 * P ^ 3)) *
          (-(1 / 2 : ℝ) * Real.sin (2 * θ (c * τ)) * Real.sin (2 * Δ (c * τ)))
      ring
    · change (ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) *
          Real.cos (2 * θ (c * τ)) * Real.sin (Δ (c * τ)) ^ 2 =
        (ρ ^ 2 / (8 * (k : ℝ) ^ 3 * P ^ 3)) *
          (2 * Real.cos (2 * θ (c * τ)) * Real.sin (Δ (c * τ)) ^ 2)
      ring
  constructor
  · intro h
    rw [hvec] at h
    have hθ_c := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
      (p := (θ (c * τ), Δ (c * τ), ρ))).comp_hasDerivAt τ h
    have hΔρ_c := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)
      (p := (θ (c * τ), Δ (c * τ), ρ))).comp_hasDerivAt τ h
    have hΔ_c := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := (Δ (c * τ), ρ))).comp_hasDerivAt τ hΔρ_c
    have hlin : HasDerivAt (fun u ↦ c⁻¹ * u) c⁻¹ (c * τ) := by
      simpa using (hasDerivAt_id (c * τ)).const_mul c⁻¹
    have hτ : c⁻¹ * (c * τ) = τ := inv_mul_cancel_left₀ hc0 τ
    have hθ : HasDerivAt θ (unpertSlowField (θ (c * τ), Δ (c * τ))).1 (c * τ) := by
      have hcomp := (hτ.symm ▸ hθ_c).comp (c * τ) hlin
      have heq : ((Prod.fst ∘ fun s ↦ (θ (c * s), Δ (c * s), ρ)) ∘ fun u ↦ c⁻¹ * u) = θ := by
        ext u; exact congrArg θ (mul_inv_cancel_left₀ hc0 u)
      rw [heq] at hcomp
      refine hcomp.congr_deriv ?_
      rw [hτ]
      change c * (unpertSlowField (θ (c * τ), Δ (c * τ))).1 * c⁻¹ =
        (unpertSlowField (θ (c * τ), Δ (c * τ))).1
      field_simp [hc0]
    have hΔ : HasDerivAt Δ (unpertSlowField (θ (c * τ), Δ (c * τ))).2 (c * τ) := by
      have hcomp := (hτ.symm ▸ hΔ_c).comp (c * τ) hlin
      have heq : ((Prod.fst ∘ Prod.snd ∘ fun s ↦ (θ (c * s), Δ (c * s), ρ)) ∘
          fun u ↦ c⁻¹ * u) = Δ := by
        ext u; exact congrArg Δ (mul_inv_cancel_left₀ hc0 u)
      rw [heq] at hcomp
      refine hcomp.congr_deriv ?_
      rw [hτ]
      change c * (unpertSlowField (θ (c * τ), Δ (c * τ))).2 * c⁻¹ =
        (unpertSlowField (θ (c * τ), Δ (c * τ))).2
      field_simp [hc0]
    exact hθ.prodMk hΔ
  · intro h
    rw [hvec]
    have hlin : HasDerivAt (fun s ↦ c * s) c τ := by
      simpa using (hasDerivAt_id τ).const_mul c
    have hθ : HasDerivAt (fun s ↦ θ (c * s))
        (c * (unpertSlowField (θ (c * τ), Δ (c * τ))).1) τ := by
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := (θ (c * τ), Δ (c * τ)))).comp_hasDerivAt (c * τ) h).comp τ hlin
      exact h1.congr_deriv (mul_comm _ _)
    have hΔ : HasDerivAt (fun s ↦ Δ (c * s))
        (c * (unpertSlowField (θ (c * τ), Δ (c * τ))).2) τ := by
      have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := (θ (c * τ), Δ (c * τ)))).comp_hasDerivAt (c * τ) h).comp τ hlin
      exact h1.congr_deriv (mul_comm _ _)
    exact hθ.prodMk (hΔ.prodMk (hasDerivAt_const τ ρ))

/-- For `K ∈ (0, 1)`, `(slowTheta K, slowDelta K)` solves the unperturbed slow system for all
`τ₂ : ℝ`. -/
theorem hasDerivAt_slowSolution {K : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1) (τ₂ : ℝ) :
    HasDerivAt (fun s ↦ (slowTheta K s, slowDelta K s))
      (unpertSlowField (slowTheta K τ₂, slowDelta K τ₂)) τ₂ := by
  have hI : HasDerivAt (fun _ : ℝ ↦ K) 0 τ₂ := hasDerivAt_const τ₂ K
  have hφ : HasDerivAt (fun s : ℝ ↦ 2 * K * s) (2 * K) τ₂ := by
    simpa using (hasDerivAt_id τ₂).const_mul (2 * K)
  have hs0 : Real.sqrt (1 - K ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hK).ne'
  have hD0 : Real.sqrt (K ^ 2 + (1 - K ^ 2) * Real.sin (2 * K * τ₂) ^ 2) ≠ 0 :=
    (aaDenom_pos hK (2 * K * τ₂)).ne'
  have hD2 : Real.sqrt (K ^ 2 + (1 - K ^ 2) * Real.sin (2 * K * τ₂) ^ 2) ^ 2 =
      K ^ 2 + (1 - K ^ 2) * Real.sin (2 * K * τ₂) ^ 2 :=
    Real.sq_sqrt (aaDenomSq_pos hK (2 * K * τ₂)).le
  have hθ : HasDerivAt (slowTheta K) (unpertSlowField (slowTheta K τ₂, slowDelta K τ₂)).1 τ₂ := by
    have h1 := hasDerivAt_aaTheta_comp hK hI hφ
    have hfun : (fun s ↦ aaTheta K (2 * K * s)) = slowTheta K := by
      ext s; exact (slowTheta_eq_aaTheta K s).symm
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    rw [unpertSlowField_def, slowTheta_eq_aaTheta, slowDelta_eq_aaDelta]
    dsimp only
    rw [sin_two_mul_aaTheta hK, Real.sin_two_mul, sin_aaDelta hK, cos_aaDelta hK]
    field_simp [hs0, hD0]
    ring
  have hΔ : HasDerivAt (slowDelta K) (unpertSlowField (slowTheta K τ₂, slowDelta K τ₂)).2 τ₂ := by
    have h1 := hasDerivAt_aaDelta_comp hK hI hφ
    have hfun : (fun s ↦ aaDelta K (2 * K * s)) = slowDelta K := by
      ext s; exact (slowDelta_eq_aaDelta K s).symm
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    rw [unpertSlowField_def, slowTheta_eq_aaTheta, slowDelta_eq_aaDelta]
    dsimp only
    rw [cos_two_mul_aaTheta hK, sin_aaDelta hK, div_pow, hD2]
    ring
  exact hθ.prodMk hΔ

/-- Initial condition `slowTheta (sin (2 θ₀)) 0 = θ₀` for `θ₀ ∈ (0, π / 4)`. -/
theorem slowTheta_zero {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 4)) :
    slowTheta (Real.sin (2 * θ₀)) 0 = θ₀ := by
  rw [slowTheta_def, mul_zero, Real.cos_zero, mul_one]
  have hcos_pos : 0 < Real.cos (2 * θ₀) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2]⟩
  have hsq : 1 - Real.sin (2 * θ₀) ^ 2 = Real.cos (2 * θ₀) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * θ₀)]
  rw [hsq, Real.sqrt_sq hcos_pos.le,
    Real.arccos_cos (by linarith [hθ₀.1]) (by linarith [hθ₀.2, Real.pi_pos])]
  ring

/-- Initial condition `slowDelta K 0 = π / 2`. -/
theorem slowDelta_zero (K : ℝ) : slowDelta K 0 = Real.pi / 2 := by
  rw [slowDelta_def, mul_zero, Real.sin_zero, mul_zero, Real.arctan_zero, add_zero]

/-- Conservation of the first integral along `(slowTheta K, slowDelta K)`. -/
theorem firstIntegral_slowSolution {K : ℝ} (hK : K ∈ Ioo (0 : ℝ) 1) (τ₂ : ℝ) :
    firstIntegral (slowTheta K τ₂) (slowDelta K τ₂) = K := by
  rw [slowTheta_eq_aaTheta, slowDelta_eq_aaDelta]
  exact firstIntegral_aa hK (2 * K * τ₂)

/-- `π / K`-periodicity of `slowTheta K` for `K ≠ 0`. -/
theorem slowTheta_periodic {K : ℝ} (hK : K ≠ 0) :
    Function.Periodic (slowTheta K) (Real.pi / K) := by
  intro τ₂
  rw [slowTheta_eq_aaTheta, slowTheta_eq_aaTheta]
  have harg : 2 * K * (τ₂ + Real.pi / K) = 2 * K * τ₂ + 2 * Real.pi := by
    field_simp [hK]
  rw [harg, aaTheta_add_two_pi]

/-- `π / K`-periodicity of `slowDelta K` for `K ≠ 0`. -/
theorem slowDelta_periodic {K : ℝ} (hK : K ≠ 0) :
    Function.Periodic (slowDelta K) (Real.pi / K) := by
  intro τ₂
  rw [slowDelta_eq_aaDelta, slowDelta_eq_aaDelta]
  have harg : 2 * K * (τ₂ + Real.pi / K) = 2 * K * τ₂ + 2 * Real.pi := by
    field_simp [hK]
  rw [harg, aaDelta_add_two_pi]

/-- Half-period reflection symmetry `slowTheta K (τ₂ + π / (2 K)) = π / 2 - slowTheta K τ₂`. -/
theorem slowTheta_half_period {K : ℝ} (hK : K ≠ 0) (τ₂ : ℝ) :
    slowTheta K (τ₂ + Real.pi / (2 * K)) = Real.pi / 2 - slowTheta K τ₂ := by
  rw [slowTheta_eq_aaTheta, slowTheta_eq_aaTheta]
  have harg : 2 * K * (τ₂ + Real.pi / (2 * K)) = 2 * K * τ₂ + Real.pi := by
    field_simp [hK]
  rw [harg, aaTheta_add_pi]

/-- Half-period reflection symmetry `slowDelta K (τ₂ + π / (2 K)) = π - slowDelta K τ₂`. -/
theorem slowDelta_half_period {K : ℝ} (hK : K ≠ 0) (τ₂ : ℝ) :
    slowDelta K (τ₂ + Real.pi / (2 * K)) = Real.pi - slowDelta K τ₂ := by
  rw [slowDelta_eq_aaDelta, slowDelta_eq_aaDelta]
  have harg : 2 * K * (τ₂ + Real.pi / (2 * K)) = 2 * K * τ₂ + Real.pi := by
    field_simp [hK]
  rw [harg, aaDelta_add_pi]

/-! ### Quadrature and Period Integral Formulas -/

/-- Exact quadrature formula for the slow time `τ₂(θ)` along the ascending half-orbit from
`θ₀` to `θ ∈ [θ₀, π / 2 - θ₀]`. -/
theorem integral_tau2_eq {θ₀ θ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 4))
    (hθ : θ ∈ Icc θ₀ (Real.pi / 2 - θ₀)) :
    let K := Real.sin (2 * θ₀)
    ∫ u in θ₀..θ,
        (1 / K) * (Real.sin (2 * u) / Real.sqrt (Real.sin (2 * u) ^ 2 - K ^ 2)) =
      (1 / (2 * K)) *
        (Real.pi / 2 - Real.arcsin (Real.cos (2 * θ) / Real.sqrt (1 - K ^ 2))) := by
  intro K
  have hK_pos : 0 < K :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2, Real.pi_pos])
  have hcos0_pos : 0 < Real.cos (2 * θ₀) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2]⟩
  have hsqK : 1 - K ^ 2 = Real.cos (2 * θ₀) ^ 2 := by
    dsimp only [K]
    linarith [Real.sin_sq_add_cos_sq (2 * θ₀)]
  have hsqrtK : Real.sqrt (1 - K ^ 2) = Real.cos (2 * θ₀) := by
    rw [hsqK, Real.sqrt_sq hcos0_pos.le]
  have hsqrtK_pos : 0 < Real.sqrt (1 - K ^ 2) := by
    rw [hsqrtK]; exact hcos0_pos
  set F : ℝ → ℝ := fun u ↦
    (1 / (2 * K)) * (Real.pi / 2 - Real.arcsin (Real.cos (2 * u) / Real.sqrt (1 - K ^ 2)))
  set f : ℝ → ℝ := fun u ↦
    (1 / K) * (Real.sin (2 * u) / Real.sqrt (Real.sin (2 * u) ^ 2 - K ^ 2))
  have hF_cont : ContinuousOn F (Icc θ₀ θ) := by
    have hcont : Continuous F := by
      refine continuous_const.mul (continuous_const.sub ?_)
      exact Real.continuous_arcsin.comp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const _)
    exact hcont.continuousOn
  have hF_deriv : ∀ u ∈ Ioo θ₀ θ, HasDerivAt F (f u) u := by
    intro u hu
    have hu_lt : u < Real.pi / 2 - θ₀ := lt_of_lt_of_le hu.2 hθ.2
    have h2u_mem : 2 * u ∈ Ioo (2 * θ₀) (Real.pi - 2 * θ₀) :=
      ⟨by linarith [hu.1], by linarith⟩
    have hcos_lt : Real.cos (2 * u) < Real.cos (2 * θ₀) :=
      Real.strictAntiOn_cos ⟨by linarith [hθ₀.1], by linarith [hθ₀.2, Real.pi_pos]⟩
        ⟨by linarith [hθ₀.1, hu.1], by linarith [hθ₀.1, hu_lt]⟩ h2u_mem.1
    have hcos_gt : -Real.cos (2 * θ₀) < Real.cos (2 * u) := by
      have h1 : Real.cos (Real.pi - 2 * θ₀) < Real.cos (2 * u) :=
        Real.strictAntiOn_cos ⟨by linarith [hθ₀.1, hu.1], by linarith [hθ₀.1, hu_lt]⟩
          ⟨by linarith [hθ₀.2, Real.pi_pos], by linarith [hθ₀.1]⟩ h2u_mem.2
      rwa [Real.cos_pi_sub] at h1
    have hv_lt : Real.cos (2 * u) / Real.sqrt (1 - K ^ 2) < 1 := by
      rw [div_lt_one hsqrtK_pos, hsqrtK]
      exact hcos_lt
    have hv_gt : -1 < Real.cos (2 * u) / Real.sqrt (1 - K ^ 2) := by
      rw [lt_div_iff₀ hsqrtK_pos, hsqrtK]
      linarith
    have hsin2u_pos : 0 < Real.sin (2 * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1, hu.1]) (by linarith [hθ₀.1, hu_lt])
    have hdiff_pos : 0 < Real.sin (2 * u) ^ 2 - K ^ 2 := by
      have hcos_sq_lt : Real.cos (2 * u) ^ 2 < Real.cos (2 * θ₀) ^ 2 := by
        nlinarith [hcos_lt, hcos_gt]
      have h1 := Real.sin_sq_add_cos_sq (2 * u)
      nlinarith [hsqK]
    have hv : HasDerivAt (fun x ↦ Real.cos (2 * x) / Real.sqrt (1 - K ^ 2))
        ((-Real.sin (2 * u) * 2) / Real.sqrt (1 - K ^ 2)) u := by
      have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact (h2x.cos).div_const _
    have harcsin := (Real.hasDerivAt_arcsin hv_gt.ne' hv_lt.ne).comp u hv
    have hsub := (hasDerivAt_const u (Real.pi / 2)).sub harcsin
    have hfull := hsub.const_mul (1 / (2 * K))
    refine hfull.congr_deriv ?_
    have h1sub : 1 - (Real.cos (2 * u) / Real.sqrt (1 - K ^ 2)) ^ 2 =
        (Real.sin (2 * u) ^ 2 - K ^ 2) / (1 - K ^ 2) := by
      have hsq : Real.sqrt (1 - K ^ 2) ^ 2 = 1 - K ^ 2 := Real.sq_sqrt (by nlinarith)
      have hcs : Real.cos (2 * u) ^ 2 = 1 - Real.sin (2 * u) ^ 2 := Real.cos_sq' (2 * u)
      have h1K0 : 1 - K ^ 2 ≠ 0 := by nlinarith [hsqK, hcos0_pos]
      rw [div_pow, hsq, hcs]
      field_simp [h1K0]
      ring
    rw [h1sub, Real.sqrt_div hdiff_pos.le]
    have hsdiff0 : Real.sqrt (Real.sin (2 * u) ^ 2 - K ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hdiff_pos).ne'
    have hsK0 : Real.sqrt (1 - K ^ 2) ≠ 0 := hsqrtK_pos.ne'
    have hK0 : K ≠ 0 := hK_pos.ne'
    dsimp only [f]
    field_simp [hsdiff0, hsK0, hK0]
    ring
  have hf_nonneg : ∀ u ∈ Ioo θ₀ θ, 0 ≤ f u := by
    intro u hu
    have hu_lt : u < Real.pi / 2 - θ₀ := lt_of_lt_of_le hu.2 hθ.2
    have hsin2u_pos : 0 < Real.sin (2 * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1, hu.1]) (by linarith [hθ₀.1, hu_lt])
    dsimp only [f]
    positivity
  have hint : IntervalIntegrable f volume θ₀ θ := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (by rwa [uIcc_of_le hθ.1]) ?_ ?_
    · rw [min_eq_left hθ.1, max_eq_right hθ.1]
      exact hF_deriv
    · rw [min_eq_left hθ.1, max_eq_right hθ.1]
      exact hf_nonneg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 hF_cont hF_deriv hint
  have hF0 : F θ₀ = 0 := by
    dsimp only [F]
    rw [hsqrtK, div_self hcos0_pos.ne', Real.arcsin_one, sub_self, mul_zero]
  rw [hftc, hF0, sub_zero]

/-- Exact period integral identity `(2 / K) ∫_{θ₀}^{π/2 - θ₀} (1 - K² / sin²(2u))^{-1/2} du = π / K`
for `θ₀ ∈ (0, π / 4)` and `K = sin(2 θ₀)`. -/
theorem period_integral_eq {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo (0 : ℝ) (Real.pi / 4)) :
    let K := Real.sin (2 * θ₀)
    (2 / K) *
        ∫ u in θ₀..(Real.pi / 2 - θ₀),
          (Real.sqrt (1 - Real.sin (2 * θ₀) ^ 2 / Real.sin (2 * u) ^ 2))⁻¹ =
      Real.pi / K := by
  intro K
  have hle : θ₀ ≤ Real.pi / 2 - θ₀ := by linarith [hθ₀.2]
  have hK_pos : 0 < K :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2, Real.pi_pos])
  have hcos0_pos : 0 < Real.cos (2 * θ₀) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2]⟩
  have hsqrtK : Real.sqrt (1 - K ^ 2) = Real.cos (2 * θ₀) := by
    have hsqK : 1 - K ^ 2 = Real.cos (2 * θ₀) ^ 2 := by
      dsimp only [K]; linarith [Real.sin_sq_add_cos_sq (2 * θ₀)]
    rw [hsqK, Real.sqrt_sq hcos0_pos.le]
  have hcongr :
      ∫ u in θ₀..(Real.pi / 2 - θ₀),
          (Real.sqrt (1 - K ^ 2 / Real.sin (2 * u) ^ 2))⁻¹ =
        K * ∫ u in θ₀..(Real.pi / 2 - θ₀),
          (1 / K) * (Real.sin (2 * u) / Real.sqrt (Real.sin (2 * u) ^ 2 - K ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [uIoc_of_le hle] at hu
    have hsin_pos : 0 < Real.sin (2 * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1, hu.1]) (by linarith [hθ₀.1, hu.2])
    have h1 : 1 - K ^ 2 / Real.sin (2 * u) ^ 2 =
        (Real.sin (2 * u) ^ 2 - K ^ 2) / Real.sin (2 * u) ^ 2 := by
      field_simp [hsin_pos.ne']
    have hdiff_nonneg : 0 ≤ Real.sin (2 * u) ^ 2 - K ^ 2 := by
      have h2u_ge : 2 * θ₀ ≤ 2 * u := by linarith [hu.1]
      have h2u_le : 2 * u ≤ Real.pi - 2 * θ₀ := by linarith [hu.2]
      have hcos_le : Real.cos (2 * u) ≤ Real.cos (2 * θ₀) :=
        Real.antitoneOn_cos ⟨by linarith [hθ₀.1], by linarith [hθ₀.2, Real.pi_pos]⟩
          ⟨by linarith [hθ₀.1, hu.1], by linarith [hθ₀.1, hu.2]⟩ h2u_ge
      have hcos_ge : -Real.cos (2 * θ₀) ≤ Real.cos (2 * u) := by
        have h' : Real.cos (Real.pi - 2 * θ₀) ≤ Real.cos (2 * u) :=
          Real.antitoneOn_cos ⟨by linarith [hθ₀.1, hu.1], by linarith [hθ₀.1, hu.2]⟩
            ⟨by linarith [hθ₀.2, Real.pi_pos], by linarith [hθ₀.1]⟩ h2u_le
        rwa [Real.cos_pi_sub] at h'
      have hcos_sq : Real.cos (2 * u) ^ 2 ≤ Real.cos (2 * θ₀) ^ 2 := by nlinarith
      have h1s := Real.sin_sq_add_cos_sq (2 * u)
      have h2s := Real.sin_sq_add_cos_sq (2 * θ₀)
      dsimp only [K]
      nlinarith
    rw [h1, Real.sqrt_div hdiff_nonneg, Real.sqrt_sq hsin_pos.le, inv_div]
    field_simp [hK_pos.ne']
  have heval := integral_tau2_eq hθ₀ ⟨hle, le_rfl⟩
  dsimp only at heval
  have hcos_end : Real.cos (2 * (Real.pi / 2 - θ₀)) / Real.sqrt (1 - K ^ 2) = -1 := by
    have h2 : 2 * (Real.pi / 2 - θ₀) = Real.pi - 2 * θ₀ := by ring
    rw [h2, Real.cos_pi_sub, hsqrtK, neg_div, div_self hcos0_pos.ne']
  change (2 / K) * ∫ u in θ₀..(Real.pi / 2 - θ₀),
      (Real.sqrt (1 - K ^ 2 / Real.sin (2 * u) ^ 2))⁻¹ = Real.pi / K
  rw [hcos_end, Real.arcsin_neg, Real.arcsin_one] at heval
  rw [hcongr, heval]
  dsimp only [K] at hK_pos ⊢
  field_simp [hK_pos.ne']
  ring

/-! ### Unperturbed Two-Mode Periodic Orbits and Resonant Family -/

/-- General family of periodic orbits of the unperturbed two-mode system for any `K ∈ (0, 1)`
and `ρ > 0`, with period `8 k³ P³ π / (K ρ²)`. -/
theorem unpert_general_solution_isPeriodic {k : ℕ} {P ρ K : ℝ} (μ₁ μ₂ β₁ : ℝ)
    (hk : 0 < k) (hP : 0 < P) (hρ : 0 < ρ) (hK : K ∈ Ioo (0 : ℝ) 1) :
    ODE.IsNonautPeriodicODESol
      (8 * (k : ℝ) ^ 3 * P ^ 3 * Real.pi / (K * ρ ^ 2))
      (twoModeVectorField k P μ₁ μ₂ β₁ 0)
      (fun τ ↦
        (aaTheta K (K * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) * τ),
         aaDelta K (K * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) * τ), ρ)) := by
  rw [ODE.isNonautPeriodicODESol_iff]
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK0 : K ≠ 0 := hK.1.ne'
  refine ⟨?_, ?_⟩
  · intro τ
    have harg :
        K * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) *
          (τ + 8 * (k : ℝ) ^ 3 * P ^ 3 * Real.pi / (K * ρ ^ 2)) =
        K * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) * τ + 2 * Real.pi := by
      field_simp [hk'.ne', hP.ne', hρ.ne', hK0]
      ring
    simp only [harg, aaTheta_add_two_pi, aaDelta_add_two_pi]
  · intro τ
    have harg : ∀ s : ℝ,
        2 * K * (ρ ^ 2 / (8 * (k : ℝ) ^ 3 * P ^ 3) * s) =
          K * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) * s := by
      intro s
      ring
    have hres := (timeRescale_eq29a_iff_eq32 (k := k) (P := P) (μ₁ := μ₁) (μ₂ := μ₂)
      (β₁ := β₁) (ρ := ρ) hk hP.ne' hρ.ne' (slowTheta K) (slowDelta K) τ).mpr
      (hasDerivAt_slowSolution hK (ρ ^ 2 / (8 * (k : ℝ) ^ 3 * P ^ 3) * τ))
    simpa only [slowTheta_eq_aaTheta, slowDelta_eq_aaDelta, harg] using hres

/-- Above the threshold `rhoThreshold k P < ρ`, the resonant unperturbed orbit `unpertOrbit k P ρ`
is a `2π / P`-periodic solution of the unperturbed two-mode ODE. -/
theorem unpertOrbit_isNonautPeriodicODESol {k : ℕ} {P ρ : ℝ} (μ₁ μ₂ β₁ : ℝ)
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) :
    ODE.IsNonautPeriodicODESol (forcingPeriod P)
      (twoModeVectorField k P μ₁ μ₂ β₁ 0) (unpertOrbit k P ρ) := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hρ_pos : 0 < ρ := (rhoThreshold_pos hk hP).trans hρ
  have hK : resonantK k P ρ ∈ Ioo (0 : ℝ) 1 := resonantK_mem_Ioo hk hP hρ
  have hper : 8 * (k : ℝ) ^ 3 * P ^ 3 * Real.pi / (resonantK k P ρ * ρ ^ 2) =
      forcingPeriod P := by
    rw [resonantK_def, forcingPeriod_def]
    field_simp [hk'.ne', hP.ne', hρ_pos.ne']
    ring
  have hfreq : resonantK k P ρ * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) = P := by
    rw [resonantK_def]
    field_simp [hk'.ne', hP.ne', hρ_pos.ne']
  have horb :
      (fun τ ↦
        (aaTheta (resonantK k P ρ) (resonantK k P ρ * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) * τ),
         aaDelta (resonantK k P ρ) (resonantK k P ρ * ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3) * τ),
         ρ)) =
      unpertOrbit k P ρ := by
    ext τ
    · simp only [hfreq, unpertOrbit_def, unpertTheta_def]
    · simp only [hfreq, unpertOrbit_def, unpertDelta_def]
    · simp only [unpertOrbit_def]
  have hgen := unpert_general_solution_isPeriodic μ₁ μ₂ β₁ hk hP hρ_pos hK
  rwa [hper, horb] at hgen

/-- The resonant unperturbed orbit has constant first integral `resonantK k P ρ`. -/
theorem firstIntegral_unpertOrbit {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    firstIntegral (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) = resonantK k P ρ := by
  rw [unpertTheta_def, unpertDelta_def]
  exact firstIntegral_aa (resonantK_mem_Ioo hk hP hρ) (P * τ)

/-- Range bound `unpertTheta k P ρ τ ∈ (0, π / 2)` above the threshold. -/
theorem unpertTheta_mem_Ioo {k : ℕ} {P ρ : ℝ}
    (hk : 0 < k) (hP : 0 < P) (hρ : rhoThreshold k P < ρ) (τ : ℝ) :
    unpertTheta k P ρ τ ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  rw [unpertTheta_def]
  exact aaTheta_mem_Ioo (resonantK_mem_Ioo hk hP hρ) (P * τ)

/-- Range bound `unpertDelta k P ρ τ ∈ (0, π)`. -/
theorem unpertDelta_mem_Ioo (k : ℕ) (P ρ τ : ℝ) :
    unpertDelta k P ρ τ ∈ Ioo (0 : ℝ) Real.pi := by
  rw [unpertDelta_def]
  exact aaDelta_mem_Ioo (resonantK k P ρ) (P * τ)

/-- Time-reversal symmetry `unpertTheta k P ρ (T - τ) = unpertTheta k P ρ τ`. -/
theorem unpertTheta_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (ρ τ : ℝ) :
    unpertTheta k P ρ (forcingPeriod P - τ) = unpertTheta k P ρ τ := by
  rw [unpertTheta_def, unpertTheta_def]
  have harg : P * (forcingPeriod P - τ) = -(P * τ) + 2 * Real.pi := by
    rw [forcingPeriod_def]
    field_simp [hP]
    ring
  rw [harg, aaTheta_add_two_pi, aaTheta_neg]

/-- Time-reversal reflection symmetry `unpertDelta k P ρ (T - τ) = π - unpertDelta k P ρ τ`. -/
theorem unpertDelta_symm (k : ℕ) {P : ℝ} (hP : P ≠ 0) (ρ τ : ℝ) :
    unpertDelta k P ρ (forcingPeriod P - τ) = Real.pi - unpertDelta k P ρ τ := by
  rw [unpertDelta_def, unpertDelta_def]
  have harg : P * (forcingPeriod P - τ) = -(P * τ) + 2 * Real.pi := by
    rw [forcingPeriod_def]
    field_simp [hP]
    ring
  rw [harg, aaDelta_add_two_pi, aaDelta_neg]

end Papers.arxiv_2401_14227

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2401_06570.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Discrete Polarised Curves, Darboux Transformations, and Monodromy

Formalization of the integrable theory of discrete polarised curves, their associated 1-parameter
families of connections, Darboux transformations, linearized Riccati equations, monodromy matrices,
and resonance points from Joseph Cho, Katrin Leschke, and Yuta Ogata, *Discrete constant mean
curvature cylinders and isothermic tori* (`arXiv:2401.06570v1`,
`CLO_discTori.tex`, Section 2.3 and Section 4.1).

## Main declarations

- `quatCrossRatio_eq_iff_third`, `quatCrossRatio_unique_third`, `quatCrossRatio_unique_fourth`:
  uniqueness of the third and fourth vertices of a division-ring cross-ratio with value distinct
  from `1`.
- `IsPolarisedCurve`, `IsArcLengthPolarised`, `curveDualForm`, `IsDualCurve`, `exists_dualCurve`:
  discrete polarised curves `f : ℤ → ℍ` with polarisation `1 / μ`, arc-length polarisation, dual
  1-form `df*`, and constructive existence of dual curves `f*`.
- `curveConnD`, `curveRetraction`, `curveConnR`, `curveConnR_eq_one_add_smul_retraction`,
  `curveConnR_eq_pairProj_combo`, `curveConnD_mulVec_ne_zero`, `curveConnR_mulVec_ne_zero`,
  `curveStepRP`, `curveConnRP`: associated 1-parameter family of connections `D(λ)`, `r(λ)`,
  retraction form `η`, projection splitting, invertibility, and induced projective connections on
  `HP¹`.
- `IsCurveDarbouxPair`, `isCurveDarbouxPair_symm`, `curveStepRP_toHP1_eq_iff`,
  `isCurveDarbouxPair_iff_parallel`: Darboux pairs of discrete polarised curves, symmetry, and
  characterization via `r(ν)^P`-parallel sections.
- `IsLinearizedRiccati`, `isLinearizedRiccati_iff_connD_parallel`, `isLinearizedRiccati_darboux`,
  `isLinearizedRiccati_a_recurrence`, `isLinearizedRiccati_of_a_recurrence`: linearized Riccati
  system for `(a, b)`, induced Darboux transform `f + a * b⁻¹`, and equivalence with the
  second-order recurrence for `a`.
- `monodromyMat`, `monodromyMatD`, `monodromyMat_eq_conj_monodromyMatD`,
  `monodromyMat_mulVec_parallel`, `monodromyMatD_mulVec_parallel`,
  `monodromyMat_eigenvector_iff_periodic`, `IsResonancePoint`,
  `isResonancePoint_iff_all_parallel_periodic`, `isResonancePoint_iff_monodromyMatD_scalar`,
  `isResonancePoint_periodic_darboux`: monodromy operators, parallel sections with multipliers,
  resonance points, scalar monodromy characterization, and periodicity of all Darboux transforms
  at resonance points.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`):
  - Section 2.3 (lines 629–708): discrete polarised curves and dual curves (lines 631–637),
    connections , , ,
    Darboux pairs  and parallel-section characterization (lines 671–674),
    linearized Riccati equation  (lines 676–690), monodromy matrix and
    resonance points (lines 692–708).
  - Section 4.1 (lines 838–842): second-order recurrence for `a` from .

## Formalization Notes

None in the statements formalized in this module.
-/

public section

open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### 1. Cross-ratio uniqueness over division rings -/

section CrossRatioUniqueness

variable {D : Type*} [DivisionRing D]

/-- Linear reformulation of `quatCrossRatio a b c d = r` in terms of the third vertex `c`. -/
theorem quatCrossRatio_eq_iff_third {a b c d r : D}
    (hab : a ≠ b) (hbc : b ≠ c) (hda : d ≠ a) :
    quatCrossRatio a b c d = r ↔
      c * (1 + (a - b)⁻¹ * r * (d - a)) = d + b * ((a - b)⁻¹ * r * (d - a)) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have h3 : d - a ≠ 0 := sub_ne_zero.mpr hda
  set u : D := (a - b)⁻¹ * r * (d - a)
  constructor
  · intro hcr
    have hstep1 : (b - c)⁻¹ * (c - d) = u := by
      have hmul := congrArg (fun x ↦ (a - b)⁻¹ * x * (d - a)) hcr
      have hl : (a - b)⁻¹ * quatCrossRatio a b c d * (d - a) = (b - c)⁻¹ * (c - d) := by
        rw [quatCrossRatio_def]
        simp only [mul_assoc]
        rw [inv_mul_cancel_left₀ h1, inv_mul_cancel₀ h3, mul_one]
      exact hl.symm.trans hmul
    have hstep2 : c - d = (b - c) * u := by
      have hmul := congrArg ((b - c) * ·) hstep1
      simpa [mul_assoc, h2] using hmul
    have hstep3 : c + c * u = d + b * u := by
      calc
        c + c * u = d + ((c - d) + c * u) := by abel
        _ = d + ((b - c) * u + c * u) := by rw [hstep2]
        _ = d + b * u := by rw [sub_mul]; abel
    simpa [mul_add, mul_one] using hstep3
  · intro hlin
    have hstep2 : c - d = (b - c) * u := by
      have h1' : c + c * u = d + b * u := by simpa [mul_add, mul_one] using hlin
      calc
        c - d = (c + c * u) - d - c * u := by abel
        _ = (d + b * u) - d - c * u := by rw [h1']
        _ = b * u - c * u := by abel
        _ = (b - c) * u := (sub_mul b c u).symm
    have hstep1 : (b - c)⁻¹ * (c - d) = u := by
      rw [hstep2, inv_mul_cancel_left₀ h2]
    rw [quatCrossRatio_def]
    calc
      (a - b) * (b - c)⁻¹ * (c - d) * (d - a)⁻¹
        = (a - b) * ((b - c)⁻¹ * (c - d)) * (d - a)⁻¹ := by simp only [mul_assoc]
      _ = (a - b) * ((a - b)⁻¹ * r * (d - a)) * (d - a)⁻¹ := by rw [hstep1]
      _ = ((a - b) * (a - b)⁻¹) * r * ((d - a) * (d - a)⁻¹) := by simp only [mul_assoc]
      _ = r := by rw [mul_inv_cancel₀ h1, one_mul, mul_inv_cancel₀ h3, mul_one]

/-- Uniqueness of the third vertex `c` of a cross-ratio with value `r ≠ 1` over any division
ring. -/
theorem quatCrossRatio_unique_third {a b c₁ c₂ d r : D}
    (hr1 : r ≠ 1) (hab : a ≠ b) (hda : d ≠ a) (hbc₁ : b ≠ c₁) (hbc₂ : b ≠ c₂)
    (hcr₁ : quatCrossRatio a b c₁ d = r) (hcr₂ : quatCrossRatio a b c₂ d = r) :
    c₁ = c₂ := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h3 : d - a ≠ 0 := sub_ne_zero.mpr hda
  set u : D := (a - b)⁻¹ * r * (d - a)
  have hlin₁ : c₁ * (1 + u) = d + b * u :=
    (quatCrossRatio_eq_iff_third hab hbc₁ hda).1 hcr₁
  have hlin₂ : c₂ * (1 + u) = d + b * u :=
    (quatCrossRatio_eq_iff_third hab hbc₂ hda).1 hcr₂
  have h1u : 1 + u ≠ 0 := by
    intro hu0
    have hbd : d + b * u = 0 := by rw [← hlin₁, hu0, mul_zero]
    have hu_neg : u = -1 := eq_neg_of_add_eq_zero_right hu0
    have hbd_eq : b = d := by
      rw [hu_neg, mul_neg, mul_one] at hbd
      exact (sub_eq_zero.1 (by simpa [sub_eq_add_neg, add_comm] using hbd)).symm
    have hmul : r * (d - a) = -(a - b) := by
      have hm := congrArg ((a - b) * ·) hu_neg
      have hl : (a - b) * u = r * (d - a) := by
        simp only [u, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
      simpa [hl] using hm
    have hneg_eq : -(a - b) = d - a := by rw [hbd_eq]; abel
    rw [hneg_eq] at hmul
    have hr_eq : r = 1 := by
      have hm := congrArg (· * (d - a)⁻¹) hmul
      simpa [mul_assoc, h3] using hm
    exact hr1 hr_eq
  have hsub : (c₁ - c₂) * (1 + u) = 0 := by
    rw [sub_mul, hlin₁, hlin₂, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_right h1u)

/-- Uniqueness of the fourth vertex `d` of a cross-ratio with central nonzero value `r ≠ 1`. -/
theorem quatCrossRatio_unique_fourth {a b c d₁ d₂ r : D}
    (hrz : ∀ z : D, r * z = z * r) (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hcd₁ : c ≠ d₁) (hd₁a : d₁ ≠ a) (hcd₂ : c ≠ d₂) (hd₂a : d₂ ≠ a)
    (hcr₁ : quatCrossRatio a b c d₁ = r) (hcr₂ : quatCrossRatio a b c d₂ = r) :
    d₁ = d₂ := by
  have hrev₁ : quatCrossRatio b a d₁ c = r :=
    quatCrossRatio_reverse_of_central hrz hr0 hab hbc hcd₁ hd₁a hcr₁
  have hrev₂ : quatCrossRatio b a d₂ c = r :=
    quatCrossRatio_reverse_of_central hrz hr0 hab hbc hcd₂ hd₂a hcr₂
  exact quatCrossRatio_unique_third hr1 hab.symm hbc.symm hd₁a.symm hd₂a.symm hrev₁ hrev₂

end CrossRatioUniqueness

/-! ### 2. Discrete polarised curves and dual curves -/

section PolarisedCurveBasics

/-- A discrete curve `f : ℤ → ℍ` equipped with a nowhere-vanishing edge polarisation `1 / μ`
and distinct consecutive vertices. -/
def IsPolarisedCurve (f : ℤ → ℍ) (μ : ℤ → ℝ) : Prop :=
  (∀ m, μ m ≠ 0) ∧ (∀ m, f m ≠ f (m + 1))

/-- Unfolding characterization of `IsPolarisedCurve`. -/
@[simp]
theorem isPolarisedCurve_iff (f : ℤ → ℍ) (μ : ℤ → ℝ) :
    IsPolarisedCurve f μ ↔ (∀ m, μ m ≠ 0) ∧ (∀ m, f m ≠ f (m + 1)) := by
  rfl

/-- Arc-length polarisation condition `|f m - f (m + 1)|² = (μ m)⁻¹`. -/
def IsArcLengthPolarised (f : ℤ → ℍ) (μ : ℤ → ℝ) : Prop :=
  ∀ m, (f m - f (m + 1)).normSq = (μ m)⁻¹

/-- Unfolding characterization of `IsArcLengthPolarised`. -/
@[simp]
theorem isArcLengthPolarised_iff (f : ℤ → ℍ) (μ : ℤ → ℝ) :
    IsArcLengthPolarised f μ ↔ ∀ m, (f m - f (m + 1)).normSq = (μ m)⁻¹ := by
  rfl

/-- Dual discrete 1-form `df*_{m, m+1} = (μ m)⁻¹ • (f m - f (m + 1))⁻¹`. -/
noncomputable def curveDualForm (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) : ℍ :=
  ((μ m)⁻¹ : ℝ) • (f m - f (m + 1))⁻¹

/-- Unfolding equation for `curveDualForm`. -/
theorem curveDualForm_def (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) :
    curveDualForm f μ m = ((μ m)⁻¹ : ℝ) • (f m - f (m + 1))⁻¹ := by
  rfl

/-- Dual curve relation `f* m - f* (m + 1) = df*_{m, m+1}`. -/
def IsDualCurve (f fstar : ℤ → ℍ) (μ : ℤ → ℝ) : Prop :=
  ∀ m, fstar m - fstar (m + 1) = curveDualForm f μ m

/-- Unfolding characterization of `IsDualCurve`. -/
@[simp]
theorem isDualCurve_iff (f fstar : ℤ → ℍ) (μ : ℤ → ℝ) :
    IsDualCurve f fstar μ ↔ ∀ m, fstar m - fstar (m + 1) = curveDualForm f μ m := by
  rfl

/-- Product `(f m - f (m + 1)) * curveDualForm f μ m` equals `((μ m)⁻¹ : ℍ)` when
`f m ≠ f (m + 1)`. -/
theorem sub_mul_curveDualForm {f : ℤ → ℍ} {μ : ℤ → ℝ} {m : ℤ} (h : f m ≠ f (m + 1)) :
    (f m - f (m + 1)) * curveDualForm f μ m = (((μ m)⁻¹ : ℝ) : ℍ) := by
  rw [curveDualForm_def, mul_smul_comm, mul_inv_cancel₀ (sub_ne_zero.mpr h),
    ← Quaternion.coe_mul_eq_smul, mul_one]

/-- Product `curveDualForm f μ m * (f m - f (m + 1))` equals `((μ m)⁻¹ : ℍ)` when
`f m ≠ f (m + 1)`. -/
theorem curveDualForm_mul_sub {f : ℤ → ℍ} {μ : ℤ → ℝ} {m : ℤ} (h : f m ≠ f (m + 1)) :
    curveDualForm f μ m * (f m - f (m + 1)) = (((μ m)⁻¹ : ℝ) : ℍ) := by
  rw [curveDualForm_def, smul_mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h),
    ← Quaternion.coe_mul_eq_smul, mul_one]

private noncomputable def dualCurvePos (f : ℤ → ℍ) (μ : ℤ → ℝ) (c : ℍ) : ℕ → ℍ
  | 0 => c
  | n + 1 => dualCurvePos f μ c n - curveDualForm f μ n

private noncomputable def dualCurveNeg (f : ℤ → ℍ) (μ : ℤ → ℝ) (c : ℍ) : ℕ → ℍ
  | 0 => c + curveDualForm f μ (-1)
  | n + 1 => dualCurveNeg f μ c n + curveDualForm f μ (Int.negSucc (n + 1))

private noncomputable def dualCurveFrom (f : ℤ → ℍ) (μ : ℤ → ℝ) (c : ℍ) : ℤ → ℍ
  | Int.ofNat n => dualCurvePos f μ c n
  | Int.negSucc n => dualCurveNeg f μ c n

private theorem dualCurveFrom_step (f : ℤ → ℍ) (μ : ℤ → ℝ) (c : ℍ) (m : ℤ) :
    dualCurveFrom f μ c m - dualCurveFrom f μ c (m + 1) = curveDualForm f μ m := by
  cases m with
  | ofNat n =>
    change dualCurvePos f μ c n - dualCurvePos f μ c (n + 1) = curveDualForm f μ n
    simp only [dualCurvePos]
    abel
  | negSucc n =>
    cases n with
    | zero =>
      change dualCurveNeg f μ c 0 - dualCurvePos f μ c 0 = curveDualForm f μ (-1)
      simp only [dualCurveNeg, dualCurvePos]
      abel
    | succ k =>
      have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [hsucc]
      change dualCurveNeg f μ c (k + 1) - dualCurveNeg f μ c k =
        curveDualForm f μ (Int.negSucc (k + 1))
      simp only [dualCurveNeg]
      abel

/-- Constructive existence of a dual curve `f*` on `ℤ` with prescribed initial value `f* 0 = c`. -/
theorem exists_dualCurve (f : ℤ → ℍ) (μ : ℤ → ℝ) (c : ℍ) :
    ∃ fstar : ℤ → ℍ, fstar 0 = c ∧ IsDualCurve f fstar μ :=
  ⟨dualCurveFrom f μ c, rfl, dualCurveFrom_step f μ c⟩

end PolarisedCurveBasics

/-! ### 3. Associated 1-parameter family of connections for discrete polarised curves -/

section CurveConnections

/-- Unframed connection matrix `D(λ)_{m+1, m}` from . -/
noncomputable def curveConnD (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℍ :=
  1 + Matrix.of ![![0, f m - f (m + 1)], ![(lam / μ m : ℝ) • (f m - f (m + 1))⁻¹, 0]]

/-- Unfolding equation for `curveConnD`. -/
theorem curveConnD_def (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    curveConnD f μ lam m =
      1 + Matrix.of ![![0, f m - f (m + 1)], ![(lam / μ m : ℝ) • (f m - f (m + 1))⁻¹, 0]] := by
  rfl

@[simp] theorem curveConnD_00 (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    curveConnD f μ lam m 0 0 = 1 := by simp [curveConnD]

@[simp] theorem curveConnD_01 (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    curveConnD f μ lam m 0 1 = f m - f (m + 1) := by simp [curveConnD]

@[simp] theorem curveConnD_10 (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    curveConnD f μ lam m 1 0 = (lam / μ m : ℝ) • (f m - f (m + 1))⁻¹ := by simp [curveConnD]

@[simp] theorem curveConnD_11 (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    curveConnD f μ lam m 1 1 = 1 := by simp [curveConnD]

/-- Retraction form matrix `η_{m+1, m}` from . -/
noncomputable def curveRetraction (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℍ :=
  let ω := curveDualForm f μ m
  Matrix.of ![![f (m + 1) * ω, -(f (m + 1) * ω * f m)], ![ω, -(ω * f m)]]

/-- Unfolding equation for `curveRetraction`. -/
theorem curveRetraction_def (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) :
    curveRetraction f μ m =
      Matrix.of
        ![![f (m + 1) * curveDualForm f μ m, -(f (m + 1) * curveDualForm f μ m * f m)],
          ![curveDualForm f μ m, -(curveDualForm f μ m * f m)]] := by
  rfl

@[simp] theorem curveRetraction_00 (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) :
    curveRetraction f μ m 0 0 = f (m + 1) * curveDualForm f μ m := by rfl

@[simp] theorem curveRetraction_01 (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) :
    curveRetraction f μ m 0 1 = -(f (m + 1) * curveDualForm f μ m * f m) := by rfl

@[simp] theorem curveRetraction_10 (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) :
    curveRetraction f μ m 1 0 = curveDualForm f μ m := by rfl

@[simp] theorem curveRetraction_11 (f : ℤ → ℍ) (μ : ℤ → ℝ) (m : ℤ) :
    curveRetraction f μ m 1 1 = -(curveDualForm f μ m * f m) := by rfl

/-- Associated framed connection matrix `r(λ)_{m+1, m} = G_{m+1} D(λ)_{m+1, m} G_m⁻¹` from
. -/
noncomputable def curveConnR (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℍ :=
  frameMat (f (m + 1)) * curveConnD f μ lam m * frameMatInv (f m)

/-- Unfolding equation for `curveConnR`. -/
theorem curveConnR_def (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    curveConnR f μ lam m = frameMat (f (m + 1)) * curveConnD f μ lam m * frameMatInv (f m) := by
  rfl

private theorem smul_div_eq_lam_mul_dual (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    (lam / μ m : ℝ) • (f m - f (m + 1))⁻¹ = lam • curveDualForm f μ m := by
  rw [curveDualForm_def, smul_smul, div_eq_mul_inv]

/-- Retraction representation `r(λ)_{m+1, m} = 1 + λ • η_{m+1, m}` (,
first identity). -/
theorem curveConnR_eq_one_add_smul_retraction (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    curveConnR f μ lam m = 1 + lam • curveRetraction f μ m := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · change (curveConnR f μ lam m) 0 0 = (1 + lam • curveRetraction f μ m) 0 0
    simp [curveConnR_def, Matrix.mul_apply, Fin.sum_univ_two, smul_div_eq_lam_mul_dual]
  · change (curveConnR f μ lam m) 0 1 = (1 + lam • curveRetraction f μ m) 0 1
    simp only [curveConnR_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      frameMat_00, frameMat_01, frameMatInv_01, frameMatInv_11,
      curveConnD_00, curveConnD_01, curveConnD_10, curveConnD_11, curveRetraction_01,
      smul_div_eq_lam_mul_dual, one_mul, mul_one, zero_add, mul_neg, mul_smul_comm,
      smul_mul_assoc, smul_neg, add_mul]
    abel
  · change (curveConnR f μ lam m) 1 0 = (1 + lam • curveRetraction f μ m) 1 0
    simp [curveConnR_def, Matrix.mul_apply, Fin.sum_univ_two, smul_div_eq_lam_mul_dual]
  · change (curveConnR f μ lam m) 1 1 = (1 + lam • curveRetraction f μ m) 1 1
    simp only [curveConnR_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, frameMat_10, frameMat_11, frameMatInv_01,
      frameMatInv_11, curveConnD_10, curveConnD_11,
      curveRetraction_11, smul_div_eq_lam_mul_dual, zero_mul, one_mul, mul_one, zero_add,
      mul_neg, smul_mul_assoc, smul_neg]
    abel

/-- Projection splitting `r(λ)_{m+1, m} = π_{f_m, f_{m+1}} + ((μ_m - λ) / μ_m) π_{f_{m+1}, f_m}`
(, second identity). -/
theorem curveConnR_eq_pairProj_combo {f : ℤ → ℍ} {μ : ℤ → ℝ} {lam : ℝ} {m : ℤ}
    (hf : f m ≠ f (m + 1)) (hμ : μ m ≠ 0) :
    curveConnR f μ lam m =
      pairProj (f m) (f (m + 1)) +
        (((μ m - lam) / μ m : ℝ) : ℍ) • pairProj (f (m + 1)) (f m) := by
  have h1 : pairProj (f m) (f (m + 1)) + pairProj (f (m + 1)) (f m) = 1 :=
    pairProj_add_symm hf
  have hneg : f (m + 1) - f m = -(f m - f (m + 1)) := (neg_sub (f m) (f (m + 1))).symm
  have hret : lam • curveRetraction f μ m =
      ((-(lam / μ m) : ℝ) : ℍ) • pairProj (f (m + 1)) (f m) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · change (lam • curveRetraction f μ m) 0 0 =
        (((-(lam / μ m) : ℝ) : ℍ) • pairProj (f (m + 1)) (f m)) 0 0
      simp only [Matrix.smul_apply, curveRetraction_00, pairProj_00, curveDualForm_def, hneg,
        inv_neg, smul_eq_mul, Quaternion.coe_neg, neg_mul, mul_neg, neg_neg,
        Quaternion.coe_mul_eq_smul, div_eq_mul_inv, mul_smul_comm, smul_smul]
    · change (lam • curveRetraction f μ m) 0 1 =
        (((-(lam / μ m) : ℝ) : ℍ) • pairProj (f (m + 1)) (f m)) 0 1
      simp only [Matrix.smul_apply, curveRetraction_01, pairProj_01, curveDualForm_def, hneg,
        inv_neg, smul_eq_mul, Quaternion.coe_neg, neg_mul, mul_neg, neg_neg,
        Quaternion.coe_mul_eq_smul, div_eq_mul_inv, mul_smul_comm, smul_mul_assoc, smul_neg,
        smul_smul]
    · change (lam • curveRetraction f μ m) 1 0 =
        (((-(lam / μ m) : ℝ) : ℍ) • pairProj (f (m + 1)) (f m)) 1 0
      simp only [Matrix.smul_apply, curveRetraction_10, pairProj_10, curveDualForm_def, hneg,
        inv_neg, smul_eq_mul, Quaternion.coe_neg, neg_mul, mul_neg, neg_neg,
        Quaternion.coe_mul_eq_smul, div_eq_mul_inv, smul_smul]
    · change (lam • curveRetraction f μ m) 1 1 =
        (((-(lam / μ m) : ℝ) : ℍ) • pairProj (f (m + 1)) (f m)) 1 1
      simp only [Matrix.smul_apply, curveRetraction_11, pairProj_11, curveDualForm_def, hneg,
        inv_neg, smul_eq_mul, Quaternion.coe_neg, neg_mul, neg_neg,
        Quaternion.coe_mul_eq_smul, div_eq_mul_inv, smul_mul_assoc, smul_neg, smul_smul]
  have hcoeff : (((μ m - lam) / μ m : ℝ) : ℍ) = 1 + ((-(lam / μ m) : ℝ) : ℍ) := by
    have hr : (μ m - lam) / μ m = 1 + -(lam / μ m) := by field_simp [hμ]; ring
    rw [hr, Quaternion.coe_add, Quaternion.coe_one]
  rw [curveConnR_eq_one_add_smul_retraction, hret, hcoeff, add_smul, one_smul, ← add_assoc, h1]

private noncomputable def curveConnDAdj (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ) (m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℍ :=
  Matrix.of ![![1, -(f m - f (m + 1))], ![-((lam / μ m : ℝ) • (f m - f (m + 1))⁻¹), 1]]

private theorem curveConnDAdj_mul_curveConnD {f : ℤ → ℍ} {μ : ℤ → ℝ} {lam : ℝ} {m : ℤ}
    (hf : f m ≠ f (m + 1)) (hμ : μ m ≠ 0) :
    curveConnDAdj f μ lam m * curveConnD f μ lam m = (((μ m - lam) / μ m : ℝ) : ℍ) • 1 := by
  have hsub : f m - f (m + 1) ≠ 0 := sub_ne_zero.mpr hf
  have hr : 1 - lam / μ m = (μ m - lam) / μ m := by field_simp [hμ]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · change (curveConnDAdj f μ lam m * curveConnD f μ lam m) 0 0 =
      ((((μ m - lam) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 0 0
    simp only [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      curveConnD_00, curveConnD_10, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, neg_mul]
    rw [mul_smul_comm, mul_inv_cancel₀ hsub, ← Quaternion.coe_mul_eq_smul, mul_one,
      ← sub_eq_add_neg, ← Quaternion.coe_one, ← Quaternion.coe_sub, hr]
  · change (curveConnDAdj f μ lam m * curveConnD f μ lam m) 0 1 =
      ((((μ m - lam) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 0 1
    simp [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two]
  · change (curveConnDAdj f μ lam m * curveConnD f μ lam m) 1 0 =
      ((((μ m - lam) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 1 0
    simp [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two]
  · change (curveConnDAdj f μ lam m * curveConnD f μ lam m) 1 1 =
      ((((μ m - lam) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 1 1
    simp only [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      curveConnD_01, curveConnD_11, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, neg_mul]
    rw [smul_mul_assoc, inv_mul_cancel₀ hsub, ← Quaternion.coe_mul_eq_smul, mul_one,
      add_comm, ← sub_eq_add_neg, ← Quaternion.coe_one, ← Quaternion.coe_sub, hr]

private theorem curveConnD_left_inv {f : ℤ → ℍ} {μ : ℤ → ℝ} {lam : ℝ} {m : ℤ}
    (hf : f m ≠ f (m + 1)) (hμ : μ m ≠ 0) (hlam : lam ≠ μ m) :
    (((μ m / (μ m - lam) : ℝ) : ℍ) • curveConnDAdj f μ lam m) * curveConnD f μ lam m = 1 := by
  have hdiff : μ m - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [Matrix.smul_mul, curveConnDAdj_mul_curveConnD hf hμ, smul_smul, ← Quaternion.coe_mul]
  have h1 : μ m / (μ m - lam) * ((μ m - lam) / μ m) = 1 := by field_simp [hμ, hdiff]
  rw [h1, Quaternion.coe_one, one_smul]

/-- `curveConnD f μ lam m` maps nonzero vectors to nonzero vectors when `f m ≠ f (m + 1)`,
`μ m ≠ 0`, and `lam ≠ μ m`. -/
theorem curveConnD_mulVec_ne_zero {f : ℤ → ℍ} {μ : ℤ → ℝ} {lam : ℝ} {m : ℤ}
    (hf : f m ≠ f (m + 1)) (hμ : μ m ≠ 0) (hlam : lam ≠ μ m) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (curveConnD f μ lam m) v ≠ 0 :=
  mulVec_ne_zero_of_mul_eq_one (curveConnD_left_inv hf hμ hlam)

/-- `curveConnR f μ lam m` maps nonzero vectors to nonzero vectors when `f m ≠ f (m + 1)`,
`μ m ≠ 0`, and `lam ≠ μ m`. -/
theorem curveConnR_mulVec_ne_zero {f : ℤ → ℍ} {μ : ℤ → ℝ} {lam : ℝ} {m : ℤ}
    (hf : f m ≠ f (m + 1)) (hμ : μ m ≠ 0) (hlam : lam ≠ μ m) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (curveConnR f μ lam m) v ≠ 0 := by
  refine mulVec_ne_zero_of_mul_eq_one (B := frameMat (f m) *
    (((μ m / (μ m - lam) : ℝ) : ℍ) • curveConnDAdj f μ lam m) * frameMatInv (f (m + 1))) ?_
  calc
    frameMat (f m) * (((μ m / (μ m - lam) : ℝ) : ℍ) • curveConnDAdj f μ lam m) *
        frameMatInv (f (m + 1)) * curveConnR f μ lam m
      = frameMat (f m) * (((((μ m / (μ m - lam) : ℝ) : ℍ) • curveConnDAdj f μ lam m) *
          ((frameMatInv (f (m + 1)) * frameMat (f (m + 1))) * curveConnD f μ lam m)) *
          frameMatInv (f m)) := by
          rw [curveConnR_def]
          simp only [Matrix.mul_assoc]
    _ = frameMat (f m) * ((((μ m / (μ m - lam) : ℝ) : ℍ) • curveConnDAdj f μ lam m) *
          curveConnD f μ lam m * frameMatInv (f m)) := by
          rw [frameMatInv_mul_frameMat, one_mul]
    _ = 1 := by
          rw [curveConnD_left_inv hf hμ hlam, one_mul, frameMat_mul_frameMatInv]

/-- Single-step projective transport `r(λ)^P_{m+1, m} : HP¹ → HP¹`. -/
noncomputable def curveStepRP (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ)
    (hf : IsPolarisedCurve f μ) (hlam : ∀ m, lam ≠ μ m) (m : ℤ) : HP1 → HP1 :=
  actHP1 (curveConnR f μ lam m)
    (curveConnR_mulVec_ne_zero (((isPolarisedCurve_iff f μ).1 hf).2 m)
      (((isPolarisedCurve_iff f μ).1 hf).1 m) (hlam m))

/-- Unfolding equation for `curveStepRP`. -/
theorem curveStepRP_def (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ)
    (hf : IsPolarisedCurve f μ) (hlam : ∀ m, lam ≠ μ m) (m : ℤ) :
    curveStepRP f μ lam hf hlam m =
      actHP1 (curveConnR f μ lam m)
        (curveConnR_mulVec_ne_zero (((isPolarisedCurve_iff f μ).1 hf).2 m)
          (((isPolarisedCurve_iff f μ).1 hf).1 m) (hlam m)) := by
  rfl

/-- Projective connection `r(λ)^P : ℤ → ℤ → HP¹ → HP¹` associated to a discrete polarised curve. -/
noncomputable def curveConnRP (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ)
    (hf : IsPolarisedCurve f μ) (hlam : ∀ m, lam ≠ μ m) : ℤ → ℤ → HP1 → HP1 :=
  fun j i ↦ if j = i + 1 then curveStepRP f μ lam hf hlam i else id

/-- Evaluation of `curveConnRP` on a forward edge `(m, m + 1)`. -/
@[simp]
theorem curveConnRP_step (f : ℤ → ℍ) (μ : ℤ → ℝ) (lam : ℝ)
    (hf : IsPolarisedCurve f μ) (hlam : ∀ m, lam ≠ μ m) (m : ℤ) (p : HP1) :
    curveConnRP f μ lam hf hlam (m + 1) m p = curveStepRP f μ lam hf hlam m p := by
  simp [curveConnRP]

end CurveConnections

/-! ### 4. Darboux transformations of discrete polarised curves -/

section CurveDarboux

/-- Darboux pair of discrete polarised curves with spectral parameter `ν`. -/
def IsCurveDarbouxPair (f fhat : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) : Prop :=
  (∀ m, f m ≠ fhat m) ∧
  (∀ m, fhat m ≠ fhat (m + 1)) ∧
  ∀ m, quatCrossRatio (f m) (f (m + 1)) (fhat (m + 1)) (fhat m) = ((ν / μ m : ℝ) : ℍ)

/-- Unfolding characterization of `IsCurveDarbouxPair`. -/
@[simp]
theorem isCurveDarbouxPair_iff (f fhat : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) :
    IsCurveDarbouxPair f fhat μ ν ↔
      (∀ m, f m ≠ fhat m) ∧
      (∀ m, fhat m ≠ fhat (m + 1)) ∧
      ∀ m, quatCrossRatio (f m) (f (m + 1)) (fhat (m + 1)) (fhat m) = ((ν / μ m : ℝ) : ℍ) := by
  rfl

/-- Symmetry of the Darboux pair relation for discrete polarised curves when `ν ≠ 0`. -/
theorem isCurveDarbouxPair_symm {f fhat : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hν : ν ≠ 0) (hd : IsCurveDarbouxPair f fhat μ ν) :
    IsCurveDarbouxPair fhat f μ ν := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff f μ).1 hf
  obtain ⟨hne, hhatne, hcr⟩ := (isCurveDarbouxPair_iff f fhat μ ν).1 hd
  refine (isCurveDarbouxPair_iff fhat f μ ν).2 ⟨fun m ↦ (hne m).symm, hfne, fun m ↦ ?_⟩
  have hr0 : ((ν / μ m : ℝ) : ℍ) ≠ 0 :=
    mt Quaternion.coe_inj.mp (div_ne_zero hν (hμ m))
  have hrz : ∀ z : ℍ, ((ν / μ m : ℝ) : ℍ) * z = z * ((ν / μ m : ℝ) : ℍ) :=
    fun z ↦ Quaternion.coe_commutes (ν / μ m) z
  have hrev := quatCrossRatio_reverse_of_central hrz hr0
    (hfne m) (hne (m + 1)) (hhatne m).symm (hne m).symm (hcr m)
  exact quatCrossRatio_swap_pairs_of_central hrz hr0
    (hfne m).symm (hne m) (hhatne m) (hne (m + 1)).symm hrev

private theorem mulVec_curveConnR_toHP1 (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m : ℤ) (p : ℍ) :
    Matrix.mulVec (curveConnR f μ ν m) ![p, 1] =
      ![p + (ν : ℍ) * f (m + 1) * curveDualForm f μ m * (p - f m),
        1 + (ν : ℍ) * curveDualForm f μ m * (p - f m)] := by
  rw [curveConnR_eq_one_add_smul_retraction]
  funext i
  fin_cases i
  · change Matrix.mulVec (1 + ν • curveRetraction f μ m) ![p, 1] 0 =
      p + (ν : ℍ) * f (m + 1) * curveDualForm f μ m * (p - f m)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      curveRetraction_00, curveRetraction_01, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, mul_one, zero_add, add_mul,
      mul_neg, ← Quaternion.coe_mul_eq_smul, mul_sub, mul_assoc]
    abel
  · change Matrix.mulVec (1 + ν • curveRetraction f μ m) ![p, 1] 1 =
      1 + (ν : ℍ) * curveDualForm f μ m * (p - f m)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      curveRetraction_10, curveRetraction_11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, mul_one, zero_add, add_mul,
      mul_neg, ← Quaternion.coe_mul_eq_smul, mul_sub, mul_assoc]
    abel

private theorem hp1FromVec_eq_toHP1_iff (v : Fin 2 → ℍ) (hv : v ≠ 0) (q : ℍ) :
    hp1FromVec v hv = toHP1 q ↔ ∃ c : ℍ, c ≠ 0 ∧ ∀ i, (![q, 1] : Fin 2 → ℍ) i * c = v i := by
  have hq : toHP1 q = hp1FromVec ![q, 1] (fun h ↦ one_ne_zero (congrFun h 1)) := by
    have h1 : (![q, 1] : Fin 2 → ℍ) 1 ≠ 0 := by simp
    simpa using (hp1FromVec_eq_toHP1_of_ne_zero h1).symm
  rw [hq, hp1FromVec_eq_iff]

/-- Single-edge equivalence between `r(ν)^P`-parallel transport and the Darboux cross-ratio
condition. -/
theorem curveStepRP_toHP1_eq_iff {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hν : ν ≠ 0) (hνμ : ∀ m, ν ≠ μ m)
    {m : ℤ} {p q : ℍ} (hp : f m ≠ p) (hq : f (m + 1) ≠ q) :
    curveStepRP f μ ν hf hνμ m (toHP1 p) = toHP1 q ↔
      p ≠ q ∧ quatCrossRatio (f m) (f (m + 1)) q p = ((ν / μ m : ℝ) : ℍ) := by
  have hfm : f m ≠ f (m + 1) := ((isPolarisedCurve_iff f μ).1 hf).2 m
  have hμm : μ m ≠ 0 := ((isPolarisedCurve_iff f μ).1 hf).1 m
  have hfm_sub : f m - f (m + 1) ≠ 0 := sub_ne_zero.mpr hfm
  have hp_sub : p - f m ≠ 0 := sub_ne_zero.mpr hp.symm
  have hq_sub : f (m + 1) - q ≠ 0 := sub_ne_zero.mpr hq
  rw [curveStepRP_def, actHP1_toHP1, hp1FromVec_eq_toHP1_iff]
  simp only [mulVec_curveConnR_toHP1]
  constructor
  · rintro ⟨c, -, hvec⟩
    have h0 := hvec 0
    have h1 := hvec 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h0 h1
    have hc_eq : c = 1 + (ν : ℍ) * curveDualForm f μ m * (p - f m) := h1
    have hdiff : (q - f (m + 1)) * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) = p - q := by
      have h0' : q * (1 + (ν : ℍ) * curveDualForm f μ m * (p - f m)) =
          p + (ν : ℍ) * f (m + 1) * curveDualForm f μ m * (p - f m) := by
        rw [← hc_eq]; exact h0
      have hcomm : (ν : ℍ) * f (m + 1) = f (m + 1) * (ν : ℍ) :=
        Quaternion.coe_commutes ν (f (m + 1))
      rw [mul_add, mul_one, hcomm] at h0'
      calc
        (q - f (m + 1)) * ((ν : ℍ) * curveDualForm f μ m * (p - f m))
          = q * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) -
              f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m) := by
              rw [sub_mul]; simp only [mul_assoc]
        _ = (q + q * ((ν : ℍ) * curveDualForm f μ m * (p - f m))) - q -
              f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m) := by abel
        _ = (p + f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m)) - q -
              f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m) := by rw [h0']
        _ = p - q := by abel
    have hνq : (ν : ℍ) ≠ 0 := mt Quaternion.coe_inj.mp hν
    have hω0 : curveDualForm f μ m ≠ 0 := by
      rw [curveDualForm_def]
      exact smul_ne_zero (inv_ne_zero hμm) (inv_ne_zero hfm_sub)
    have hprod_ne : (q - f (m + 1)) * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hq.symm)
        (mul_ne_zero (mul_ne_zero hνq hω0) hp_sub)
    have hpq : p ≠ q := sub_ne_zero.1 (hdiff ▸ hprod_ne)
    refine ⟨hpq, ?_⟩
    have hcr_step : (f (m + 1) - q)⁻¹ * (q - p) * (p - f m)⁻¹ =
        (ν : ℍ) * curveDualForm f μ m := by
      have hneg_diff : (f (m + 1) - q) * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) = q - p := by
        calc
          (f (m + 1) - q) * ((ν : ℍ) * curveDualForm f μ m * (p - f m))
            = -((q - f (m + 1)) * ((ν : ℍ) * curveDualForm f μ m * (p - f m))) := by
              rw [← neg_sub q (f (m + 1)), neg_mul]
          _ = -(p - q) := by rw [hdiff]
          _ = q - p := neg_sub p q
      have hm1 := congrArg (fun x ↦ (f (m + 1) - q)⁻¹ * x * (p - f m)⁻¹) hneg_diff.symm
      have hr : (f (m + 1) - q)⁻¹ *
          ((f (m + 1) - q) * ((ν : ℍ) * curveDualForm f μ m * (p - f m))) * (p - f m)⁻¹ =
          (ν : ℍ) * curveDualForm f μ m := by
        simp only [mul_assoc]
        rw [inv_mul_cancel_left₀ hq_sub, mul_inv_cancel₀ hp_sub, mul_one]
      exact hm1.trans hr
    rw [quatCrossRatio_def]
    calc
      (f m - f (m + 1)) * (f (m + 1) - q)⁻¹ * (q - p) * (p - f m)⁻¹
        = (f m - f (m + 1)) * ((f (m + 1) - q)⁻¹ * (q - p) * (p - f m)⁻¹) := by
          simp only [mul_assoc]
      _ = (f m - f (m + 1)) * ((ν : ℍ) * curveDualForm f μ m) := by rw [hcr_step]
      _ = (ν : ℍ) * ((f m - f (m + 1)) * curveDualForm f μ m) := by
          rw [← mul_assoc, ← Quaternion.coe_commutes ν (f m - f (m + 1)), mul_assoc]
      _ = (ν : ℍ) * (((μ m)⁻¹ : ℝ) : ℍ) := by rw [sub_mul_curveDualForm hfm]
      _ = ((ν / μ m : ℝ) : ℍ) := by rw [← Quaternion.coe_mul, div_eq_mul_inv]
  · rintro ⟨-, hcr⟩
    set c : ℍ := 1 + (ν : ℍ) * curveDualForm f μ m * (p - f m)
    have hcr_step : (f (m + 1) - q)⁻¹ * (q - p) * (p - f m)⁻¹ =
        (ν : ℍ) * curveDualForm f μ m := by
      have hm := congrArg ((f m - f (m + 1))⁻¹ * ·) hcr
      have hl : (f m - f (m + 1))⁻¹ * quatCrossRatio (f m) (f (m + 1)) q p =
          (f (m + 1) - q)⁻¹ * (q - p) * (p - f m)⁻¹ := by
        rw [quatCrossRatio_def]
        simp only [mul_assoc]
        rw [inv_mul_cancel_left₀ hfm_sub]
      have hr : (f m - f (m + 1))⁻¹ * ((ν / μ m : ℝ) : ℍ) = (ν : ℍ) * curveDualForm f μ m := by
        rw [curveDualForm_def, ← Quaternion.coe_commutes (ν / μ m), Quaternion.coe_mul_eq_smul,
          div_eq_mul_inv, ← smul_smul, Quaternion.coe_mul_eq_smul]
      exact hl.symm.trans (hm.trans hr)
    have hneg_diff : (f (m + 1) - q) * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) = q - p := by
      have hm := congrArg (fun x ↦ (f (m + 1) - q) * x * (p - f m)) hcr_step
      have hl : (f (m + 1) - q) * ((f (m + 1) - q)⁻¹ * (q - p) * (p - f m)⁻¹) * (p - f m) =
          q - p := by
        simp only [mul_assoc]
        rw [mul_inv_cancel_left₀ hq_sub, inv_mul_cancel₀ hp_sub, mul_one]
      simpa [mul_assoc] using hm.symm.trans hl
    have h0 : q * c = p + (ν : ℍ) * f (m + 1) * curveDualForm f μ m * (p - f m) := by
      have hcomm : (ν : ℍ) * f (m + 1) = f (m + 1) * (ν : ℍ) :=
        Quaternion.coe_commutes ν (f (m + 1))
      rw [hcomm]
      have hsub : q * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) -
          f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m) = p - q := by
        calc
          q * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) -
              f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m)
            = -((f (m + 1) - q) * ((ν : ℍ) * curveDualForm f μ m * (p - f m))) := by
              rw [sub_mul]; simp only [mul_assoc]; abel
          _ = -(q - p) := by rw [hneg_diff]
          _ = p - q := neg_sub q p
      calc
        q * c = q + q * ((ν : ℍ) * curveDualForm f μ m * (p - f m)) := by
          simp only [c, mul_add, mul_one]
        _ = q + (p - q) + f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m) := by
          rw [← hsub]; abel
        _ = p + f (m + 1) * (ν : ℍ) * curveDualForm f μ m * (p - f m) := by abel
    have hc : c ≠ 0 := by
      intro hc0
      have hvec0 : Matrix.mulVec (curveConnR f μ ν m) ![p, 1] = 0 := by
        funext i
        fin_cases i
        · change (Matrix.mulVec (curveConnR f μ ν m) ![p, 1]) 0 = 0
          rw [mulVec_curveConnR_toHP1]
          change p + (ν : ℍ) * f (m + 1) * curveDualForm f μ m * (p - f m) = 0
          rw [← h0, hc0, mul_zero]
        · change (Matrix.mulVec (curveConnR f μ ν m) ![p, 1]) 1 = 0
          rw [mulVec_curveConnR_toHP1]
          exact hc0
      exact curveConnR_mulVec_ne_zero hfm hμm (hνμ m) ![p, 1]
        (fun h ↦ one_ne_zero (congrFun h 1)) hvec0
    refine ⟨c, hc, fun i ↦ ?_⟩
    fin_cases i
    · simpa using h0
    · simp [c]

/-- Characterization of Darboux pairs of discrete polarised curves via `r(ν)^P`-parallel sections
(`Fact` on lines 671–674 of `CLO_discTori.tex`). -/
theorem isCurveDarbouxPair_iff_parallel {f fhat : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hν : ν ≠ 0) (hνμ : ∀ m, ν ≠ μ m)
    (hne : ∀ m, f m ≠ fhat m) :
    IsCurveDarbouxPair f fhat μ ν ↔
      IsParallelCurveSection (curveConnRP f μ ν hf hνμ) (fun m ↦ toHP1 (fhat m)) := by
  rw [isCurveDarbouxPair_iff, isParallelCurveSection_iff]
  constructor
  · rintro ⟨_, hhat, hcr⟩ m
    rw [curveConnRP_step]
    exact (curveStepRP_toHP1_eq_iff hf hν hνμ (hne m) (hne (m + 1))).2 ⟨hhat m, hcr m⟩
  · intro hpar
    have hstep : ∀ m, fhat m ≠ fhat (m + 1) ∧
        quatCrossRatio (f m) (f (m + 1)) (fhat (m + 1)) (fhat m) = ((ν / μ m : ℝ) : ℍ) := by
      intro m
      have hm := hpar m
      rw [curveConnRP_step] at hm
      exact (curveStepRP_toHP1_eq_iff hf hν hνμ (hne m) (hne (m + 1))).1 hm
    exact ⟨hne, fun m ↦ (hstep m).1, fun m ↦ (hstep m).2⟩

end CurveDarboux

/-! ### 5. Linearized Riccati equation and second-order recurrence -/

section LinearizedRiccati

/-- Linearized Riccati system  for `(a, b) : ℤ → ℍ`:
`da_{m, m+1} = -df_{m, m+1} b_m`, `db_{m, m+1} = -ν df*_{m, m+1} a_m`. -/
def IsLinearizedRiccati (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (a b : ℤ → ℍ) : Prop :=
  ∀ m, a m - a (m + 1) = -((f m - f (m + 1)) * b m) ∧
    b m - b (m + 1) = -((ν : ℍ) * curveDualForm f μ m * a m)

/-- Unfolding characterization of `IsLinearizedRiccati`. -/
@[simp]
theorem isLinearizedRiccati_iff (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (a b : ℤ → ℍ) :
    IsLinearizedRiccati f μ ν a b ↔
      ∀ m, a m - a (m + 1) = -((f m - f (m + 1)) * b m) ∧
        b m - b (m + 1) = -((ν : ℍ) * curveDualForm f μ m * a m) := by
  rfl

/-- Equivalence between `IsLinearizedRiccati` and `D(ν)`-parallel transport of `![a m, b m]`. -/
theorem isLinearizedRiccati_iff_connD_parallel (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (a b : ℤ → ℍ) :
    IsLinearizedRiccati f μ ν a b ↔
      ∀ m, Matrix.mulVec (curveConnD f μ ν m) ![a m, b m] = ![a (m + 1), b (m + 1)] := by
  rw [isLinearizedRiccati_iff]
  constructor
  · intro h m
    obtain ⟨ha, hb⟩ := h m
    funext i
    fin_cases i
    · change Matrix.mulVec (curveConnD f μ ν m) ![a m, b m] 0 = a (m + 1)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, curveConnD_00, curveConnD_01,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
      calc
        a m + (f m - f (m + 1)) * b m
          = a m - -((f m - f (m + 1)) * b m) := (sub_neg_eq_add _ _).symm
        _ = a m - (a m - a (m + 1)) := by rw [ha]
        _ = a (m + 1) := by abel
    · change Matrix.mulVec (curveConnD f μ ν m) ![a m, b m] 1 = b (m + 1)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, curveConnD_10, curveConnD_11,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
      rw [smul_div_eq_lam_mul_dual, ← Quaternion.coe_mul_eq_smul]
      calc
        (ν : ℍ) * curveDualForm f μ m * a m + b m
          = b m - -((ν : ℍ) * curveDualForm f μ m * a m) := by abel
        _ = b m - (b m - b (m + 1)) := by rw [hb]
        _ = b (m + 1) := by abel
  · intro h m
    have h0 : Matrix.mulVec (curveConnD f μ ν m) ![a m, b m] 0 = a (m + 1) := congrFun (h m) 0
    have h1 : Matrix.mulVec (curveConnD f μ ν m) ![a m, b m] 1 = b (m + 1) := congrFun (h m) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, curveConnD_00, curveConnD_01,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, curveConnD_10, curveConnD_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h1
    rw [smul_div_eq_lam_mul_dual, ← Quaternion.coe_mul_eq_smul] at h1
    constructor
    · rw [← h0]; abel
    · rw [← h1]; abel

private theorem frameMat_mulVec_ab (f a b : ℍ) :
    Matrix.mulVec (frameMat f) ![a, b] = ![a + f * b, b] := by
  funext i
  fin_cases i
  · change Matrix.mulVec (frameMat f) ![a, b] 0 = a + f * b
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change Matrix.mulVec (frameMat f) ![a, b] 1 = b
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem mulVec_mul_eq {A B : Matrix (Fin 2) (Fin 2) ℍ} (v : Fin 2 → ℍ) :
    Matrix.mulVec (A * B) v = Matrix.mulVec A (Matrix.mulVec B v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul,
    mul_assoc]
  abel

/-- A nowhere-vanishing solution `(a, b)` of the linearized Riccati system produces a Darboux
transform `fhat m = f m + a m * (b m)⁻¹` (line 690 of `CLO_discTori.tex`). -/
theorem isLinearizedRiccati_darboux {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {a b : ℤ → ℍ}
    (hf : IsPolarisedCurve f μ) (hric : IsLinearizedRiccati f μ ν a b)
    (hν : ν ≠ 0) (hνμ : ∀ m, ν ≠ μ m) (ha : ∀ m, a m ≠ 0) (hb : ∀ m, b m ≠ 0) :
    IsCurveDarbouxPair f (fun m ↦ f m + a m * (b m)⁻¹) μ ν := by
  have hne : ∀ m, f m ≠ f m + a m * (b m)⁻¹ := by
    intro m heq
    have hab0 : a m * (b m)⁻¹ = 0 := by
      have := congrArg (· - f m) heq
      simpa using this.symm
    exact mul_ne_zero (ha m) (inv_ne_zero (hb m)) hab0
  rw [isCurveDarbouxPair_iff_parallel hf hν hνμ hne, isParallelCurveSection_iff]
  have hD := (isLinearizedRiccati_iff_connD_parallel f μ ν a b).1 hric
  intro m
  rw [curveConnRP_step, curveStepRP_def]
  have hψ : ∀ k, hp1FromVec (Matrix.mulVec (frameMat (f k)) ![a k, b k])
      (frameMat_mulVec_ne_zero (f k) ![a k, b k]
        (fun h ↦ hb k (by simpa using congrFun h 1))) =
      toHP1 (f k + a k * (b k)⁻¹) := by
    intro k
    have hv1 : Matrix.mulVec (frameMat (f k)) ![a k, b k] 1 ≠ 0 := by
      simpa [frameMat_mulVec_ab] using hb k
    rw [hp1FromVec_eq_toHP1_of_ne_zero hv1]
    congr 1
    simp only [frameMat_mulVec_ab, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_mul, mul_inv_cancel_right₀ (hb k)]
    abel
  rw [← hψ m, ← hψ (m + 1), actHP1_hp1FromVec]
  have hstep : Matrix.mulVec (curveConnR f μ ν m) (Matrix.mulVec (frameMat (f m)) ![a m, b m]) =
      Matrix.mulVec (frameMat (f (m + 1))) ![a (m + 1), b (m + 1)] := by
    rw [← mulVec_mul_eq, curveConnR_def, Matrix.mul_assoc, Matrix.mul_assoc,
      frameMatInv_mul_frameMat, mul_one, mulVec_mul_eq, hD m]
  congr 1

/-- Second-order recurrence for `a` deduced from the linearized Riccati system (line 841 of
`CLO_discTori.tex`). -/
theorem isLinearizedRiccati_a_recurrence {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {a b : ℤ → ℍ}
    (hf : IsPolarisedCurve f μ) (hric : IsLinearizedRiccati f μ ν a b) (m : ℤ) :
    (ν : ℍ) * curveDualForm f μ m * a m -
      (f m - f (m + 1))⁻¹ * (a m - a (m + 1)) +
      (f (m + 1) - f (m + 2))⁻¹ * (a (m + 1) - a (m + 2)) = 0 := by
  have hfne := ((isPolarisedCurve_iff f μ).1 hf).2
  have hric' := (isLinearizedRiccati_iff f μ ν a b).1 hric
  have hbm : (f m - f (m + 1))⁻¹ * (a m - a (m + 1)) = -b m := by
    rw [(hric' m).1, mul_neg, inv_mul_cancel_left₀ (sub_ne_zero.mpr (hfne m))]
  have hbm1 : (f (m + 1) - f (m + 2))⁻¹ * (a (m + 1) - a (m + 2)) = -b (m + 1) := by
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [← h2, (hric' (m + 1)).1, mul_neg, inv_mul_cancel_left₀ (sub_ne_zero.mpr (hfne (m + 1)))]
  rw [hbm, hbm1]
  have hb := (hric' m).2
  calc
    (ν : ℍ) * curveDualForm f μ m * a m - -b m + -b (m + 1)
      = (ν : ℍ) * curveDualForm f μ m * a m + (b m - b (m + 1)) := by abel
    _ = (ν : ℍ) * curveDualForm f μ m * a m + -((ν : ℍ) * curveDualForm f μ m * a m) := by
        rw [hb]
    _ = 0 := add_neg_cancel _

/-- Converse reconstruction of `(a, b)` solving `IsLinearizedRiccati` from a solution `a` of the
second-order recurrence (line 841 of `CLO_discTori.tex`). -/
theorem isLinearizedRiccati_of_a_recurrence {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {a : ℤ → ℍ}
    (hf : IsPolarisedCurve f μ)
    (hrec : ∀ m, (ν : ℍ) * curveDualForm f μ m * a m -
      (f m - f (m + 1))⁻¹ * (a m - a (m + 1)) +
      (f (m + 1) - f (m + 2))⁻¹ * (a (m + 1) - a (m + 2)) = 0) :
    IsLinearizedRiccati f μ ν a (fun m ↦ -((f m - f (m + 1))⁻¹ * (a m - a (m + 1)))) := by
  have hfne := ((isPolarisedCurve_iff f μ).1 hf).2
  refine (isLinearizedRiccati_iff f μ ν a _).2 fun m ↦ ?_
  have h2 : m + 1 + 1 = m + 2 := by omega
  constructor
  · rw [mul_neg, neg_neg, mul_inv_cancel_left₀ (sub_ne_zero.mpr (hfne m))]
  · have hm := hrec m
    rw [h2]
    calc
      -((f m - f (m + 1))⁻¹ * (a m - a (m + 1))) -
          -((f (m + 1) - f (m + 2))⁻¹ * (a (m + 1) - a (m + 2)))
        = ((ν : ℍ) * curveDualForm f μ m * a m -
            (f m - f (m + 1))⁻¹ * (a m - a (m + 1)) +
            (f (m + 1) - f (m + 2))⁻¹ * (a (m + 1) - a (m + 2))) -
            (ν : ℍ) * curveDualForm f μ m * a m := by abel
      _ = -((ν : ℍ) * curveDualForm f μ m * a m) := by rw [hm, zero_sub]

end LinearizedRiccati

/-! ### 6. Monodromy matrices, multipliers, and resonance points -/

section MonodromyAndResonance

/-- Monodromy matrix `ℳ_{r, ν}` for `k` steps starting at `m₀`: left-ordered transport product
`r(ν)_{m₀+k, m₀+k-1} * ... * r(ν)_{m₀+1, m₀}` (lines 697–700 of `CLO_discTori.tex`). -/
noncomputable def monodromyMat (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m₀ : ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℍ
  | 0 => 1
  | k + 1 => curveConnR f μ ν (m₀ + k) * monodromyMat f μ ν m₀ k

@[simp] theorem monodromyMat_zero (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m₀ : ℤ) :
    monodromyMat f μ ν m₀ 0 = 1 := by
  rfl

@[simp] theorem monodromyMat_succ (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m₀ : ℤ) (k : ℕ) :
    monodromyMat f μ ν m₀ (k + 1) =
      curveConnR f μ ν (m₀ + k) * monodromyMat f μ ν m₀ k := by
  rfl

/-- Unframed monodromy matrix `ℳ_{D, ν}` for `k` steps starting at `m₀`: left-ordered product
`D(ν)_{m₀+k, m₀+k-1} * ... * D(ν)_{m₀+1, m₀}`. -/
noncomputable def monodromyMatD (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m₀ : ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℍ
  | 0 => 1
  | k + 1 => curveConnD f μ ν (m₀ + k) * monodromyMatD f μ ν m₀ k

@[simp] theorem monodromyMatD_zero (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m₀ : ℤ) :
    monodromyMatD f μ ν m₀ 0 = 1 := by
  rfl

@[simp] theorem monodromyMatD_succ (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m₀ : ℤ) (k : ℕ) :
    monodromyMatD f μ ν m₀ (k + 1) =
      curveConnD f μ ν (m₀ + k) * monodromyMatD f μ ν m₀ k := by
  rfl

/-- Gauge conjugation linking framed and unframed monodromy matrices:
`ℳ_{r, ν}(m₀, k) = G_{m₀+k} * ℳ_{D, ν}(m₀, k) * G_{m₀}⁻¹`. -/
theorem monodromyMat_eq_conj_monodromyMatD (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m₀ : ℤ) (k : ℕ) :
    monodromyMat f μ ν m₀ k =
      frameMat (f (m₀ + k)) * monodromyMatD f μ ν m₀ k * frameMatInv (f m₀) := by
  induction k with
  | zero =>
    simp [frameMat_mul_frameMatInv]
  | succ k ih =>
    have hadd : m₀ + (k : ℤ) + 1 = m₀ + ((k + 1 : ℕ) : ℤ) := by omega
    rw [monodromyMat_succ, ih, curveConnR_def, monodromyMatD_succ, hadd]
    calc
      frameMat (f (m₀ + ↑(k + 1))) * curveConnD f μ ν (m₀ + ↑k) * frameMatInv (f (m₀ + ↑k)) *
          (frameMat (f (m₀ + ↑k)) * monodromyMatD f μ ν m₀ k * frameMatInv (f m₀))
        = frameMat (f (m₀ + ↑(k + 1))) * (curveConnD f μ ν (m₀ + ↑k) *
            ((frameMatInv (f (m₀ + ↑k)) * frameMat (f (m₀ + ↑k))) *
              monodromyMatD f μ ν m₀ k)) * frameMatInv (f m₀) := by
            simp only [Matrix.mul_assoc]
      _ = frameMat (f (m₀ + ↑(k + 1))) *
            (curveConnD f μ ν (m₀ + ↑k) * monodromyMatD f μ ν m₀ k) * frameMatInv (f m₀) := by
            rw [frameMatInv_mul_frameMat, one_mul]

/-- Framed monodromy transports any `curveConnR`-parallel section `k` steps forward. -/
theorem monodromyMat_mulVec_parallel {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {ψ : ℤ → Fin 2 → ℍ}
    (hpar : ∀ m, Matrix.mulVec (curveConnR f μ ν m) (ψ m) = ψ (m + 1)) (m₀ : ℤ) (k : ℕ) :
    Matrix.mulVec (monodromyMat f μ ν m₀ k) (ψ m₀) = ψ (m₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : m₀ + (k : ℤ) + 1 = m₀ + ((k + 1 : ℕ) : ℤ) := by omega
    rw [monodromyMat_succ, mulVec_mul_eq, ih, hpar, hadd]

/-- Unframed monodromy transports any `curveConnD`-parallel section `k` steps forward. -/
theorem monodromyMatD_mulVec_parallel {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {φ : ℤ → Fin 2 → ℍ}
    (hpar : ∀ m, Matrix.mulVec (curveConnD f μ ν m) (φ m) = φ (m + 1)) (m₀ : ℤ) (k : ℕ) :
    Matrix.mulVec (monodromyMatD f μ ν m₀ k) (φ m₀) = φ (m₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : m₀ + (k : ℤ) + 1 = m₀ + ((k + 1 : ℕ) : ℤ) := by omega
    rw [monodromyMatD_succ, mulVec_mul_eq, ih, hpar, hadd]

/-- Monodromy matrix `monodromyMat f μ ν m₀ k` preserves nonzero vectors whenever every step is
invertible. -/
theorem monodromyMat_mulVec_ne_zero {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hνμ : ∀ m, ν ≠ μ m) (m₀ : ℤ) (k : ℕ) :
    ∀ v : Fin 2 → ℍ, v ≠ 0 → Matrix.mulVec (monodromyMat f μ ν m₀ k) v ≠ 0 := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff f μ).1 hf
  induction k with
  | zero =>
    intro v hv
    simpa using hv
  | succ k ih =>
    intro v hv
    rw [monodromyMat_succ, mulVec_mul_eq]
    exact curveConnR_mulVec_ne_zero (hfne _) (hμ _) (hνμ _) _ (ih v hv)

/-- A `curveConnR`-parallel section closes up projectively after `M` steps if and only if its
initial value is a right eigenvector of `monodromyMat f μ ν m₀ M` (lines 701–705 of
`CLO_discTori.tex`). -/
theorem monodromyMat_eigenvector_iff_periodic {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {M : ℕ}
    {ψ : ℤ → Fin 2 → ℍ}
    (hpar : ∀ m, Matrix.mulVec (curveConnR f μ ν m) (ψ m) = ψ (m + 1))
    {m₀ : ℤ} (hψ0 : ψ m₀ ≠ 0) (hψM : ψ (m₀ + M) ≠ 0) :
    hp1FromVec (ψ m₀) hψ0 = hp1FromVec (ψ (m₀ + M)) hψM ↔
      ∃ h : ℍ, h ≠ 0 ∧ Matrix.mulVec (monodromyMat f μ ν m₀ M) (ψ m₀) = fun i ↦ ψ m₀ i * h := by
  rw [eq_comm, hp1FromVec_eq_iff, monodromyMat_mulVec_parallel hpar m₀ M]
  constructor
  · rintro ⟨h, hh, hvec⟩
    exact ⟨h, hh, funext fun i ↦ (hvec i).symm⟩
  · rintro ⟨h, hh, hvec⟩
    exact ⟨h, hh, fun i ↦ (congrFun hvec i).symm⟩

/-- A spectral parameter `ν` is a resonance point of period `M` if every nonzero vector in `ℍ²`
is a right eigenvector of the monodromy matrix `ℳ_{r, ν}(0, M)` (lines 706–708 of
`CLO_discTori.tex`). -/
def IsResonancePoint (f : ℤ → ℍ) (μ : ℤ → ℝ) (M : ℕ) (ν : ℝ) : Prop :=
  ∀ v : Fin 2 → ℍ, v ≠ 0 →
    ∃ h : ℍ, h ≠ 0 ∧ Matrix.mulVec (monodromyMat f μ ν 0 M) v = fun i ↦ v i * h

/-- Unfolding characterization of `IsResonancePoint`. -/
@[simp]
theorem isResonancePoint_iff (f : ℤ → ℍ) (μ : ℤ → ℝ) (M : ℕ) (ν : ℝ) :
    IsResonancePoint f μ M ν ↔
      ∀ v : Fin 2 → ℍ, v ≠ 0 →
        ∃ h : ℍ, h ≠ 0 ∧ Matrix.mulVec (monodromyMat f μ ν 0 M) v = fun i ↦ v i * h := by
  rfl

private noncomputable def curveConnRInv (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ) (m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℍ :=
  frameMat (f m) * (((μ m / (μ m - ν) : ℝ) : ℍ) • curveConnDAdj f μ ν m) * frameMatInv (f (m + 1))

private theorem curveConnR_mul_curveConnRInv {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {m : ℤ}
    (hf : f m ≠ f (m + 1)) (hμ : μ m ≠ 0) (hν : ν ≠ μ m) :
    curveConnR f μ ν m * curveConnRInv f μ ν m = 1 := by
  have hsub : f m - f (m + 1) ≠ 0 := sub_ne_zero.mpr hf
  have hdiff : μ m - ν ≠ 0 := sub_ne_zero.mpr hν.symm
  have hDmul : curveConnD f μ ν m * curveConnDAdj f μ ν m = (((μ m - ν) / μ m : ℝ) : ℍ) • 1 := by
    have hr : 1 - ν / μ m = (μ m - ν) / μ m := by field_simp [hμ]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · change (curveConnD f μ ν m * curveConnDAdj f μ ν m) 0 0 =
        ((((μ m - ν) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 0 0
      simp only [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        curveConnD_00, curveConnD_01, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, mul_neg]
      rw [mul_smul_comm, mul_inv_cancel₀ hsub, ← Quaternion.coe_mul_eq_smul, mul_one,
        ← sub_eq_add_neg, ← Quaternion.coe_one, ← Quaternion.coe_sub, hr]
    · change (curveConnD f μ ν m * curveConnDAdj f μ ν m) 0 1 =
        ((((μ m - ν) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 0 1
      simp [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two]
    · change (curveConnD f μ ν m * curveConnDAdj f μ ν m) 1 0 =
        ((((μ m - ν) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 1 0
      simp [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two]
    · change (curveConnD f μ ν m * curveConnDAdj f μ ν m) 1 1 =
        ((((μ m - ν) / μ m : ℝ) : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 1 1
      simp only [curveConnDAdj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        curveConnD_10, curveConnD_11, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, mul_neg]
      rw [smul_mul_assoc, inv_mul_cancel₀ hsub, ← Quaternion.coe_mul_eq_smul, mul_one,
        add_comm, ← sub_eq_add_neg, ← Quaternion.coe_one, ← Quaternion.coe_sub, hr]
  have h1 : μ m / (μ m - ν) * ((μ m - ν) / μ m) = 1 := by field_simp [hμ, hdiff]
  have hDinv : curveConnD f μ ν m *
      ((((μ m / (μ m - ν) : ℝ) : ℍ) • curveConnDAdj f μ ν m)) = 1 := by
    set s : ℝ := μ m / (μ m - ν)
    have hsmul : curveConnD f μ ν m * ((s : ℍ) • curveConnDAdj f μ ν m) =
        (s : ℍ) • (curveConnD f μ ν m * curveConnDAdj f μ ν m) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, mul_add]
      congr 1 <;> rw [← mul_assoc, ← Quaternion.coe_commutes s, mul_assoc]
    rw [hsmul, hDmul, smul_smul, ← Quaternion.coe_mul, h1, Quaternion.coe_one, one_smul]
  calc
    curveConnR f μ ν m * curveConnRInv f μ ν m
      = frameMat (f (m + 1)) * (curveConnD f μ ν m * ((frameMatInv (f m) * frameMat (f m)) *
          ((((μ m / (μ m - ν) : ℝ) : ℍ) • curveConnDAdj f μ ν m) *
            frameMatInv (f (m + 1))))) := by
          rw [curveConnR_def, curveConnRInv]
          simp only [Matrix.mul_assoc]
    _ = frameMat (f (m + 1)) * ((curveConnD f μ ν m *
          ((((μ m / (μ m - ν) : ℝ) : ℍ) • curveConnDAdj f μ ν m))) * frameMatInv (f (m + 1))) := by
          rw [frameMatInv_mul_frameMat, one_mul]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [hDinv, one_mul, frameMat_mul_frameMatInv]

private noncomputable def parallelSectionPos (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ)
    (v₀ : Fin 2 → ℍ) : ℕ → Fin 2 → ℍ
  | 0 => v₀
  | n + 1 => Matrix.mulVec (curveConnR f μ ν n) (parallelSectionPos f μ ν v₀ n)

private noncomputable def parallelSectionNeg (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ)
    (v₀ : Fin 2 → ℍ) : ℕ → Fin 2 → ℍ
  | 0 => Matrix.mulVec (curveConnRInv f μ ν (-1)) v₀
  | n + 1 => Matrix.mulVec (curveConnRInv f μ ν (Int.negSucc (n + 1)))
      (parallelSectionNeg f μ ν v₀ n)

private noncomputable def parallelSectionFrom (f : ℤ → ℍ) (μ : ℤ → ℝ) (ν : ℝ)
    (v₀ : Fin 2 → ℍ) : ℤ → Fin 2 → ℍ
  | Int.ofNat n => parallelSectionPos f μ ν v₀ n
  | Int.negSucc n => parallelSectionNeg f μ ν v₀ n

private theorem parallelSectionFrom_step {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hνμ : ∀ m, ν ≠ μ m) (v₀ : Fin 2 → ℍ) (m : ℤ) :
    Matrix.mulVec (curveConnR f μ ν m) (parallelSectionFrom f μ ν v₀ m) =
      parallelSectionFrom f μ ν v₀ (m + 1) := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff f μ).1 hf
  cases m with
  | ofNat n =>
    change Matrix.mulVec (curveConnR f μ ν n) (parallelSectionPos f μ ν v₀ n) =
      parallelSectionPos f μ ν v₀ (n + 1)
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change Matrix.mulVec (curveConnR f μ ν (-1)) (parallelSectionNeg f μ ν v₀ 0) =
        parallelSectionPos f μ ν v₀ 0
      simp only [parallelSectionNeg, parallelSectionPos, ← mulVec_mul_eq,
        curveConnR_mul_curveConnRInv (hfne (-1)) (hμ (-1)) (hνμ (-1)), Matrix.one_mulVec]
    | succ k =>
      have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [hsucc]
      change Matrix.mulVec (curveConnR f μ ν (Int.negSucc (k + 1)))
          (parallelSectionNeg f μ ν v₀ (k + 1)) =
        parallelSectionNeg f μ ν v₀ k
      simp only [parallelSectionNeg, ← mulVec_mul_eq,
        curveConnR_mul_curveConnRInv (hfne _) (hμ _) (hνμ _), Matrix.one_mulVec]

/-- Resonance points are equivalently characterized by projective `M`-periodicity of every
nowhere-vanishing `curveConnR`-parallel section. -/
theorem isResonancePoint_iff_all_parallel_periodic {f : ℤ → ℍ} {μ : ℤ → ℝ} {M : ℕ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hνμ : ∀ m, ν ≠ μ m) :
    IsResonancePoint f μ M ν ↔
      ∀ (ψ : ℤ → Fin 2 → ℍ) (hψ : ∀ m, ψ m ≠ 0),
        (∀ m, Matrix.mulVec (curveConnR f μ ν m) (ψ m) = ψ (m + 1)) →
        hp1FromVec (ψ 0) (hψ 0) = hp1FromVec (ψ M) (hψ M) := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff f μ).1 hf
  constructor
  · intro hres ψ hψ hpar
    have hM : hp1FromVec (ψ 0) (hψ 0) = hp1FromVec (ψ (0 + (M : ℤ))) (by simpa using hψ M) :=
      (monodromyMat_eigenvector_iff_periodic hpar (hψ 0) (by simpa using hψ M)).2
        ((isResonancePoint_iff f μ M ν).1 hres (ψ 0) (hψ 0))
    simpa using hM
  · intro hall
    refine (isResonancePoint_iff f μ M ν).2 fun v hv ↦ ?_
    let ψ := parallelSectionFrom f μ ν v
    have hpar : ∀ m, Matrix.mulVec (curveConnR f μ ν m) (ψ m) = ψ (m + 1) :=
      parallelSectionFrom_step hf hνμ v
    have hψ0 : ψ 0 = v := rfl
    have hψ : ∀ m, ψ m ≠ 0 := by
      intro m
      cases m with
      | ofNat n =>
        induction n with
        | zero => simpa [hψ0] using hv
        | succ k ih =>
          change Matrix.mulVec (curveConnR f μ ν k) (ψ k) ≠ 0
          exact curveConnR_mulVec_ne_zero (hfne _) (hμ _) (hνμ _) _ ih
      | negSucc n =>
        induction n with
        | zero =>
          intro h0
          have hm := hpar (-1)
          change Matrix.mulVec (curveConnR f μ ν (-1)) (ψ (Int.negSucc 0)) = ψ 0 at hm
          rw [h0, Matrix.mulVec_zero, hψ0] at hm
          exact hv hm.symm
        | succ k ih =>
          intro h0
          have hm := hpar (Int.negSucc (k + 1))
          have hsucc : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
          rw [hsucc, h0, Matrix.mulVec_zero] at hm
          exact ih hm.symm
    have heq := hall ψ hψ hpar
    have hM : hp1FromVec (ψ 0) (hψ 0) = hp1FromVec (ψ (0 + (M : ℤ))) (by simpa using hψ M) := by
      simpa using heq
    have heig := (monodromyMat_eigenvector_iff_periodic hpar (hψ 0) (by simpa using hψ M)).1 hM
    simpa [hψ0] using heig

private theorem matrix_all_eigenvectors_iff_real_scalar (A : Matrix (Fin 2) (Fin 2) ℍ) :
    (∀ v : Fin 2 → ℍ, v ≠ 0 → ∃ h : ℍ, h ≠ 0 ∧ Matrix.mulVec A v = fun i ↦ v i * h) ↔
      ∃ h : ℝ, h ≠ 0 ∧ A = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
  constructor
  · intro hall
    have he0 : (![1, 0] : Fin 2 → ℍ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have he1 : (![0, 1] : Fin 2 → ℍ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    have he01 : (![1, 1] : Fin 2 → ℍ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    obtain ⟨h₀, hh₀, hv₀⟩ := hall ![1, 0] he0
    obtain ⟨h₁, -, hv₁⟩ := hall ![0, 1] he1
    obtain ⟨h₂, -, hv₂⟩ := hall ![1, 1] he01
    have hA00 : A 0 0 = h₀ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₀ 0
    have hA10 : A 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₀ 1
    have hA01 : A 0 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₁ 0
    have hA11 : A 1 1 = h₁ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv₁ 1
    have hh02 : h₀ = h₂ := by
      have h0 := congrFun hv₂ 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01] using h0
    have hh12 : h₁ = h₂ := by
      have h1 := congrFun hv₂ 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11] using h1
    have hh01 : h₀ = h₁ := hh02.trans hh12.symm
    have hcomm : ∀ q : ℍ, h₀ * q = q * h₀ := by
      intro q
      have hvq : (![q, 1] : Fin 2 → ℍ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      obtain ⟨hq, -, hv⟩ := hall ![q, 1] hvq
      have h1 := congrFun hv 1
      have hq_eq : hq = h₀ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11, hh01] using h1.symm
      have h0 := congrFun hv 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hq_eq] using h0
    have hI := hcomm quatI
    have hJ := hcomm quatJ
    have hJ_imI : h₀.imI = 0 := by
      have hk := congrArg QuaternionAlgebra.imK hJ
      simp at hk
      linarith
    have hI_imJ : h₀.imJ = 0 := by
      have hk := congrArg QuaternionAlgebra.imK hI
      simp at hk
      linarith
    have hI_imK : h₀.imK = 0 := by
      have hj := congrArg QuaternionAlgebra.imJ hI
      simp at hj
      linarith
    have hreal : h₀ = (h₀.re : ℍ) := by
      ext
      · simp
      · simpa using hJ_imI
      · simpa using hI_imJ
      · simpa using hI_imK
    have hre0 : h₀.re ≠ 0 := by
      intro h0
      apply hh₀
      rw [hreal, h0, Quaternion.coe_zero]
    refine ⟨h₀.re, hre0, Matrix.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · change A 0 0 = ((h₀.re : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 0 0
      rw [hA00, hreal]; simp
    · change A 0 1 = ((h₀.re : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 0 1
      rw [hA01]; simp
    · change A 1 0 = ((h₀.re : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 1 0
      rw [hA10]; simp
    · change A 1 1 = ((h₀.re : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) 1 1
      rw [hA11, ← hh01, hreal]; simp
  · rintro ⟨h, hh, rfl⟩ v _
    refine ⟨(h : ℍ), mt Quaternion.coe_inj.mp hh, funext fun i ↦ ?_⟩
    fin_cases i
    · change Matrix.mulVec ((h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) v 0 = v 0 * (h : ℍ)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Quaternion.coe_commutes]
    · change Matrix.mulVec ((h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) v 1 = v 1 * (h : ℍ)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Quaternion.coe_commutes]

/-- For an `M`-periodic curve (`f M = f 0`), `ν` is a resonance point if and only if the unframed
monodromy matrix `ℳ_{D, ν}(0, M)` is a nonzero real scalar multiple of the identity. -/
theorem isResonancePoint_iff_monodromyMatD_scalar {f : ℤ → ℍ} {μ : ℤ → ℝ} {M : ℕ} {ν : ℝ}
    (hfM : f M = f 0) :
    IsResonancePoint f μ M ν ↔
      ∃ h : ℝ, h ≠ 0 ∧ monodromyMatD f μ ν 0 M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
  rw [isResonancePoint_iff, matrix_all_eigenvectors_iff_real_scalar]
  have hconj : monodromyMat f μ ν 0 M =
      frameMat (f 0) * monodromyMatD f μ ν 0 M * frameMatInv (f 0) := by
    simpa [hfM] using monodromyMat_eq_conj_monodromyMatD f μ ν 0 M
  constructor
  · rintro ⟨h, hh, hM⟩
    refine ⟨h, hh, ?_⟩
    have h1 := congrArg (fun X ↦ frameMatInv (f 0) * X * frameMat (f 0)) hM
    rw [hconj] at h1
    have hl : frameMatInv (f 0) *
        (frameMat (f 0) * monodromyMatD f μ ν 0 M * frameMatInv (f 0)) * frameMat (f 0) =
        monodromyMatD f μ ν 0 M := by
      calc
        frameMatInv (f 0) * (frameMat (f 0) * monodromyMatD f μ ν 0 M * frameMatInv (f 0)) *
            frameMat (f 0)
          = (frameMatInv (f 0) * frameMat (f 0)) * monodromyMatD f μ ν 0 M *
              (frameMatInv (f 0) * frameMat (f 0)) := by simp only [Matrix.mul_assoc]
        _ = monodromyMatD f μ ν 0 M := by
            rw [frameMatInv_mul_frameMat, one_mul, mul_one]
    have hr : frameMatInv (f 0) * ((h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) * frameMat (f 0) =
        (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.coe_commutes]
    exact hl.symm.trans (h1.trans hr)
  · rintro ⟨h, hh, hD⟩
    refine ⟨h, hh, ?_⟩
    rw [hconj, hD]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.coe_commutes]

private theorem curveConnR_periodic {f : ℤ → ℍ} {μ : ℤ → ℝ} {M : ℕ}
    (hfM : ∀ m, f (m + M) = f m) (hμM : ∀ m, μ (m + M) = μ m) (ν : ℝ) (m : ℤ) :
    curveConnR f μ ν (m + M) = curveConnR f μ ν m := by
  have h1 : m + (M : ℤ) + 1 = m + 1 + (M : ℤ) := by omega
  simp only [curveConnR_def, curveConnD_def, h1, hfM, hμM]

private theorem monodromyMat_shift {f : ℤ → ℍ} {μ : ℤ → ℝ} {M : ℕ} (ν : ℝ)
    (hfM : ∀ m, f (m + M) = f m) (hμM : ∀ m, μ (m + M) = μ m) (m : ℤ) :
    monodromyMat f μ ν (m + 1) M * curveConnR f μ ν m =
      curveConnR f μ ν m * monodromyMat f μ ν m M := by
  have hgen : ∀ k : ℕ,
      monodromyMat f μ ν (m + 1) k * curveConnR f μ ν m =
        curveConnR f μ ν (m + k) * monodromyMat f μ ν m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : m + 1 + (k : ℤ) = m + ((k + 1 : ℕ) : ℤ) := by omega
      rw [monodromyMat_succ, Matrix.mul_assoc, ih, h1, monodromyMat_succ]
  simpa [curveConnR_periodic hfM hμM ν m] using hgen M

private theorem monodromyMat_scalar_all {f : ℤ → ℍ} {μ : ℤ → ℝ} {M : ℕ} {ν : ℝ} {h : ℝ}
    (hf : IsPolarisedCurve f μ) (hνμ : ∀ m, ν ≠ μ m)
    (hfM : ∀ m, f (m + M) = f m) (hμM : ∀ m, μ (m + M) = μ m)
    (h0 : monodromyMat f μ ν 0 M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) (m : ℤ) :
    monodromyMat f μ ν m M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff f μ).1 hf
  have hcomm_scalar : ∀ A : Matrix (Fin 2) (Fin 2) ℍ,
      A * ((h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) =
        ((h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) * A := by
    intro A
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Quaternion.coe_commutes]
  have hstep_fwd : ∀ k : ℤ,
      monodromyMat f μ ν k M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) →
      monodromyMat f μ ν (k + 1) M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
    intro k hk
    have hsh := monodromyMat_shift ν hfM hμM k
    rw [hk, hcomm_scalar] at hsh
    have hm := congrArg (· * curveConnRInv f μ ν k) hsh
    simpa [Matrix.mul_assoc, curveConnR_mul_curveConnRInv (hfne k) (hμ k) (hνμ k)] using hm
  have hstep_bwd : ∀ k : ℤ,
      monodromyMat f μ ν (k + 1) M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) →
      monodromyMat f μ ν k M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) := by
    intro k hk
    have hsh := monodromyMat_shift ν hfM hμM k
    rw [hk, ← hcomm_scalar] at hsh
    have hlinv : curveConnRInv f μ ν k * curveConnR f μ ν k = 1 := by
      calc
        curveConnRInv f μ ν k * curveConnR f μ ν k
          = frameMat (f k) * (((((μ k / (μ k - ν) : ℝ) : ℍ) • curveConnDAdj f μ ν k) *
              ((frameMatInv (f (k + 1)) * frameMat (f (k + 1))) * curveConnD f μ ν k)) *
              frameMatInv (f k)) := by
              rw [curveConnRInv, curveConnR_def]
              simp only [Matrix.mul_assoc]
        _ = frameMat (f k) * ((((μ k / (μ k - ν) : ℝ) : ℍ) • curveConnDAdj f μ ν k) *
              curveConnD f μ ν k * frameMatInv (f k)) := by
              rw [frameMatInv_mul_frameMat, one_mul]
        _ = 1 := by
              rw [curveConnD_left_inv (hfne k) (hμ k) (hνμ k), one_mul, frameMat_mul_frameMatInv]
    have hm := congrArg (curveConnRInv f μ ν k * ·) hsh.symm
    simpa [← Matrix.mul_assoc, hlinv] using hm
  cases m with
  | ofNat n =>
    induction n with
    | zero => exact h0
    | succ n ih => exact hstep_fwd (Int.ofNat n) ih
  | negSucc n =>
    induction n with
    | zero => exact hstep_bwd (-1) (by simpa using h0)
    | succ n ih =>
      have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      exact hstep_bwd (Int.negSucc (n + 1)) (by rwa [hsucc])

private theorem actHP1_monodromy_parallel {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hνμ : ∀ m, ν ≠ μ m) {F : ℤ → HP1}
    (hpar : IsParallelCurveSection (curveConnRP f μ ν hf hνμ) F) (m₀ : ℤ) (k : ℕ) :
    actHP1 (monodromyMat f μ ν m₀ k) (monodromyMat_mulVec_ne_zero hf hνμ m₀ k) (F m₀) =
      F (m₀ + k) := by
  obtain ⟨hμ, hfne⟩ := (isPolarisedCurve_iff f μ).1 hf
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : m₀ + (k : ℤ) + 1 = m₀ + ((k + 1 : ℕ) : ℤ) := by omega
    have hstep : actHP1 (monodromyMat f μ ν m₀ (k + 1))
        (monodromyMat_mulVec_ne_zero hf hνμ m₀ (k + 1)) (F m₀) =
        actHP1 (curveConnR f μ ν (m₀ + k))
          (curveConnR_mulVec_ne_zero (hfne _) (hμ _) (hνμ _))
          (actHP1 (monodromyMat f μ ν m₀ k) (monodromyMat_mulVec_ne_zero hf hνμ m₀ k) (F m₀)) :=
      actHP1_mul (curveConnR f μ ν (m₀ + k)) (monodromyMat f μ ν m₀ k) _ _ _ (F m₀)
    rw [hstep, ih]
    have hm := (isParallelCurveSection_iff _ _).1 hpar (m₀ + k)
    rw [curveConnRP_step, curveStepRP_def] at hm
    simpa [hadd] using hm

/-- At a resonance point `ν` of an `M`-periodic discrete polarised curve, every Darboux transform
is automatically `M`-periodic (lines 706–708 of `CLO_discTori.tex`). -/
theorem isResonancePoint_periodic_darboux {f fhat : ℤ → ℍ} {μ : ℤ → ℝ} {M : ℕ} {ν : ℝ}
    (hf : IsPolarisedCurve f μ) (hfM : ∀ m, f (m + M) = f m) (hμM : ∀ m, μ (m + M) = μ m)
    (hν : ν ≠ 0) (hνμ : ∀ m, ν ≠ μ m) (hres : IsResonancePoint f μ M ν)
    (hd : IsCurveDarbouxPair f fhat μ ν) :
    ∀ m, fhat (m + M) = fhat m := by
  have hne : ∀ m, f m ≠ fhat m := ((isCurveDarbouxPair_iff f fhat μ ν).1 hd).1
  have hpar : IsParallelCurveSection (curveConnRP f μ ν hf hνμ) (fun m ↦ toHP1 (fhat m)) :=
    (isCurveDarbouxPair_iff_parallel hf hν hνμ hne).1 hd
  obtain ⟨h, hh, hM0⟩ :=
    (matrix_all_eigenvectors_iff_real_scalar _).1 ((isResonancePoint_iff f μ M ν).1 hres)
  intro m
  have hMm : monodromyMat f μ ν m M = (h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ) :=
    monodromyMat_scalar_all hf hνμ hfM hμM hM0 m
  have hact := actHP1_monodromy_parallel hf hνμ hpar m M
  have hfix : actHP1 (monodromyMat f μ ν m M) (monodromyMat_mulVec_ne_zero hf hνμ m M)
      (toHP1 (fhat m)) = toHP1 (fhat m) := by
    rw [actHP1_toHP1, hp1FromVec_eq_toHP1_iff]
    refine ⟨(h : ℍ), mt Quaternion.coe_inj.mp hh, fun i ↦ ?_⟩
    rw [hMm]
    fin_cases i
    · change (![fhat m, 1] : Fin 2 → ℍ) 0 * (h : ℍ) =
        Matrix.mulVec ((h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) ![fhat m, 1] 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Quaternion.coe_commutes]
    · change (![fhat m, 1] : Fin 2 → ℍ) 1 * (h : ℍ) =
        Matrix.mulVec ((h : ℍ) • (1 : Matrix (Fin 2) (Fin 2) ℍ)) ![fhat m, 1] 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Quaternion.coe_commutes]
  exact toHP1_inj.1 (hact.symm.trans hfix)

end MonodromyAndResonance

end Papers.arxiv_2401_06570

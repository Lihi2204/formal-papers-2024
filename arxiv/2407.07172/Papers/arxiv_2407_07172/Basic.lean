module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "Lorentzian
   anti-de Sitter plane", arXiv:2407.07172v1, https://arxiv.org/abs/2407.07172v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Distance
public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Two-Dimensional Anti-de Sitter Plane: Geometry, Control Formulation, and PMP

Formalization of Sections 1.1–1.4 and 2.1–2.4 of A. Z. Ali and Yu. L. Sachkov,
"Lorentzian anti-de Sitter plane" (`arXiv:2407.07172v1`, Russian original).

Coordinate convention: throughout this formalization, a point `q : ℝ × ℝ` represents `(θ, φ)`
where `θ = q.1` is the spacelike coordinate and `φ = q.2` is the timelike coordinate, matching the
metric `dθ² - cosh² θ dφ²` and `TauCeti.Manifold.minkowskiMetric2` (`dx² - dt²`, future direction
`(0, 1)`). (Note that the source text writes `(φ, θ)` in three places in §§1.1, 1.3, 1.11 and
`(θ, φ)` in §§1.8–2.18.)

## Main declarations

* `Papers.arxiv_2407_07172.adsHyperboloidCoord`, `adsHyperboloidCoord_mem`,
  `adsHyperboloidCoord_surjective`, `adsHyperboloidCoord_eq_iff`
* `Papers.arxiv_2407_07172.signatureBilin_fderiv_adsHyperboloidCoord`
* `Papers.arxiv_2407_07172.adsMetric`, `isLorentzianMetric_adsMetric`,
  `adsTimeOrientation`, `isCausalSpacetime_adsTimeOrientation`,
  `isLipCausalSpacetime_adsTimeOrientation`
* `Papers.arxiv_2407_07172.adsFrame1`, `adsFrame2`, `adsMetric_adsFrame1_self`,
  `adsMetric_adsFrame2_self`, `adsMetric_adsFrame1_adsFrame2`
* `Papers.arxiv_2407_07172.controlSet`, `controlField`,
  `IsAdmissibleControlOn`, `objectiveELength`, `objectiveJ`,
  `isLipFutureCausalCurveOn_iff_exists_admissibleControl`, `curveELength_eq_objectiveELength`
* `Papers.arxiv_2407_07172.linHam1`, `linHam2`, `pmpHam`, `IsPMPExtremalOn`,
  `pmp_hamiltonian_partial_theta`, `pmp_hamiltonian_partial_phi`,
  `pmp_hamiltonian_partial_xi1`, `pmp_hamiltonian_partial_xi2`

## Source correspondence

* `variantAli.tex`:
  - §§1.1, 2.1 (`L84–108, L484–486`): `adsHyperboloidCoord`, `adsHyperboloidCoord_mem`,
    `adsHyperboloidCoord_surjective`, `adsHyperboloidCoord_eq_iff`.
  - §§1.2, 2.2 (`L110–120, L488–528`): `signatureBilin_fderiv_adsHyperboloidCoord`,
    `adsMetric`, `isLorentzianMetric_adsMetric`, `adsMetric_eigen_basis`,
    `adsTimeOrientation`, `adsFrame1`, `adsFrame2`.
  - §§1.3, 2.3 (`L121–130, L530–532`): `controlSet`, `controlField`,
    `IsAdmissibleControlOn`, `objectiveELength`, `objectiveJ`,
    `isLipFutureCausalCurveOn_iff_exists_admissibleControl`, `curveELength_eq_objectiveELength`.
  - §§1.4, 2.4 (`L132–175, L534–536`): `linHam1`, `linHam2`, `pmpHam`, `IsPMPExtremalOn`,
    partial-derivative equivalence lemmas.

## Formalization Notes

None in §§1.1–1.4 / 2.1–2.4.
-/

public section

open Bundle Filter Manifold MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Papers.arxiv_2407_07172

/-! ### 1. Ambient Pseudo-Euclidean Space ℝ³₂ and Covering of the Hyperboloid H₁² -/

/-- Canonical parametrization `Π(θ, φ) = (cosh θ cos φ, cosh θ sin φ, sinh θ)` from `ℝ × ℝ` onto
the one-sheeted hyperboloid `H₁² ⊂ ℝ³₂` with `-x₁² - x₂² + x₃² = -1`. -/
@[expose]
def adsHyperboloidCoord (q : ℝ × ℝ) : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  (![Real.cosh q.1 * Real.cos q.2, Real.cosh q.1 * Real.sin q.2], ![Real.sinh q.1])

@[simp]
theorem adsHyperboloidCoord_fst_zero (q : ℝ × ℝ) :
    (adsHyperboloidCoord q).1 0 = Real.cosh q.1 * Real.cos q.2 := rfl

@[simp]
theorem adsHyperboloidCoord_fst_one (q : ℝ × ℝ) :
    (adsHyperboloidCoord q).1 1 = Real.cosh q.1 * Real.sin q.2 := rfl

@[simp]
theorem adsHyperboloidCoord_snd_zero (q : ℝ × ℝ) :
    (adsHyperboloidCoord q).2 0 = Real.sinh q.1 := rfl

/-- Every point of the parametrization lies on the hyperboloid `H₁²`. -/
theorem adsHyperboloidCoord_mem (q : ℝ × ℝ) :
    adsHyperboloidCoord q ∈ PseudoEuclidean.hyperbolicQuadric 2 1 (-1 : ℝ) := by
  rw [PseudoEuclidean.mem_hyperbolicQuadric_iff, PseudoEuclidean.signatureQuad_apply]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
    adsHyperboloidCoord_fst_zero, adsHyperboloidCoord_fst_one, adsHyperboloidCoord_snd_zero]
  have htrig : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q.2
  have hhyp : Real.cosh q.1 ^ 2 - Real.sinh q.1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq q.1
  nlinarith [sq_nonneg (Real.cosh q.1)]

/-- Periodicity of the covering parametrization in `φ` with period `2π`. -/
theorem adsHyperboloidCoord_add_two_pi_mul_int (θ φ : ℝ) (k : ℤ) :
    adsHyperboloidCoord (θ, φ + 2 * k * Real.pi) = adsHyperboloidCoord (θ, φ) := by
  have hcos : Real.cos (φ + 2 * k * Real.pi) = Real.cos φ := by
    have h := Real.cos_add_int_mul_two_pi φ k
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hsin : Real.sin (φ + 2 * k * Real.pi) = Real.sin φ := by
    have h := Real.sin_add_int_mul_two_pi φ k
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  ext i <;> fin_cases i <;> simp [hcos, hsin]

/-- Exact fiber characterization of `adsHyperboloidCoord`: two points in `ℝ × ℝ` have the same
image in `H₁²` iff their `θ`-coordinates agree and their `φ`-coordinates differ by `2πk`. -/
theorem adsHyperboloidCoord_eq_iff (q₁ q₂ : ℝ × ℝ) :
    adsHyperboloidCoord q₁ = adsHyperboloidCoord q₂ ↔
      q₁.1 = q₂.1 ∧ ∃ k : ℤ, q₁.2 - q₂.2 = 2 * k * Real.pi := by
  constructor
  · intro h
    have hs : Real.sinh q₁.1 = Real.sinh q₂.1 := by
      have h' := congrArg (fun p ↦ p.2 0) h
      simpa only [adsHyperboloidCoord_snd_zero] using h'
    have hθ : q₁.1 = q₂.1 := Real.sinh_injective hs
    have hch : 0 < Real.cosh q₁.1 := Real.cosh_pos q₁.1
    have hc : Real.cos q₁.2 = Real.cos q₂.2 := by
      have h' := congrArg (fun p ↦ p.1 0) h
      simp only [adsHyperboloidCoord_fst_zero, hθ] at h'
      exact mul_left_cancel₀ (Real.cosh_pos q₂.1).ne' h'
    have hs' : Real.sin q₁.2 = Real.sin q₂.2 := by
      have h' := congrArg (fun p ↦ p.1 1) h
      simp only [adsHyperboloidCoord_fst_one, hθ] at h'
      exact mul_left_cancel₀ (Real.cosh_pos q₂.1).ne' h'
    have hcos_diff : Real.cos (q₁.2 - q₂.2) = 1 := by
      rw [Real.cos_sub, hc, hs', ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (q₁.2 - q₂.2)).mp hcos_diff
    refine ⟨hθ, k, ?_⟩
    linarith
  · rintro ⟨hθ, k, hk⟩
    have hφ : q₁.2 = q₂.2 + 2 * k * Real.pi := by linarith
    have hq1 : q₁ = (q₁.1, q₁.2) := Prod.mk.eta.symm
    rw [hq1, hθ, hφ]
    exact adsHyperboloidCoord_add_two_pi_mul_int q₂.1 q₂.2 k

/-- Surjectivity of `adsHyperboloidCoord` onto the hyperboloid `H₁²`. -/
theorem adsHyperboloidCoord_surjective :
    ∀ x ∈ PseudoEuclidean.hyperbolicQuadric 2 1 (-1 : ℝ),
      ∃ q : ℝ × ℝ, adsHyperboloidCoord q = x := by
  intro x hx
  rw [PseudoEuclidean.mem_hyperbolicQuadric_iff, PseudoEuclidean.signatureQuad_apply,
    Fin.sum_univ_two, Fin.sum_univ_one] at hx
  set θ : ℝ := Real.arsinh (x.2 0)
  have hsinh : Real.sinh θ = x.2 0 := Real.sinh_arsinh (x.2 0)
  have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 = Real.cosh θ ^ 2 := by
    have hch2 : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := Real.cosh_sq' θ
    rw [hsinh] at hch2
    linarith
  have hch_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  set z : ℂ := ⟨x.1 0, x.1 1⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre : x.1 0 = 0 := congrArg Complex.re h0
    have him : x.1 1 = 0 := congrArg Complex.im h0
    rw [hre, him] at hsq
    linarith [sq_pos_of_pos hch_pos]
  have hnorm : ‖z‖ = Real.cosh θ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (x.1 0 * x.1 0 + x.1 1 * x.1 1) = Real.cosh θ
    rw [← sq, ← sq, hsq, Real.sqrt_sq hch_pos.le]
  refine ⟨(θ, z.arg), ?_⟩
  ext i
  · fin_cases i
    · change Real.cosh θ * Real.cos z.arg = x.1 0
      rw [Complex.cos_arg hz_ne, hnorm]
      change Real.cosh θ * (x.1 0 / Real.cosh θ) = x.1 0
      field_simp [hch_pos.ne']
    · change Real.cosh θ * Real.sin z.arg = x.1 1
      rw [Complex.sin_arg, hnorm]
      change Real.cosh θ * (x.1 1 / Real.cosh θ) = x.1 1
      field_simp [hch_pos.ne']
  · fin_cases i
    change Real.sinh θ = x.2 0
    exact hsinh

/-! ### 2. Induced Metric g̃ = dθ² - cosh² θ dφ², Time Orientation, and Orthonormal Frame -/

/-- Smoothness (`C^∞`) of the hyperboloid covering map `adsHyperboloidCoord`. -/
theorem contDiff_adsHyperboloidCoord : ContDiff ℝ ∞ adsHyperboloidCoord := by
  have h10 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.cosh q.1 * Real.cos q.2) :=
    (Real.contDiff_cosh.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  have h11 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.cosh q.1 * Real.sin q.2) :=
    (Real.contDiff_cosh.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  have h20 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sinh q.1) :=
    Real.contDiff_sinh.comp contDiff_fst
  have hf1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (adsHyperboloidCoord q).1) := by
    rw [contDiff_pi]
    intro i; fin_cases i <;> assumption
  have hf2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (adsHyperboloidCoord q).2) := by
    rw [contDiff_pi]
    intro i; fin_cases i; exact h20
  exact hf1.prodMk hf2

/-- Fréchet derivative of `adsHyperboloidCoord`, matching §2.2 formulas for
`dx₁, dx₂, dx₃`. -/
theorem hasFDerivAt_adsHyperboloidCoord (q : ℝ × ℝ) :
    HasFDerivAt adsHyperboloidCoord
      ((ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | ⟨0, _⟩ =>
          (Real.sinh q.1 * Real.cos q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (Real.cosh q.1 * Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
        | ⟨1, _⟩ =>
          (Real.sinh q.1 * Real.sin q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.cosh q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.pi fun (_ : Fin 1) ↦
          Real.cosh q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
  have hch : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cosh p.1)
      (Real.sinh q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cosh q.1).comp_hasFDerivAt q hasFDerivAt_fst
  have hsh : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sinh p.1)
      (Real.cosh q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_sinh q.1).comp_hasFDerivAt q hasFDerivAt_fst
  have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.2)
      ((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hsin : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.2)
      (Real.cos q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have hx1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cosh p.1 * Real.cos p.2)
      ((Real.sinh q.1 * Real.cos q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (Real.cosh q.1 * Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    convert (hch.mul hcos) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp; ring
  have hx2 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cosh p.1 * Real.sin p.2)
      ((Real.sinh q.1 * Real.sin q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.cosh q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    convert (hch.mul hsin) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp; ring
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ (adsHyperboloidCoord p).1)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | ⟨0, _⟩ =>
          (Real.sinh q.1 * Real.cos q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (Real.cosh q.1 * Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
        | ⟨1, _⟩ =>
          (Real.sinh q.1 * Real.sin q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (Real.cosh q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hx1
    · exact hx2
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ (adsHyperboloidCoord p).2)
      (ContinuousLinearMap.pi fun (_ : Fin 1) ↦
        Real.cosh q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i; exact hsh
  exact hfst.prodMk hsnd

theorem fderiv_adsHyperboloidCoord_apply (q v : ℝ × ℝ) :
    fderiv ℝ adsHyperboloidCoord q v =
      (![Real.sinh q.1 * Real.cos q.2 * v.1 - Real.cosh q.1 * Real.sin q.2 * v.2,
         Real.sinh q.1 * Real.sin q.2 * v.1 + Real.cosh q.1 * Real.cos q.2 * v.2],
       ![Real.cosh q.1 * v.1]) := by
  rw [(hasFDerivAt_adsHyperboloidCoord q).fderiv]
  ext i <;> fin_cases i <;> simp

/-- The pullback of the ambient pseudo-Euclidean metric `ds² = -dx₁² - dx₂² + dx₃²` along
`adsHyperboloidCoord` equals `dθ² - cosh² θ dφ²` (§2.2). -/
theorem signatureBilin_fderiv_adsHyperboloidCoord (q u v : ℝ × ℝ) :
    PseudoEuclidean.signatureBilin 2 1 ℝ
        (fderiv ℝ adsHyperboloidCoord q u) (fderiv ℝ adsHyperboloidCoord q v) =
      u.1 * v.1 - Real.cosh q.1 ^ 2 * u.2 * v.2 := by
  rw [fderiv_adsHyperboloidCoord_apply, fderiv_adsHyperboloidCoord_apply,
    PseudoEuclidean.signatureBilin_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have htrig : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q.2
  have hhyp : Real.cosh q.1 ^ 2 - Real.sinh q.1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq q.1
  calc
    -( (Real.sinh q.1 * Real.cos q.2 * u.1 - Real.cosh q.1 * Real.sin q.2 * u.2) *
         (Real.sinh q.1 * Real.cos q.2 * v.1 - Real.cosh q.1 * Real.sin q.2 * v.2) +
       (Real.sinh q.1 * Real.sin q.2 * u.1 + Real.cosh q.1 * Real.cos q.2 * u.2) *
         (Real.sinh q.1 * Real.sin q.2 * v.1 + Real.cosh q.1 * Real.cos q.2 * v.2) ) +
      (Real.cosh q.1 * u.1) * (Real.cosh q.1 * v.1)
      = (Real.cosh q.1 ^ 2 - Real.sinh q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2)) *
          (u.1 * v.1) -
        Real.cosh q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) * (u.2 * v.2) := by ring
    _ = (Real.cosh q.1 ^ 2 - Real.sinh q.1 ^ 2) * (u.1 * v.1) -
          Real.cosh q.1 ^ 2 * (u.2 * v.2) := by rw [htrig]; ring
    _ = u.1 * v.1 - Real.cosh q.1 ^ 2 * u.2 * v.2 := by rw [hhyp]; ring

/-- Coordinate bilinear form `dθ² - cosh² θ dφ²` on `ℝ × ℝ` as a continuous bilinear map. -/
@[expose]
def adsMetricCLM (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    Real.cosh q.1 ^ 2 •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp]
theorem adsMetricCLM_apply (q u v : ℝ × ℝ) :
    adsMetricCLM q u v = u.1 * v.1 - Real.cosh q.1 ^ 2 * u.2 * v.2 := by
  change (u.1 * v.1 - (Real.cosh q.1 ^ 2 * (u.2 * v.2))) = _
  ring

/-- The Lorentzian metric `g̃ = dθ² - cosh² θ dφ²` on the universal cover `ℝ × ℝ`. -/
def adsMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  let B₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let sec :
      Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ,
        fun q : ℝ × ℝ ↦
          TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ⟯ :=
    { toFun := fun q ↦ (adsMetricCLM q : TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ]
        TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <| by
        have hcosh2 :
            ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ ↦ Real.cosh q.1 ^ 2) x₀ :=
          (((Real.contDiff_cosh (n := ∞)).comp contDiff_fst).pow 2).contMDiff.contMDiffAt
        have hclm :
            ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) ∞
              adsMetricCLM x₀ :=
          (contMDiffAt_const (c := B₁)).sub (hcosh2.smul (contMDiffAt_const (c := B₂)))
        refine hclm.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun x ↦ ?_
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        let b : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ := adsMetricCLM x
        change ((trivializationAt ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ) x₀) ⟨x, b⟩).2 v w =
          adsMetricCLM x v w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt',
          Trivial.linearMapAt_trivialization, LinearMap.id_apply]
        have hsymm (u : ℝ × ℝ) :
            (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).symm x u = u := by
          have h := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀)
            |>.symm_apply_apply_mk (by simp : x ∈ (trivializationAt (ℝ × ℝ)
              (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).baseSet)
              (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
          rwa [trivializationAt_model_space_apply] at h
        rw [hsymm v, hsymm w]; rfl }
  { toContMDiffSection := sec
    symm := fun q ↦ ⟨fun v w ↦ by
      change adsMetricCLM q (NormedSpace.fromTangentSpace q v)
          (NormedSpace.fromTangentSpace q w) =
        adsMetricCLM q (NormedSpace.fromTangentSpace q w)
          (NormedSpace.fromTangentSpace q v)
      rw [adsMetricCLM_apply, adsMetricCLM_apply]; ring⟩
    nondegenerate := fun q ↦ by
      have hch_ne : Real.cosh q.1 ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos q.1).ne'
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have h1 : (NormedSpace.fromTangentSpace q v).1 = 0 := by
          have h : sec q v ((NormedSpace.fromTangentSpace q).symm (1, 0)) = 0 :=
            hv ((NormedSpace.fromTangentSpace q).symm (1, 0))
          change adsMetricCLM q (NormedSpace.fromTangentSpace q v)
            (NormedSpace.fromTangentSpace q ((NormedSpace.fromTangentSpace q).symm (1, 0))) = 0
            at h
          rw [adsMetricCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at h; linarith
        have h2 : (NormedSpace.fromTangentSpace q v).2 = 0 := by
          have h : sec q v ((NormedSpace.fromTangentSpace q).symm (0, 1)) = 0 :=
            hv ((NormedSpace.fromTangentSpace q).symm (0, 1))
          change adsMetricCLM q (NormedSpace.fromTangentSpace q v)
            (NormedSpace.fromTangentSpace q ((NormedSpace.fromTangentSpace q).symm (0, 1))) = 0
            at h
          rw [adsMetricCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at h
          have : Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hch_ne
        exact (NormedSpace.fromTangentSpace q).injective (Prod.ext h1 h2)
      · have h1 : (NormedSpace.fromTangentSpace q v).1 = 0 := by
          have h : sec q ((NormedSpace.fromTangentSpace q).symm (1, 0)) v = 0 :=
            hv ((NormedSpace.fromTangentSpace q).symm (1, 0))
          change adsMetricCLM q
            (NormedSpace.fromTangentSpace q ((NormedSpace.fromTangentSpace q).symm (1, 0)))
            (NormedSpace.fromTangentSpace q v) = 0 at h
          rw [adsMetricCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at h; linarith
        have h2 : (NormedSpace.fromTangentSpace q v).2 = 0 := by
          have h : sec q ((NormedSpace.fromTangentSpace q).symm (0, 1)) v = 0 :=
            hv ((NormedSpace.fromTangentSpace q).symm (0, 1))
          change adsMetricCLM q
            (NormedSpace.fromTangentSpace q ((NormedSpace.fromTangentSpace q).symm (0, 1)))
            (NormedSpace.fromTangentSpace q v) = 0 at h
          rw [adsMetricCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at h
          have : Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hch_ne
        exact (NormedSpace.fromTangentSpace q).injective (Prod.ext h1 h2) }

/-- Evaluation of `adsMetric` on tangent vectors `(u₁, u₂)` and `(v₁, v₂)`. -/
@[simp]
theorem adsMetric_apply (q : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    adsMetric q u v =
      (NormedSpace.fromTangentSpace q u).1 * (NormedSpace.fromTangentSpace q v).1 -
        Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q u).2 *
          (NormedSpace.fromTangentSpace q v).2 :=
  adsMetricCLM_apply q (NormedSpace.fromTangentSpace q u) (NormedSpace.fromTangentSpace q v)

/-- Pullback compatibility: `adsMetric` agrees everywhere with the pullback of `ds²` under `Π`. -/
theorem adsMetric_eq_pullback_hyperboloid (q : ℝ × ℝ)
    (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    adsMetric q u v = PseudoEuclidean.signatureBilin 2 1 ℝ
      (fderiv ℝ adsHyperboloidCoord q (NormedSpace.fromTangentSpace q u))
      (fderiv ℝ adsHyperboloidCoord q (NormedSpace.fromTangentSpace q v)) := by
  rw [adsMetric_apply, signatureBilin_fderiv_adsHyperboloidCoord]

/-- `adsMetric` is a Lorentzian metric of signature `(1, 1)`. -/
theorem isLorentzianMetric_adsMetric : IsLorentzianMetric 1 adsMetric := by
  refine isLorentzianMetric_of_signature_eq (n := 1) (g := adsMetric) (x₀ := (0, 0)) ?_
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ) :=
    (QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))
  let e : (adsMetric (0, 0)).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
      map_app' := fun v ↦ by
        change Q₀ v = adsMetric (0, 0) v v
        have h : adsMetric (0, 0) v v =
            (NormedSpace.fromTangentSpace (0, 0) v).1 * (NormedSpace.fromTangentSpace (0, 0) v).1 -
              Real.cosh (0 : ℝ) ^ 2 * (NormedSpace.fromTangentSpace (0, 0) v).2 *
                (NormedSpace.fromTangentSpace (0, 0) v).2 :=
          adsMetric_apply (0, 0) v v
        rw [h]
        change (v : ℝ × ℝ).1 * (v : ℝ × ℝ).1 + -((v : ℝ × ℝ).2 * (v : ℝ × ℝ).2) = _
        simp only [NormedSpace.fromTangentSpace_apply, Real.cosh_zero, one_pow, one_mul]
        ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

/-- Spectral calibration of the coordinate basis `∂_θ = (1, 0)` and `∂_φ = (0, 1)` (§2.2). -/
theorem adsMetric_eigen_basis (q : ℝ × ℝ) :
    adsMetric q ((NormedSpace.fromTangentSpace q).symm (1, 0))
        ((NormedSpace.fromTangentSpace q).symm (1, 0)) = 1 ∧
      adsMetric q ((NormedSpace.fromTangentSpace q).symm (0, 1))
        ((NormedSpace.fromTangentSpace q).symm (0, 1)) = -Real.cosh q.1 ^ 2 ∧
      adsMetric q ((NormedSpace.fromTangentSpace q).symm (1, 0))
        ((NormedSpace.fromTangentSpace q).symm (0, 1)) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [adsMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
      ring

/-- Future time orientation `∂_φ = (0, 1)` on `(ℝ × ℝ, adsMetric)`. -/
@[expose]
def adsTimeOrientation : TimeOrientation adsMetric where
  timeField :=
    { toFun := fun q : ℝ × ℝ ↦ (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := ((0 : ℝ), (1 : ℝ)))).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            change ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀)
              ⟨x, (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)⟩).2 = ((0 : ℝ), (1 : ℝ))
            rw [trivializationAt_model_space_apply] }
  timelike q := by
    change adsMetric q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm (0, 1))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm (0, 1)) < 0
    rw [adsMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    have : 0 < Real.cosh q.1 ^ 2 := sq_pos_of_pos (Real.cosh_pos q.1)
    linarith

@[simp]
theorem adsTimeOrientation_apply (q : ℝ × ℝ) :
    NormedSpace.fromTangentSpace q (adsTimeOrientation q) = (0, 1) := rfl

/-- Characterization of future-pointing causal vectors for `adsTimeOrientation`. -/
theorem isFutureCausalVector_adsTimeOrientation_iff (q : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    IsFutureCausalVector adsTimeOrientation q v ↔
      (NormedSpace.fromTangentSpace q v).1 ^ 2 ≤
        Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 ^ 2 ∧
      0 < (NormedSpace.fromTangentSpace q v).2 := by
  rw [isFutureCausalVector_iff, adsMetric_apply, adsMetric_apply, adsTimeOrientation_apply]
  have hch : 0 < Real.cosh q.1 ^ 2 := sq_pos_of_pos (Real.cosh_pos q.1)
  constructor
  · intro ⟨h1, h2⟩
    have hv1 : (NormedSpace.fromTangentSpace q v).1 ^ 2 ≤
        Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 ^ 2 := by nlinarith
    have hv2 : 0 < Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 := by linarith
    exact ⟨hv1, (mul_pos_iff_of_pos_left hch).mp hv2⟩
  · intro ⟨h1, h2⟩
    refine ⟨by nlinarith, ?_⟩
    have : 0 < Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 := mul_pos hch h2
    linarith

/-- Characterization of future-pointing timelike vectors for `adsTimeOrientation`. -/
theorem isFutureTimelikeVector_adsTimeOrientation_iff (q : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    IsFutureTimelikeVector adsTimeOrientation q v ↔
      (NormedSpace.fromTangentSpace q v).1 ^ 2 <
        Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 ^ 2 ∧
      0 < (NormedSpace.fromTangentSpace q v).2 := by
  rw [isFutureTimelikeVector_iff, adsMetric_apply, adsMetric_apply, adsTimeOrientation_apply]
  have hch : 0 < Real.cosh q.1 ^ 2 := sq_pos_of_pos (Real.cosh_pos q.1)
  constructor
  · intro ⟨h1, h2⟩
    have hv1 : (NormedSpace.fromTangentSpace q v).1 ^ 2 <
        Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 ^ 2 := by nlinarith
    have hv2 : 0 < Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 := by linarith
    exact ⟨hv1, (mul_pos_iff_of_pos_left hch).mp hv2⟩
  · intro ⟨h1, h2⟩
    refine ⟨by nlinarith, ?_⟩
    have : 0 < Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 := mul_pos hch h2
    linarith

/-- Along any locally Lipschitz future-pointing causal curve on `[a, b]`, the timelike coordinate
`φ(t) = (γ t).2` is strictly increasing: `γ a < γ b` in the second coordinate. -/
theorem snd_lt_of_isLipFutureCausalCurveOn {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b) :
    (γ a).2 < (γ b).2 := by
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  have hae := ((isLipFutureCausalCurveOn_iff adsTimeOrientation γ a b).mp hγ).2.2
  have hae_deriv : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      HasDerivAt (Prod.snd ∘ γ)
        (NormedSpace.fromTangentSpace (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t)).2 t := by
    filter_upwards [hγ.isLocalLipschitzCurveOn.ae_hasDerivAt_comp hsnd] with t ht
    convert ht using 1
    rw [mfderiv_eq_fderiv, fderiv_snd]
    rfl
  have hae_pos : ∀ᵐ t ∂(volume.restrict (Ioc a b)), 0 < deriv (Prod.snd ∘ γ) t := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_deriv] with t ⟨_, hfc⟩ hdt
    rw [isFutureCausalVector_adsTimeOrientation_iff] at hfc
    rw [hdt.deriv]
    exact hfc.2
  have hint : IntervalIntegrable (deriv (Prod.snd ∘ γ)) volume a b :=
    (hγ.isLocalLipschitzCurveOn.absolutelyContinuousOnInterval_comp hγ.lt.le hsnd)
      |>.intervalIntegrable_deriv_of_finiteDimensional
  have hftc := hγ.isLocalLipschitzCurveOn.integral_deriv_comp_eq_sub hγ.lt.le hsnd
  have hpos_int : 0 < ∫ t in a..b, deriv (Prod.snd ∘ γ) t := by
    rw [intervalIntegral.integral_of_le hγ.lt.le]
    refine setIntegral_pos_iff_support_of_nonneg_ae ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp hint) |>.mpr ?_
    · filter_upwards [hae_pos] with t ht; exact ht.le
    · by_contra hle
      rw [not_lt, le_zero_iff] at hle
      have hres : volume.restrict (Ioc a b) (Function.support (deriv (Prod.snd ∘ γ))) = 0 := by
        rw [Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet]
        simpa only [Set.inter_comm] using hle
      have hae0 : ∀ᵐ t ∂(volume.restrict (Ioc a b)), deriv (Prod.snd ∘ γ) t = 0 := by
        have h : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
            t ∉ Function.support (deriv (Prod.snd ∘ γ)) := by
          rw [ae_iff]
          simpa only [not_not] using show volume.restrict (Ioc a b)
            {a | a ∈ Function.support (deriv (Prod.snd ∘ γ))} = 0 from hres
        filter_upwards [h] with t ht
        simpa only [Function.mem_support, not_not] using ht
      have hfalse : ∀ᵐ t ∂(volume.restrict (Ioc a b)), False := by
        filter_upwards [hae_pos, hae0] with t h1 h2; linarith
      have hvol0 : volume (Ioc a b) = 0 := by
        have h := ae_iff.mp hfalse
        simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using h
      have hvol_pos : 0 < volume (Ioc a b) := by
        rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith [hγ.lt]
      exact hvol_pos.ne' hvol0
  linarith

/-- `(ℝ × ℝ, adsMetric, adsTimeOrientation)` is a Lipschitz causal spacetime (no closed Lipschitz
future-pointing causal curves). -/
theorem isLipCausalSpacetime_adsTimeOrientation : IsLipCausalSpacetime adsTimeOrientation := by
  rw [isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve]
  intro γ a b hγ hab
  exact (snd_lt_of_isLipFutureCausalCurveOn hγ).ne (congrArg Prod.snd hab)

/-- `(ℝ × ℝ, adsMetric, adsTimeOrientation)` is a causal spacetime. -/
theorem isCausalSpacetime_adsTimeOrientation : IsCausalSpacetime adsTimeOrientation := by
  rw [isCausalSpacetime_iff_no_closed_futureCausalCurve]
  intro γ a b hγ hab
  exact (snd_lt_of_isLipFutureCausalCurveOn hγ.isLipFutureCausalCurveOn).ne
    (congrArg Prod.snd hab)

/-- First orthonormal frame vector field `X₁ = (1 / cosh θ) ∂_φ` (§1.2). -/
@[expose]
def adsFrame1 (q : ℝ × ℝ) : ℝ × ℝ := (0, (Real.cosh q.1)⁻¹)

/-- Second orthonormal frame vector field `X₂ = ∂_θ` (§1.2). -/
@[expose]
def adsFrame2 (_ : ℝ × ℝ) : ℝ × ℝ := (1, 0)

@[simp]
theorem adsFrame1_apply (q : ℝ × ℝ) : adsFrame1 q = (0, (Real.cosh q.1)⁻¹) := rfl

@[simp]
theorem adsFrame2_apply (q : ℝ × ℝ) : adsFrame2 q = (1, 0) := rfl

theorem contDiff_adsFrame1 : ContDiff ℝ ∞ adsFrame1 :=
  contDiff_const.prodMk ((Real.contDiff_cosh.comp contDiff_fst).inv fun q ↦ (Real.cosh_pos q.1).ne')

theorem contDiff_adsFrame2 : ContDiff ℝ ∞ adsFrame2 := contDiff_const

/-- `X₁, X₂` form an orthonormal frame for `adsMetric`: `g̃(X₁, X₁) = -1`, `g̃(X₂, X₂) = 1`,
`g̃(X₁, X₂) = 0`. -/
theorem adsMetric_adsFrame1_self (q : ℝ × ℝ) :
    adsMetric q ((NormedSpace.fromTangentSpace q).symm (adsFrame1 q))
      ((NormedSpace.fromTangentSpace q).symm (adsFrame1 q)) = -1 := by
  rw [adsMetric_apply, ContinuousLinearEquiv.apply_symm_apply, adsFrame1_apply]
  have hch : Real.cosh q.1 ≠ 0 := (Real.cosh_pos q.1).ne'
  field_simp [hch]; ring

theorem adsMetric_adsFrame2_self (q : ℝ × ℝ) :
    adsMetric q ((NormedSpace.fromTangentSpace q).symm (adsFrame2 q))
      ((NormedSpace.fromTangentSpace q).symm (adsFrame2 q)) = 1 := by
  rw [adsMetric_apply, ContinuousLinearEquiv.apply_symm_apply, adsFrame2_apply]; ring

theorem adsMetric_adsFrame1_adsFrame2 (q : ℝ × ℝ) :
    adsMetric q ((NormedSpace.fromTangentSpace q).symm (adsFrame1 q))
      ((NormedSpace.fromTangentSpace q).symm (adsFrame2 q)) = 0 := by
  rw [adsMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, adsFrame1_apply, adsFrame2_apply]; ring

theorem isFutureTimelikeVector_adsFrame1 (q : ℝ × ℝ) :
    IsFutureTimelikeVector adsTimeOrientation q
      ((NormedSpace.fromTangentSpace q).symm (adsFrame1 q)) := by
  rw [isFutureTimelikeVector_adsTimeOrientation_iff, ContinuousLinearEquiv.apply_symm_apply,
    adsFrame1_apply]
  have hch : 0 < Real.cosh q.1 := Real.cosh_pos q.1
  exact ⟨by ring_nf; positivity, inv_pos.mpr hch⟩

/-! ### 3. Lorentzian Optimal Control Problem Formulation (§§1.3, 2.3) -/

/-- The control set `U = {(u₁, u₂) ∈ ℝ² | u₁² - u₂² ≥ 0, u₁ > 0}` (§1.3). -/
@[expose]
def controlSet : Set (ℝ × ℝ) := {u : ℝ × ℝ | 0 ≤ u.1 ^ 2 - u.2 ^ 2 ∧ 0 < u.1}

theorem controlSet_def : controlSet = {u : ℝ × ℝ | 0 ≤ u.1 ^ 2 - u.2 ^ 2 ∧ 0 < u.1} := rfl

@[simp]
theorem mem_controlSet_iff (u : ℝ × ℝ) :
    u ∈ controlSet ↔ 0 ≤ u.1 ^ 2 - u.2 ^ 2 ∧ 0 < u.1 := Iff.rfl

theorem mem_controlSet_iff_abs (u : ℝ × ℝ) :
    u ∈ controlSet ↔ |u.2| ≤ u.1 ∧ 0 < u.1 := by
  rw [mem_controlSet_iff]
  refine and_congr_left fun hu1 ↦ ?_
  rw [sub_nonneg, ← sq_abs]
  exact ⟨fun h ↦ abs_le_of_sq_le_sq' h hu1.le |>.2, fun h ↦ by nlinarith [abs_nonneg u.2]⟩

theorem mem_controlSet_iff_add_sub (u : ℝ × ℝ) :
    u ∈ controlSet ↔ 0 ≤ u.1 + u.2 ∧ 0 ≤ u.1 - u.2 ∧ 0 < u.1 := by
  rw [mem_controlSet_iff_abs, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- Controlled vector field `u₁ X₁(q) + u₂ X₂(q) = (u₂, u₁ / cosh θ)` (§1.3). -/
@[expose]
def controlField (u q : ℝ × ℝ) : ℝ × ℝ := u.1 • adsFrame1 q + u.2 • adsFrame2 q

@[simp]
theorem controlField_apply (u q : ℝ × ℝ) :
    controlField u q = (u.2, u.1 / Real.cosh q.1) := by
  ext <;> simp [controlField, div_eq_mul_inv]

/-- Metric norm-squared of the controlled velocity:
`-g̃(u₁ X₁ + u₂ X₂, u₁ X₁ + u₂ X₂) = u₁² - u₂²`. -/
theorem adsMetric_controlField_self_neg (u q : ℝ × ℝ) :
    -adsMetric q ((NormedSpace.fromTangentSpace q).symm (controlField u q))
      ((NormedSpace.fromTangentSpace q).symm (controlField u q)) = u.1 ^ 2 - u.2 ^ 2 := by
  rw [adsMetric_apply, ContinuousLinearEquiv.apply_symm_apply, controlField_apply]
  have hch : Real.cosh q.1 ≠ 0 := (Real.cosh_pos q.1).ne'
  field_simp [hch]; ring

/-- Equivalence between `controlField u q` with `u ∈ controlSet` and future-pointing causal
vectors at `q`. -/
theorem isFutureCausalVector_controlField_iff (q : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    IsFutureCausalVector adsTimeOrientation q v ↔
      ∃ u ∈ controlSet, controlField u q = NormedSpace.fromTangentSpace q v := by
  rw [isFutureCausalVector_adsTimeOrientation_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(Real.cosh q.1 * (NormedSpace.fromTangentSpace q v).2,
      (NormedSpace.fromTangentSpace q v).1), ?_, ?_⟩
    · rw [mem_controlSet_iff]
      refine ⟨?_, mul_pos (Real.cosh_pos q.1) h2⟩
      have hmul : (Real.cosh q.1 * (NormedSpace.fromTangentSpace q v).2) ^ 2 -
            (NormedSpace.fromTangentSpace q v).1 ^ 2 =
          Real.cosh q.1 ^ 2 * (NormedSpace.fromTangentSpace q v).2 ^ 2 -
            (NormedSpace.fromTangentSpace q v).1 ^ 2 := by ring
      linarith
    · rw [controlField_apply]
      ext
      · rfl
      · change Real.cosh q.1 * (NormedSpace.fromTangentSpace q v).2 / Real.cosh q.1 =
          (NormedSpace.fromTangentSpace q v).2
        field_simp [(Real.cosh_pos q.1).ne']
  · rintro ⟨u, hu, huv⟩
    rw [mem_controlSet_iff] at hu
    rw [controlField_apply] at huv
    have hv1 : (NormedSpace.fromTangentSpace q v).1 = u.2 := (congrArg Prod.fst huv).symm
    have hv2 : (NormedSpace.fromTangentSpace q v).2 = u.1 / Real.cosh q.1 :=
      (congrArg Prod.snd huv).symm
    rw [hv1, hv2]
    have hch : Real.cosh q.1 ≠ 0 := (Real.cosh_pos q.1).ne'
    refine ⟨?_, div_pos hu.2 (Real.cosh_pos q.1)⟩
    have : Real.cosh q.1 ^ 2 * (u.1 / Real.cosh q.1) ^ 2 = u.1 ^ 2 := by field_simp [hch]
    linarith

/-- An admissible trajectory `(q, u)` on `[t₀, t₁]` of the Lorentzian control system (§1.3):
`t₀ < t₁`, `q` is locally Lipschitz on `[t₀, t₁]`, and a.e. `q'(t) = u₁(t) X₁(q t) + u₂(t) X₂(q t)`
with `u(t) ∈ U`. -/
def IsAdmissibleControlOn (q u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) : Prop :=
  t₀ < t₁ ∧ IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) q (Icc t₀ t₁) ∧
    ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      HasDerivAt q (controlField (u t) (q t)) t ∧ u t ∈ controlSet

theorem isAdmissibleControlOn_iff (q u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) :
    IsAdmissibleControlOn q u t₀ t₁ ↔
      t₀ < t₁ ∧ IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) q (Icc t₀ t₁) ∧
        ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
          HasDerivAt q (controlField (u t) (q t)) t ∧ u t ∈ controlSet := Iff.rfl

/-- Extended Lorentzian length functional `J(u) = ∫_{[t₀, t₁]} √(u₁² - u₂²) dt` (§1.3). -/
@[expose]
def objectiveELength (u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc t₀ t₁, ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2))

/-- Real-valued cost functional `J(u) = ∫_{t₀}^{t₁} √(u₁² - u₂²) dt` (§1.3). -/
@[expose]
def objectiveJ (u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)

/-- Every admissible control trajectory is a locally Lipschitz future-pointing causal curve. -/
theorem IsAdmissibleControlOn.isLipFutureCausalCurveOn {q u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsAdmissibleControlOn q u t₀ t₁) :
    IsLipFutureCausalCurveOn adsTimeOrientation q t₀ t₁ := by
  refine (isLipFutureCausalCurveOn_iff adsTimeOrientation q t₀ t₁).mpr ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2] with t ⟨hd, hu⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q t := hd.differentiableAt.mdifferentiableAt
  have hv : NormedSpace.fromTangentSpace (q t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) q t) =
      controlField (u t) (q t) := by
    rw [NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv, hd.deriv]
  refine ⟨hmd, (isFutureCausalVector_controlField_iff (q t) _).mpr ⟨u t, hu, hv.symm⟩⟩

/-- Locally Lipschitz future-pointing causal curves on `[t₀, t₁]` coincide with admissible
control trajectories of `q̇ = u₁ X₁(q) + u₂ X₂(q)`, `u ∈ U`. -/
theorem isLipFutureCausalCurveOn_iff_exists_admissibleControl (q : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) :
    IsLipFutureCausalCurveOn adsTimeOrientation q t₀ t₁ ↔
      ∃ u : ℝ → ℝ × ℝ, IsAdmissibleControlOn q u t₀ t₁ := by
  constructor
  · intro hq
    refine ⟨fun t ↦ (Real.cosh (q t).1 * (deriv q t).2, (deriv q t).1), hq.lt,
      hq.isLocalLipschitzCurveOn, ?_⟩
    have hae := ((isLipFutureCausalCurveOn_iff adsTimeOrientation q t₀ t₁).mp hq).2.2
    filter_upwards [hae] with t ⟨hmd, hfc⟩
    have hdiff : DifferentiableAt ℝ q t := hmd.differentiableAt
    have hd : HasDerivAt q (deriv q t) t := hdiff.hasDerivAt
    have hvel : NormedSpace.fromTangentSpace (q t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) q t) =
        deriv q t := by
      rw [NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv]
    rw [isFutureCausalVector_adsTimeOrientation_iff, hvel] at hfc
    have hu : (Real.cosh (q t).1 * (deriv q t).2, (deriv q t).1) ∈ controlSet := by
      rw [mem_controlSet_iff]
      refine ⟨?_, mul_pos (Real.cosh_pos (q t).1) hfc.2⟩
      have : (Real.cosh (q t).1 * (deriv q t).2) ^ 2 - (deriv q t).1 ^ 2 =
          Real.cosh (q t).1 ^ 2 * (deriv q t).2 ^ 2 - (deriv q t).1 ^ 2 := by ring
      linarith [hfc.1]
    have hcf :
        controlField (Real.cosh (q t).1 * (deriv q t).2, (deriv q t).1) (q t) = deriv q t := by
      ext <;> simp [(Real.cosh_pos (q t).1).ne']
    exact ⟨hcf.symm ▸ hd, hu⟩
  · rintro ⟨u, hu⟩
    exact hu.isLipFutureCausalCurveOn

/-- For any admissible control trajectory `(q, u)`, the Lorentzian proper-time length equals
`objectiveELength u t₀ t₁ = ∫ √(u₁² - u₂²) dt`. -/
theorem curveELength_eq_objectiveELength {q u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsAdmissibleControlOn q u t₀ t₁) :
    Lorentzian.curveELength adsMetric q t₀ t₁ = objectiveELength u t₀ t₁ := by
  rw [Lorentzian.curveELength_def, objectiveELength]
  refine lintegral_congr_ae ?_
  filter_upwards [h.2.2] with t ⟨hd, _⟩
  have hv : curveVelocity 𝓘(ℝ, ℝ × ℝ) q t =
      (NormedSpace.fromTangentSpace (q t)).symm (controlField (u t) (q t)) := by
    apply (NormedSpace.fromTangentSpace (q t)).injective
    rw [NormedSpace.fromTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
      curveVelocity_eq_deriv, hd.deriv]
  have hneg : -adsMetric (q t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) q t)
      (curveVelocity 𝓘(ℝ, ℝ × ℝ) q t) = (u t).1 ^ 2 - (u t).2 ^ 2 := by
    rw [hv, adsMetric_controlField_self_neg]
  rw [hneg]

/-- Real-valued equality `Lorentzian.curveLength adsMetric q t₀ t₁ = objectiveJ u t₀ t₁` when
`√(u₁² - u₂²)` is interval integrable. -/
theorem curveLength_eq_objectiveJ {q u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsAdmissibleControlOn q u t₀ t₁)
    (hint : IntervalIntegrable (fun t ↦ Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)) volume t₀ t₁) :
    Lorentzian.curveLength adsMetric q t₀ t₁ = objectiveJ u t₀ t₁ := by
  rw [Lorentzian.curveLength_def, curveELength_eq_objectiveELength h, objectiveELength,
    objectiveJ, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    intervalIntegral.integral_of_le h.1.le,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h.1.le).mp hint)
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _)]

/-! ### 4. Pontryagin Maximum Principle (PMP) Conditions (§§1.4, 2.4) -/

/-- Linear Hamiltonian `h₁(θ, ξ) = ⟨ξ, X₁(q)⟩ = ξ₂ / cosh θ` (§1.4). -/
@[expose]
def linHam1 (q ξ : ℝ × ℝ) : ℝ := ξ.2 / Real.cosh q.1

/-- Linear Hamiltonian `h₂(θ, ξ) = ⟨ξ, X₂(q)⟩ = ξ₁` (§1.4). -/
@[expose]
def linHam2 (_ ξ : ℝ × ℝ) : ℝ := ξ.1

@[simp]
theorem linHam1_apply (q ξ : ℝ × ℝ) : linHam1 q ξ = ξ.2 / Real.cosh q.1 := rfl

@[simp]
theorem linHam2_apply (q ξ : ℝ × ℝ) : linHam2 q ξ = ξ.1 := rfl

/-- The PMP Hamiltonian `h_u^ν(q, ξ) = h₁ u₁ + h₂ u₂ - ν √(u₁² - u₂²)` (§1.4). -/
@[expose]
def pmpHam (ν : ℝ) (q ξ u : ℝ × ℝ) : ℝ :=
  linHam1 q ξ * u.1 + linHam2 q ξ * u.2 - ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2)

@[simp]
theorem pmpHam_apply (ν : ℝ) (q ξ u : ℝ × ℝ) :
    pmpHam ν q ξ u =
      linHam1 q ξ * u.1 + linHam2 q ξ * u.2 - ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2) := rfl

theorem pmpHam_eq_coord (ν : ℝ) (q ξ u : ℝ × ℝ) :
    pmpHam ν q ξ u =
      ξ.1 * u.2 + ξ.2 * (u.1 / Real.cosh q.1) - ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2) := by
  simp only [pmpHam_apply, linHam1_apply, linHam2_apply]
  ring

/-- Partial derivatives of `pmpHam` justifying the Hamiltonian system in §1.4:
`-∂_θ h_u^ν = ξ₂ u₁ sinh θ / cosh² θ`. -/
theorem pmp_hamiltonian_partial_theta (ν : ℝ) (θ₀ φ₀ : ℝ) (ξ u : ℝ × ℝ) :
    HasDerivAt (fun θ : ℝ ↦ pmpHam ν (θ, φ₀) ξ u)
      (-(ξ.2 * u.1 * Real.sinh θ₀ / Real.cosh θ₀ ^ 2)) θ₀ := by
  have hrec : HasDerivAt (fun θ : ℝ ↦ (Real.cosh θ)⁻¹)
      (-Real.sinh θ₀ / Real.cosh θ₀ ^ 2) θ₀ :=
    (Real.hasDerivAt_cosh θ₀).inv (Real.cosh_pos θ₀).ne'
  have hfun : (fun θ : ℝ ↦ pmpHam ν (θ, φ₀) ξ u) =
      fun θ : ℝ ↦
        ξ.2 * u.1 * (Real.cosh θ)⁻¹ + (ξ.1 * u.2 - ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2)) := by
    ext θ; simp only [pmpHam_eq_coord, div_eq_mul_inv]; ring
  rw [hfun]
  convert ((hrec.const_mul (ξ.2 * u.1)).add_const _) using 1
  ring

theorem pmp_hamiltonian_partial_phi (ν : ℝ) (θ₀ φ₀ : ℝ) (ξ u : ℝ × ℝ) :
    HasDerivAt (fun φ : ℝ ↦ pmpHam ν (θ₀, φ) ξ u) 0 φ₀ := by
  have hfun : (fun φ : ℝ ↦ pmpHam ν (θ₀, φ) ξ u) = fun _ ↦ pmpHam ν (θ₀, φ₀) ξ u := by
    ext φ; simp
  rw [hfun]; exact hasDerivAt_const φ₀ _

theorem pmp_hamiltonian_partial_xi1 (ν : ℝ) (q : ℝ × ℝ) (ξ₁₀ ξ₂₀ : ℝ) (u : ℝ × ℝ) :
    HasDerivAt (fun ξ₁ : ℝ ↦ pmpHam ν q (ξ₁, ξ₂₀) u) u.2 ξ₁₀ := by
  have hfun : (fun ξ₁ : ℝ ↦ pmpHam ν q (ξ₁, ξ₂₀) u) =
      fun ξ₁ : ℝ ↦ u.2 * id ξ₁ + (ξ₂₀ * (u.1 / Real.cosh q.1) -
        ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2)) := by
    ext ξ₁; rw [pmpHam_eq_coord]; simp; ring
  rw [hfun]
  simpa only [mul_one] using ((hasDerivAt_id ξ₁₀).const_mul u.2).add_const
    (ξ₂₀ * (u.1 / Real.cosh q.1) - ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2))

theorem pmp_hamiltonian_partial_xi2 (ν : ℝ) (q : ℝ × ℝ) (ξ₁₀ ξ₂₀ : ℝ) (u : ℝ × ℝ) :
    HasDerivAt (fun ξ₂ : ℝ ↦ pmpHam ν q (ξ₁₀, ξ₂) u) (u.1 / Real.cosh q.1) ξ₂₀ := by
  have hfun : (fun ξ₂ : ℝ ↦ pmpHam ν q (ξ₁₀, ξ₂) u) =
      fun ξ₂ : ℝ ↦ (u.1 / Real.cosh q.1) * id ξ₂ +
        (ξ₁₀ * u.2 - ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2)) := by
    ext ξ₂; rw [pmpHam_eq_coord]; simp; ring
  rw [hfun]
  simpa only [mul_one] using ((hasDerivAt_id ξ₂₀).const_mul (u.1 / Real.cosh q.1)).add_const
    (ξ₁₀ * u.2 - ν * Real.sqrt (u.1 ^ 2 - u.2 ^ 2))

/-- Pontryagin Maximum Principle (PMP) extremal conditions on `[t₀, t₁]` (§1.4):
1. Hamiltonian ODE for `(ξ₁, ξ₂, θ, φ)`;
2. Maximality condition `h_u^ν(q(t), ξ(t)) = max_{u' ∈ U} h_{u'}^ν(q(t), ξ(t))`;
3. Nontriviality `(ξ₁(t), ξ₂(t), ν) ≠ (0, 0, 0)` with `ν ∈ {-1, 0}`. -/
def IsPMPExtremalOn (ν : ℝ) (q ξ u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) : Prop :=
  (ν = -1 ∨ ν = 0) ∧ t₀ < t₁ ∧
    (∀ t ∈ Icc t₀ t₁,
      u t ∈ controlSet ∧
      ((ξ t).1 ≠ 0 ∨ (ξ t).2 ≠ 0 ∨ ν ≠ 0) ∧
      HasDerivWithinAt (fun s ↦ (ξ s).1)
        ((ξ t).2 * (u t).1 * Real.sinh (q t).1 / Real.cosh (q t).1 ^ 2) (Icc t₀ t₁) t ∧
      HasDerivWithinAt (fun s ↦ (ξ s).2) 0 (Icc t₀ t₁) t ∧
      HasDerivWithinAt (fun s ↦ (q s).1) (u t).2 (Icc t₀ t₁) t ∧
      HasDerivWithinAt (fun s ↦ (q s).2) ((u t).1 / Real.cosh (q t).1) (Icc t₀ t₁) t ∧
      ∀ u' ∈ controlSet, pmpHam ν (q t) (ξ t) u' ≤ pmpHam ν (q t) (ξ t) (u t))

theorem isPMPExtremalOn_iff (ν : ℝ) (q ξ u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) :
    IsPMPExtremalOn ν q ξ u t₀ t₁ ↔
      (ν = -1 ∨ ν = 0) ∧ t₀ < t₁ ∧
        (∀ t ∈ Icc t₀ t₁,
          u t ∈ controlSet ∧
          ((ξ t).1 ≠ 0 ∨ (ξ t).2 ≠ 0 ∨ ν ≠ 0) ∧
          HasDerivWithinAt (fun s ↦ (ξ s).1)
            ((ξ t).2 * (u t).1 * Real.sinh (q t).1 / Real.cosh (q t).1 ^ 2) (Icc t₀ t₁) t ∧
          HasDerivWithinAt (fun s ↦ (ξ s).2) 0 (Icc t₀ t₁) t ∧
          HasDerivWithinAt (fun s ↦ (q s).1) (u t).2 (Icc t₀ t₁) t ∧
          HasDerivWithinAt (fun s ↦ (q s).2) ((u t).1 / Real.cosh (q t).1) (Icc t₀ t₁) t ∧
          ∀ u' ∈ controlSet, pmpHam ν (q t) (ξ t) u' ≤ pmpHam ν (q t) (ξ t) (u t)) := Iff.rfl

end Papers.arxiv_2407_07172

end

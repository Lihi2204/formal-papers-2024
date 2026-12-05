module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Baysazan, Tolga Birkandan, Ismail
   Eyuphan Unver, "Analysis of scalar fields with series convolution", arXiv:2405.16986 (v1),
   https://arxiv.org/abs/2405.16986, DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The Five-Dimensional NGK Metric and Klein–Gordon Separation

Formalization of Section 2 ("The NGK Metric") of Baysazan, Birkandan, and Ünver under standard
Lean axioms:

1. **Coordinate domain, metric functions, and potential**: open domain `ngkDomain`, harmonic
   function `ngkH`, gauge potential `ngkGaugePotential` and `ngkPotentialVec`, metric matrix
   `ngkMetricMatrix`, diagonalization `ngkMetricMatrix_quadraticForm`, determinant
   `ngkMetricMatrix_det`, volume density `ngkVolumeDensity`, and inverse `ngkInvMetricMatrix`.
2. **Smooth Lorentzian metric carrier**: `ngkMetric` as a `ContMDiffNondegenerateMetric` on
   `ngkDomain` with Lorentzian signature `(4, 1)` (`isLorentzianMetric_ngkMetric`).
3. **Charged massive Klein–Gordon equation and separation**: operator `ngkKleinGordonOp`, radial
   and angular ODE predicates `IsNGKRadialODESolOn` and `IsNGKAngularODESolOn` (with bridges
   to `ODE.IsSecondOrderLinearODESolOn`), forward separation
   `ngkKleinGordonOp_separatedAnsatz_eq_zero`, converse separation
   `isNGKRadialODESolOn_and_angular_of_kleinGordon` (and real specialization), and non-vacuity
   witness `exists_ngkMetric_lorentzian_witness`.
-/

public section

namespace Papers.arxiv_2405_16986

open Bundle Filter Manifold Matrix Set TopologicalSpace
open scoped BigOperators Manifold Topology

/-! ### 1. Coordinate Domain, Metric Functions, Determinant, and Inverse Metric -/

section MetricAlgebra

open scoped ContDiff

/-- The five-dimensional NGK coordinate domain `(t, r, θ, y, z)` with `r = x 1 > 0`. -/
noncomputable def ngkDomain : TopologicalSpace.Opens (Fin 5 → ℝ) :=
  ⟨{x : Fin 5 → ℝ | 0 < x 1}, isOpen_lt continuous_const (continuous_apply 1)⟩

/-- Definitional unfolding of `ngkDomain`. -/
theorem ngkDomain_def :
    (ngkDomain : Set (Fin 5 → ℝ)) = {x : Fin 5 → ℝ | 0 < x 1} := by rfl

/-- Membership characterization for `ngkDomain`. -/
@[simp, grind =]
theorem mem_ngkDomain_iff (x : Fin 5 → ℝ) : x ∈ ngkDomain ↔ 0 < x 1 := Iff.rfl

/-- `ngkDomain` is nonempty. -/
theorem nonempty_ngkDomain : (ngkDomain : Set (Fin 5 → ℝ)).Nonempty :=
  ⟨![0, 1, 0, 0, 0], by norm_num [mem_ngkDomain_iff]⟩

/-- The helicoid harmonic function `H(r) = 1 + a * c₂ * arsinh (r / a)`. -/
noncomputable def ngkH (a c₂ r : ℝ) : ℝ := 1 + a * c₂ * Real.arsinh (r / a)

/-- Definitional unfolding of `ngkH`. -/
theorem ngkH_def (a c₂ r : ℝ) : ngkH a c₂ r = 1 + a * c₂ * Real.arsinh (r / a) := by rfl

/-- In the uncharged limit `c₂ = 0`, `ngkH a 0 r = 1`. -/
@[simp] theorem ngkH_zero_c₂ (a r : ℝ) : ngkH a 0 r = 1 := by simp [ngkH_def]

/-- Lower bound `1 ≤ ngkH a c₂ r` when `0 ≤ a`, `0 ≤ c₂`, and `0 ≤ r`. -/
theorem ngkH_ge_one {a c₂ r : ℝ} (ha : 0 ≤ a) (hc₂ : 0 ≤ c₂) (hr : 0 ≤ r) :
    1 ≤ ngkH a c₂ r := by
  have hars := Real.arsinh_nonneg_iff.mpr (div_nonneg hr ha)
  linarith [mul_nonneg (mul_nonneg ha hc₂) hars, ngkH_def a c₂ r]

/-- Strict positivity `0 < ngkH a c₂ r` when `0 ≤ a`, `0 ≤ c₂`, and `0 ≤ r`. -/
theorem ngkH_pos {a c₂ r : ℝ} (ha : 0 ≤ a) (hc₂ : 0 ≤ c₂) (hr : 0 ≤ r) :
    0 < ngkH a c₂ r := lt_of_lt_of_le zero_lt_one (ngkH_ge_one ha hc₂ hr)

/-- Nonvanishing of `ngkH a c₂ r` when `0 ≤ a`, `0 ≤ c₂`, and `0 ≤ r`. -/
theorem ngkH_ne_zero {a c₂ r : ℝ} (ha : 0 ≤ a) (hc₂ : 0 ≤ c₂) (hr : 0 ≤ r) :
    ngkH a c₂ r ≠ 0 := (ngkH_pos ha hc₂ hr).ne'

/-- Smoothness of `x ↦ ngkH a c₂ (x 1)` on `Fin 5 → ℝ`. -/
theorem contDiff_ngkH (a c₂ : ℝ) : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ ↦ ngkH a c₂ (x 1)) := by
  have hproj : ContDiff ℝ ∞ (fun x : Fin 5 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1).contDiff
  simpa only [ngkH_def] using contDiff_const.add (contDiff_const.mul (hproj.div_const a).arsinh)

/-- The time component `A_t(r) = √(3 / 2) / H(r)` of the NGK electromagnetic potential. -/
noncomputable def ngkGaugePotential (a c₂ r : ℝ) : ℝ := Real.sqrt (3 / 2) / ngkH a c₂ r

/-- Definitional unfolding of `ngkGaugePotential`. -/
theorem ngkGaugePotential_def (a c₂ r : ℝ) :
    ngkGaugePotential a c₂ r = Real.sqrt (3 / 2) / ngkH a c₂ r := by rfl

/-- The electromagnetic covector `A_ν` with `A_0 = A_t(r)` and `A_i = 0` for `i ≠ 0`. -/
noncomputable def ngkPotentialVec (a c₂ : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i ↦ if i = 0 then ngkGaugePotential a c₂ (x 1) else 0

/-- Definitional unfolding of `ngkPotentialVec`. -/
theorem ngkPotentialVec_def (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkPotentialVec a c₂ x = fun i ↦ if i = 0 then ngkGaugePotential a c₂ (x 1) else 0 := by rfl

/-- Evaluation of `ngkPotentialVec` at index `0`. -/
@[simp, grind =] theorem ngkPotentialVec_zero (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkPotentialVec a c₂ x 0 = ngkGaugePotential a c₂ (x 1) := by rfl

/-- Vanishing of `ngkPotentialVec` at spatial indices `i ≠ 0`. -/
@[simp, grind =] theorem ngkPotentialVec_of_ne (a c₂ : ℝ) (x : Fin 5 → ℝ) {i : Fin 5}
    (hi : i ≠ 0) : ngkPotentialVec a c₂ x i = 0 := by simp [ngkPotentialVec_def, hi]

/-- The spatial conformal prefactor `f(r) = H(r) / √(1 + a² / r²)` in the NGK metric. -/
noncomputable def ngkMetricFactor (a c₂ r : ℝ) : ℝ :=
  ngkH a c₂ r / Real.sqrt (1 + a ^ 2 / r ^ 2)

/-- Definitional unfolding of `ngkMetricFactor`. -/
theorem ngkMetricFactor_def (a c₂ r : ℝ) :
    ngkMetricFactor a c₂ r = ngkH a c₂ r / Real.sqrt (1 + a ^ 2 / r ^ 2) := by rfl

/-- Strict positivity of `ngkMetricFactor` for `0 ≤ a`, `0 ≤ c₂`, and `0 < r`. -/
theorem ngkMetricFactor_pos {a c₂ r : ℝ} (ha : 0 ≤ a) (hc₂ : 0 ≤ c₂) (hr : 0 < r) :
    0 < ngkMetricFactor a c₂ r := by
  rw [ngkMetricFactor_def]
  exact div_pos (ngkH_pos ha hc₂ hr.le) (Real.sqrt_pos.mpr (by positivity))

/-- Equivalent radial form `ngkMetricFactor a c₂ r = r * H(r) / √(a² + r²)` for `0 < r`. -/
theorem ngkMetricFactor_eq_mul_div (a c₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    ngkMetricFactor a c₂ r = r * ngkH a c₂ r / Real.sqrt (a ^ 2 + r ^ 2) := by
  rw [ngkMetricFactor_def,
    show 1 + a ^ 2 / r ^ 2 = (a ^ 2 + r ^ 2) / r ^ 2 from by field_simp [hr.ne']; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  have hsq : Real.sqrt (a ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hr.ne', hsq]

/-- Smoothness of `x ↦ ngkMetricFactor a c₂ (x 1)` on `ngkDomain`. -/
theorem contDiffOn_ngkMetricFactor (a c₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun x : Fin 5 → ℝ ↦ ngkMetricFactor a c₂ (x 1)) ngkDomain := by
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 5 → ℝ ↦ x 1) ngkDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1).contDiff.contDiffOn
  have hsqrt : ContDiffOn ℝ ∞
      (fun x : Fin 5 → ℝ ↦ Real.sqrt (1 + a ^ 2 / x 1 ^ 2)) ngkDomain :=
    (contDiffOn_const.add (contDiffOn_const.div (hx1.pow 2) fun x hx ↦
      pow_ne_zero 2 (mem_ngkDomain_iff x |>.mp hx).ne')).sqrt fun x hx ↦
      (by have : 0 < x 1 := mem_ngkDomain_iff x |>.mp hx; positivity :
        0 < 1 + a ^ 2 / x 1 ^ 2).ne'
  have hdiv := (contDiff_ngkH a c₂).contDiffOn.div hsqrt fun x hx ↦
    (Real.sqrt_pos.mpr (by have : 0 < x 1 := mem_ngkDomain_iff x |>.mp hx; positivity)).ne'
  simpa only [ngkMetricFactor_def] using (by convert hdiv :
    ContDiffOn ℝ ∞ (fun x : Fin 5 → ℝ ↦ ngkH a c₂ (x 1) / Real.sqrt (1 + a ^ 2 / x 1 ^ 2))
      ngkDomain)

private def block32 (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![a₀, 0, 0, 0, 0; 0, a₁, 0, 0, 0; 0, 0, a₂, 0, 0; 0, 0, 0, a₃, a₄; 0, 0, 0, a₄, a₅]

private lemma block32_entries (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    block32 a₀ a₁ a₂ a₃ a₄ a₅ 0 0 = a₀ ∧ block32 a₀ a₁ a₂ a₃ a₄ a₅ 1 1 = a₁ ∧
      block32 a₀ a₁ a₂ a₃ a₄ a₅ 2 2 = a₂ ∧ block32 a₀ a₁ a₂ a₃ a₄ a₅ 3 3 = a₃ ∧
      block32 a₀ a₁ a₂ a₃ a₄ a₅ 3 4 = a₄ ∧ block32 a₀ a₁ a₂ a₃ a₄ a₅ 4 3 = a₄ ∧
      block32 a₀ a₁ a₂ a₃ a₄ a₅ 4 4 = a₅ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma block32_isSymm (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) : (block32 a₀ a₁ a₂ a₃ a₄ a₅).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma block32_quadForm (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (v : Fin 5 → ℝ) :
    v ⬝ᵥ (block32 a₀ a₁ a₂ a₃ a₄ a₅ *ᵥ v) = a₀ * v 0 ^ 2 + a₁ * v 1 ^ 2 + a₂ * v 2 ^ 2 +
      (a₃ * v 3 ^ 2 + 2 * a₄ * v 3 * v 4 + a₅ * v 4 ^ 2) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_five]
  change v 0 * (a₀ * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4) + v 1 * (0 * v 0 + a₁ * v 1 +
    0 * v 2 + 0 * v 3 + 0 * v 4) + v 2 * (0 * v 0 + 0 * v 1 + a₂ * v 2 + 0 * v 3 + 0 * v 4) +
    v 3 * (0 * v 0 + 0 * v 1 + 0 * v 2 + a₃ * v 3 + a₄ * v 4) +
    v 4 * (0 * v 0 + 0 * v 1 + 0 * v 2 + a₄ * v 3 + a₅ * v 4) = _; ring

private lemma block32_det (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (block32 a₀ a₁ a₂ a₃ a₄ a₅).det = a₀ * a₁ * a₂ * (a₃ * a₅ - a₄ ^ 2) := by
  rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin 5)]
  · rw [show block32 a₀ a₁ a₂ a₃ a₄ a₅ 0 0 = a₀ from rfl, Fin.val_zero, pow_zero, one_mul,
      det_succ_row_zero, Finset.sum_eq_single (0 : Fin 4)]
    · rw [show (block32 a₀ a₁ a₂ a₃ a₄ a₅).submatrix Fin.succ (Fin.succAbove 0) 0 0 = a₁ from rfl,
        Fin.val_zero, pow_zero, one_mul, det_succ_row_zero, Finset.sum_eq_single (0 : Fin 3)]
      · rw [show ((block32 a₀ a₁ a₂ a₃ a₄ a₅).submatrix Fin.succ (Fin.succAbove 0)).submatrix
            Fin.succ (Fin.succAbove 0) 0 0 = a₂ from rfl, Fin.val_zero, pow_zero, one_mul,
          det_fin_two]
        change a₀ * (a₁ * (a₂ * (a₃ * a₅ - a₄ * a₄))) = _; ring
      · exact fun j _ hj ↦ by fin_cases j <;> simp_all [block32]
      · simp
    · exact fun j _ hj ↦ by fin_cases j <;> simp_all [block32]
    · simp
  · exact fun j _ hj ↦ by fin_cases j <;> simp_all [block32]
  · simp

private lemma block32_mul_eq_one {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h0 : a₀ * b₀ = 1) (h1 : a₁ * b₁ = 1) (h2 : a₂ * b₂ = 1)
    (h33 : a₃ * b₃ + a₄ * b₄ = 1) (h34 : a₃ * b₄ + a₄ * b₅ = 0)
    (h43 : a₄ * b₃ + a₅ * b₄ = 0) (h44 : a₄ * b₄ + a₅ * b₅ = 1) :
    block32 a₀ a₁ a₂ a₃ a₄ a₅ * block32 b₀ b₁ b₂ b₃ b₄ b₅ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block32, h0, h1, h2, h33, h34, h43, h44]

/-- Coordinate matrix `g_{μν}(x)` of the five-dimensional NGK metric. -/
noncomputable def ngkMetricMatrix (a c₂ : ℝ) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-(ngkH a c₂ (x 1) ^ 2)⁻¹, 0, 0, 0, 0;
     0, ngkMetricFactor a c₂ (x 1), 0, 0, 0;
     0, 0, ngkMetricFactor a c₂ (x 1) * (a ^ 2 + x 1 ^ 2), 0, 0;
     0, 0, 0, ngkMetricFactor a c₂ (x 1) * (1 + a ^ 2 * Real.sin (x 2) ^ 2 / x 1 ^ 2),
       -ngkMetricFactor a c₂ (x 1) * (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2));
     0, 0, 0, -ngkMetricFactor a c₂ (x 1) * (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)),
       ngkMetricFactor a c₂ (x 1) * (1 + a ^ 2 * Real.cos (x 2) ^ 2 / x 1 ^ 2)]

/-- Definitional unfolding of `ngkMetricMatrix`. -/
theorem ngkMetricMatrix_def (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkMetricMatrix a c₂ x =
      !![-(ngkH a c₂ (x 1) ^ 2)⁻¹, 0, 0, 0, 0;
         0, ngkMetricFactor a c₂ (x 1), 0, 0, 0;
         0, 0, ngkMetricFactor a c₂ (x 1) * (a ^ 2 + x 1 ^ 2), 0, 0;
         0, 0, 0, ngkMetricFactor a c₂ (x 1) * (1 + a ^ 2 * Real.sin (x 2) ^ 2 / x 1 ^ 2),
           -ngkMetricFactor a c₂ (x 1) * (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2));
         0, 0, 0, -ngkMetricFactor a c₂ (x 1) * (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)),
           ngkMetricFactor a c₂ (x 1) * (1 + a ^ 2 * Real.cos (x 2) ^ 2 / x 1 ^ 2)] := by rfl

private lemma ngkMetricMatrix_eq_block32 (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkMetricMatrix a c₂ x = block32
      (-(ngkH a c₂ (x 1) ^ 2)⁻¹) (ngkMetricFactor a c₂ (x 1))
      (ngkMetricFactor a c₂ (x 1) * (a ^ 2 + x 1 ^ 2))
      (ngkMetricFactor a c₂ (x 1) * (1 + a ^ 2 * Real.sin (x 2) ^ 2 / x 1 ^ 2))
      (-ngkMetricFactor a c₂ (x 1) * (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)))
      (ngkMetricFactor a c₂ (x 1) * (1 + a ^ 2 * Real.cos (x 2) ^ 2 / x 1 ^ 2)) := by rfl

/-- Symmetry of the NGK metric matrix `ngkMetricMatrix a c₂ x`. -/
theorem ngkMetricMatrix_isSymm (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    (ngkMetricMatrix a c₂ x).IsSymm := by
  rw [ngkMetricMatrix_eq_block32]; exact block32_isSymm _ _ _ _ _ _

/-- Smoothness of every coordinate entry of `ngkMetricMatrix a c₂` on `ngkDomain`. -/
theorem contDiffOn_ngkMetricMatrix_entry (a c₂ : ℝ) (ha : 0 ≤ a) (hc₂ : 0 ≤ c₂) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x : Fin 5 → ℝ ↦ ngkMetricMatrix a c₂ x i j) ngkDomain := by
  have hx1 : ContDiffOn ℝ ∞ (fun x : Fin 5 → ℝ ↦ x 1) ngkDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1).contDiff.contDiffOn
  have hx2 : ContDiffOn ℝ ∞ (fun x : Fin 5 → ℝ ↦ x 2) ngkDomain :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2).contDiff.contDiffOn
  have hf := contDiffOn_ngkMetricFactor a c₂
  have hx1_ne : ∀ x ∈ ngkDomain, x 1 ^ 2 ≠ 0 := fun x hx ↦
    pow_ne_zero 2 (mem_ngkDomain_iff x |>.mp hx).ne'
  fin_cases i <;> fin_cases j <;> change ContDiffOn ℝ ∞ (fun x : Fin 5 → ℝ ↦ _) ngkDomain
  all_goals first
    | exact contDiffOn_const
    | exact (((contDiff_ngkH a c₂).contDiffOn.pow 2).inv fun x hx ↦
        pow_ne_zero 2 (ngkH_ne_zero ha hc₂ (mem_ngkDomain_iff x |>.mp hx).le)).neg
    | exact hf | exact hf.mul (contDiffOn_const.add (hx1.pow 2))
    | exact hf.mul (contDiffOn_const.add
        ((contDiffOn_const.mul (hx2.sin.pow 2)).div (hx1.pow 2) hx1_ne))
    | exact (hf.neg).mul ((contDiffOn_const.mul (contDiffOn_const.mul hx2).sin).div
        (contDiffOn_const.mul (hx1.pow 2)) fun x hx ↦ mul_ne_zero two_ne_zero (hx1_ne x hx))
    | exact hf.mul (contDiffOn_const.add
        ((contDiffOn_const.mul (hx2.cos.pow 2)).div (hx1.pow 2) hx1_ne))

/-- Orthogonal diagonalization of the NGK quadratic form on `Fin 5 → ℝ`. -/
theorem ngkMetricMatrix_quadraticForm (a c₂ : ℝ) (x v : Fin 5 → ℝ) :
    v ⬝ᵥ (ngkMetricMatrix a c₂ x *ᵥ v) =
      -(ngkH a c₂ (x 1))⁻¹ ^ 2 * v 0 ^ 2 + ngkMetricFactor a c₂ (x 1) * v 1 ^ 2 +
        ngkMetricFactor a c₂ (x 1) * (a ^ 2 + x 1 ^ 2) * v 2 ^ 2 +
        ngkMetricFactor a c₂ (x 1) * (Real.cos (x 2) * v 3 + Real.sin (x 2) * v 4) ^ 2 +
        ngkMetricFactor a c₂ (x 1) * (1 + a ^ 2 / x 1 ^ 2) *
          (Real.sin (x 2) * v 3 - Real.cos (x 2) * v 4) ^ 2 := by
  rw [ngkMetricMatrix_eq_block32, block32_quadForm, Real.sin_two_mul]
  linear_combination
    -(ngkMetricFactor a c₂ (x 1) * (v 3 ^ 2 + v 4 ^ 2)) * Real.sin_sq_add_cos_sq (x 2)

/-- The NGK metric volume density `√(-det g) = r * H(r)`. -/
noncomputable def ngkVolumeDensity (a c₂ : ℝ) (x : Fin 5 → ℝ) : ℝ := x 1 * ngkH a c₂ (x 1)

/-- Definitional unfolding of `ngkVolumeDensity`. -/
theorem ngkVolumeDensity_def (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkVolumeDensity a c₂ x = x 1 * ngkH a c₂ (x 1) := by rfl

/-- Exact determinant formula `(ngkMetricMatrix a c₂ x).det = -(x 1 * H(x 1))²` on `ngkDomain`. -/
theorem ngkMetricMatrix_det {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 ≤ c₂) {x : Fin 5 → ℝ}
    (hx : x ∈ ngkDomain) :
    (ngkMetricMatrix a c₂ x).det = -(x 1 * ngkH a c₂ (x 1)) ^ 2 := by
  have hr : 0 < x 1 := mem_ngkDomain_iff x |>.mp hx
  have hH : ngkH a c₂ (x 1) ≠ 0 := ngkH_ne_zero ha.le hc₂ hr.le
  rw [ngkMetricMatrix_eq_block32, block32_det]
  let f := ngkMetricFactor a c₂ (x 1)
  have h2 : x 1 ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have h4 : 2 * x 1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero h2
  have hblock :
      f * (1 + a ^ 2 * Real.sin (x 2) ^ 2 / x 1 ^ 2) *
          (f * (1 + a ^ 2 * Real.cos (x 2) ^ 2 / x 1 ^ 2)) -
        (-f * (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2))) ^ 2 =
      f ^ 2 * (1 + a ^ 2 / x 1 ^ 2) := by
    rw [Real.sin_two_mul]; field_simp [h2, h4]
    linear_combination f ^ 2 * a ^ 2 * x 1 ^ 2 * Real.sin_sq_add_cos_sq (x 2)
  change -(ngkH a c₂ (x 1) ^ 2)⁻¹ * f * (f * (a ^ 2 + x 1 ^ 2)) * _ = _
  have h1p : 0 < 1 + a ^ 2 / x 1 ^ 2 := by positivity
  have hf_sq : f ^ 2 = ngkH a c₂ (x 1) ^ 2 / (1 + a ^ 2 / x 1 ^ 2) := by
    dsimp only [f]; rw [ngkMetricFactor_def, div_pow, Real.sq_sqrt h1p.le]
  rw [hblock, show -(ngkH a c₂ (x 1) ^ 2)⁻¹ * f * (f * (a ^ 2 + x 1 ^ 2)) *
      (f ^ 2 * (1 + a ^ 2 / x 1 ^ 2)) =
    -(ngkH a c₂ (x 1) ^ 2)⁻¹ * (f ^ 2) ^ 2 * (a ^ 2 + x 1 ^ 2) *
      (1 + a ^ 2 / x 1 ^ 2) from by ring, hf_sq]
  field_simp [hH, h2, h1p.ne']; ring

/-- Identification of the NGK volume density with `√(-det g)` on `ngkDomain`. -/
theorem sqrt_neg_ngkMetricMatrix_det {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 ≤ c₂) {x : Fin 5 → ℝ}
    (hx : x ∈ ngkDomain) :
    Real.sqrt (-(ngkMetricMatrix a c₂ x).det) = ngkVolumeDensity a c₂ x := by
  have hr : 0 < x 1 := mem_ngkDomain_iff x |>.mp hx
  rw [ngkMetricMatrix_det ha hc₂ hx, neg_neg,
    Real.sqrt_sq (mul_pos hr (ngkH_pos ha.le hc₂ hr.le)).le, ngkVolumeDensity_def]

/-- Explicit inverse metric matrix `g^{μν}(x)` of the five-dimensional NGK metric. -/
noncomputable def ngkInvMetricMatrix (a c₂ : ℝ) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let H := ngkH a c₂ (x 1)
  let s := Real.sqrt (1 + a ^ 2 / x 1 ^ 2)
  !![-(H ^ 2), 0, 0, 0, 0;
     0, s / H, 0, 0, 0;
     0, 0, s / (H * (a ^ 2 + x 1 ^ 2)), 0, 0;
     0, 0, 0, (1 + a ^ 2 * Real.cos (x 2) ^ 2 / x 1 ^ 2) / (H * s),
       (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)) / (H * s);
     0, 0, 0, (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)) / (H * s),
       (1 + a ^ 2 * Real.sin (x 2) ^ 2 / x 1 ^ 2) / (H * s)]

/-- Definitional unfolding of `ngkInvMetricMatrix`. -/
theorem ngkInvMetricMatrix_def (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkInvMetricMatrix a c₂ x =
      let H := ngkH a c₂ (x 1)
      let s := Real.sqrt (1 + a ^ 2 / x 1 ^ 2)
      !![-(H ^ 2), 0, 0, 0, 0;
         0, s / H, 0, 0, 0;
         0, 0, s / (H * (a ^ 2 + x 1 ^ 2)), 0, 0;
         0, 0, 0, (1 + a ^ 2 * Real.cos (x 2) ^ 2 / x 1 ^ 2) / (H * s),
           (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)) / (H * s);
         0, 0, 0, (a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)) / (H * s),
           (1 + a ^ 2 * Real.sin (x 2) ^ 2 / x 1 ^ 2) / (H * s)] := by rfl

private lemma ngkInvMetricMatrix_eq_block32 (a c₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkInvMetricMatrix a c₂ x =
      let H := ngkH a c₂ (x 1); let s := Real.sqrt (1 + a ^ 2 / x 1 ^ 2)
      block32 (-(H ^ 2)) (s / H) (s / (H * (a ^ 2 + x 1 ^ 2)))
        ((1 + a ^ 2 * Real.cos (x 2) ^ 2 / x 1 ^ 2) / (H * s))
        ((a ^ 2 * Real.sin (2 * x 2) / (2 * x 1 ^ 2)) / (H * s))
        ((1 + a ^ 2 * Real.sin (x 2) ^ 2 / x 1 ^ 2) / (H * s)) := by rfl

/-- Right inverse identity `ngkMetricMatrix a c₂ x * ngkInvMetricMatrix a c₂ x = 1` on
`ngkDomain`. -/
theorem ngkMetricMatrix_mul_invMetricMatrix {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 ≤ c₂)
    {x : Fin 5 → ℝ} (hx : x ∈ ngkDomain) :
    ngkMetricMatrix a c₂ x * ngkInvMetricMatrix a c₂ x = 1 := by
  have hr : 0 < x 1 := mem_ngkDomain_iff x |>.mp hx
  have hH : ngkH a c₂ (x 1) ≠ 0 := ngkH_ne_zero ha.le hc₂ hr.le
  have har_pos : 0 < a ^ 2 + x 1 ^ 2 := by positivity
  have har_ne : Real.sqrt (a ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr har_pos).ne'
  have hr2 : x 1 ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hs_ne : Real.sqrt (1 + a ^ 2 / x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_eq : Real.sqrt (1 + a ^ 2 / x 1 ^ 2) = Real.sqrt (a ^ 2 + x 1 ^ 2) / x 1 := by
    rw [show 1 + a ^ 2 / x 1 ^ 2 = (a ^ 2 + x 1 ^ 2) / x 1 ^ 2 from by field_simp [hr2]; ring,
      Real.sqrt_div har_pos.le, Real.sqrt_sq hr.le]
  have htrig : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  rw [ngkMetricMatrix_eq_block32, ngkInvMetricMatrix_eq_block32]
  refine block32_mul_eq_one (by field_simp [hH])
    (by rw [ngkMetricFactor_def]; field_simp [hH, hs_ne])
    (by rw [ngkMetricFactor_def]; field_simp [hH, hs_ne, har_pos.ne']) ?_
    (by rw [ngkMetricFactor_def, Real.sin_two_mul]; field_simp [hH, hs_ne, hr2]; ring)
    (by rw [ngkMetricFactor_def, Real.sin_two_mul]; field_simp [hH, hs_ne, hr2]; ring) ?_
  all_goals
    rw [ngkMetricFactor_def, Real.sin_two_mul, hs_eq]
    field_simp [hH, har_ne, hr.ne', hr2]; rw [Real.sq_sqrt har_pos.le]
    linear_combination a ^ 2 * x 1 ^ 2 * htrig

/-- Left inverse identity `ngkInvMetricMatrix a c₂ x * ngkMetricMatrix a c₂ x = 1` on
`ngkDomain`. -/
theorem ngkInvMetricMatrix_mul_metricMatrix {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 ≤ c₂)
    {x : Fin 5 → ℝ} (hx : x ∈ ngkDomain) :
    ngkInvMetricMatrix a c₂ x * ngkMetricMatrix a c₂ x = 1 := by
  have hsymm_inv : (ngkInvMetricMatrix a c₂ x)ᵀ = ngkInvMetricMatrix a c₂ x := by
    rw [ngkInvMetricMatrix_eq_block32]; exact (block32_isSymm _ _ _ _ _ _).eq
  rw [← Matrix.transpose_one, ← ngkMetricMatrix_mul_invMetricMatrix ha hc₂ hx,
    Matrix.transpose_mul, (ngkMetricMatrix_isSymm a c₂ x).eq, hsymm_inv]

end MetricAlgebra

/-! ### 2. Smooth Lorentzian Metric Carrier on `ngkDomain` -/

section LorentzianCarrier

open scoped ContDiff

private noncomputable def coordTangentEquiv {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (x : U) : TangentSpace 𝓘(ℝ, Fin n → ℝ) x ≃L[ℝ] (Fin n → ℝ) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x).trans
    (NormedSpace.fromTangentSpace (x : Fin n → ℝ))

private lemma coordTangentEquiv_apply {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    (x : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    coordTangentEquiv x v =
      NormedSpace.fromTangentSpace (x : Fin n → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x v) := rfl

private noncomputable def matrixBilinCLM (M : Matrix (Fin 5) (Fin 5) ℝ) :
    (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, M i j •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j))

private lemma matrixBilinCLM_apply (M : Matrix (Fin 5) (Fin 5) ℝ) (u v : Fin 5 → ℝ) :
    matrixBilinCLM M u v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [matrixBilinCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isSymm_matrixBilinCLM {M : Matrix (Fin 5) (Fin 5) ℝ} (hM : M.IsSymm) :
    (matrixBilinCLM M).toBilinForm.IsSymm := ⟨fun u v ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, matrixBilinCLM_apply]
  rw [Matrix.dotProduct_mulVec, dotProduct_comm _ v, ← Matrix.mulVec_transpose, hM.eq]⟩

private noncomputable def ngkMetricBilinAt (a c₂ : ℝ) (x : ngkDomain) :
    TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x →L[ℝ] ℝ :=
  (coordTangentEquiv x).symm.arrowCongr
    ((coordTangentEquiv x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (matrixBilinCLM (ngkMetricMatrix a c₂ x))

private lemma ngkMetricBilinAt_apply (a c₂ : ℝ) (x : ngkDomain)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    ngkMetricBilinAt a c₂ x u v =
      matrixBilinCLM (ngkMetricMatrix a c₂ x) (coordTangentEquiv x u) (coordTangentEquiv x v) := rfl

private lemma extChartAt_opens_eq_coe (U : TopologicalSpace.Opens (Fin 5 → ℝ)) (x y : U) :
    extChartAt 𝓘(ℝ, Fin 5 → ℝ) x y = (y : Fin 5 → ℝ) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private lemma mem_baseSet_trivializationAt_opens (U : TopologicalSpace.Opens (Fin 5 → ℝ))
    (x₀ y : U) :
    y ∈ (trivializationAt (Fin 5 → ℝ)
      (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : U → Type _) x₀).baseSet := by
  simp [TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

private lemma trivializationAt_symm_opens_eq (U : TopologicalSpace.Opens (Fin 5 → ℝ))
    (x₀ y : U) (u : Fin 5 → ℝ) :
    NormedSpace.fromTangentSpace (y : Fin 5 → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 5 → ℝ)) y
        ((trivializationAt (Fin 5 → ℝ)
          (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : U → Type _) x₀).symm y u)) = u := by
  have hy₀ : y ∈ (chartAt (Fin 5 → ℝ) x₀).source := by
    simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  have hsymm : (trivializationAt (Fin 5 → ℝ)
      (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : U → Type _) x₀).symm y u =
      (trivializationAt (Fin 5 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) : U → Type _) x₀).symmL ℝ y u :=
    (Trivialization.symmL_apply _ (mem_baseSet_trivializationAt_opens U x₀ y) u).symm
  rw [hsymm, TangentBundle.symmL_trivializationAt_eq_core hy₀,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  change ((tangentBundleCore 𝓘(ℝ, Fin 5 → ℝ) U).coordChange (achart (Fin 5 → ℝ) x₀)
    (achart (Fin 5 → ℝ) y) y) u = u
  have heq : (extChartAt 𝓘(ℝ, Fin 5 → ℝ) y ∘ (extChartAt 𝓘(ℝ, Fin 5 → ℝ) x₀).symm) =ᶠ[
      nhds (extChartAt 𝓘(ℝ, Fin 5 → ℝ) x₀ y)] id := by
    filter_upwards [by rw [extChartAt_opens_eq_coe]; exact U.isOpen.mem_nhds y.2] with z _
    have hzt : z ∈ (extChartAt 𝓘(ℝ, Fin 5 → ℝ) x₀).target := by
      rwa [Opens.extChartAt_opens_target]
    rw [Function.comp_apply, extChartAt_opens_eq_coe,
      show ((extChartAt 𝓘(ℝ, Fin 5 → ℝ) x₀).symm z : Fin 5 → ℝ) = z by
        rw [Opens.coe_extChartAt_symm_apply U x₀ hzt]; simp, id_eq]
  have htc : tangentCoordChange 𝓘(ℝ, Fin 5 → ℝ) x₀ y y = ContinuousLinearMap.id ℝ _ := by
    rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ, heq.fderiv_eq,
      fderiv_id]
  rw [tangentBundleCore_coordChange_achart, ← tangentCoordChange_def, htc,
    ContinuousLinearMap.id_apply]

private lemma contMDiff_ngkMetricBilinAt (a c₂ : ℝ) (ha : 0 ≤ a) (hc₂ : 0 ≤ c₂) :
    ContMDiff 𝓘(ℝ, Fin 5 → ℝ)
      (𝓘(ℝ, Fin 5 → ℝ).prod 𝓘(ℝ, (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ)) ∞
      (fun x : ngkDomain ↦ TotalSpace.mk' ((Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ) x
        (ngkMetricBilinAt a c₂ x)) := fun x₀ ↦ by
  rw [contMDiffAt_section_iff]; simp only [hom_trivializationAt_apply]
  have heq : (fun y : ngkDomain ↦
      ContinuousLinearMap.inCoordinates (Fin 5 → ℝ) (TangentSpace 𝓘(ℝ, Fin 5 → ℝ))
        ((Fin 5 → ℝ) →L[ℝ] ℝ) (fun z : ngkDomain ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) z →L[ℝ] ℝ)
        x₀ y x₀ y (ngkMetricBilinAt a c₂ y)) =
      fun y : ngkDomain ↦ matrixBilinCLM (ngkMetricMatrix a c₂ y) := funext fun y ↦ by
    ext u v; have hy₀ := mem_baseSet_trivializationAt_opens ngkDomain x₀ y
    rw [inCoordinates_apply_eq₂ hy₀ hy₀ (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    rw [ngkMetricBilinAt_apply, coordTangentEquiv_apply, coordTangentEquiv_apply,
      trivializationAt_symm_opens_eq, trivializationAt_symm_opens_eq]
  have hsm : ContDiffOn ℝ ∞ (fun q : Fin 5 → ℝ ↦ matrixBilinCLM (ngkMetricMatrix a c₂ q))
      ngkDomain := ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (contDiffOn_ngkMetricMatrix_entry a c₂ ha hc₂ i j).smul contDiffOn_const
  rw [heq]
  exact ((hsm.contDiffAt (ngkDomain.isOpen.mem_nhds x₀.2)).contMDiffAt).comp x₀
    (contMDiff_subtype_val x₀)

/-- Smooth nondegenerate five-dimensional NGK metric on `ngkDomain`. -/
noncomputable def ngkMetric (a c₂ : ℝ) (ha : 0 < a) (hc₂ : 0 ≤ c₂) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 5 → ℝ)) (M := ngkDomain) where
  toContMDiffSection := ⟨ngkMetricBilinAt a c₂, contMDiff_ngkMetricBilinAt a c₂ ha.le hc₂⟩
  symm x := ⟨fun u v ↦ by
    change ngkMetricBilinAt a c₂ x u v = ngkMetricBilinAt a c₂ x v u
    rw [ngkMetricBilinAt_apply, ngkMetricBilinAt_apply]
    exact (isSymm_matrixBilinCLM (ngkMetricMatrix_isSymm a c₂ x)).eq _ _⟩
  nondegenerate x := by
    have hleft : ∀ u : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x,
        (∀ v, ngkMetricBilinAt a c₂ x u v = 0) → u = 0 := fun u hu ↦ by
      apply (coordTangentEquiv x).injective; rw [map_zero]; ext k
      have hk := hu ((coordTangentEquiv x).symm (ngkInvMetricMatrix a c₂ x *ᵥ Pi.single k 1))
      rw [ngkMetricBilinAt_apply, ContinuousLinearEquiv.apply_symm_apply, matrixBilinCLM_apply,
        Matrix.mulVec_mulVec, ngkMetricMatrix_mul_invMetricMatrix ha hc₂ x.2, one_mulVec] at hk
      simpa [dotProduct, Pi.single_apply] using hk
    exact ⟨fun u hu ↦ hleft u fun v ↦ hu v, fun v hv ↦ hleft v fun u ↦ by
      have := (isSymm_matrixBilinCLM (ngkMetricMatrix_isSymm a c₂ x)).eq
        (coordTangentEquiv x u) (coordTangentEquiv x v)
      simpa only [ContinuousLinearMap.toBilinForm_apply, ngkMetricBilinAt_apply] using
        this.symm ▸ hv u⟩

/-- Pointwise evaluation formula for `ngkMetric`. -/
@[simp] theorem ngkMetric_apply (a c₂ : ℝ) (ha : 0 < a) (hc₂ : 0 ≤ c₂) (x : ngkDomain)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    ngkMetric a c₂ ha hc₂ x u v =
      (NormedSpace.fromTangentSpace (x : Fin 5 → ℝ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 5 → ℝ)) x u)) ⬝ᵥ
        (ngkMetricMatrix a c₂ x *ᵥ
          (NormedSpace.fromTangentSpace (x : Fin 5 → ℝ)
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 5 → ℝ)) x v))) := by
  change ngkMetricBilinAt a c₂ x u v = _
  rw [ngkMetricBilinAt_apply, matrixBilinCLM_apply, coordTangentEquiv_apply,
    coordTangentEquiv_apply]

/-- Chart reading of `ngkMetric` on `ngkDomain`. -/
@[simp] theorem ngkMetric_chartMetric (a c₂ : ℝ) (ha : 0 < a) (hc₂ : 0 ≤ c₂) (x₀ : ngkDomain)
    {z : Fin 5 → ℝ} (hz : z ∈ ngkDomain) (u v : Fin 5 → ℝ) :
    (ngkMetric a c₂ ha hc₂).chartMetric x₀ z u v = u ⬝ᵥ (ngkMetricMatrix a c₂ z *ᵥ v) := by
  have hzt : z ∈ (extChartAt 𝓘(ℝ, Fin 5 → ℝ) x₀).target := by rwa [Opens.extChartAt_opens_target]
  have hcoe : ((extChartAt 𝓘(ℝ, Fin 5 → ℝ) x₀).symm z : Fin 5 → ℝ) = z := by
    rw [Opens.coe_extChartAt_symm_apply ngkDomain x₀ hzt]; simp
  rw [(ngkMetric a c₂ ha hc₂).chartMetric_apply hzt u v, ngkMetric_apply,
    trivializationAt_symm_opens_eq, trivializationAt_symm_opens_eq, hcoe]

/-- **Lorentzian Signature**: `ngkMetric` has Lorentzian signature `(4, 1)` everywhere on
`ngkDomain`. -/
theorem isLorentzianMetric_ngkMetric (a c₂ : ℝ) (ha : 0 < a) (hc₂ : 0 ≤ c₂) :
    TauCeti.Manifold.IsLorentzianMetric 4 (ngkMetric a c₂ ha hc₂) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]; intro x
  have hr : 0 < (x : Fin 5 → ℝ) 1 := mem_ngkDomain_iff x |>.mp x.2
  let H := ngkH a c₂ ((x : Fin 5 → ℝ) 1); let f := ngkMetricFactor a c₂ ((x : Fin 5 → ℝ) 1)
  let θ := (x : Fin 5 → ℝ) 2
  have hH_pos : 0 < H := ngkH_pos ha.le hc₂ hr.le
  have hf_pos : 0 < f := ngkMetricFactor_pos ha.le hc₂ hr
  have har_pos : 0 < a ^ 2 + (x : Fin 5 → ℝ) 1 ^ 2 := by positivity
  have h1p_pos : 0 < 1 + a ^ 2 / (x : Fin 5 → ℝ) 1 ^ 2 := by positivity
  let s₁ := Real.sqrt f; let s₂ := Real.sqrt (f * (a ^ 2 + (x : Fin 5 → ℝ) 1 ^ 2))
  let s₄ := Real.sqrt (f * (1 + a ^ 2 / (x : Fin 5 → ℝ) 1 ^ 2)); let s₀ := H⁻¹
  have hs₁ : s₁ ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
  have hs₂ : s₂ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hf_pos har_pos)).ne'
  have hs₄ : s₄ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hf_pos h1p_pos)).ne'
  have hH_ne : H ≠ 0 := hH_pos.ne'
  let c := Real.cos θ; let s := Real.sin θ
  have htrig : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  let eFin : (Fin 5 → ℝ) ≃ₗ[ℝ] ((ℝ × ℝ × ℝ × ℝ) × ℝ) :=
    { toFun := fun v ↦
        ((s₁ * v 1, s₂ * v 2, s₁ * (c * v 3 + s * v 4), s₄ * (s * v 3 - c * v 4)), s₀ * v 0)
      map_add' := fun u v ↦ by ext <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun r v ↦ by
        ext <;> simp only [Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
          RingHom.id_apply] <;> ring
      invFun := fun w i ↦ match i with
        | 0 => H * w.2 | 1 => s₁⁻¹ * w.1.1 | 2 => s₂⁻¹ * w.1.2.1
        | 3 => c * (s₁⁻¹ * w.1.2.2.1) + s * (s₄⁻¹ * w.1.2.2.2)
        | 4 => s * (s₁⁻¹ * w.1.2.2.1) - c * (s₄⁻¹ * w.1.2.2.2)
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> dsimp only [s₀]
        · change _ = v 0; field_simp [hH_ne]
        · change _ = v 1; field_simp [hs₁]
        · change _ = v 2; field_simp [hs₂]
        · change _ = v 3; field_simp [hs₁, hs₄]; linear_combination v 3 * htrig
        · change _ = v 4; field_simp [hs₁, hs₄]; linear_combination v 4 * htrig
      right_inv := fun ⟨⟨w₁, w₂, w₃, w₄⟩, w₀⟩ ↦ by
        dsimp only [s₀]; refine Prod.ext (Prod.ext (by field_simp [hs₁])
          (Prod.ext (by field_simp [hs₂]) (Prod.ext ?_ ?_))) (by field_simp [hH_ne])
        · rw [show s₁ * (c * (c * (s₁⁻¹ * w₃) + s * (s₄⁻¹ * w₄)) +
              s * (s * (s₁⁻¹ * w₃) - c * (s₄⁻¹ * w₄))) =
            (s₁ * s₁⁻¹) * (s ^ 2 + c ^ 2) * w₃ from by ring, mul_inv_cancel₀ hs₁, htrig]; ring
        · rw [show s₄ * (s * (c * (s₁⁻¹ * w₃) + s * (s₄⁻¹ * w₄)) -
              c * (s * (s₁⁻¹ * w₃) - c * (s₄⁻¹ * w₄))) =
            (s₄ * s₄⁻¹) * (s ^ 2 + c ^ 2) * w₄ from by ring, mul_inv_cancel₀ hs₄, htrig]; ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ × ℝ × ℝ) × ℝ) :=
    (Qsq.prod (Qsq.prod (Qsq.prod Qsq))).prod (-Qsq)
  let e : (ngkMetric a c₂ ha hc₂ x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := (coordTangentEquiv x).toLinearEquiv.trans eFin
      map_app' := fun v ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          ngkMetric_apply]
        rw [ngkMetricMatrix_quadraticForm]
        simp only [Q₀, Qsq, eFin, QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply,
          LinearEquiv.coe_trans]
        have h1 : s₁ ^ 2 = f := Real.sq_sqrt hf_pos.le
        have h2 : s₂ ^ 2 = f * (a ^ 2 + (x : Fin 5 → ℝ) 1 ^ 2) :=
          Real.sq_sqrt (mul_pos hf_pos har_pos).le
        have h4 : s₄ ^ 2 = f * (1 + a ^ 2 / (x : Fin 5 → ℝ) 1 ^ 2) :=
          Real.sq_sqrt (mul_pos hf_pos h1p_pos).le
        let u := NormedSpace.fromTangentSpace (x : Fin 5 → ℝ)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 5 → ℝ)) x v)
        change (s₁ * u 1) * (s₁ * u 1) + ((s₂ * u 2) * (s₂ * u 2) +
          ((s₁ * (c * u 3 + s * u 4)) * (s₁ * (c * u 3 + s * u 4)) +
          (s₄ * (s * u 3 - c * u 4)) * (s₄ * (s * u 3 - c * u 4)))) +
          -(s₀ * u 0 * (s₀ * u 0)) = _
        dsimp only [s₀]
        linear_combination (u 1) ^ 2 * h1 + (u 2) ^ 2 * h2 +
          (c * u 3 + s * u 4) ^ 2 * h1 + (s * u 3 - c * u 4) ^ 2 * h4 }
  have hpd : Qsq.PosDef := fun r hr0 ↦ mul_self_pos.mpr hr0
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
        ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2)
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst (ngkMetric a c₂ ha hc₂) x,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩]
    simp only [Q₀, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd (ngkMetric a c₂ ha hc₂) x,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩]
    simp only [Q₀, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]

end LorentzianCarrier

/-! ### 3. Charged Massive Klein–Gordon Operator and Separation of Variables -/

section KleinGordonSeparation

/-- Gauge-covariant derivative `D_i Φ x = ∂_i Φ x - I * q * A_i(x) * Φ x` on `Fin 5 → ℝ`. -/
noncomputable def ngkCovariantDeriv (a c₂ q : ℝ) (i : Fin 5) (Φ : (Fin 5 → ℝ) → ℂ)
    (x : Fin 5 → ℝ) : ℂ :=
  fderiv ℝ Φ x (Pi.single i 1) - Complex.I * (q : ℂ) * (ngkPotentialVec a c₂ x i : ℂ) * Φ x

/-- Definitional unfolding of `ngkCovariantDeriv`. -/
theorem ngkCovariantDeriv_def (a c₂ q : ℝ) (i : Fin 5) (Φ : (Fin 5 → ℝ) → ℂ) (x : Fin 5 → ℝ) :
    ngkCovariantDeriv a c₂ q i Φ x =
      fderiv ℝ Φ x (Pi.single i 1) -
        Complex.I * (q : ℂ) * (ngkPotentialVec a c₂ x i : ℂ) * Φ x := by rfl

/-- Gauge-covariant massive Klein–Gordon operator
`(r * H(r))⁻¹ * ∑ i j, D_i ((r * H(r)) * g^{ij} * D_j Φ) - μ² * Φ` on `Fin 5 → ℝ`. -/
noncomputable def ngkKleinGordonOp (a c₂ q μ : ℝ) (Φ : (Fin 5 → ℝ) → ℂ) (x : Fin 5 → ℝ) : ℂ :=
  ((ngkVolumeDensity a c₂ x : ℂ))⁻¹ *
    ∑ i : Fin 5, ∑ j : Fin 5, ngkCovariantDeriv a c₂ q i
      (fun y ↦ (ngkVolumeDensity a c₂ y : ℂ) *
        (ngkInvMetricMatrix a c₂ y i j : ℂ) * ngkCovariantDeriv a c₂ q j Φ y) x -
    ((μ ^ 2 : ℝ) : ℂ) * Φ x

/-- Definitional unfolding of `ngkKleinGordonOp`. -/
theorem ngkKleinGordonOp_def (a c₂ q μ : ℝ) (Φ : (Fin 5 → ℝ) → ℂ) (x : Fin 5 → ℝ) :
    ngkKleinGordonOp a c₂ q μ Φ x =
      ((ngkVolumeDensity a c₂ x : ℂ))⁻¹ *
        ∑ i : Fin 5, ∑ j : Fin 5, ngkCovariantDeriv a c₂ q i
          (fun y ↦ (ngkVolumeDensity a c₂ y : ℂ) *
            (ngkInvMetricMatrix a c₂ y i j : ℂ) * ngkCovariantDeriv a c₂ q j Φ y) x -
        ((μ ^ 2 : ℝ) : ℂ) * Φ x := by rfl

/-- Oscillatory Killing-coordinate phase factor `exp(-i ω t) * exp(i m₁ y) * exp(i m₂ z)` of
the separated NGK scalar field ansatz. -/
noncomputable def ngkPhaseFactor (ω m₁ m₂ : ℝ) (x : Fin 5 → ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ω : ℂ) * (x 0 : ℂ)) *
    Complex.exp (Complex.I * (m₁ : ℂ) * (x 3 : ℂ)) *
    Complex.exp (Complex.I * (m₂ : ℂ) * (x 4 : ℂ))

/-- Definitional unfolding of `ngkPhaseFactor`. -/
theorem ngkPhaseFactor_def (ω m₁ m₂ : ℝ) (x : Fin 5 → ℝ) :
    ngkPhaseFactor ω m₁ m₂ x =
      Complex.exp (-Complex.I * (ω : ℂ) * (x 0 : ℂ)) *
        Complex.exp (Complex.I * (m₁ : ℂ) * (x 3 : ℂ)) *
        Complex.exp (Complex.I * (m₂ : ℂ) * (x 4 : ℂ)) := by rfl

/-- Separated scalar field ansatz
`Φ(t, r, θ, y, z) = exp(-i ω t) * exp(i m₁ y) * exp(i m₂ z) * R(r) * S(θ)`. -/
noncomputable def ngkSeparatedAnsatz (ω m₁ m₂ : ℝ) (R S : ℝ → ℂ) (x : Fin 5 → ℝ) : ℂ :=
  ngkPhaseFactor ω m₁ m₂ x * R (x 1) * S (x 2)

/-- Definitional unfolding of `ngkSeparatedAnsatz`. -/
theorem ngkSeparatedAnsatz_def (ω m₁ m₂ : ℝ) (R S : ℝ → ℂ) (x : Fin 5 → ℝ) :
    ngkSeparatedAnsatz ω m₁ m₂ R S x =
      Complex.exp (-Complex.I * (ω : ℂ) * (x 0 : ℂ)) *
        Complex.exp (Complex.I * (m₁ : ℂ) * (x 3 : ℂ)) *
        Complex.exp (Complex.I * (m₂ : ℂ) * (x 4 : ℂ)) * R (x 1) * S (x 2) := by rfl

/-- The radial potential numerator
`r √(a² + r²) H(r) [√6 q H(r) ω + H(r)² ω² + (3/2) q² - μ²] - (m₁² + m₂²) r²`
appearing in the NGK radial Klein–Gordon ODE. -/
noncomputable def ngkRadialPotential (a c₂ q μ ω m₁ m₂ r : ℝ) : ℝ :=
  r * Real.sqrt (a ^ 2 + r ^ 2) * ngkH a c₂ r *
    (Real.sqrt 6 * q * ngkH a c₂ r * ω + ngkH a c₂ r ^ 2 * ω ^ 2 + (3 / 2 : ℝ) * q ^ 2 - μ ^ 2) -
    (m₁ ^ 2 + m₂ ^ 2) * r ^ 2

/-- Definitional unfolding of `ngkRadialPotential`. -/
theorem ngkRadialPotential_def (a c₂ q μ ω m₁ m₂ r : ℝ) :
    ngkRadialPotential a c₂ q μ ω m₁ m₂ r =
      r * Real.sqrt (a ^ 2 + r ^ 2) * ngkH a c₂ r *
        (Real.sqrt 6 * q * ngkH a c₂ r * ω + ngkH a c₂ r ^ 2 * ω ^ 2 +
          (3 / 2 : ℝ) * q ^ 2 - μ ^ 2) - (m₁ ^ 2 + m₂ ^ 2) * r ^ 2 := by rfl

/-- Solution predicate for the NGK radial Klein–Gordon ODE on `T ⊆ ℝ` with separation constant
`lam : ℂ`. -/
def IsNGKRadialODESolOn (a c₂ q μ ω m₁ m₂ : ℝ) (lam : ℂ) (R : ℝ → ℂ) (T : Set ℝ) : Prop :=
  ∀ r ∈ T, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
    deriv (deriv R) r + ((r / (a ^ 2 + r ^ 2) : ℝ) : ℂ) * deriv R r +
      (((ngkRadialPotential a c₂ q μ ω m₁ m₂ r : ℝ) : ℂ) - lam) /
        ((a ^ 2 + r ^ 2 : ℝ) : ℂ) * R r = 0

/-- Definitional unfolding of `IsNGKRadialODESolOn`. -/
theorem isNGKRadialODESolOn_def (a c₂ q μ ω m₁ m₂ : ℝ) (lam : ℂ) (R : ℝ → ℂ) (T : Set ℝ) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ lam R T =
      (∀ r ∈ T, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        deriv (deriv R) r + ((r / (a ^ 2 + r ^ 2) : ℝ) : ℂ) * deriv R r +
          (((ngkRadialPotential a c₂ q μ ω m₁ m₂ r : ℝ) : ℂ) - lam) /
            ((a ^ 2 + r ^ 2 : ℝ) : ℂ) * R r = 0) := by rfl

/-- Pointwise characterization of `IsNGKRadialODESolOn`. -/
@[simp, grind =]
theorem isNGKRadialODESolOn_iff (a c₂ q μ ω m₁ m₂ : ℝ) (lam : ℂ) (R : ℝ → ℂ) (T : Set ℝ) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ lam R T ↔
      ∀ r ∈ T, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        deriv (deriv R) r + ((r / (a ^ 2 + r ^ 2) : ℝ) : ℂ) * deriv R r +
          (((ngkRadialPotential a c₂ q μ ω m₁ m₂ r : ℝ) : ℂ) - lam) /
            ((a ^ 2 + r ^ 2 : ℝ) : ℂ) * R r = 0 := by rfl

/-- Solution predicate for the NGK angular Klein–Gordon ODE on `T ⊆ ℝ` with separation constant
`lam : ℂ`. -/
def IsNGKAngularODESolOn (a m₁ m₂ : ℝ) (lam : ℂ) (S : ℝ → ℂ) (T : Set ℝ) : Prop :=
  ∀ θ ∈ T, DifferentiableAt ℝ S θ ∧ DifferentiableAt ℝ (deriv S) θ ∧
    deriv (deriv S) θ -
      (((a ^ 2 * (m₁ * Real.cos θ + m₂ * Real.sin θ) ^ 2 : ℝ) : ℂ) - lam) * S θ = 0

/-- Definitional unfolding of `IsNGKAngularODESolOn`. -/
theorem isNGKAngularODESolOn_def (a m₁ m₂ : ℝ) (lam : ℂ) (S : ℝ → ℂ) (T : Set ℝ) :
    IsNGKAngularODESolOn a m₁ m₂ lam S T =
      (∀ θ ∈ T, DifferentiableAt ℝ S θ ∧ DifferentiableAt ℝ (deriv S) θ ∧
        deriv (deriv S) θ -
          (((a ^ 2 * (m₁ * Real.cos θ + m₂ * Real.sin θ) ^ 2 : ℝ) : ℂ) - lam) *
            S θ = 0) := by rfl

/-- Pointwise characterization of `IsNGKAngularODESolOn`. -/
@[simp, grind =]
theorem isNGKAngularODESolOn_iff (a m₁ m₂ : ℝ) (lam : ℂ) (S : ℝ → ℂ) (T : Set ℝ) :
    IsNGKAngularODESolOn a m₁ m₂ lam S T ↔
      ∀ θ ∈ T, DifferentiableAt ℝ S θ ∧ DifferentiableAt ℝ (deriv S) θ ∧
        deriv (deriv S) θ -
          (((a ^ 2 * (m₁ * Real.cos θ + m₂ * Real.sin θ) ^ 2 : ℝ) : ℂ) - lam) *
            S θ = 0 := by rfl

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s : ℝ ↦ (f s : ℂ)) t = ((deriv f t : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt
      (fun (h : DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) t) ↦
        hf (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp t h)),
      Complex.ofReal_zero]

private lemma differentiableAt_ofReal_comp_iff (f : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) t ↔ DifferentiableAt ℝ f t :=
  ⟨fun h ↦ Complex.reCLM.differentiableAt.comp t h,
    fun h ↦ Complex.ofRealCLM.differentiableAt.comp t h⟩

private lemma secondOrder_ofReal_iff (p₁ p₀ y : ℝ → ℝ) (T : Set ℝ) :
    (∀ t ∈ T, DifferentiableAt ℝ (fun s : ℝ ↦ (y s : ℂ)) t ∧
        DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (y s : ℂ))) t ∧
        deriv (deriv (fun s : ℝ ↦ (y s : ℂ))) t + (p₁ t : ℂ) * deriv (fun s : ℝ ↦ (y s : ℂ)) t +
          (p₀ t : ℂ) * (y t : ℂ) = 0) ↔
      ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) p₁ p₀ y T := by
  rw [ODE.isSecondOrderLinearODESolOn_iff]; refine forall₂_congr fun t _ ↦ ?_
  have h2eq : deriv (fun s : ℝ ↦ (y s : ℂ)) = fun s ↦ ((deriv y s : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp y)
  rw [differentiableAt_ofReal_comp_iff, h2eq, differentiableAt_ofReal_comp_iff, deriv_ofReal_comp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [one_mul]; exact_mod_cast (Iff.rfl :
    deriv (deriv y) t + p₁ t * deriv y t + p₀ t * y t = 0 ↔
      deriv (deriv y) t + p₁ t * deriv y t + p₀ t * y t = 0)

/-- Bridge between real-valued solutions of the NGK radial equation (with real `lam : ℝ`) and
`ODE.IsSecondOrderLinearODESolOn` over `ℝ`. -/
theorem isNGKRadialODESolOn_real_iff (a c₂ q μ ω m₁ m₂ lam : ℝ) (R : ℝ → ℝ) (T : Set ℝ) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) (fun r ↦ (R r : ℂ)) T ↔
      ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun r ↦ r / (a ^ 2 + r ^ 2))
        (fun r ↦ (ngkRadialPotential a c₂ q μ ω m₁ m₂ r - lam) / (a ^ 2 + r ^ 2)) R T := by
  rw [← secondOrder_ofReal_iff, isNGKRadialODESolOn_iff]
  refine forall₂_congr fun r _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  push_cast; rfl

/-- Bridge between real-valued solutions of the NGK angular equation (with real `lam : ℝ`) and
`ODE.IsSecondOrderLinearODESolOn` over `ℝ`. -/
theorem isNGKAngularODESolOn_real_iff (a m₁ m₂ lam : ℝ) (S : ℝ → ℝ) (T : Set ℝ) :
    IsNGKAngularODESolOn a m₁ m₂ (lam : ℂ) (fun θ ↦ (S θ : ℂ)) T ↔
      ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun θ ↦ -(a ^ 2 * (m₁ * Real.cos θ + m₂ * Real.sin θ) ^ 2 - lam)) S T := by
  rw [← secondOrder_ofReal_iff, isNGKAngularODESolOn_iff]
  refine forall₂_congr fun θ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  push_cast; simp only [zero_mul, add_zero]; constructor <;> intro h <;> linear_combination h

private lemma deriv_re_im_eqOn {f : ℝ → ℂ} {T : Set ℝ} (hf : ∀ t ∈ T, DifferentiableAt ℝ f t) :
    ∀ t ∈ T, deriv (fun s ↦ (f s).re) t = (deriv f t).re ∧
      deriv (fun s ↦ (f s).im) t = (deriv f t).im := fun t ht ↦
  ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht).hasDerivAt).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht).hasDerivAt).deriv⟩

private lemma differentiableAt_re_im_iff {f : ℝ → ℂ} {t : ℝ} :
    DifferentiableAt ℝ f t ↔
      DifferentiableAt ℝ (fun s ↦ (f s).re) t ∧ DifferentiableAt ℝ (fun s ↦ (f s).im) t := by
  refine ⟨fun h ↦ ⟨Complex.reCLM.differentiableAt.comp t h,
    Complex.imCLM.differentiableAt.comp t h⟩, fun ⟨hr, hi⟩ ↦ ?_⟩
  rw [show f = fun s ↦ (f s).re + (f s).im * Complex.I from
    funext fun s ↦ (Complex.re_add_im (f s)).symm]
  exact (Complex.ofRealCLM.differentiableAt.comp t hr).add
    ((Complex.ofRealCLM.differentiableAt.comp t hi).mul_const Complex.I)

private lemma isSecondOrder_proj {p₁ p₀ : ℝ → ℝ} {y : ℝ → ℂ} {T : Set ℝ} (hT : IsOpen T)
    (p : ℂ →L[ℝ] ℝ)
    (h : ∀ t ∈ T, DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv y) t + (p₁ t : ℂ) * deriv y t + (p₀ t : ℂ) * y t = 0) :
    ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) p₁ p₀ (fun t ↦ p (y t)) T := by
  rw [ODE.isSecondOrderLinearODESolOn_iff]; intro t ht
  have hev : deriv (fun s ↦ p (y s)) =ᶠ[𝓝 t] fun s ↦ p (deriv y s) := by
    filter_upwards [hT.mem_nhds ht] with s hs
    exact (p.hasFDerivAt.comp_hasDerivAt s (h s hs).1.hasDerivAt).deriv
  obtain ⟨hd1, hd2, heq⟩ := h t ht
  refine ⟨p.differentiableAt.comp t hd1,
    (p.differentiableAt.comp t hd2).congr_of_eventuallyEq hev, ?_⟩
  rw [one_mul, hev.deriv_eq,
    show deriv (fun s ↦ p (deriv y s)) t = p (deriv (deriv y) t) from
      (p.hasFDerivAt.comp_hasDerivAt t hd2.hasDerivAt).deriv,
    show deriv (fun s ↦ p (y s)) t = p (deriv y t) from
      (p.hasFDerivAt.comp_hasDerivAt t hd1.hasDerivAt).deriv]
  have h0 := congrArg p heq; simp only [map_add, map_zero] at h0
  have hsmul : ∀ (r : ℝ) (z : ℂ), p ((r : ℂ) * z) = r * p z := fun r z ↦ by
    simpa [Complex.real_smul] using p.map_smul r z
  rwa [hsmul, hsmul] at h0

private lemma isSecondOrder_re_im_iff {p₁ p₀ : ℝ → ℝ} {y : ℝ → ℂ} {T : Set ℝ} (hT : IsOpen T) :
    (∀ t ∈ T, DifferentiableAt ℝ y t ∧ DifferentiableAt ℝ (deriv y) t ∧
      deriv (deriv y) t + (p₁ t : ℂ) * deriv y t + (p₀ t : ℂ) * y t = 0) ↔
    ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) p₁ p₀ (fun t ↦ (y t).re) T ∧
      ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) p₁ p₀ (fun t ↦ (y t).im) T := by
  refine ⟨fun h ↦ ⟨isSecondOrder_proj hT Complex.reCLM h, isSecondOrder_proj hT Complex.imCLM h⟩,
    ?_⟩
  rw [ODE.isSecondOrderLinearODESolOn_iff, ODE.isSecondOrderLinearODESolOn_iff]
  rintro ⟨hre, him⟩ t ht
  have hy : ∀ s ∈ T, DifferentiableAt ℝ y s := fun s hs ↦
    differentiableAt_re_im_iff.mpr ⟨(hre s hs).1, (him s hs).1⟩
  have hev_re : deriv (fun s ↦ (y s).re) =ᶠ[𝓝 t] fun s ↦ (deriv y s).re :=
    Filter.Eventually.mono (hT.mem_nhds ht) fun s hs ↦ (deriv_re_im_eqOn hy s hs).1
  have hev_im : deriv (fun s ↦ (y s).im) =ᶠ[𝓝 t] fun s ↦ (deriv y s).im :=
    Filter.Eventually.mono (hT.mem_nhds ht) fun s hs ↦ (deriv_re_im_eqOn hy s hs).2
  have hd2 : DifferentiableAt ℝ (deriv y) t := differentiableAt_re_im_iff.mpr
    ⟨(hre t ht).2.1.congr_of_eventuallyEq hev_re.symm,
      (him t ht).2.1.congr_of_eventuallyEq hev_im.symm⟩
  have h2re : (deriv (deriv y) t).re = deriv (deriv (fun s ↦ (y s).re)) t := by
    rw [hev_re.deriv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd2.hasDerivAt).deriv.symm
  have h2im : (deriv (deriv y) t).im = deriv (deriv (fun s ↦ (y s).im)) t := by
    rw [hev_im.deriv_eq]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd2.hasDerivAt).deriv.symm
  refine ⟨hy t ht, hd2, Complex.ext ?_ ?_⟩
  · simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re, h2re, (deriv_re_im_eqOn hy t ht).1.symm, one_mul] using
      (hre t ht).2.2
  · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im, h2im, (deriv_re_im_eqOn hy t ht).2.symm, one_mul] using
      (him t ht).2.2

/-- Real and imaginary part splitting of `IsNGKRadialODESolOn` on an open set `T` (for real
`lam : ℝ`) via `ODE.IsSecondOrderLinearODESolOn`. -/
theorem isNGKRadialODESolOn_re_im_iff {a c₂ q μ ω m₁ m₂ lam : ℝ} (R : ℝ → ℂ) {T : Set ℝ}
    (hT : IsOpen T) :
    IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) R T ↔
      ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun r ↦ r / (a ^ 2 + r ^ 2))
          (fun r ↦ (ngkRadialPotential a c₂ q μ ω m₁ m₂ r - lam) / (a ^ 2 + r ^ 2))
          (fun r ↦ (R r).re) T ∧
        ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun r ↦ r / (a ^ 2 + r ^ 2))
          (fun r ↦ (ngkRadialPotential a c₂ q μ ω m₁ m₂ r - lam) / (a ^ 2 + r ^ 2))
          (fun r ↦ (R r).im) T := by
  rw [← isSecondOrder_re_im_iff hT, isNGKRadialODESolOn_iff]
  refine forall₂_congr fun r _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  push_cast; rfl

/-- Real and imaginary part splitting of `IsNGKAngularODESolOn` on an open set `T` (for real
`lam : ℝ`) via `ODE.IsSecondOrderLinearODESolOn`. -/
theorem isNGKAngularODESolOn_re_im_iff {a m₁ m₂ lam : ℝ} (S : ℝ → ℂ) {T : Set ℝ}
    (hT : IsOpen T) :
    IsNGKAngularODESolOn a m₁ m₂ (lam : ℂ) S T ↔
      ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun θ ↦ -(a ^ 2 * (m₁ * Real.cos θ + m₂ * Real.sin θ) ^ 2 - lam))
          (fun θ ↦ (S θ).re) T ∧
        ODE.IsSecondOrderLinearODESolOn (𝕜 := ℝ) (fun _ ↦ 1) (fun _ ↦ 0)
          (fun θ ↦ -(a ^ 2 * (m₁ * Real.cos θ + m₂ * Real.sin θ) ^ 2 - lam))
          (fun θ ↦ (S θ).im) T := by
  rw [← isSecondOrder_re_im_iff hT, isNGKAngularODESolOn_iff]
  refine forall₂_congr fun θ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  push_cast; simp only [zero_mul, add_zero]; constructor <;> intro h <;> linear_combination h

/-- Restriction of a holomorphic solution `ODE.IsSecondOrderLinearODESolOn (𝕜 := ℂ)` on an open
complex set `U` to a real set `T` (`(↑) '' T ⊆ U`). -/
theorem isSecondOrderLinearODESolOn_ofReal_comp {p₂ p₁ p₀ y : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {T : Set ℝ} (hTU : ∀ t ∈ T, (t : ℂ) ∈ U)
    (hy : ODE.IsSecondOrderLinearODESolOn p₂ p₁ p₀ y U) :
    ∀ t ∈ T, DifferentiableAt ℝ (fun r : ℝ ↦ y r) t ∧
      DifferentiableAt ℝ (deriv (fun r : ℝ ↦ y r)) t ∧
      p₂ t * deriv (deriv (fun r : ℝ ↦ y r)) t +
        p₁ t * deriv (fun r : ℝ ↦ y r) t + p₀ t * y t = 0 := fun t ht ↦ by
  obtain ⟨hd1, hd2, heq⟩ := hy (t : ℂ) (hTU t ht)
  have hev : deriv (fun r : ℝ ↦ y r) =ᶠ[𝓝 t] fun r : ℝ ↦ deriv y r := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hTU t ht))] with s hs
    exact (hy s hs).1.hasDerivAt.comp_ofReal.deriv
  refine ⟨hd1.hasDerivAt.comp_ofReal.differentiableAt,
    hd2.hasDerivAt.comp_ofReal.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [hev.deriv_eq, hd1.hasDerivAt.comp_ofReal.deriv, hd2.hasDerivAt.comp_ofReal.deriv]; exact heq

/-- Restriction of a holomorphic complex solution of the NGK angular ODE on an open set `U ⊆ ℂ`
to a real interval/set `T ⊆ ℝ` (`(↑) '' T ⊆ U`). -/
theorem isNGKAngularODESolOn_of_complexODE {a m₁ m₂ : ℝ} {lam : ℂ} {S : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {T : Set ℝ} (hTU : ∀ θ ∈ T, (θ : ℂ) ∈ U)
    (hS : ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
      (fun θ ↦ -((a : ℂ) ^ 2 * ((m₁ : ℂ) * Complex.cos θ + (m₂ : ℂ) * Complex.sin θ) ^ 2 -
        lam)) S U) :
    IsNGKAngularODESolOn a m₁ m₂ lam (fun θ : ℝ ↦ S θ) T := fun θ hθ ↦ by
  obtain ⟨hd1, hd2, heq⟩ := isSecondOrderLinearODESolOn_ofReal_comp hU hTU hS θ hθ
  refine ⟨hd1, hd2, ?_⟩
  simp only [one_mul, zero_mul, add_zero, neg_mul] at heq ⊢
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at heq
  push_cast at heq ⊢; linear_combination heq

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (Function.update x j) (Pi.single j 1) (x j) := by
  classical
  refine hasDerivAt_pi.mpr fun i ↦ ?_; by_cases hij : i = j
  · subst hij; simpa using hasDerivAt_id' (x i)
  · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using
      hasDerivAt_const (x j) (x i)

private lemma fderiv_pi_single_eq_of_hasDerivAt {f : (Fin 5 → ℝ) → ℂ} {x : Fin 5 → ℝ}
    {i : Fin 5} {d : ℂ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (Function.update x i t)) d (x i)) :
    fderiv ℝ f x (Pi.single i 1) = d :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq (x i) (hasDerivAt_update x i)
    (Function.update_eq_self i x).symm).unique hd

private lemma differentiableAt_proj_real (k : Fin 5) (x : Fin 5 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ y k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).differentiableAt

private lemma diff_comp_proj {f : ℝ → ℂ} (k : Fin 5) {x : Fin 5 → ℝ}
    (hf : DifferentiableAt ℝ f (x k)) : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ f (y k)) x :=
  hf.comp x (differentiableAt_proj_real k x)

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t :=
  (((Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_mul c)).comp_ofReal).congr_deriv (by ring)

private lemma ngkPhaseFactor_differentiableAt (ω m₁ m₂ : ℝ) (x : Fin 5 → ℝ) :
    DifferentiableAt ℝ (ngkPhaseFactor ω m₁ m₂) x := by
  have hexp : ∀ (k : Fin 5) (c : ℂ),
      DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ Complex.exp (c * (y k : ℂ))) x := fun k c ↦
    (Complex.differentiable_exp (c * (x k : ℂ))).comp x ((differentiableAt_const c).mul
      (Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_proj_real k x)))
  rw [show ngkPhaseFactor ω m₁ m₂ = (fun y ↦ Complex.exp (-Complex.I * (ω : ℂ) * (y 0 : ℂ)) *
    Complex.exp (Complex.I * (m₁ : ℂ) * (y 3 : ℂ)) *
    Complex.exp (Complex.I * (m₂ : ℂ) * (y 4 : ℂ))) from funext (ngkPhaseFactor_def ω m₁ m₂)]
  exact ((hexp 0 (-Complex.I * ω)).mul (hexp 3 (Complex.I * m₁))).mul (hexp 4 (Complex.I * m₂))

private lemma ngkSeparatedAnsatz_differentiableAt {ω m₁ m₂ : ℝ} {R S : ℝ → ℂ}
    {x : Fin 5 → ℝ} (hR : DifferentiableAt ℝ R (x 1)) (hS : DifferentiableAt ℝ S (x 2)) :
    DifferentiableAt ℝ (ngkSeparatedAnsatz ω m₁ m₂ R S) x := by
  rw [show ngkSeparatedAnsatz ω m₁ m₂ R S = fun y ↦ ngkPhaseFactor ω m₁ m₂ y * R (y 1) * S (y 2)
    from funext fun y ↦ by rw [ngkSeparatedAnsatz_def, ngkPhaseFactor_def]]
  exact ((ngkPhaseFactor_differentiableAt ω m₁ m₂ x).mul (diff_comp_proj 1 hR)).mul
    (diff_comp_proj 2 hS)

private lemma ngkCovariantDeriv_separatedAnsatz (a c₂ q ω m₁ m₂ : ℝ) {R S : ℝ → ℂ}
    {y : Fin 5 → ℝ} (hR : DifferentiableAt ℝ R (y 1)) (hS : DifferentiableAt ℝ S (y 2)) :
    ngkCovariantDeriv a c₂ q 0 (ngkSeparatedAnsatz ω m₁ m₂ R S) y =
        -Complex.I * ((ω : ℂ) + (q : ℂ) * (ngkGaugePotential a c₂ (y 1) : ℂ)) *
          ngkSeparatedAnsatz ω m₁ m₂ R S y ∧
      ngkCovariantDeriv a c₂ q 1 (ngkSeparatedAnsatz ω m₁ m₂ R S) y =
        ngkPhaseFactor ω m₁ m₂ y * deriv R (y 1) * S (y 2) ∧
      ngkCovariantDeriv a c₂ q 2 (ngkSeparatedAnsatz ω m₁ m₂ R S) y =
        ngkPhaseFactor ω m₁ m₂ y * R (y 1) * deriv S (y 2) ∧
      ngkCovariantDeriv a c₂ q 3 (ngkSeparatedAnsatz ω m₁ m₂ R S) y =
        Complex.I * (m₁ : ℂ) * ngkSeparatedAnsatz ω m₁ m₂ R S y ∧
      ngkCovariantDeriv a c₂ q 4 (ngkSeparatedAnsatz ω m₁ m₂ R S) y =
        Complex.I * (m₂ : ℂ) * ngkSeparatedAnsatz ω m₁ m₂ R S y := by
  have hdiff := ngkSeparatedAnsatz_differentiableAt (ω := ω) (m₁ := m₁) (m₂ := m₂) hR hS
  have hd_exp : ∀ (k : Fin 5) (c C : ℂ),
      (∀ t : ℝ, ngkSeparatedAnsatz ω m₁ m₂ R S (Function.update y k t) =
        Complex.exp (c * (t : ℂ)) * C) →
      fderiv ℝ (ngkSeparatedAnsatz ω m₁ m₂ R S) y (Pi.single k 1) =
        c * ngkSeparatedAnsatz ω m₁ m₂ R S y := fun k c C heq ↦ by
    have h0 := heq (y k); rw [Function.update_eq_self] at h0
    exact fderiv_pi_single_eq_of_hasDerivAt hdiff
      ((((hasDerivAt_cexp_const_mul c (y k)).mul_const C).congr_of_eventuallyEq
        (Filter.Eventually.of_forall heq)).congr_deriv (by rw [h0]; ring))
  have hd0 := hd_exp 0 (-Complex.I * ω)
    (Complex.exp (Complex.I * m₁ * y 3) * Complex.exp (Complex.I * m₂ * y 4) * R (y 1) * S (y 2))
    fun t ↦ by simp [ngkSeparatedAnsatz_def]; ring
  have hd3 := hd_exp 3 (Complex.I * m₁)
    (Complex.exp (-Complex.I * ω * y 0) * Complex.exp (Complex.I * m₂ * y 4) * R (y 1) * S (y 2))
    fun t ↦ by simp [ngkSeparatedAnsatz_def]; ring
  have hd4 := hd_exp 4 (Complex.I * m₂)
    (Complex.exp (-Complex.I * ω * y 0) * Complex.exp (Complex.I * m₁ * y 3) * R (y 1) * S (y 2))
    fun t ↦ by simp [ngkSeparatedAnsatz_def]; ring
  have hd1 : fderiv ℝ (ngkSeparatedAnsatz ω m₁ m₂ R S) y (Pi.single 1 1) =
      ngkPhaseFactor ω m₁ m₂ y * deriv R (y 1) * S (y 2) :=
    fderiv_pi_single_eq_of_hasDerivAt hdiff
      (((hR.hasDerivAt.const_mul _).mul_const _).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun t ↦ by simp [ngkSeparatedAnsatz_def, ngkPhaseFactor_def]))
  have hd2 : fderiv ℝ (ngkSeparatedAnsatz ω m₁ m₂ R S) y (Pi.single 2 1) =
      ngkPhaseFactor ω m₁ m₂ y * R (y 1) * deriv S (y 2) :=
    fderiv_pi_single_eq_of_hasDerivAt hdiff
      ((hS.hasDerivAt.const_mul _).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun t ↦ by simp [ngkSeparatedAnsatz_def, ngkPhaseFactor_def]))
  refine ⟨by rw [ngkCovariantDeriv_def, hd0, ngkPotentialVec_zero]; ring,
    by simp [ngkCovariantDeriv_def, hd1], by simp [ngkCovariantDeriv_def, hd2],
    by simp [ngkCovariantDeriv_def, hd3], by simp [ngkCovariantDeriv_def, hd4]⟩

private lemma ngkDensity_mul_invMetric_on {a c₂ : ℝ} (ha : 0 < a) (hc₂ : 0 ≤ c₂)
    {y : Fin 5 → ℝ} (hy : y ∈ ngkDomain) :
    ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y 0 0 = -(y 1 * ngkH a c₂ (y 1) ^ 3) ∧
      ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y 1 1 = Real.sqrt (a ^ 2 + y 1 ^ 2) ∧
      ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y 2 2 = (Real.sqrt (a ^ 2 + y 1 ^ 2))⁻¹ ∧
      ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y 3 3 =
        (y 1 ^ 2 + a ^ 2 * Real.cos (y 2) ^ 2) / Real.sqrt (a ^ 2 + y 1 ^ 2) ∧
      ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y 3 4 =
        (a ^ 2 * Real.sin (y 2) * Real.cos (y 2)) / Real.sqrt (a ^ 2 + y 1 ^ 2) ∧
      ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y 4 3 =
        (a ^ 2 * Real.sin (y 2) * Real.cos (y 2)) / Real.sqrt (a ^ 2 + y 1 ^ 2) ∧
      ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y 4 4 =
        (y 1 ^ 2 + a ^ 2 * Real.sin (y 2) ^ 2) / Real.sqrt (a ^ 2 + y 1 ^ 2) := by
  have hr : 0 < y 1 := mem_ngkDomain_iff y |>.mp hy
  have hH : ngkH a c₂ (y 1) ≠ 0 := ngkH_ne_zero ha.le hc₂ hr.le
  have har_pos : 0 < a ^ 2 + y 1 ^ 2 := by positivity
  have hs_eq : Real.sqrt (1 + a ^ 2 / y 1 ^ 2) = Real.sqrt (a ^ 2 + y 1 ^ 2) / y 1 := by
    rw [show 1 + a ^ 2 / y 1 ^ 2 = (a ^ 2 + y 1 ^ 2) / y 1 ^ 2 from by field_simp [hr.ne']; ring,
      Real.sqrt_div har_pos.le, Real.sqrt_sq hr.le]
  have hr2 : y 1 ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have har_ne : Real.sqrt (a ^ 2 + y 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr har_pos).ne'
  rw [ngkVolumeDensity_def, ngkInvMetricMatrix_eq_block32]
  obtain ⟨e0, e1, e2, e33, e34, e43, e44⟩ := block32_entries _ _ _ _ _ _
  refine ⟨by rw [e0]; ring, by rw [e1, hs_eq]; field_simp [hH, hr.ne'],
    by rw [e2, hs_eq]; field_simp [hH, hr.ne', har_ne]; rw [Real.sq_sqrt har_pos.le],
    by rw [e33, hs_eq]; field_simp [hH, har_ne, hr.ne', hr2],
    by rw [e34, hs_eq, Real.sin_two_mul]; field_simp [hH, har_ne, hr.ne', hr2],
    by rw [e43, hs_eq, Real.sin_two_mul]; field_simp [hH, har_ne, hr.ne', hr2],
    by rw [e44, hs_eq]; field_simp [hH, har_ne, hr.ne', hr2]⟩

private lemma sum_five_block32 {M : Type*} [AddCommMonoid M] (f : Fin 5 → Fin 5 → M)
    (h : ∀ i j : Fin 5, ¬ (i = 0 ∧ j = 0) → ¬ (i = 1 ∧ j = 1) → ¬ (i = 2 ∧ j = 2) →
      ¬ (i = 3 ∧ j = 3) → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) → ¬ (i = 4 ∧ j = 4) →
      f i j = 0) :
    ∑ i : Fin 5, ∑ j : Fin 5, f i j =
      f 0 0 + f 1 1 + f 2 2 + (f 3 3 + f 3 4 + f 4 3 + f 4 4) := by
  have hz : ∀ (i j : Fin 5), (i, j) ∉ ({(0, 0), (1, 1), (2, 2), (3, 3), (3, 4), (4, 3),
      (4, 4)} : Finset (Fin 5 × Fin 5)) → f i j = 0 := fun i j hij ↦ by
    apply h i j <;> intro ⟨hi, hj⟩ <;> subst hi hj <;> exact hij (by decide)
  simp only [Fin.sum_univ_five, hz 0 1 (by decide), hz 0 2 (by decide), hz 0 3 (by decide),
    hz 0 4 (by decide), hz 1 0 (by decide), hz 1 2 (by decide), hz 1 3 (by decide),
    hz 1 4 (by decide), hz 2 0 (by decide), hz 2 1 (by decide), hz 2 3 (by decide),
    hz 2 4 (by decide), hz 3 0 (by decide), hz 3 1 (by decide), hz 3 2 (by decide),
    hz 4 0 (by decide), hz 4 1 (by decide), hz 4 2 (by decide)]; abel

private lemma tendsto_update {x : Fin 5 → ℝ} {i : Fin 5} :
    Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by
  simpa only [Function.update_eq_self] using (hasDerivAt_update x i).continuousAt.tendsto

private lemma fderiv_coeff_mul_separatedAnsatz {ω m₁ m₂ : ℝ} {R S : ℝ → ℂ}
    {x : Fin 5 → ℝ} (hR : DifferentiableAt ℝ R (x 1)) (hS : DifferentiableAt ℝ S (x 2))
    (i : Fin 5) (hi1 : i ≠ 1) (hi2 : i ≠ 2) {F : (Fin 5 → ℝ) → ℂ} {c : ℝ → ℝ → ℂ}
    (hc : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ c (y 1) (y 2)) x)
    (hF : F =ᶠ[𝓝 x] fun y ↦ c (y 1) (y 2) * ngkSeparatedAnsatz ω m₁ m₂ R S y) :
    fderiv ℝ F x (Pi.single i 1) =
      c (x 1) (x 2) * fderiv ℝ (ngkSeparatedAnsatz ω m₁ m₂ R S) x (Pi.single i 1) := by
  have hΦ := ngkSeparatedAnsatz_differentiableAt (ω := ω) (m₁ := m₁) (m₂ := m₂) hR hS
  have hd_Φ : HasDerivAt (fun t : ℝ ↦ ngkSeparatedAnsatz ω m₁ m₂ R S (Function.update x i t))
      (fderiv ℝ (ngkSeparatedAnsatz ω m₁ m₂ R S) x (Pi.single i 1)) (x i) :=
    hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (x i) (hasDerivAt_update x i)
      (Function.update_eq_self i x).symm
  have hconst : (fun t : ℝ ↦ c ((Function.update x i t) 1) ((Function.update x i t) 2) *
      ngkSeparatedAnsatz ω m₁ m₂ R S (Function.update x i t)) =
      fun t : ℝ ↦ c (x 1) (x 2) * ngkSeparatedAnsatz ω m₁ m₂ R S (Function.update x i t) := by
    ext t; rw [Function.update_of_ne hi1.symm, Function.update_of_ne hi2.symm]
  exact fderiv_pi_single_eq_of_hasDerivAt ((hc.mul hΦ).congr_of_eventuallyEq hF)
    ((hconst ▸ hd_Φ.const_mul _).congr_of_eventuallyEq (tendsto_update.eventually hF))

private lemma ngkCovariantDeriv_spatial_term {a c₂ q ω m₁ m₂ : ℝ} {R S : ℝ → ℂ}
    {x : Fin 5 → ℝ} (hR : DifferentiableAt ℝ R (x 1)) (hS : DifferentiableAt ℝ S (x 2))
    {i : Fin 5} (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hi2 : i ≠ 2) {mᵢ mⱼ : ℝ}
    (hfdΦ : fderiv ℝ (ngkSeparatedAnsatz ω m₁ m₂ R S) x (Pi.single i 1) =
      Complex.I * (mᵢ : ℂ) * ngkSeparatedAnsatz ω m₁ m₂ R S x)
    {G : (Fin 5 → ℝ) → ℂ} {c : ℝ → ℝ → ℝ}
    (hc : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ c (y 1) (y 2)) x)
    (hev : G =ᶠ[𝓝 x] fun y ↦
      ((c (y 1) (y 2) : ℝ) : ℂ) * (Complex.I * (mⱼ : ℂ)) * ngkSeparatedAnsatz ω m₁ m₂ R S y) :
    ngkCovariantDeriv a c₂ q i G x =
      -((c (x 1) (x 2) : ℝ) : ℂ) * ((mᵢ : ℂ) * (mⱼ : ℂ)) *
        ngkSeparatedAnsatz ω m₁ m₂ R S x := by
  have hc' : DifferentiableAt ℝ
      (fun y : Fin 5 → ℝ ↦ ((c (y 1) (y 2) : ℝ) : ℂ) * (Complex.I * (mⱼ : ℂ))) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hc).mul_const _
  have hfd := fderiv_coeff_mul_separatedAnsatz hR hS i hi1 hi2
    (c := fun r θ ↦ ((c r θ : ℝ) : ℂ) * (Complex.I * (mⱼ : ℂ))) hc' hev
  rw [ngkCovariantDeriv_def, hfd, hfdΦ, ngkPotentialVec_of_ne _ _ _ hi0,
    Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  calc ((c (x 1) (x 2) : ℝ) : ℂ) * (Complex.I * (mⱼ : ℂ)) *
        (Complex.I * (mᵢ : ℂ) * ngkSeparatedAnsatz ω m₁ m₂ R S x)
      = ((c (x 1) (x 2) : ℝ) : ℂ) * ((mᵢ : ℂ) * (mⱼ : ℂ)) *
          ngkSeparatedAnsatz ω m₁ m₂ R S x * (Complex.I * Complex.I) := by ring
    _ = -((c (x 1) (x 2) : ℝ) : ℂ) * ((mᵢ : ℂ) * (mⱼ : ℂ)) *
          ngkSeparatedAnsatz ω m₁ m₂ R S x := by rw [Complex.I_mul_I]; ring

/-- **Master separation identity**: on `ngkDomain`, for any twice-differentiable `R` on `(0, ∞)`
and `S` on `ℝ`, `ngkKleinGordonOp` on `ngkSeparatedAnsatz` decomposes into the sum of the
radial and angular differential operators. -/
theorem ngkKleinGordonOp_separatedAnsatz {a c₂ q μ ω m₁ m₂ : ℝ} (ha : 0 < a) (hc₂ : 0 ≤ c₂)
    {R S : ℝ → ℂ}
    (hR : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r)
    (hS : ∀ θ : ℝ, DifferentiableAt ℝ S θ ∧ DifferentiableAt ℝ (deriv S) θ)
    {x : Fin 5 → ℝ} (hx : x ∈ ngkDomain) :
    ngkKleinGordonOp a c₂ q μ (ngkSeparatedAnsatz ω m₁ m₂ R S) x =
      ngkPhaseFactor ω m₁ m₂ x /
          ((x 1 * ngkH a c₂ (x 1) * Real.sqrt (a ^ 2 + x 1 ^ 2) : ℝ) : ℂ) *
        (S (x 2) * (((a ^ 2 + x 1 ^ 2 : ℝ) : ℂ) * deriv (deriv R) (x 1) +
            (x 1 : ℂ) * deriv R (x 1) +
            (ngkRadialPotential a c₂ q μ ω m₁ m₂ (x 1) : ℂ) * R (x 1)) +
          R (x 1) * (deriv (deriv S) (x 2) -
            ((a ^ 2 * (m₁ * Real.cos (x 2) + m₂ * Real.sin (x 2)) ^ 2 : ℝ) : ℂ) * S (x 2))) := by
  have hr : 0 < x 1 := mem_ngkDomain_iff x |>.mp hx
  have hH_ne : ngkH a c₂ (x 1) ≠ 0 := ngkH_ne_zero ha.le hc₂ hr.le
  have har_pos : 0 < a ^ 2 + x 1 ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (a ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr har_pos).ne'
  have hH_c : (ngkH a c₂ (x 1) : ℂ) ≠ 0 := by exact_mod_cast hH_ne
  let Φ := ngkSeparatedAnsatz ω m₁ m₂ R S; let E := ngkPhaseFactor ω m₁ m₂
  let G : Fin 5 → Fin 5 → (Fin 5 → ℝ) → ℂ := fun i j y ↦
    (ngkVolumeDensity a c₂ y : ℂ) * (ngkInvMetricMatrix a c₂ y i j : ℂ) *
      ngkCovariantDeriv a c₂ q j Φ y
  have hzero : ∀ i j : Fin 5, ¬ (i = 0 ∧ j = 0) → ¬ (i = 1 ∧ j = 1) → ¬ (i = 2 ∧ j = 2) →
      ¬ (i = 3 ∧ j = 3) → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) → ¬ (i = 4 ∧ j = 4) →
      ngkCovariantDeriv a c₂ q i (G i j) x = 0 := fun i j h00 h11 h22 h33 h34 h43 h44 ↦ by
    have hG0 : G i j = fun _ ↦ (0 : ℂ) := by
      ext y; fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd ⟨rfl, rfl⟩ h00 | exact absurd ⟨rfl, rfl⟩ h11 | exact absurd ⟨rfl, rfl⟩ h22
        | exact absurd ⟨rfl, rfl⟩ h33 | exact absurd ⟨rfl, rfl⟩ h34 | exact absurd ⟨rfl, rfl⟩ h43
        | exact absurd ⟨rfl, rfl⟩ h44 | simp [G, ngkInvMetricMatrix_def]
    rw [hG0]; simp [ngkCovariantDeriv_def]
  have hU_nhds : ∀ᶠ y in 𝓝 x, y ∈ ngkDomain := ngkDomain.isOpen.mem_nhds hx
  have hx1_d := differentiableAt_proj_real 1 x
  have hsq_d : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ Real.sqrt (a ^ 2 + y 1 ^ 2)) x :=
    ((hx1_d.pow 2).const_add (a ^ 2)).sqrt har_pos.ne'
  have hT00 : ngkCovariantDeriv a c₂ q 0 (G 0 0) x =
      ((x 1 * ngkH a c₂ (x 1) *
          (Real.sqrt 6 * q * ngkH a c₂ (x 1) * ω + ngkH a c₂ (x 1) ^ 2 * ω ^ 2 +
            (3 / 2 : ℝ) * q ^ 2) : ℝ) : ℂ) * Φ x := by
    let c₀ : ℝ → ℝ → ℂ := fun r _ ↦
      Complex.I * ((r * ngkH a c₂ r ^ 2 * (ngkH a c₂ r * ω + Real.sqrt (3 / 2) * q) : ℝ) : ℂ)
    have hev : G 0 0 =ᶠ[𝓝 x] fun y ↦ c₀ (y 1) (y 2) * Φ y := by
      filter_upwards [hU_nhds] with y hy
      have hyr : 0 < y 1 := mem_ngkDomain_iff y |>.mp hy
      dsimp only [G, c₀]
      rw [← Complex.ofReal_mul, (ngkDensity_mul_invMetric_on ha hc₂ hy).1,
        (ngkCovariantDeriv_separatedAnsatz a c₂ q ω m₁ m₂ (hR (y 1) hyr).1 (hS (y 2)).1).1,
        ngkGaugePotential_def]
      push_cast; field_simp [ngkH_ne_zero ha.le hc₂ hyr.le]; ring
    have hc₀_d : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ c₀ (y 1) (y 2)) x := by
      have hyH : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ ngkH a c₂ (y 1)) x :=
        (contDiff_ngkH a c₂).differentiable (by norm_num) x
      exact (differentiableAt_const Complex.I).mul (Complex.ofRealCLM.differentiableAt.comp x
        ((hx1_d.mul (hyH.pow 2)).mul ((hyH.mul_const ω).add_const _)))
    have hfd := fderiv_coeff_mul_separatedAnsatz (hR (x 1) hr).1 (hS (x 2)).1
      0 (by decide) (by decide) hc₀_d hev
    have hfdΦ : fderiv ℝ Φ x (Pi.single 0 1) = -Complex.I * (ω : ℂ) * Φ x := by
      have h0 := (ngkCovariantDeriv_separatedAnsatz a c₂ q ω m₁ m₂ (hR (x 1) hr).1 (hS (x 2)).1).1
      rw [ngkCovariantDeriv_def, ngkPotentialVec_zero] at h0; linear_combination h0
    have hsq6 : (Real.sqrt (3 / 2) * 2 : ℂ) = (Real.sqrt 6 : ℂ) := by
      exact_mod_cast (show Real.sqrt (3 / 2) * 2 = Real.sqrt 6 from by
        rw [show Real.sqrt 6 = Real.sqrt (3 / 2 * 2 ^ 2) from by congr 1; norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
    have hsq32 : (Real.sqrt (3 / 2) : ℂ) ^ 2 = (3 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
    rw [ngkCovariantDeriv_def, hfd, hfdΦ, hev.eq_of_nhds, ngkPotentialVec_zero,
      ngkGaugePotential_def]
    dsimp only [c₀]; push_cast; field_simp [hH_c]; ring_nf
    rw [Complex.I_sq, hsq32, ← hsq6]; ring
  have hT11 : ngkCovariantDeriv a c₂ q 1 (G 1 1) x =
      (Real.sqrt (a ^ 2 + x 1 ^ 2) : ℂ) * E x * deriv (deriv R) (x 1) * S (x 2) +
      ((x 1 / Real.sqrt (a ^ 2 + x 1 ^ 2) : ℝ) : ℂ) * E x * deriv R (x 1) * S (x 2) := by
    let g11 : (Fin 5 → ℝ) → ℂ := fun y ↦
      (Real.sqrt (a ^ 2 + y 1 ^ 2) : ℂ) * E y * deriv R (y 1) * S (y 2)
    have hev : G 1 1 =ᶠ[𝓝 x] g11 := by
      filter_upwards [hU_nhds] with y hy
      have hyr : 0 < y 1 := mem_ngkDomain_iff y |>.mp hy
      dsimp only [G, g11, E]
      rw [← Complex.ofReal_mul, (ngkDensity_mul_invMetric_on ha hc₂ hy).2.1,
        (ngkCovariantDeriv_separatedAnsatz a c₂ q ω m₁ m₂ (hR (y 1) hyr).1 (hS (y 2)).1).2.1]
      ring
    have hg11_d : DifferentiableAt ℝ g11 x :=
      (((Complex.ofRealCLM.differentiableAt.comp x hsq_d).mul
        (ngkPhaseFactor_differentiableAt ω m₁ m₂ x)).mul
        (diff_comp_proj 1 (hR (x 1) hr).2)).mul (diff_comp_proj 2 (hS (x 2)).1)
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (a ^ 2 + t ^ 2) : ℂ))
        ((x 1 / Real.sqrt (a ^ 2 + x 1 ^ 2) : ℝ) : ℂ) (x 1) :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x 1)
        ((((hasDerivAt_pow 2 (x 1)).const_add (a ^ 2)).sqrt har_pos.ne').congr_deriv
          (by rw [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
                mul_div_mul_left _ _ two_ne_zero]; rfl))
    have hd_g11 : HasDerivAt (fun t : ℝ ↦ g11 (Function.update x 1 t))
        ((Real.sqrt (a ^ 2 + x 1 ^ 2) : ℂ) * E x * deriv (deriv R) (x 1) * S (x 2) +
          ((x 1 / Real.sqrt (a ^ 2 + x 1 ^ 2) : ℝ) : ℂ) * E x * deriv R (x 1) * S (x 2))
        (x 1) := by
      rw [show (fun t : ℝ ↦ g11 (Function.update x 1 t)) =
          fun t : ℝ ↦ ((Real.sqrt (a ^ 2 + t ^ 2) : ℂ) * deriv R t) * (E x * S (x 2)) by
        ext t; simp [g11, E, ngkPhaseFactor_def]; ring]
      exact ((hd_sq.mul (hR (x 1) hr).2.hasDerivAt).mul_const _).congr_deriv (by ring)
    simp [ngkCovariantDeriv_def, fderiv_pi_single_eq_of_hasDerivAt
      (hg11_d.congr_of_eventuallyEq hev)
      (hd_g11.congr_of_eventuallyEq (tendsto_update.eventually hev))]
  have hT22 : ngkCovariantDeriv a c₂ q 2 (G 2 2) x =
      ((Real.sqrt (a ^ 2 + x 1 ^ 2))⁻¹ : ℂ) * E x * R (x 1) * deriv (deriv S) (x 2) := by
    let g22 : (Fin 5 → ℝ) → ℂ := fun y ↦
      (Real.sqrt (a ^ 2 + y 1 ^ 2) : ℂ)⁻¹ * E y * R (y 1) * deriv S (y 2)
    have hev : G 2 2 =ᶠ[𝓝 x] g22 := by
      filter_upwards [hU_nhds] with y hy
      have hyr : 0 < y 1 := mem_ngkDomain_iff y |>.mp hy
      dsimp only [G, g22, E]
      rw [← Complex.ofReal_mul, (ngkDensity_mul_invMetric_on ha hc₂ hy).2.2.1,
        (ngkCovariantDeriv_separatedAnsatz a c₂ q ω m₁ m₂ (hR (y 1) hyr).1 (hS (y 2)).1).2.2.1]
      push_cast; ring
    have hc_inv :
        DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ (Real.sqrt (a ^ 2 + y 1 ^ 2) : ℂ)⁻¹) x :=
      (Complex.ofRealCLM.differentiableAt.comp x hsq_d).inv
        (by simpa [Function.comp_def] using hsqrt_ne)
    have hg22_d : DifferentiableAt ℝ g22 x :=
      ((hc_inv.mul (ngkPhaseFactor_differentiableAt ω m₁ m₂ x)).mul
        (diff_comp_proj 1 (hR (x 1) hr).1)).mul (diff_comp_proj 2 (hS (x 2)).2)
    have hd_g22 : HasDerivAt (fun t : ℝ ↦ g22 (Function.update x 2 t))
        ((Real.sqrt (a ^ 2 + x 1 ^ 2) : ℂ)⁻¹ * E x * R (x 1) * deriv (deriv S) (x 2)) (x 2) := by
      rw [show (fun t : ℝ ↦ g22 (Function.update x 2 t)) =
          fun t : ℝ ↦ ((Real.sqrt (a ^ 2 + x 1 ^ 2) : ℂ)⁻¹ * E x * R (x 1)) * deriv S t by
        ext t; simp [g22, E, ngkPhaseFactor_def]]
      exact (hS (x 2)).2.hasDerivAt.const_mul _
    simpa [ngkCovariantDeriv_def, Complex.ofReal_inv] using fderiv_pi_single_eq_of_hasDerivAt
      (hg22_d.congr_of_eventuallyEq hev)
      (hd_g22.congr_of_eventuallyEq (tendsto_update.eventually hev))
  have hcovx := ngkCovariantDeriv_separatedAnsatz a c₂ q ω m₁ m₂ (hR (x 1) hr).1 (hS (x 2)).1
  have hfd3 : fderiv ℝ Φ x (Pi.single 3 1) = Complex.I * (m₁ : ℂ) * Φ x := by
    simpa [ngkCovariantDeriv_def] using hcovx.2.2.2.1
  have hfd4 : fderiv ℝ Φ x (Pi.single 4 1) = Complex.I * (m₂ : ℂ) * Φ x := by
    simpa [ngkCovariantDeriv_def] using hcovx.2.2.2.2
  have hsp : ∀ {i j : Fin 5} {mᵢ mⱼ : ℝ} (c : ℝ → ℝ → ℝ), i ≠ 0 → i ≠ 1 → i ≠ 2 →
      fderiv ℝ Φ x (Pi.single i 1) = Complex.I * (mᵢ : ℂ) * Φ x →
      DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ c (y 1) (y 2)) x →
      (∀ y ∈ ngkDomain, ngkVolumeDensity a c₂ y * ngkInvMetricMatrix a c₂ y i j =
        c (y 1) (y 2)) →
      (∀ y : Fin 5 → ℝ, DifferentiableAt ℝ R (y 1) → DifferentiableAt ℝ S (y 2) →
        ngkCovariantDeriv a c₂ q j Φ y = Complex.I * (mⱼ : ℂ) * Φ y) →
      ngkCovariantDeriv a c₂ q i (G i j) x =
        -((c (x 1) (x 2) : ℝ) : ℂ) * ((mᵢ : ℂ) * (mⱼ : ℂ)) * Φ x :=
    fun c hi0 hi1 hi2 hfdᵢ hc hm hj ↦
      ngkCovariantDeriv_spatial_term (hR (x 1) hr).1 (hS (x 2)).1 hi0 hi1 hi2 hfdᵢ hc (by
        filter_upwards [hU_nhds] with y hy
        have hyr : 0 < y 1 := mem_ngkDomain_iff y |>.mp hy
        dsimp only [G]; rw [← Complex.ofReal_mul, hm y hy, hj y (hR (y 1) hyr).1 (hS (y 2)).1]
        ring)
  let c33 : ℝ → ℝ → ℝ := fun r θ ↦ (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) / Real.sqrt (a ^ 2 + r ^ 2)
  let c34 : ℝ → ℝ → ℝ := fun r θ ↦ (a ^ 2 * Real.sin θ * Real.cos θ) / Real.sqrt (a ^ 2 + r ^ 2)
  let c44 : ℝ → ℝ → ℝ := fun r θ ↦ (r ^ 2 + a ^ 2 * Real.sin θ ^ 2) / Real.sqrt (a ^ 2 + r ^ 2)
  have hc34 : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ c34 (y 1) (y 2)) x := by
    dsimp only [c34]; fun_prop (disch := exact hsqrt_ne)
  have hm1 : ∀ y : Fin 5 → ℝ, DifferentiableAt ℝ R (y 1) → DifferentiableAt ℝ S (y 2) →
      ngkCovariantDeriv a c₂ q 3 Φ y = Complex.I * (m₁ : ℂ) * Φ y :=
    fun _ h1 h2 ↦ (ngkCovariantDeriv_separatedAnsatz a c₂ q ω m₁ m₂ h1 h2).2.2.2.1
  have hm2 : ∀ y : Fin 5 → ℝ, DifferentiableAt ℝ R (y 1) → DifferentiableAt ℝ S (y 2) →
      ngkCovariantDeriv a c₂ q 4 Φ y = Complex.I * (m₂ : ℂ) * Φ y :=
    fun _ h1 h2 ↦ (ngkCovariantDeriv_separatedAnsatz a c₂ q ω m₁ m₂ h1 h2).2.2.2.2
  have hT33 := hsp c33 (by decide) (by decide) (by decide) hfd3
    (by dsimp only [c33]; fun_prop (disch := exact hsqrt_ne))
    (fun _ hy ↦ (ngkDensity_mul_invMetric_on ha hc₂ hy).2.2.2.1) hm1
  have hT34 := hsp c34 (by decide) (by decide) (by decide) hfd3 hc34
    (fun _ hy ↦ (ngkDensity_mul_invMetric_on ha hc₂ hy).2.2.2.2.1) hm2
  have hT43 := hsp c34 (by decide) (by decide) (by decide) hfd4 hc34
    (fun _ hy ↦ (ngkDensity_mul_invMetric_on ha hc₂ hy).2.2.2.2.2.1) hm1
  have hT44 := hsp c44 (by decide) (by decide) (by decide) hfd4
    (by dsimp only [c44]; fun_prop (disch := exact hsqrt_ne))
    (fun _ hy ↦ (ngkDensity_mul_invMetric_on ha hc₂ hy).2.2.2.2.2.2) hm2
  rw [ngkKleinGordonOp_def]
  change ((ngkVolumeDensity a c₂ x : ℂ))⁻¹ *
      (∑ i : Fin 5, ∑ j : Fin 5, ngkCovariantDeriv a c₂ q i (G i j) x) - ((μ ^ 2 : ℝ) : ℂ) * Φ x = _
  rw [sum_five_block32 _ hzero, hT00, hT11, hT22, hT33, hT34, hT43, hT44]
  have hsqrt_sq : (Real.sqrt (a ^ 2 + x 1 ^ 2) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt har_pos.le
  have hsqrt_c : (Real.sqrt (a ^ 2 + x 1 ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
  have hx1_c : (x 1 : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  dsimp only [c33, c34, c44]
  rw [ngkVolumeDensity_def, ngkRadialPotential_def, show Φ x = E x * R (x 1) * S (x 2) from rfl]
  push_cast; field_simp [hsqrt_c, hx1_c, hH_c]; rw [hsqrt_sq]; ring

/-- **Forward separation theorem**: if `R` solves the radial NGK ODE on `(0, ∞)` and `S` solves
the angular NGK ODE on `ℝ` with the same separation constant `lam`, then
`ngkSeparatedAnsatz ω m₁ m₂ R S` solves the five-dimensional gauge-covariant Klein–Gordon
equation everywhere on `ngkDomain`. -/
theorem ngkKleinGordonOp_separatedAnsatz_eq_zero {a c₂ q μ ω m₁ m₂ : ℝ} (ha : 0 < a)
    (hc₂ : 0 ≤ c₂) {lam : ℂ} {R S : ℝ → ℂ}
    (hR : IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ lam R (Set.Ioi 0))
    (hS : IsNGKAngularODESolOn a m₁ m₂ lam S Set.univ)
    {x : Fin 5 → ℝ} (hx : x ∈ ngkDomain) :
    ngkKleinGordonOp a c₂ q μ (ngkSeparatedAnsatz ω m₁ m₂ R S) x = 0 := by
  have hr : 0 < x 1 := mem_ngkDomain_iff x |>.mp hx
  rw [ngkKleinGordonOp_separatedAnsatz ha hc₂ (fun r hr' ↦ ⟨(hR r hr').1, (hR r hr').2.1⟩)
    (fun θ ↦ ⟨(hS θ (Set.mem_univ θ)).1, (hS θ (Set.mem_univ θ)).2.1⟩) hx]
  have har_c : (a : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : a ^ 2 + x 1 ^ 2 ≠ 0)
  have hR_mul : ((a ^ 2 + x 1 ^ 2 : ℝ) : ℂ) * deriv (deriv R) (x 1) +
      (x 1 : ℂ) * deriv R (x 1) +
      (ngkRadialPotential a c₂ q μ ω m₁ m₂ (x 1) : ℂ) * R (x 1) = lam * R (x 1) := by
    have hmul := congrArg (((a ^ 2 + x 1 ^ 2 : ℝ) : ℂ) * ·) (hR (x 1) hr).2.2
    push_cast at hmul ⊢; simp only [mul_zero] at hmul; field_simp [har_c] at hmul
    linear_combination hmul
  have hS_mul : deriv (deriv S) (x 2) -
      ((a ^ 2 * (m₁ * Real.cos (x 2) + m₂ * Real.sin (x 2)) ^ 2 : ℝ) : ℂ) * S (x 2) =
      -lam * S (x 2) := by linear_combination (hS (x 2) (Set.mem_univ (x 2))).2.2
  rw [hR_mul, hS_mul]; ring

/-- **Converse separation theorem**: if a separated ansatz `Φ = ngkSeparatedAnsatz ω m₁ m₂ R S`
with `R` twice-differentiable on `(0, ∞)`, `S` twice-differentiable on `ℝ`, `R r₀ ≠ 0` at some
`r₀ > 0`, and `S θ₀ ≠ 0` at some `θ₀` satisfies the Klein–Gordon equation everywhere on
`ngkDomain`, then there exists a separation constant `lam : ℂ` such that `R` solves
`IsNGKRadialODESolOn` on `(0, ∞)` and `S` solves `IsNGKAngularODESolOn` on `ℝ`. -/
theorem isNGKRadialODESolOn_and_angular_of_kleinGordon {a c₂ q μ ω m₁ m₂ : ℝ} (ha : 0 < a)
    (hc₂ : 0 ≤ c₂) {R S : ℝ → ℂ}
    (hR : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r)
    (hS : ∀ θ : ℝ, DifferentiableAt ℝ S θ ∧ DifferentiableAt ℝ (deriv S) θ)
    (hKG : ∀ x ∈ ngkDomain, ngkKleinGordonOp a c₂ q μ (ngkSeparatedAnsatz ω m₁ m₂ R S) x = 0)
    {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) (hRr₀ : R r₀ ≠ 0) (hSθ₀ : S θ₀ ≠ 0) :
    ∃ lam : ℂ,
      IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ lam R (Set.Ioi 0) ∧
      IsNGKAngularODESolOn a m₁ m₂ lam S Set.univ := by
  let Lr : ℝ → ℂ := fun r ↦ ((a ^ 2 + r ^ 2 : ℝ) : ℂ) * deriv (deriv R) r +
    (r : ℂ) * deriv R r + (ngkRadialPotential a c₂ q μ ω m₁ m₂ r : ℂ) * R r
  let Lθ : ℝ → ℂ := fun θ ↦
    deriv (deriv S) θ - ((a ^ 2 * (m₁ * Real.cos θ + m₂ * Real.sin θ) ^ 2 : ℝ) : ℂ) * S θ
  have hsep : ∀ r ∈ Set.Ioi (0 : ℝ), ∀ θ : ℝ, S θ * Lr r + R r * Lθ θ = 0 := fun r hr θ ↦ by
    let x : Fin 5 → ℝ := ![0, r, θ, 0, 0]
    have hx : x ∈ ngkDomain := by simpa [mem_ngkDomain_iff, x] using hr
    have h0 := hKG x hx; rw [ngkKleinGordonOp_separatedAnsatz ha hc₂ hR hS hx] at h0
    have hphase_ne : ngkPhaseFactor ω m₁ m₂ x ≠ 0 := by
      rw [ngkPhaseFactor_def]
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (Complex.exp_ne_zero _)
    have hden_ne : ((x 1 * ngkH a c₂ (x 1) * Real.sqrt (a ^ 2 + x 1 ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (mul_pos hr (ngkH_pos ha.le hc₂ hr.le))
        (Real.sqrt_pos.mpr (by positivity))).ne'
    exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero hphase_ne hden_ne)
  let lam : ℂ := Lr r₀ / R r₀
  refine ⟨lam, fun r hr ↦ ⟨(hR r hr).1, (hR r hr).2, ?_⟩, fun θ _ ↦ ⟨(hS θ).1, (hS θ).2, ?_⟩⟩
  · have har_c : (a : ℂ) ^ 2 + (r : ℂ) ^ 2 ≠ 0 :=
      by exact_mod_cast (by positivity : a ^ 2 + r ^ 2 ≠ 0)
    have hLθ0 : Lθ θ₀ = -lam * S θ₀ := by
      dsimp only [lam]; field_simp [hRr₀]; linear_combination hsep r₀ hr₀ θ₀
    have h1 := hsep r hr θ₀; rw [hLθ0] at h1
    have hLr_eq : Lr r = lam * R r := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination h1)).resolve_left hSθ₀)
    dsimp only [Lr] at hLr_eq; push_cast at hLr_eq ⊢; field_simp [har_c]; linear_combination hLr_eq
  · have hLr0 : Lr r₀ = lam * R r₀ := by dsimp only [lam]; field_simp [hRr₀]
    have hR_mul : R r₀ * (Lθ θ + lam * S θ) = 0 := by
      have h0 := hsep r₀ hr₀ θ; rw [hLr0] at h0; linear_combination h0
    have hLθ_eq : Lθ θ = -lam * S θ :=
      by linear_combination (mul_eq_zero.mp hR_mul).resolve_left hRr₀
    dsimp only [Lθ] at hLθ_eq; linear_combination hLθ_eq

/-- Real-valued specialization of the converse separation theorem: when `R, S : ℝ → ℝ` are
real-valued, the separation constant is real (`lam : ℝ`). -/
theorem isNGKRadialODESolOn_and_angular_of_kleinGordon_real {a c₂ q μ ω m₁ m₂ : ℝ} (ha : 0 < a)
    (hc₂ : 0 ≤ c₂) {R S : ℝ → ℝ}
    (hR : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r)
    (hS : ∀ θ : ℝ, DifferentiableAt ℝ S θ ∧ DifferentiableAt ℝ (deriv S) θ)
    (hKG : ∀ x ∈ ngkDomain,
      ngkKleinGordonOp a c₂ q μ (ngkSeparatedAnsatz ω m₁ m₂ (fun r ↦ (R r : ℂ))
        (fun θ ↦ (S θ : ℂ))) x = 0)
    {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) (hRr₀ : R r₀ ≠ 0) (hSθ₀ : S θ₀ ≠ 0) :
    ∃ lam : ℝ,
      IsNGKRadialODESolOn a c₂ q μ ω m₁ m₂ (lam : ℂ) (fun r ↦ (R r : ℂ)) (Set.Ioi 0) ∧
      IsNGKAngularODESolOn a m₁ m₂ (lam : ℂ) (fun θ ↦ (S θ : ℂ)) Set.univ := by
  have hlift : ∀ (f : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ f t → DifferentiableAt ℝ (deriv f) t →
      DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) t ∧
        DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (f s : ℂ))) t := fun f t h1 h2 ↦ by
    rw [show deriv (fun s : ℝ ↦ (f s : ℂ)) = fun s ↦ ((deriv f s : ℝ) : ℂ) from
      funext (deriv_ofReal_comp f)]
    exact ⟨(differentiableAt_ofReal_comp_iff f t).mpr h1,
      (differentiableAt_ofReal_comp_iff (deriv f) t).mpr h2⟩
  obtain ⟨lamC, hRad, hAng⟩ := isNGKRadialODESolOn_and_angular_of_kleinGordon ha hc₂
    (fun r hr ↦ hlift R r (hR r hr).1 (hR r hr).2) (fun θ ↦ hlift S θ (hS θ).1 (hS θ).2)
    hKG hr₀ (Complex.ofReal_ne_zero.mpr hRr₀) (Complex.ofReal_ne_zero.mpr hSθ₀)
  have heqθ := (hAng θ₀ (Set.mem_univ θ₀)).2.2
  rw [show deriv (fun t : ℝ ↦ (S t : ℂ)) = fun t ↦ ((deriv S t : ℝ) : ℂ) from
    funext (deriv_ofReal_comp S), deriv_ofReal_comp] at heqθ
  have him0 := congrArg Complex.im heqθ
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im] at him0
  have him : lamC.im = 0 :=
    (mul_eq_zero.mp (by linarith : lamC.im * S θ₀ = 0)).resolve_right hSθ₀
  have hlam : (lamC.re : ℂ) = lamC := Complex.ext rfl him.symm
  exact ⟨lamC.re, by rwa [hlam], by rwa [hlam]⟩

end KleinGordonSeparation

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness: for `a = 1`, `c₂ = 1 / 2`, and `x = ![0, 1, π / 4, 0, 0]`,
`ngkMetric` is a genuine Lorentzian `(4, 1)` metric on `ngkDomain` with strictly positive `H > 1`,
negative determinant, nonvanishing gauge potential, timelike `e₀`, and spacelike `e₁`. -/
theorem exists_ngkMetric_lorentzian_witness :
    ∃ (x : ngkDomain) (v₀ v₁ : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x),
      TauCeti.Manifold.IsLorentzianMetric 4 (ngkMetric 1 (1 / 2) one_pos (by norm_num)) ∧
      1 < ngkH 1 (1 / 2) ((x : Fin 5 → ℝ) 1) ∧ (ngkMetricMatrix 1 (1 / 2) x).det < 0 ∧
      ngkGaugePotential 1 (1 / 2) ((x : Fin 5 → ℝ) 1) ≠ 0 ∧
      ngkMetric 1 (1 / 2) one_pos (by norm_num) x v₀ v₀ < 0 ∧
      0 < ngkMetric 1 (1 / 2) one_pos (by norm_num) x v₁ v₁ := by
  let x₀ : Fin 5 → ℝ := ![0, 1, Real.pi / 4, 0, 0]
  have hx₀ : x₀ ∈ ngkDomain := by norm_num [mem_ngkDomain_iff, x₀]
  let x : ngkDomain := ⟨x₀, hx₀⟩
  let mkV : (Fin 5 → ℝ) → TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x := fun v ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 5 → ℝ)) x).symm
      ((NormedSpace.fromTangentSpace (x : Fin 5 → ℝ)).symm v)
  let v₀ := mkV (Pi.single 0 1); let v₁ := mkV (Pi.single 1 1)
  have hx1 : (x : Fin 5 → ℝ) 1 = 1 := rfl
  have hH_gt : 1 < ngkH 1 (1 / 2) ((x : Fin 5 → ℝ) 1) := by
    rw [hx1, ngkH_def]; linarith [Real.arsinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 1 / 1)]
  have hH1 : 1 < ngkH 1 (1 / 2) 1 := hx1 ▸ hH_gt
  have hdet : (ngkMetricMatrix 1 (1 / 2) x).det < 0 := by
    rw [ngkMetricMatrix_det one_pos (by norm_num) x.2, hx1]
    linarith [sq_pos_of_pos (by linarith [hH1] : 0 < 1 * ngkH 1 (1 / 2) 1)]
  have hpot : ngkGaugePotential 1 (1 / 2) ((x : Fin 5 → ℝ) 1) ≠ 0 := by
    rw [ngkGaugePotential_def, hx1]
    exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by linarith [hH1])
  have hv_eval : ∀ v : Fin 5 → ℝ, NormedSpace.fromTangentSpace (x : Fin 5 → ℝ)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 5 → ℝ)) x (mkV v)) = v := fun v ↦ by
    dsimp only [mkV]; simp only [ContinuousLinearEquiv.apply_symm_apply]
  have htime : ngkMetric 1 (1 / 2) one_pos (by norm_num) x v₀ v₀ < 0 := by
    rw [ngkMetric_apply, hv_eval, ngkMetricMatrix_quadraticForm]
    simp only [Pi.single_apply, one_ne_zero, ↓reduceIte]; norm_num [hx1]
    exact pow_pos (by linarith [hH1]) 2
  have hspace : 0 < ngkMetric 1 (1 / 2) one_pos (by norm_num) x v₁ v₁ := by
    rw [ngkMetric_apply, hv_eval, ngkMetricMatrix_quadraticForm]
    simp only [Pi.single_apply, zero_ne_one, ↓reduceIte]; norm_num [hx1]
    exact ngkMetricFactor_pos zero_le_one (by norm_num) one_pos
  exact ⟨x, v₀, v₁, isLorentzianMetric_ngkMetric 1 (1 / 2) one_pos (by norm_num),
    hH_gt, hdet, hpot, htime, hspace⟩

end Witness

end Papers.arxiv_2405_16986

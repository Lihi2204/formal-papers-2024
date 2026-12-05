module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v1), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_16513.ModifiedGravityExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Krššák–Pereira Boosted Spherical Tetrad (Section 4.4.3)

This module formalizes Example 3 (Section 4.4.3) of Blixt, Jiménez Cano, and Wojnar,
*Foliation-generating observers under Lorentz transformations* (`arXiv:2408.16513v1`), covering the
spherically symmetric diagonal metric `ds² = -A(r) dt² + B(r) dr² + r² dΩ²`, its diagonal static
observer, the boosted Krššák–Pereira orthonormal tetrad and dual cotetrad, exact geodesic and
vorticity-free kinematics of the boosted observer, orthogonal spatial foliation, pure Lorentz
rotation invariance, a non-vacuous Schwarzschild witness with nonvanishing expansion and shear, and
the erratum counterexample for the printed cotetrad in Eq. (681) under standard Lean axioms.

## Main declarations

* `krssakDiag`, `krssakMetric`, `isLorentzianMetric_krssakMetric`, `krssakStaticVec`,
  `krssakStaticObs`, `krssakStaticObs_coords`: diagonal spherical metric and static observer.
* `krssakTetradVec`, `krssakTetrad`, `krssakCotetradMatrix`, `krssakTetrad_cotetrad_basis`:
  Krššák–Pereira boosted orthonormal tetrad and its exact dual cotetrad matrix.
* `krssakPrintedCotetradMatrix`, `krssakPrintedCotetrad_not_dual`: counterexample showing that Eq.
  (681) transposes the `(0, 1)` and `(1, 0)` off-diagonal entries relative to Eq. (690) and
  `krssakMetric`.
* `krssakBoostedObs`, `krssakBoostedObs_coords`, `krssakBoostedObs_covDeriv_symm`,
  `krssakBoostedObs_accel`, `krssakBoostedObs_vorticity`, `krssakBoostedObs_isDistFoliation`,
  `krssakBoostedObs_isInvolutiveDistribution`,
  `krssakSchwarzschild_expansion_ne_zero_and_shear_ne_zero`,
  `krssakPureRotation_preserves_foliation`: kinematics, foliation proof, Schwarzschild expansion and
  shear witness, and pure-rotation invariance.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v1`), Section 4.4.3 (Example 3,
  lines 669–703, Eqs. (673), (677), (681), (690), (700), lines 702–703):
  `krssakMetric`, `krssakStaticObs`, `krssakTetrad`, `krssakCotetradMatrix`,
  `krssakBoostedObs_accel`, `krssakBoostedObs_vorticity`, `krssakBoostedObs_isDistFoliation`,
  `krssakSchwarzschild_expansion_ne_zero_and_shear_ne_zero`,
  `krssakPureRotation_preserves_foliation`.

## Formalization notes

* Section 4.4.3, Eq. (681) (`arXiv:2408.16513v1`): the upper-left `2 × 2` block of the printed
  inverse tetrad `\tilde{E}^A_μ` is transposed relative to the dual of the boosted tetrad
  `\tilde{e}_A^μ` in Eq. (690) and the metric `ds² = -A(r) dt² + B(r) dr² + r² dΩ²` in Eq. (673):
  the `(0, 1)` entry of the dual cotetrad is `-√(B / A) √(1 - A)` and the `(1, 0)` entry is
  `-√(1 - A)` (`krssakCotetradMatrix`, `krssakTetrad_cotetrad_basis`), whereas Eq. (681) prints
  `-√(1 - A)` at `(0, 1)` and `-√(B / A) √(1 - A)` at `(1, 0)`. A concrete Schwarzschild-profile
  counterexample at `r = 4, θ = π / 2` (`A = 1 / 2`, `B = 2`) is proved in
  `krssakPrintedCotetrad_not_dual`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### Internal Smoothness and Chart Helpers -/

private theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private theorem contDiffOn_sqrt_of_pos {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {s : Set α} {f : α → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hpos : ∀ x ∈ s, 0 < f x) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt (f x)) s := fun x hx ↦
  ((Real.contDiffAt_sqrt (hpos x hx).ne').contDiffWithinAt).comp x (hf x hx) (mapsTo_univ _ _)

private theorem partialDeriv_r_of_eq {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {f : (Fin 4 → ℝ) → ℝ} {φ : ℝ → ℝ} {x : U} {d : ℝ}
    (hev : f =ᶠ[𝓝 x.1] fun y ↦ φ (y 1)) (hd : HasDerivAt φ d (x.1 1)) (μ : Fin 4) :
    partialDeriv f μ x.1 = if μ = 1 then d else 0 := by
  rw [partialDeriv_congr_of_eventuallyEq hev, partialDeriv_comp_proj hd.differentiableAt, hd.deriv]
  simp [eq_comm]

private theorem minkowskiDiag_three (A : Fin 4) :
    minkowskiDiag 3 A = if A = 0 then -1 else 1 := by
  fin_cases A
  · exact minkowskiDiag_zero 3
  · exact minkowskiDiag_succ 3 0
  · exact minkowskiDiag_succ 3 1
  · exact minkowskiDiag_succ 3 2

private theorem minkowskiMatrix4_apply (i j : Fin 4) :
    minkowskiMatrix4 i j = if i = j then if i = 0 then -1 else 1 else 0 := by
  rw [← minkowskiEta_three_eq, minkowskiEta_apply, minkowskiDiag_three]

private theorem contDiffOn_radial {I_r : Set ℝ} {hI : IsOpen I_r} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I_r) :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 1)) (nashedChartDomain I_r hI) :=
  hf.comp (contDiff_coord 1).contDiffOn fun _ hx ↦ (mem_nashedChartDomain.mp hx).1

private theorem chartMetricOfDiag_covDeriv_sub_comm {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) (d : (Fin n → ℝ) → Fin n → ℝ)
    (hd_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ d x i) U) (hd_ne : ∀ x ∈ U, ∀ i, d x i ≠ 0)
    (V : (Fin n → ℝ) → (Fin n → ℝ)) (hV : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ V x i) U)
    (x : U) (ν μ : Fin n) :
    (chartMetricOfDiag U d hd_smooth hd_ne) x
        ((chartMetricOfDiag U d hd_smooth hd_ne).leviCivitaConnection (chartVecSection U V hV) x
          (chartCoordBasis U x ν)) (chartCoordBasis U x μ) -
      (chartMetricOfDiag U d hd_smooth hd_ne) x
        ((chartMetricOfDiag U d hd_smooth hd_ne).leviCivitaConnection (chartVecSection U V hV) x
          (chartCoordBasis U x μ)) (chartCoordBasis U x ν) =
      partialDeriv (fun y ↦ d y μ * V y μ) ν x.1 -
        partialDeriv (fun y ↦ d y ν * V y ν) μ x.1 := by
  have hd (a) := ((hd_smooth a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hVd (a) := ((hV a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  rw [chartMetricOfDiag_covDeriv_basis U d hd_smooth hd_ne V hV x ν μ,
    chartMetricOfDiag_covDeriv_basis U d hd_smooth hd_ne V hV x μ ν,
    partialDeriv_mul (hd μ) (hVd μ), partialDeriv_mul (hd ν) (hVd ν)]
  by_cases hμν : μ = ν
  · subst hμν; simp
  · simp [hμν, Ne.symm hμν]; ring

/-! ### Krššák–Pereira Boosted Spherical Tetrad -/

section KrssakPereira

/-- Diagonal metric components `(-A(r), B(r), r², r² sin² θ)`. -/
def krssakDiag (A B : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-A (x 1), B (x 1), x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

private theorem contDiffOn_krssakDiag {I_r : Set ℝ} {hI : IsOpen I_r} {A B : ℝ → ℝ}
    (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ krssakDiag A B x i) (nashedChartDomain I_r hI) := by
  have hr := (contDiff_coord 1).contDiffOn (s := (nashedChartDomain I_r hI : Set (Fin 4 → ℝ)))
  have hsθ : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) (nashedChartDomain I_r hI) :=
    (Real.contDiff_sin.comp (contDiff_coord 2)).contDiffOn
  fin_cases i
  · exact (contDiffOn_radial (hI := hI) hA).neg
  · exact contDiffOn_radial (hI := hI) hB
  · exact hr.pow 2
  · exact (hr.pow 2).mul (hsθ.pow 2)

private theorem krssakDiag_ne_zero {I_r : Set ℝ} {hI : IsOpen I_r} (hr_pos : ∀ r ∈ I_r, 0 < r)
    {A B : ℝ → ℝ} (hA_pos : ∀ r ∈ I_r, 0 < A r) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    {x : Fin 4 → ℝ} (hx : x ∈ nashedChartDomain I_r hI) (i : Fin 4) :
    krssakDiag A B x i ≠ 0 := by
  have hxm := mem_nashedChartDomain.mp hx
  fin_cases i
  · exact neg_ne_zero.mpr (hA_pos (x 1) hxm.1).ne'
  · exact (hB_pos (x 1) hxm.1).ne'
  · exact pow_ne_zero 2 (hr_pos (x 1) hxm.1).ne'
  · exact mul_ne_zero (pow_ne_zero 2 (hr_pos (x 1) hxm.1).ne')
      (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hxm.2.1 hxm.2.2).ne')

/-- Spherically symmetric diagonal metric `ds² = -A(r) dt² + B(r) dr² + r² dΩ²` on
`nashedChartDomain I_r hI`. -/
def krssakMetric (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_pos : ∀ r ∈ I_r, 0 < A r) (hB_pos : ∀ r ∈ I_r, 0 < B r) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := nashedChartDomain I_r hI) :=
  chartMetricOfDiag (nashedChartDomain I_r hI) (krssakDiag A B)
    (contDiffOn_krssakDiag hA hB) (fun _ hx i ↦ krssakDiag_ne_zero hr_pos hA_pos hB_pos hx i)

/-- The metric `krssakMetric` has Lorentzian signature `(3, 1)` on `nashedChartDomain I_r hI`. -/
theorem isLorentzianMetric_krssakMetric (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hB : ContDiffOn ℝ ∞ B I_r) (hA_pos : ∀ r ∈ I_r, 0 < A r) (hB_pos : ∀ r ∈ I_r, 0 < B r) :
    IsLorentzianMetric 3 (krssakMetric I_r hI hr_pos A B hA hB hA_pos hB_pos) :=
  isLorentzianMetric_chartMetricOfDiag (nashedChartDomain I_r hI) (krssakDiag A B)
    (contDiffOn_krssakDiag hA hB)
    (fun _ hx ↦ neg_lt_zero.mpr (hA_pos _ (mem_nashedChartDomain.mp hx).1))
    (fun _ hx i ↦ by
      have hxm := mem_nashedChartDomain.mp hx
      fin_cases i
      · exact hB_pos _ hxm.1
      · exact sq_pos_of_pos (hr_pos _ hxm.1)
      · exact mul_pos (sq_pos_of_pos (hr_pos _ hxm.1))
          (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hxm.2.1 hxm.2.2)))

/-- Coordinate components `(1 / √A(r), 0, 0, 0)` of the diagonal static observer. -/
def krssakStaticVec (A : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1 / Real.sqrt (A (x 1)), 0, 0, 0]

private theorem contDiffOn_krssakStaticVec {I_r : Set ℝ} {hI : IsOpen I_r} {A : ℝ → ℝ}
    (hA : ContDiffOn ℝ ∞ A I_r) (hA_pos : ∀ r ∈ I_r, 0 < A r) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ krssakStaticVec A x i) (nashedChartDomain I_r hI) := by
  have hsA : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sqrt (A (x 1)))
      (nashedChartDomain I_r hI) :=
    contDiffOn_sqrt_of_pos (contDiffOn_radial (hI := hI) hA)
      fun _ hx ↦ hA_pos _ (mem_nashedChartDomain.mp hx).1
  fin_cases i
  · exact contDiffOn_const.div hsA
      fun _ hx ↦ (Real.sqrt_pos.mpr (hA_pos _ (mem_nashedChartDomain.mp hx).1)).ne'
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const

/-- The diagonal static observer `u^μ = (1 / √A(r), 0, 0, 0)` on `krssakMetric`. -/
def krssakStaticObs (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_pos : ∀ r ∈ I_r, 0 < A r) (hB_pos : ∀ r ∈ I_r, 0 < B r) :
    ObserverField (krssakMetric I_r hI hr_pos A B hA hB hA_pos hB_pos) where
  toContMDiffSection := chartVecSection (nashedChartDomain I_r hI) (krssakStaticVec A)
    (contDiffOn_krssakStaticVec hA hA_pos)
  norm_sq x := by
    rw [krssakMetric, chartMetricOfDiag_apply, chartTangentEquiv_chartVecSection]
    have hAp := hA_pos (x.1 1) (mem_nashedChartDomain.mp x.2).1
    simp only [Fin.sum_univ_four, krssakDiag, krssakStaticVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    rw [one_div, show -A (x.1 1) * (Real.sqrt (A (x.1 1)))⁻¹ * (Real.sqrt (A (x.1 1)))⁻¹ =
        -A (x.1 1) / Real.sqrt (A (x.1 1)) ^ 2 by ring,
      Real.sq_sqrt hAp.le, neg_div, div_self hAp.ne']

@[simp]
theorem krssakStaticObs_coords (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_pos : ∀ r ∈ I_r, 0 < A r) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    (x : nashedChartDomain I_r hI) :
    chartTangentEquiv (nashedChartDomain I_r hI) x
        (krssakStaticObs I_r hI hr_pos A B hA hB hA_pos hB_pos x) =
      ![1 / Real.sqrt (A (x.1 1)), 0, 0, 0] :=
  chartTangentEquiv_chartVecSection _ _ _ x

/-- Coordinate vectors `\tilde{e}_A^μ` of the Krššák–Pereira boosted spherical tetrad. -/
def krssakTetradVec (A B : ℝ → ℝ) (C : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match C with
  | 0 => ![1 / A (x 1), Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))), 0, 0]
  | 1 => ![Real.sqrt (1 - A (x 1)) / A (x 1), 1 / Real.sqrt (A (x 1) * B (x 1)), 0, 0]
  | 2 => ![0, 0, 1 / x 1, 0]
  | 3 => ![0, 0, 0, 1 / (x 1 * Real.sin (x 2))]

private theorem contDiffOn_krssakTetradVec {I_r : Set ℝ} {hI : IsOpen I_r}
    (hr_pos : ∀ r ∈ I_r, 0 < r) {A B : ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A I_r)
    (hB : ContDiffOn ℝ ∞ B I_r) (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1)
    (hB_pos : ∀ r ∈ I_r, 0 < B r) (C i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ krssakTetradVec A B C x i) (nashedChartDomain I_r hI) := by
  let U : Set (Fin 4 → ℝ) := nashedChartDomain I_r hI
  have hr : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1) U := (contDiff_coord 1).contDiffOn
  have hsθ : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sin (x 2)) U :=
    (Real.contDiff_sin.comp (contDiff_coord 2)).contDiffOn
  have cA := contDiffOn_radial (hI := hI) hA; have cB := contDiffOn_radial (hI := hI) hB
  have c1A : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ 1 - A (x 1)) U := contDiffOn_const.sub cA
  have h1A_pos : ∀ x ∈ U, 0 < 1 - A (x 1) :=
    fun _ hx ↦ sub_pos.mpr (hA_range _ (mem_nashedChartDomain.mp hx).1).2
  have hAB_pos : ∀ x ∈ U, 0 < A (x 1) * B (x 1) :=
    fun _ hx ↦ mul_pos (hA_range _ (mem_nashedChartDomain.mp hx).1).1
      (hB_pos _ (mem_nashedChartDomain.mp hx).1)
  have cs1A := contDiffOn_sqrt_of_pos c1A h1A_pos
  have csAB := contDiffOn_sqrt_of_pos (cA.mul cB) hAB_pos
  have csq := contDiffOn_sqrt_of_pos (c1A.div (cA.mul cB) fun _ hx ↦ (hAB_pos _ hx).ne')
    fun _ hx ↦ div_pos (h1A_pos _ hx) (hAB_pos _ hx)
  fin_cases C <;> fin_cases i <;> simp only [krssakTetradVec] <;>
    first
    | exact contDiffOn_const
    | exact contDiffOn_const.div cA fun _ hx ↦ (hA_range _ (mem_nashedChartDomain.mp hx).1).1.ne'
    | exact csq
    | exact cs1A.div cA fun _ hx ↦ (hA_range _ (mem_nashedChartDomain.mp hx).1).1.ne'
    | exact contDiffOn_const.div csAB fun _ hx ↦ (Real.sqrt_pos.mpr (hAB_pos _ hx)).ne'
    | exact contDiffOn_const.div hr fun _ hx ↦ (hr_pos _ (mem_nashedChartDomain.mp hx).1).ne'
    | exact contDiffOn_const.div (hr.mul hsθ) fun _ hx ↦
        let hxm := mem_nashedChartDomain.mp hx
        mul_ne_zero (hr_pos _ hxm.1).ne' (Real.sin_pos_of_pos_of_lt_pi hxm.2.1 hxm.2.2).ne'

private theorem krssakTetradVec_ortho {I_r : Set ℝ} {hI : IsOpen I_r} (hr_pos : ∀ r ∈ I_r, 0 < r)
    {A B : ℝ → ℝ} (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    {x : Fin 4 → ℝ} (hx : x ∈ nashedChartDomain I_r hI) (C D : Fin 4) :
    ∑ i : Fin 4, krssakDiag A B x i * krssakTetradVec A B C x i * krssakTetradVec A B D x i =
      minkowskiEta 3 C D := by
  have hxm := mem_nashedChartDomain.mp hx
  have hAp := (hA_range (x 1) hxm.1).1; have hAlt := (hA_range (x 1) hxm.1).2
  have hBp := hB_pos (x 1) hxm.1; have hr := hr_pos (x 1) hxm.1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hxm.2.1 hxm.2.2
  have h1A : 0 ≤ 1 - A (x 1) := (sub_pos.mpr hAlt).le
  have hAB : 0 < A (x 1) * B (x 1) := mul_pos hAp hBp
  have hsq1 : Real.sqrt (1 - A (x 1)) ^ 2 = 1 - A (x 1) := Real.sq_sqrt h1A
  have hsq2 : Real.sqrt (A (x 1) * B (x 1)) ^ 2 = A (x 1) * B (x 1) := Real.sq_sqrt hAB.le
  have hsq3 : Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) ^ 2 =
      (1 - A (x 1)) / (A (x 1) * B (x 1)) := Real.sq_sqrt (div_nonneg h1A hAB.le)
  have hratio : Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) / Real.sqrt (A (x 1) * B (x 1)) =
      Real.sqrt (1 - A (x 1)) / (A (x 1) * B (x 1)) := by
    rw [Real.sqrt_div h1A, div_div, ← sq, hsq2]
  rw [minkowskiEta_apply, minkowskiDiag_three]
  rcases (by omega : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, krssakDiag,
      krssakTetradVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add]
  · rw [show -A (x 1) * (1 / A (x 1)) * (1 / A (x 1)) +
        B (x 1) * Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) *
          Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) =
      -(A (x 1))⁻¹ + B (x 1) * Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) ^ 2 by
        field_simp [hAp.ne'], hsq3]
    field_simp [hAp.ne', hBp.ne']; ring
  · rw [show -A (x 1) * (1 / A (x 1)) * (Real.sqrt (1 - A (x 1)) / A (x 1)) +
        B (x 1) * Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) *
          (1 / Real.sqrt (A (x 1) * B (x 1))) =
      -Real.sqrt (1 - A (x 1)) / A (x 1) +
        B (x 1) * (Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) /
          Real.sqrt (A (x 1) * B (x 1))) by field_simp [hAp.ne'], hratio]
    field_simp [hAp.ne', hBp.ne']; ring
  · rw [show -A (x 1) * (Real.sqrt (1 - A (x 1)) / A (x 1)) * (1 / A (x 1)) +
        B (x 1) * (1 / Real.sqrt (A (x 1) * B (x 1))) *
          Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) =
      -Real.sqrt (1 - A (x 1)) / A (x 1) +
        B (x 1) * (Real.sqrt ((1 - A (x 1)) / (A (x 1) * B (x 1))) /
          Real.sqrt (A (x 1) * B (x 1))) by field_simp [hAp.ne'], hratio]
    field_simp [hAp.ne', hBp.ne']; ring
  · rw [show -A (x 1) * (Real.sqrt (1 - A (x 1)) / A (x 1)) *
          (Real.sqrt (1 - A (x 1)) / A (x 1)) +
        B (x 1) * (1 / Real.sqrt (A (x 1) * B (x 1))) * (1 / Real.sqrt (A (x 1) * B (x 1))) =
      -(Real.sqrt (1 - A (x 1)) ^ 2) / A (x 1) +
        B (x 1) / Real.sqrt (A (x 1) * B (x 1)) ^ 2 by field_simp [hAp.ne'], hsq1, hsq2]
    field_simp [hAp.ne', hBp.ne']; ring
  · field_simp [hr.ne']
  · field_simp [hr.ne', hsin.ne']

/-- The Krššák–Pereira boosted orthonormal tetrad on `krssakMetric`. -/
def krssakTetrad (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r) :
    OrthonormalTetrad 3
      (krssakMetric I_r hI hr_pos A B hA hB (fun r hr ↦ (hA_range r hr).1) hB_pos) :=
  OrthonormalTetrad.ofChart _ (krssakTetradVec A B)
    (contDiffOn_krssakTetradVec hr_pos hA hB hA_range hB_pos)
    (fun x C D ↦ by
      rw [krssakMetric, chartMetricOfDiag_apply, chartTangentEquiv_chartVecSection,
        chartTangentEquiv_chartVecSection]
      exact krssakTetradVec_ortho hr_pos hA_range hB_pos x.2 C D)

/-- Corrected dual cotetrad matrix `\tilde{E}^A_μ` of `krssakTetrad`. -/
def krssakCotetradMatrix (A B : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, -Real.sqrt (B (x 1) / A (x 1)) * Real.sqrt (1 - A (x 1)), 0, 0],
      ![-Real.sqrt (1 - A (x 1)), Real.sqrt (B (x 1) / A (x 1)), 0, 0],
      ![0, 0, x 1, 0],
      ![0, 0, 0, x 1 * Real.sin (x 2)]]

/-- Evaluation of the dual cotetrad `(krssakTetrad ...).cotetrad C x` on `chartCoordBasis`
recovers `krssakCotetradMatrix A B x.1 C μ`. -/
theorem krssakTetrad_cotetrad_basis (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    (x : nashedChartDomain I_r hI) (C μ : Fin 4) :
    (krssakTetrad I_r hI hr_pos A B hA hB hA_range hB_pos).cotetrad C x
        (chartCoordBasis (nashedChartDomain I_r hI) x μ) =
      krssakCotetradMatrix A B x.1 C μ := by
  have hxm := mem_nashedChartDomain.mp x.2
  have hAp := (hA_range (x.1 1) hxm.1).1; have hAlt := (hA_range (x.1 1) hxm.1).2
  have hBp := hB_pos (x.1 1) hxm.1; have hr := hr_pos (x.1 1) hxm.1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hxm.2.1 hxm.2.2
  have h1A : 0 ≤ 1 - A (x.1 1) := (sub_pos.mpr hAlt).le
  have hsA := (Real.sqrt_pos.mpr hAp).ne'; have hsB := (Real.sqrt_pos.mpr hBp).ne'
  rw [OrthonormalTetrad.cotetrad_apply, krssakTetrad, OrthonormalTetrad.ofChart_vec_apply,
    krssakMetric, chartMetricOfDiag_apply, chartTangentEquiv_chartVecSection,
    chartTangentEquiv_chartCoordBasis]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, minkowskiDiag_three]
  rcases (by omega : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, krssakDiag, krssakTetradVec,
      krssakCotetradMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_mul, one_mul]
  · field_simp [hAp.ne']
  · rw [Real.sqrt_div h1A, Real.sqrt_mul hAp.le, Real.sqrt_div hBp.le]
    field_simp [hsA, hsB]
    rw [Real.sq_sqrt hBp.le]
  · rw [mul_zero, neg_zero]
  · rw [mul_zero, neg_zero]
  · field_simp [hAp.ne']
  · rw [Real.sqrt_mul hAp.le, Real.sqrt_div hBp.le]
    field_simp [hsA, hsB]
    exact (Real.sq_sqrt hBp.le).symm
  · rw [mul_zero]
  · rw [mul_zero]
  · rw [mul_zero, neg_zero]
  · rw [mul_zero]
  · field_simp [hr.ne']
  · rw [mul_zero]
  · rw [mul_zero, neg_zero]
  · rw [mul_zero]
  · rw [mul_zero]
  · field_simp [hr.ne', hsin.ne']

/-- The printed cotetrad matrix `\tilde{E}^A_μ` swapping the `(0, 1)` and `(1, 0)` off-diagonal
entries relative to `krssakCotetradMatrix`. -/
def krssakPrintedCotetradMatrix (A B : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, -Real.sqrt (1 - A (x 1)), 0, 0],
      ![-Real.sqrt (B (x 1) / A (x 1)) * Real.sqrt (1 - A (x 1)), Real.sqrt (B (x 1) / A (x 1)),
        0, 0],
      ![0, 0, x 1, 0],
      ![0, 0, 0, x 1 * Real.sin (x 2)]]

private theorem krssakSchwSetup :
    let A : ℝ → ℝ := fun r ↦ 1 - 2 / r
    let B : ℝ → ℝ := fun r ↦ (1 - 2 / r)⁻¹
    let I_r : Set ℝ := Set.Ioi 2
    ContDiffOn ℝ ∞ A I_r ∧ ContDiffOn ℝ ∞ B I_r ∧
      (∀ r ∈ I_r, 0 < A r ∧ A r < 1) ∧ (∀ r ∈ I_r, 0 < B r) ∧
      (![0, 4, Real.pi / 2, 0] : Fin 4 → ℝ) ∈ nashedChartDomain I_r isOpen_Ioi := by
  intro A B I_r
  have hr_ne : ∀ r ∈ I_r, r ≠ 0 := fun r hr ↦ by linarith [Set.mem_Ioi.mp hr]
  have hA : ContDiffOn ℝ ∞ A I_r :=
    contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id hr_ne)
  have hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1 := fun r hr ↦ by
    have hr2 : 2 < r := Set.mem_Ioi.mp hr; have hr0 : 0 < r := by linarith
    refine ⟨?_, ?_⟩
    · rw [show A r = (r - 2) / r by dsimp [A]; field_simp [hr0.ne']]
      exact div_pos (by linarith) hr0
    · dsimp [A]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hr0]
  refine ⟨hA, hA.inv fun r hr ↦ (hA_range r hr).1.ne', hA_range,
    fun r hr ↦ inv_pos.mpr (hA_range r hr).1, ?_⟩
  simp only [mem_nashedChartDomain, I_r, Matrix.cons_val_one, Matrix.cons_val,
    Set.mem_Ioi, Set.mem_Ioo]
  refine ⟨by norm_num, by positivity, ?_⟩
  linarith [Real.pi_pos]

/-- Erratum counterexample: on the Schwarzschild exterior profile `A(r) = 1 - 2 / r`,
`B(r) = (1 - 2 / r)⁻¹` on `I_r = Set.Ioi 2` at `x = ![0, 4, π / 2, 0]`,
`krssakPrintedCotetradMatrix` disagrees with the dual cotetrad of `krssakTetrad` at `(0, 1)` and
fails to reconstruct `diag(-A, B, r², r² sin² θ)`. -/
theorem krssakPrintedCotetrad_not_dual :
    let A : ℝ → ℝ := fun r ↦ 1 - 2 / r
    let B : ℝ → ℝ := fun r ↦ (1 - 2 / r)⁻¹
    let I_r : Set ℝ := Set.Ioi 2
    ∃ (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
      (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
      (x : nashedChartDomain I_r isOpen_Ioi),
      krssakPrintedCotetradMatrix A B x.1 0 1 ≠
        (krssakTetrad I_r isOpen_Ioi (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr]) A B hA hB
          hA_range hB_pos).cotetrad 0 x (chartCoordBasis (nashedChartDomain I_r isOpen_Ioi) x 1) ∧
      ((krssakPrintedCotetradMatrix A B x.1)ᵀ * minkowskiEta 3 *
        krssakPrintedCotetradMatrix A B x.1) 0 0 ≠ krssakDiag A B x.1 0 := by
  obtain ⟨hA, hB, hA_range, hB_pos, hx⟩ := krssakSchwSetup
  let A : ℝ → ℝ := fun r ↦ 1 - 2 / r
  let B : ℝ → ℝ := fun r ↦ (1 - 2 / r)⁻¹
  let x : nashedChartDomain (Set.Ioi 2) isOpen_Ioi := ⟨![0, 4, Real.pi / 2, 0], hx⟩
  have hA4 : A (x.1 1) = 1 / 2 := by dsimp [A, x]; norm_num
  have hB4 : B (x.1 1) = 2 := by dsimp [B, x]; norm_num
  have hsq4 : Real.sqrt (2 / (1 / 2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) / (1 / 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 - 1 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hA, hB, hA_range, hB_pos, x, ?_, ?_⟩
  · rw [krssakTetrad_cotetrad_basis]
    change krssakPrintedCotetradMatrix A B x.1 0 1 ≠ krssakCotetradMatrix A B x.1 0 1
    simp only [krssakPrintedCotetradMatrix, krssakCotetradMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hA4, hB4, hsq4]
    intro h; exact (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 2)) (by linarith)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, minkowskiEta_three_eq,
      minkowskiMatrix4_apply, krssakPrintedCotetradMatrix, krssakDiag, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, one_mul]
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add]
    have hx1 : x.1 1 = 4 := rfl
    rw [hx1, show (1 - 2 / (4 : ℝ)) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, hsq4]
    intro heq
    linarith [hs2]

/-- The boosted Krššák–Pereira observer `\tilde{u} = \tilde{e}_0`. -/
def krssakBoostedObs (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r) :
    ObserverField (krssakMetric I_r hI hr_pos A B hA hB (fun r hr ↦ (hA_range r hr).1) hB_pos) :=
  (krssakTetrad I_r hI hr_pos A B hA hB hA_range hB_pos).observer

@[simp]
theorem krssakBoostedObs_coords (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    (x : nashedChartDomain I_r hI) :
    chartTangentEquiv (nashedChartDomain I_r hI) x
        (krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos x) =
      ![1 / A (x.1 1), Real.sqrt ((1 - A (x.1 1)) / (A (x.1 1) * B (x.1 1))), 0, 0] := by
  rw [krssakBoostedObs, OrthonormalTetrad.observer_apply, krssakTetrad,
    OrthonormalTetrad.ofChart_vec_apply, chartTangentEquiv_chartVecSection]; rfl

/-- Symmetry of the covariant derivative `g(∇_w \tilde{u}, v) = g(∇_v \tilde{u}, w)` for
`krssakBoostedObs`, since the lowered 1-form `\tilde{u}_μ = (-1, √(B (1 - A) / A), 0, 0)` is
exact (`d(\tilde{u}♭) = 0`). -/
theorem krssakBoostedObs_covDeriv_symm (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    (x : nashedChartDomain I_r hI) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    let g := krssakMetric I_r hI hr_pos A B hA hB (fun r hr ↦ (hA_range r hr).1) hB_pos
    let u := krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos
    g x (g.leviCivitaConnection u x w) v = g x (g.leviCivitaConnection u x v) w := by
  intro g u
  let U := nashedChartDomain I_r hI
  let V := krssakTetradVec A B 0
  have hV := contDiffOn_krssakTetradVec (hI := hI) hr_pos hA hB hA_range hB_pos 0
  have hu_sec : (u : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) = ⇑(chartVecSection U V hV) :=
    funext fun y ↦ by
      rw [show u y = (krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos).toContMDiffSection y
        from rfl, krssakBoostedObs, OrthonormalTetrad.observer_apply, krssakTetrad,
        OrthonormalTetrad.ofChart_vec_apply]
  suffices hbasis : ∀ μ ν : Fin 4,
      g x (g.leviCivitaConnection u x (chartCoordBasis U x ν)) (chartCoordBasis U x μ) =
        g x (g.leviCivitaConnection u x (chartCoordBasis U x μ)) (chartCoordBasis U x ν) by
    conv_lhs => rw [tangent_eq_sum_chartCoordBasis U x v, tangent_eq_sum_chartCoordBasis U x w]
    conv_rhs => rw [tangent_eq_sum_chartCoordBasis U x v, tangent_eq_sum_chartCoordBasis U x w]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hbasis μ ν]; ring
  intro μ ν
  refine sub_eq_zero.mp ?_
  have hsub := chartMetricOfDiag_covDeriv_sub_comm U (krssakDiag A B)
    (contDiffOn_krssakDiag hA hB) (fun _ hy i ↦ krssakDiag_ne_zero hr_pos
      (fun r hr ↦ (hA_range r hr).1) hB_pos hy i) V hV x ν μ
  dsimp only [g, krssakMetric] at hsub ⊢
  rw [← hu_sec] at hsub
  rw [hsub]
  have hlow_ev (k : Fin 4) : (fun y ↦ krssakDiag A B y k * V y k) =ᶠ[𝓝 x.1]
      fun y ↦ if k = 0 then -1
        else if k = 1 then Real.sqrt (B (y 1) * (1 - A (y 1)) / A (y 1)) else 0 := by
    refine Filter.eventually_of_mem (U.isOpen.mem_nhds x.2) fun y hy ↦ ?_
    have hym := mem_nashedChartDomain.mp hy
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp only [V, krssakDiag, krssakTetradVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_mul, one_div]
    · rw [mul_inv_cancel₀ (hA_range (y 1) hym.1).1.ne']
    · have hAp := (hA_range (y 1) hym.1).1; have h1A := sub_pos.mpr (hA_range (y 1) hym.1).2
      have hBp := hB_pos (y 1) hym.1
      rw [Real.sqrt_div h1A.le, Real.sqrt_mul hAp.le,
        Real.sqrt_div (mul_nonneg hBp.le h1A.le), Real.sqrt_mul hBp.le]
      field_simp [(Real.sqrt_pos.mpr hAp).ne', (Real.sqrt_pos.mpr hBp).ne']
      rw [Real.sq_sqrt hBp.le]
    · rw [mul_zero]
    · rw [mul_zero]
  have hdiff1 : DifferentiableAt ℝ (fun r ↦ Real.sqrt (B r * (1 - A r) / A r)) (x.1 1) := by
    have hc : ContDiffOn ℝ ∞ (fun r ↦ Real.sqrt (B r * (1 - A r) / A r)) I_r :=
      contDiffOn_sqrt_of_pos (((hB.mul (contDiffOn_const.sub hA)).div hA
          fun r hr ↦ (hA_range r hr).1.ne'))
        fun r hr ↦ div_pos (mul_pos (hB_pos r hr) (sub_pos.mpr (hA_range r hr).2))
          (hA_range r hr).1
    exact (hc.contDiffAt (hI.mem_nhds (mem_nashedChartDomain.mp x.2).1)).differentiableAt (by simp)
  have hpd (a b : Fin 4) : partialDeriv (fun y ↦ krssakDiag A B y a * V y a) b x.1 =
      if a = 1 then if b = 1 then
        deriv (fun r ↦ Real.sqrt (B r * (1 - A r) / A r)) (x.1 1) else 0 else 0 := by
    rw [partialDeriv_congr_of_eventuallyEq (hlow_ev a)]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      simp [partialDeriv_const, partialDeriv_comp_proj hdiff1, eq_comm]
  rw [hpd μ ν, hpd ν μ]
  rcases (by omega : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3) with rfl | rfl | rfl | rfl <;> simp

/-- The Krššák–Pereira boosted observer is geodesic / free-falling (`\dot{\tilde{u}} = 0`). -/
theorem krssakBoostedObs_accel (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    (x : nashedChartDomain I_r hI) :
    (krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos).accel x = 0 :=
  ObserverField.accel_eq_zero_of_covDeriv_symm _
    (krssakBoostedObs_covDeriv_symm I_r hI hr_pos A B hA hB hA_range hB_pos x)

/-- The Krššák–Pereira boosted observer is vorticity-free (`\tilde{ω} = 0`). -/
theorem krssakBoostedObs_vorticity (I_r : Set ℝ) (hI : IsOpen I_r) (hr_pos : ∀ r ∈ I_r, 0 < r)
    (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
    (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
    (x : nashedChartDomain I_r hI) :
    (krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos).vorticity x = 0 :=
  ObserverField.vorticity_eq_zero_of_covDeriv_symm _
    (krssakBoostedObs_covDeriv_symm I_r hI hr_pos A B hA hB hA_range hB_pos x)

/-- The Krššák–Pereira boosted observer generates an orthogonal spatial foliation. -/
theorem krssakBoostedObs_isDistFoliation (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hB : ContDiffOn ℝ ∞ B I_r) (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1)
    (hB_pos : ∀ r ∈ I_r, 0 < B r) :
    (krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos).almostProduct.IsDistFoliation :=
  ((krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos).spatialDist_isDistFoliation_iff).mpr
    (krssakBoostedObs_vorticity I_r hI hr_pos A B hA hB hA_range hB_pos)

/-- The spatial distribution of `krssakBoostedObs` is involutive. -/
theorem krssakBoostedObs_isInvolutiveDistribution (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hB : ContDiffOn ℝ ∞ B I_r) (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1)
    (hB_pos : ∀ r ∈ I_r, 0 < B r) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ)
      (krssakBoostedObs I_r hI hr_pos A B hA hB hA_range hB_pos).spatialDist :=
  ((krssakBoostedObs I_r hI hr_pos A B hA hB hA_range
    hB_pos).spatialDist_isInvolutiveDistribution_iff).mpr
    (krssakBoostedObs_vorticity I_r hI hr_pos A B hA hB hA_range hB_pos)

/-- Concrete non-vacuous witness on the Schwarzschild exterior (`A(r) = 1 - 2 / r`,
`B(r) = (1 - 2 / r)⁻¹` on `I_r = Set.Ioi 2` at `r = 4, θ = π / 2`): the boosted observer has
nonvanishing expansion and nonvanishing shear while remaining free-falling and foliation-generating.
-/
theorem krssakSchwarzschild_expansion_ne_zero_and_shear_ne_zero :
    let A : ℝ → ℝ := fun r ↦ 1 - 2 / r
    let B : ℝ → ℝ := fun r ↦ (1 - 2 / r)⁻¹
    let I_r : Set ℝ := Set.Ioi 2
    ∃ (hA : ContDiffOn ℝ ∞ A I_r) (hB : ContDiffOn ℝ ∞ B I_r)
      (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1) (hB_pos : ∀ r ∈ I_r, 0 < B r)
      (x : nashedChartDomain I_r isOpen_Ioi),
      let u := krssakBoostedObs I_r isOpen_Ioi (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr])
        A B hA hB hA_range hB_pos
      u.expansion x ≠ 0 ∧ u.shear x ≠ 0 ∧ u.accel x = 0 ∧ u.almostProduct.IsDistFoliation := by
  obtain ⟨hA, hB, hA_range, hB_pos, hx⟩ := krssakSchwSetup
  let A : ℝ → ℝ := fun r ↦ 1 - 2 / r
  let B : ℝ → ℝ := fun r ↦ (1 - 2 / r)⁻¹
  let I_r : Set ℝ := Set.Ioi 2
  let U := nashedChartDomain I_r isOpen_Ioi
  let x : U := ⟨![0, 4, Real.pi / 2, 0], hx⟩
  refine ⟨hA, hB, hA_range, hB_pos, x, ?_⟩
  let u := krssakBoostedObs I_r isOpen_Ioi (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr])
    A B hA hB hA_range hB_pos
  let V := krssakTetradVec A B 0
  have hV := contDiffOn_krssakTetradVec (hI := isOpen_Ioi)
    (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr]) hA hB hA_range hB_pos 0
  have hu_sec : (u : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) = ⇑(chartVecSection U V hV) :=
    funext fun y ↦ by
      rw [show u y = (krssakBoostedObs I_r isOpen_Ioi
        (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr]) A B hA hB hA_range hB_pos).toContMDiffSection y
        from rfl, krssakBoostedObs, OrthonormalTetrad.observer_apply, krssakTetrad,
        OrthonormalTetrad.ofChart_vec_apply]
  have hV_ev : ∀ y ∈ U, V y 1 = Real.sqrt (2 / y 1) := fun y hy ↦ by
    have hAy := (hA_range (y 1) (mem_nashedChartDomain.mp hy).1).1
    simp only [V, krssakTetradVec, Matrix.cons_val_one, Matrix.cons_val_zero, A, B]
    rw [mul_inv_cancel₀ hAy.ne', div_one, show 1 - (1 - 2 / y 1) = 2 / y 1 by ring]
  have hx1 : x.1 1 = 4 := rfl
  have hd_two_div : HasDerivAt (fun r : ℝ ↦ 2 / r) (-(1 / 8 : ℝ)) 4 := by
    have h := (hasDerivAt_const (4 : ℝ) (2 : ℝ)).div (hasDerivAt_id (4 : ℝ)) (by norm_num)
    convert h using 1
    · funext r; simp
    · norm_num
  have hpdV1 : partialDeriv (fun y ↦ V y 1) 1 x.1 = -Real.sqrt (1 / 2) / 8 := by
    have hs12 : Real.sqrt (1 / 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq12 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hd_s : HasDerivAt (fun r : ℝ ↦ Real.sqrt (2 / r)) (-Real.sqrt (1 / 2) / 8) 4 := by
      have h := (Real.hasDerivAt_sqrt (by norm_num : (2 / (4 : ℝ)) ≠ 0)).comp (4 : ℝ) hd_two_div
      convert h using 1
      · rfl
      · rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num]
        field_simp [hs12]; linarith [hsq12]
    rw [partialDeriv_r_of_eq (Filter.eventually_of_mem (U.isOpen.mem_nhds x.2) hV_ev)
      (by rw [hx1]; exact hd_s) 1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hpdV_zero (i : Fin 4) (hi : i ≠ 1) : partialDeriv (fun y ↦ V y i) i x.1 = 0 := by
    fin_cases i
    · exact partialDeriv_eq_zero_of_independent
        (((hV 0).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp))
        (Filter.Eventually.of_forall fun _ ↦ by simp [V, krssakTetradVec])
    · exact (hi rfl).elim
    · exact partialDeriv_eq_zero_of_independent
        (((hV 2).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp))
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    · exact partialDeriv_eq_zero_of_independent
        (((hV 3).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp))
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_indep (a b : Fin 4) (hb : b ≠ 1) (ha : ¬(a = 3 ∧ b = 2)) :
      partialDeriv (fun y ↦ krssakDiag A B y a) b x.1 = 0 :=
    partialDeriv_eq_zero_of_independent
      (((contDiffOn_krssakDiag hA hB a).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt
        (by simp)) (Filter.Eventually.of_forall fun _ ↦ by fin_cases a <;> fin_cases b <;>
          simp_all [krssakDiag])
  have hdiag_r {a : Fin 4} {φ : ℝ → ℝ} {c : ℝ}
      (hev : (fun y : Fin 4 → ℝ ↦ krssakDiag A B y a) =ᶠ[𝓝 x.1] fun y ↦ φ (y 1))
      (hd : HasDerivAt φ c 4) : partialDeriv (fun y ↦ krssakDiag A B y a) 1 x.1 = c := by
    rw [partialDeriv_r_of_eq hev (by simpa [hx1] using hd) 1]; rfl
  have hpd_d0 : partialDeriv (fun y ↦ krssakDiag A B y 0) 1 x.1 = -(1 / 8 : ℝ) :=
    hdiag_r (φ := fun r ↦ -(1 - 2 / r)) (Filter.Eventually.of_forall fun _ ↦ rfl)
      (by convert (hd_two_div.const_sub 1).neg using 1; norm_num)
  have hpd_d1 : partialDeriv (fun y ↦ krssakDiag A B y 1) 1 x.1 = -(1 / 2 : ℝ) :=
    hdiag_r (φ := fun r ↦ (1 - 2 / r)⁻¹) (Filter.Eventually.of_forall fun _ ↦ rfl)
      (by convert ((hd_two_div.const_sub 1).inv (by norm_num)) using 1; norm_num)
  have hpd_d2 : partialDeriv (fun y ↦ krssakDiag A B y 2) 1 x.1 = 8 :=
    hdiag_r (φ := fun r ↦ r ^ 2) (Filter.Eventually.of_forall fun _ ↦ rfl)
      (by convert hasDerivAt_pow 2 (4 : ℝ) using 1; norm_num)
  have hpd_d3 : partialDeriv (fun y ↦ krssakDiag A B y 3) 1 x.1 = 8 := by
    have hd_3 := (hasDerivAt_pow 2 (4 : ℝ)).mul_const (Real.sin (Real.pi / 2) ^ 2)
    have hcd :=
      ((contDiffOn_krssakDiag hA hB 3).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt
        (by simp)
    rw [partialDeriv_eq_deriv hcd (by
      convert hd_3 using 1; funext t; simp [krssakDiag, x])]
    simp [Real.sin_pi_div_two]; norm_num
  have hpd_d3_2 : partialDeriv (fun y ↦ krssakDiag A B y 3) 2 x.1 = 0 := by
    have hd_s := ((Real.hasDerivAt_sin (Real.pi / 2)).pow 2).const_mul ((4 : ℝ) ^ 2)
    have hcd :=
      ((contDiffOn_krssakDiag hA hB 3).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt
        (by simp)
    rw [partialDeriv_eq_deriv hcd (by
      convert hd_s using 1
      · funext t; simp [krssakDiag, hx1]
      · rfl)]
    simp [Real.cos_pi_div_two]
  have hVx : V x.1 1 = Real.sqrt (1 / 2) := by rw [hV_ev x.1 x.2, hx1]; norm_num
  have hVx0 : V x.1 0 = 2 := by dsimp [V, krssakTetradVec, A, x]; norm_num
  have hdx0 : krssakDiag A B x.1 0 = -(1 / 2) := by simp [krssakDiag, A, x]; norm_num
  have hdx1 : krssakDiag A B x.1 1 = 2 := by simp [krssakDiag, B, x]; norm_num
  have hdx2 : krssakDiag A B x.1 2 = 16 := by simp [krssakDiag, x]; norm_num
  have hdx3 : krssakDiag A B x.1 3 = 16 := by
    simp [krssakDiag, x, Real.sin_pi_div_two]; norm_num
  have hexp : u.expansion x = 3 * Real.sqrt (1 / 2) / 8 := by
    rw [ObserverField.expansion_def, hu_sec, krssakMetric, chartMetricOfDiag_divVec,
      Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hpdV_zero 0 (by simp), hpdV1, hpdV_zero 2 (by simp),
      hpdV_zero 3 (by simp), hVx0, hVx, show V x.1 2 = 0 from rfl, show V x.1 3 = 0 from rfl,
      hdx0, hdx1, hdx2, hdx3, hpd_d0, hpd_d1, hpd_d2, hpd_d3, hpd_d3_2,
      hd_indep 0 0 (by simp) (by simp), hd_indep 0 2 (by simp) (by simp),
      hd_indep 0 3 (by simp) (by simp), hd_indep 1 0 (by simp) (by simp),
      hd_indep 1 2 (by simp) (by simp), hd_indep 1 3 (by simp) (by simp),
      hd_indep 2 0 (by simp) (by simp), hd_indep 2 2 (by simp) (by simp),
      hd_indep 2 3 (by simp) (by simp), hd_indep 3 0 (by simp) (by simp),
      hd_indep 3 3 (by simp) (by simp)]
    ring
  have hshear22 : u.shear x (chartCoordBasis U x 2) (chartCoordBasis U x 2) ≠ 0 := by
    have ha0 : u.accel x = 0 := krssakBoostedObs_accel I_r isOpen_Ioi
      (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr]) A B hA hB hA_range hB_pos x
    have hK22 : u.extrinsicCurv x (chartCoordBasis U x 2) (chartCoordBasis U x 2) =
        4 * Real.sqrt (1 / 2) := by
      rw [ObserverField.extrinsicCurv_apply, ha0]
      simp only [map_zero, zero_apply, zero_mul, add_zero]
      rw [hu_sec, krssakMetric, chartMetricOfDiag_covDeriv_basis U (krssakDiag A B)
          (contDiffOn_krssakDiag hA hB) (fun _ hy i ↦ krssakDiag_ne_zero
            (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr]) (fun r hr ↦ (hA_range r hr).1) hB_pos
            hy i) V hV x 2 2, Fin.sum_univ_four]
      simp [hpdV_zero 2 (by simp), hVx0, hVx, show V x.1 2 = 0 from rfl,
        show V x.1 3 = 0 from rfl, hpd_d2, hd_indep 2 0 (by simp) (by simp),
        hd_indep 2 2 (by simp) (by simp), hd_indep 2 3 (by simp) (by simp)]
      ring
    have hsp22 : u.spatialProj x (chartCoordBasis U x 2) (chartCoordBasis U x 2) = 16 := by
      rw [ObserverField.spatialProj_apply]
      dsimp only [krssakMetric]
      rw [chartMetricOfDiag_apply_basis, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hdx2,
        chartMetricOfDiag_apply, krssakBoostedObs_coords, chartTangentEquiv_chartCoordBasis]
      simp [Fin.sum_univ_four]
    have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    rw [ObserverField.shear_apply, show (2⁻¹ : ℝ) * (krssakMetric _ _ _ _ _ _ _ _ _ x
        ((krssakMetric _ _ _ _ _ _ _ _ _).leviCivitaConnection _ x (chartCoordBasis U x 2))
          (chartCoordBasis U x 2) + _ + _ + _) =
        u.extrinsicCurv x (chartCoordBasis U x 2) (chartCoordBasis U x 2) from
      (ObserverField.extrinsicCurv_apply u x _ _).symm, hK22, hsp22, hexp, hdim]
    intro heq
    have hsq : Real.sqrt (1 / 2 : ℝ) = 0 := by linarith
    exact (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 1 / 2)) hsq
  refine ⟨?_, fun h0 ↦ hshear22 (by rw [h0]; simp),
    krssakBoostedObs_accel I_r isOpen_Ioi (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr])
      A B hA hB hA_range hB_pos x,
    krssakBoostedObs_isDistFoliation I_r isOpen_Ioi (fun _ hr ↦ by linarith [Set.mem_Ioi.mp hr])
      A B hA hB hA_range hB_pos⟩
  rw [hexp]; exact div_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)))
    (by norm_num)

/-- Pure Lorentz rotation invariance: applying any smooth field of pure Lorentz rotations `R` to
`krssakTetrad` preserves the observer, foliation, and all kinematic tensors. -/
theorem krssakPureRotation_preserves_foliation (I_r : Set ℝ) (hI : IsOpen I_r)
    (hr_pos : ∀ r ∈ I_r, 0 < r) (A B : ℝ → ℝ) (hA : ContDiffOn ℝ ∞ A I_r)
    (hB : ContDiffOn ℝ ∞ B I_r) (hA_range : ∀ r ∈ I_r, 0 < A r ∧ A r < 1)
    (hB_pos : ∀ r ∈ I_r, 0 < B r)
    (R : nashedChartDomain I_r hI → Matrix (Fin 4) (Fin 4) ℝ)
    (hR_smooth : ∀ C D, ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (fun x ↦ R x C D))
    (hR : ∀ x, IsPureLorentzRotation (R x)) :
    let e := krssakTetrad I_r hI hr_pos A B hA hB hA_range hB_pos
    let eR := e.lorentzTransform R hR_smooth (fun x ↦ (hR x).isLorentzMatrix)
    eR.observer = e.observer ∧
      eR.observer.almostProduct.IsDistFoliation ∧
      eR.observer.accel = e.observer.accel ∧
      eR.observer.expansion = e.observer.expansion ∧
      eR.observer.vorticity = e.observer.vorticity ∧
      eR.observer.shear = e.observer.shear := by
  intro e eR
  have hobs := e.lorentzTransform_observer_eq_of_pureRotation R hR_smooth hR
  have hgeom := e.pureRotation_geometry_unchanged R hR_smooth hR
  refine ⟨hobs, e.pureRotation_isDistFoliation R hR_smooth hR ?_,
    hgeom.2.2.2.1, hgeom.2.2.2.2.1, hgeom.2.2.2.2.2.1, hgeom.2.2.2.2.2.2.1⟩
  exact krssakBoostedObs_isDistFoliation I_r hI hr_pos A B hA hB hA_range hB_pos

end KrssakPereira

end Papers.arxiv_2408_16513

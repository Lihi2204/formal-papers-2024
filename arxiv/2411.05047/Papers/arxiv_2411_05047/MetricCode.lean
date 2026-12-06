module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound", arXiv:2411.05047 (v1),
   https://arxiv.org/abs/2411.05047v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Geometry.Sphere.SphericalCode

/-!
# Metric Codes and Spherical Code Background Bridges

This module formalizes the Euclidean spherical-code preliminaries and the definition of metric
(nonlinear / Lipschitz) codes in pointed metric spaces from K. Mahesh Krishna, *Functional
Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound* (`arXiv:2411.05047v1`).

Part 1 exports paper-level bridges from `PaperLib.Geometry.Sphere.SphericalCode` for Euclidean
`(d, n, θ)`-spherical codes, extremal spherical code sizes, Euclidean kissing numbers, the
three-term recurrence and `[-1, 1]` weight orthogonality of normalized spherical Gegenbauer
polynomials, the Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein linear programming bound, and
Pfender's kernel upper bound.

Part 2 formalizes `(n, θ)`-metric codes (also termed `(n, θ)`-nonlinear or `(n, θ)`-Lipschitz
codes) in an arbitrary pointed metric space `(M, m₀)` using the pointed Lipschitz Banach space
`PointedLipschitzFun M m₀`, together with extremal metric code sizes, the nonlinear kissing
number (`θ = π / 3`), and a concrete witness showing that the nonlinear kissing number of
`(ℝ, 0)` equals `2`.

## Main declarations

* `Papers.arxiv_2411_05047.IsEuclideanSphericalCode`,
  `Papers.arxiv_2411_05047.euclideanSphericalCodeMax`,
  `Papers.arxiv_2411_05047.euclideanKissingNumber`: Euclidean spherical codes, maximal code
  sizes, and kissing numbers.
* `Papers.arxiv_2411_05047.sphericalGegenbauer_recurrence`,
  `Papers.arxiv_2411_05047.sphericalGegenbauer_recurrence_eval`,
  `Papers.arxiv_2411_05047.sphericalGegenbauer_orthogonality`: three-term recurrence and
  weight orthogonality of spherical Gegenbauer polynomials.
* `Papers.arxiv_2411_05047.delsarte_lp_bound_euclidean`,
  `Papers.arxiv_2411_05047.delsarte_lp_bound_card_index`,
  `Papers.arxiv_2411_05047.pfender_spherical_bound`,
  `Papers.arxiv_2411_05047.pfender_spherical_bound_inv`: DGSKLP linear programming and Pfender
  upper bounds for spherical codes.
* `Papers.arxiv_2411_05047.IsMetricCode`,
  `Papers.arxiv_2411_05047.AdmitsMetricCode`,
  `Papers.arxiv_2411_05047.metricCodeMax`,
  `Papers.arxiv_2411_05047.nonlinearKissingNumber`: `(n, θ)`-metric codes in pointed metric
  spaces `(M, m₀)`, extremal metric code cardinalities, and the nonlinear kissing number.
* `Papers.arxiv_2411_05047.isMetricCode_realWitness`,
  `Papers.arxiv_2411_05047.nonlinearKissingNumber_real_eq_two`,
  `Papers.arxiv_2411_05047.not_isMetricCode_zero_real`: non-vacuity and non-tautology witnesses
  on `(ℝ, 0)`.

## Source correspondence

Read against `CODES.tex` (`arXiv:2411.05047v1`):
* Section 1:
  `IsEuclideanSphericalCode`, `euclideanSphericalCodeMax`, `euclideanKissingNumber`,
  `sphericalGegenbauer_recurrence`, `sphericalGegenbauer_orthogonality`,
  `delsarte_lp_bound_euclidean`, `delsarte_lp_bound_card_index`, `pfender_spherical_bound`,
  `pfender_spherical_bound_inv`.
* Section 2:
  `IsMetricCode`, `AdmitsMetricCode`, `metricCodeMax`, `nonlinearKissingNumber`, and the
  witnesses on `(ℝ, 0)`.

## Formalization Notes

* In Section 1, the normalized spherical Gegenbauer weight `(1 - r ^ 2) ^ ((D - 3) / 2)` is not
  integrable on `[-1, 1]` for `D ≤ 1`, and the normalized Gegenbauer recurrence degenerates at
  `D ≤ 1` (`G_4^{(1)}(1) = -5 < 0`, `G_4^{(0)}(1) = -3 < 0`), so `sphericalGegenbauer_orthogonality`
  requires `2 ≤ D` and Theorem 1.3 (`CODES.tex:141–159`) requires dimension/index `≥ 2`. Since the
  display formula of Theorem 1.3 writes `G_k^{(n)}` alongside ambient dimension `d`, both the
  ambient-dimension (`2 ≤ d`, `delsarte_lp_bound_euclidean`) and code-cardinality index
  (`2 ≤ n`, `delsarte_lp_bound_card_index`) versions are exported.
* In Theorem 1.4 (`CODES.tex:164–178`), the unnormalized quotient bound `pfender_spherical_bound`
  carries `(hn : 1 ≤ n)` because `ℕ` includes `0` (whereas `pfender_spherical_bound_inv` holds for
  all `n : ℕ`). See `README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2411_05047

open Finset MeasureTheory Polynomial
open scoped RealInnerProductSpace

/-! ### 1. Euclidean Spherical Codes, Gegenbauer Polynomials, and Classical Upper Bounds -/

section SphericalCodeBridges

/-- A `(d, n, θ)`-spherical code in Euclidean space `EuclideanSpace ℝ (Fin d)` is an `n`-tuple
`τ` of unit vectors whose distinct entries satisfy `⟪τ j, τ k⟫ ≤ Real.cos θ`. -/
@[expose]
def IsEuclideanSphericalCode (d n : ℕ) (θ : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  InnerProductGeometry.IsSphericalCode θ τ

/-- Definitional unfolding of `IsEuclideanSphericalCode`. -/
theorem isEuclideanSphericalCode_def (d n : ℕ) (θ : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsEuclideanSphericalCode d n θ τ ↔ InnerProductGeometry.IsSphericalCode θ τ :=
  Iff.rfl

@[simp, grind =]
theorem isEuclideanSphericalCode_iff (d n : ℕ) (θ : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsEuclideanSphericalCode d n θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧ ∀ j k : Fin n, j ≠ k → ⟪τ j, τ k⟫ ≤ Real.cos θ :=
  Iff.rfl

/-- Maximum cardinality `A(d, θ)` of a `(d, n, θ)`-spherical code in `EuclideanSpace ℝ (Fin d)`.
-/
@[expose]
noncomputable def euclideanSphericalCodeMax (d : ℕ) (θ : ℝ) : ℕ :=
  InnerProductGeometry.sphericalCodeMax d θ

/-- Definitional formula for `euclideanSphericalCodeMax`. -/
theorem euclideanSphericalCodeMax_def (d : ℕ) (θ : ℝ) :
    euclideanSphericalCodeMax d θ = InnerProductGeometry.sphericalCodeMax d θ := rfl

/-- The Euclidean kissing number `K(d) = A(d, π / 3)` in dimension `d`. -/
@[expose]
noncomputable def euclideanKissingNumber (d : ℕ) : ℕ :=
  InnerProductGeometry.kissingNumber d

/-- Definitional formula for `euclideanKissingNumber`. -/
theorem euclideanKissingNumber_def (d : ℕ) :
    euclideanKissingNumber d = InnerProductGeometry.kissingNumber d := rfl

/-- The Euclidean kissing number equals `euclideanSphericalCodeMax d (Real.pi / 3)`. -/
theorem euclideanKissingNumber_eq_sphericalCodeMax (d : ℕ) :
    euclideanKissingNumber d = euclideanSphericalCodeMax d (Real.pi / 3) := rfl

/-- In dimension `0`, the unit sphere is empty and the Euclidean kissing number is `0`. -/
@[simp]
theorem euclideanKissingNumber_zero : euclideanKissingNumber 0 = 0 :=
  InnerProductGeometry.kissingNumber_zero

/-- In dimension `1`, the Euclidean kissing number is `2`. -/
theorem euclideanKissingNumber_one : euclideanKissingNumber 1 = 2 :=
  InnerProductGeometry.kissingNumber_one

/-- Three-term recurrence for normalized spherical Gegenbauer polynomials at degree `2 ≤ k` over
any characteristic-zero field `K`. -/
theorem sphericalGegenbauer_recurrence {K : Type*} [Field K] [CharZero K] {D k : ℕ}
    (hk : 2 ≤ k) :
    Polynomial.sphericalGegenbauerPoly K D k =
      Polynomial.C ((2 * (k : K) + (D : K) - 4) / ((k : K) + (D : K) - 3)) * Polynomial.X *
        Polynomial.sphericalGegenbauerPoly K D (k - 1) -
      Polynomial.C (((k : K) - 1) / ((k : K) + (D : K) - 3)) *
        Polynomial.sphericalGegenbauerPoly K D (k - 2) :=
  Polynomial.sphericalGegenbauerPoly_rec_ge_two hk

/-- Pointwise evaluation form of the three-term recurrence for real spherical Gegenbauer
polynomials at degree `2 ≤ k`. -/
theorem sphericalGegenbauer_recurrence_eval (D : ℕ) {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    (Polynomial.sphericalGegenbauerPoly ℝ D k).eval r =
      ((2 * (k : ℝ) + (D : ℝ) - 4) * r *
          (Polynomial.sphericalGegenbauerPoly ℝ D (k - 1)).eval r -
        ((k : ℝ) - 1) * (Polynomial.sphericalGegenbauerPoly ℝ D (k - 2)).eval r) /
      ((k : ℝ) + (D : ℝ) - 3) := by
  rw [sphericalGegenbauer_recurrence hk]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Weight orthogonality on `[-1, 1]` of normalized spherical Gegenbauer polynomials of distinct
degrees `k ≠ l` against `(1 - r ^ 2) ^ ((D - 3) / 2)` for `2 ≤ D`. -/
theorem sphericalGegenbauer_orthogonality {D : ℕ} (hD : 2 ≤ D) {k l : ℕ} (hkl : k ≠ l) :
    ∫ r in (-1 : ℝ)..1, (1 - r ^ 2) ^ (((D : ℝ) - 3) / 2) *
      (Polynomial.sphericalGegenbauerPoly ℝ D k).eval r *
      (Polynomial.sphericalGegenbauerPoly ℝ D l).eval r = 0 :=
  Polynomial.integral_sphericalGegenbauerPoly_mul_eq_zero hD hkl

/-- **Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein linear programming bound** in Euclidean
space `EuclideanSpace ℝ (Fin d)` for ambient dimension `2 ≤ d`. -/
theorem delsarte_lp_bound_euclidean {d n : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsEuclideanSphericalCode d n θ τ)
    {m : ℕ} {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ d k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 :=
  hcode.euclidean_delsarte_lp_bound hd hP_neg hP_eq ha0 hak

/-- **Dimension-free Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein linear programming bound**
at code-cardinality Gegenbauer index `D = n` (`2 ≤ n`) on any real inner product space `E`. -/
theorem delsarte_lp_bound_card_index {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} {τ : Fin n → E}
    (hcode : InnerProductGeometry.IsSphericalCode θ τ) {m : ℕ} {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ n k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 :=
  hcode.delsarte_lp_bound_card_index hn hP_neg hP_eq ha0 hak

/-- **Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender bound** for a
`(d, n, θ)`-spherical code in `EuclideanSpace ℝ (Fin d)`: for `1 ≤ n` and `0 < c`, if
`0 ≤ ∑ j, ∑ k, φ ⟪τ j, τ k⟫` and `φ r + c ≤ 0` for all `r ∈ [-1, Real.cos θ]`, then
`(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem pfender_spherical_bound {d n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsEuclideanSphericalCode d n θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hcode.pfender_bound_real hn hc hsum hneg

/-- **Normalized reciprocal DGSKLP-Pfender bound** for a `(d, n, θ)`-spherical code in
`EuclideanSpace ℝ (Fin d)`: if additionally `φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c` for every
`n : ℕ`. -/
theorem pfender_spherical_bound_inv {d n : ℕ} {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsEuclideanSphericalCode d n θ τ)
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0)
    (hle : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.pfender_bound_inv_real hc hsum hneg hle

end SphericalCodeBridges

/-! ### 1b. Pointed Lipschitz Functions `Lip₀(M, m₀)` -/

section PointedLipschitz

/-- Real-valued globally Lipschitz functions on a pointed metric space `(M, m₀)` vanishing at `m₀`,
forming the pointed Lipschitz space `Lip₀(M, m₀)`. -/
structure PointedLipschitzFun (M : Type*) [MetricSpace M] (m₀ : M) where
  /-- Underlying function `M → ℝ`. -/
  toFun : M → ℝ
  /-- Vanishing at the distinguished basepoint `m₀`. -/
  map_basepoint' : toFun m₀ = 0
  /-- Global Lipschitz condition. -/
  exists_lipschitz' : ∃ C : NNReal, LipschitzWith C toFun

instance {M : Type*} [MetricSpace M] {m₀ : M} :
    FunLike (PointedLipschitzFun M m₀) M ℝ where
  coe := PointedLipschitzFun.toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    cases h
    rfl

@[simp]
theorem PointedLipschitzFun.coe_mk {M : Type*} [MetricSpace M] {m₀ : M} (f : M → ℝ)
    (h0 : f m₀ = 0) (hlip : ∃ C : NNReal, LipschitzWith C f) (x : M) :
    (⟨f, h0, hlip⟩ : PointedLipschitzFun M m₀) x = f x := rfl

@[ext]
theorem PointedLipschitzFun.ext {M : Type*} [MetricSpace M] {m₀ : M}
    {f g : PointedLipschitzFun M m₀} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem PointedLipschitzFun.map_basepoint {M : Type*} [MetricSpace M] {m₀ : M}
    (f : PointedLipschitzFun M m₀) : f m₀ = 0 :=
  f.map_basepoint'

/-- The Lipschitz seminorm (a norm on `Lip₀(M, m₀)`) given by the infimum of all nonnegative
Lipschitz constants. -/
noncomputable instance {M : Type*} [MetricSpace M] {m₀ : M} :
    Norm (PointedLipschitzFun M m₀) where
  norm f := sInf {c : ℝ | 0 ≤ c ∧ ∀ x y : M, |f x - f y| ≤ c * dist x y}

theorem PointedLipschitzFun.norm_nonneg {M : Type*} [MetricSpace M] {m₀ : M}
    (f : PointedLipschitzFun M m₀) : 0 ≤ ‖f‖ := by
  change 0 ≤ sInf {c : ℝ | 0 ≤ c ∧ ∀ x y : M, |f x - f y| ≤ c * dist x y}
  exact Real.sInf_nonneg fun _ hc ↦ hc.1

theorem PointedLipschitzFun.norm_le_of_bound {M : Type*} [MetricSpace M] {m₀ : M}
    {f : PointedLipschitzFun M m₀} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : M, |f x - f y| ≤ c * dist x y) : ‖f‖ ≤ c :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hc, h⟩

theorem PointedLipschitzFun.abs_sub_le_norm_mul_dist {M : Type*} [MetricSpace M] {m₀ : M}
    (f : PointedLipschitzFun M m₀) (x y : M) : |f x - f y| ≤ ‖f‖ * dist x y := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    have hne : {c : ℝ | 0 ≤ c ∧ ∀ a b : M, |f a - f b| ≤ c * dist a b}.Nonempty := by
      obtain ⟨C, hC⟩ := f.exists_lipschitz'
      refine ⟨(C : ℝ), C.coe_nonneg, fun a b ↦ ?_⟩
      change |f.toFun a - f.toFun b| ≤ (C : ℝ) * dist a b
      simpa [Real.dist_eq] using hC.dist_le_mul a b
    have hle : |f x - f y| / dist x y ≤ ‖f‖ := by
      refine le_csInf hne fun c hc ↦ ?_
      exact (div_le_iff₀ hpos).mpr (hc.2 x y)
    exact (div_le_iff₀ hpos).mp hle

theorem PointedLipschitzFun.abs_apply_le_norm_mul_dist {M : Type*} [MetricSpace M] {m₀ : M}
    (f : PointedLipschitzFun M m₀) (x : M) : |f x| ≤ ‖f‖ * dist x m₀ := by
  simpa [f.map_basepoint] using f.abs_sub_le_norm_mul_dist x m₀

instance {M : Type*} [MetricSpace M] {m₀ : M} : Zero (PointedLipschitzFun M m₀) where
  zero := ⟨fun _ ↦ 0, rfl, ⟨0, LipschitzWith.const 0⟩⟩

@[simp]
theorem PointedLipschitzFun.zero_apply {M : Type*} [MetricSpace M] {m₀ : M} (x : M) :
    (0 : PointedLipschitzFun M m₀) x = 0 := rfl

@[simp]
theorem PointedLipschitzFun.norm_zero {M : Type*} [MetricSpace M] {m₀ : M} :
    ‖(0 : PointedLipschitzFun M m₀)‖ = 0 :=
  le_antisymm (norm_le_of_bound le_rfl fun _ _ ↦ by simp)
    (norm_nonneg (0 : PointedLipschitzFun M m₀))

instance {M : Type*} [MetricSpace M] {m₀ : M} : Neg (PointedLipschitzFun M m₀) where
  neg f := ⟨fun x ↦ -(f x), by simp, by
    obtain ⟨C, hC⟩ := f.exists_lipschitz'
    exact ⟨C, hC.neg⟩⟩

@[simp]
theorem PointedLipschitzFun.neg_apply {M : Type*} [MetricSpace M] {m₀ : M}
    (f : PointedLipschitzFun M m₀) (x : M) : (-f) x = -(f x) := rfl

@[simp]
theorem PointedLipschitzFun.norm_neg {M : Type*} [MetricSpace M] {m₀ : M}
    (f : PointedLipschitzFun M m₀) : ‖-f‖ = ‖f‖ := by
  apply le_antisymm
  · refine norm_le_of_bound (norm_nonneg f) fun x y ↦ ?_
    have h := f.abs_sub_le_norm_mul_dist x y
    rwa [neg_apply, neg_apply, show -f x - -f y = -(f x - f y) by ring, abs_neg]
  · refine norm_le_of_bound (norm_nonneg (-f)) fun x y ↦ ?_
    have h := (-f).abs_sub_le_norm_mul_dist x y
    rwa [neg_apply, neg_apply, show -f x - -f y = -(f x - f y) by ring, abs_neg] at h

/-- The identity map on `(ℝ, 0)` viewed as an element of `PointedLipschitzFun ℝ 0`. -/
@[expose]
def PointedLipschitzFun.idReal : PointedLipschitzFun ℝ 0 :=
  ⟨id, rfl, ⟨1, LipschitzWith.id⟩⟩

@[simp]
theorem PointedLipschitzFun.idReal_apply (x : ℝ) : PointedLipschitzFun.idReal x = x := rfl

theorem PointedLipschitzFun.norm_idReal : ‖PointedLipschitzFun.idReal‖ = 1 := by
  apply le_antisymm
  · exact norm_le_of_bound zero_le_one fun x y ↦ by simp [Real.dist_eq]
  · have h := PointedLipschitzFun.idReal.abs_apply_le_norm_mul_dist 1
    simpa using h

/-- Embeds a continuous linear functional `f : StrongDual ℝ X` into `PointedLipschitzFun X 0`. -/
@[expose]
def StrongDual.toPointedLipschitzFun {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : StrongDual ℝ X) : PointedLipschitzFun X 0 :=
  ⟨f, map_zero f, ⟨‖f‖₊, f.lipschitzWith⟩⟩

@[simp]
theorem StrongDual.toPointedLipschitzFun_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : StrongDual ℝ X) (x : X) :
    StrongDual.toPointedLipschitzFun f x = f x := rfl

theorem StrongDual.norm_toPointedLipschitzFun {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : StrongDual ℝ X) :
    ‖StrongDual.toPointedLipschitzFun f‖ = ‖f‖ := by
  apply le_antisymm
  · refine PointedLipschitzFun.norm_le_of_bound (norm_nonneg f) fun x y ↦ ?_
    simpa [Real.norm_eq_abs, dist_eq_norm, map_sub] using f.le_opNorm (x - y)
  · refine f.opNorm_le_bound (PointedLipschitzFun.norm_nonneg _) fun x ↦ ?_
    simpa [Real.norm_eq_abs, dist_zero_right] using
      (StrongDual.toPointedLipschitzFun f).abs_apply_le_norm_mul_dist x

end PointedLipschitz

/-! ### 2. Metric Codes and the Nonlinear Kissing Number Problem -/

section MetricCode

/-- An `(n, θ)`-metric code (also called an `(n, θ)`-nonlinear code or `(n, θ)`-Lipschitz code)
in a pointed metric space `(M, m₀)` consists of an `n`-tuple `f` in `PointedLipschitzFun M m₀`
and an `n`-tuple `τ` in `M` satisfying `‖f j‖ = 1`, `dist (τ j) m₀ = 1`, `f j (τ j) = 1` for all
`j`, and `f j (τ k) ≤ Real.cos θ` for all `j ≠ k`. -/
@[expose]
def IsMetricCode {M : Type*} [MetricSpace M] (m₀ : M) {n : ℕ} (θ : ℝ)
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) : Prop :=
  (∀ j : Fin n, ‖f j‖ = 1) ∧
  (∀ j : Fin n, dist (τ j) m₀ = 1) ∧
  (∀ j : Fin n, f j (τ j) = 1) ∧
  (∀ j k : Fin n, j ≠ k → f j (τ k) ≤ Real.cos θ)

/-- Definitional unfolding of `IsMetricCode`. -/
theorem isMetricCode_def {M : Type*} [MetricSpace M] (m₀ : M) {n : ℕ} (θ : ℝ)
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) :
    IsMetricCode m₀ θ f τ ↔
      (∀ j : Fin n, ‖f j‖ = 1) ∧
      (∀ j : Fin n, dist (τ j) m₀ = 1) ∧
      (∀ j : Fin n, f j (τ j) = 1) ∧
      (∀ j k : Fin n, j ≠ k → f j (τ k) ≤ Real.cos θ) :=
  Iff.rfl

@[simp, grind =]
theorem isMetricCode_iff {M : Type*} [MetricSpace M] (m₀ : M) {n : ℕ} (θ : ℝ)
    (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M) :
    IsMetricCode m₀ θ f τ ↔
      (∀ j : Fin n, ‖f j‖ = 1) ∧
      (∀ j : Fin n, dist (τ j) m₀ = 1) ∧
      (∀ j : Fin n, f j (τ j) = 1) ∧
      (∀ j k : Fin n, j ≠ k → f j (τ k) ≤ Real.cos θ) :=
  Iff.rfl

/-- Every Lipschitz functional in an `(n, θ)`-metric code has unit Lipschitz norm. -/
theorem IsMetricCode.norm_fun_eq_one {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (j : Fin n) :
    ‖f j‖ = 1 :=
  hcode.1 j

/-- Every code point in an `(n, θ)`-metric code lies at unit distance from the basepoint `m₀`. -/
theorem IsMetricCode.dist_eq_one {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (j : Fin n) :
    dist (τ j) m₀ = 1 :=
  hcode.2.1 j

/-- Diagonal pairing `f j (τ j) = 1` in an `(n, θ)`-metric code. -/
theorem IsMetricCode.apply_self {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (j : Fin n) :
    f j (τ j) = 1 :=
  hcode.2.2.1 j

/-- Off-diagonal pairing bound `f j (τ k) ≤ Real.cos θ` (`j ≠ k`) in an `(n, θ)`-metric code. -/
theorem IsMetricCode.apply_le_cos {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {j k : Fin n} (hjk : j ≠ k) :
    f j (τ k) ≤ Real.cos θ :=
  hcode.2.2.2 j k hjk

/-- Every pairing `f j (τ k)` in an `(n, θ)`-metric code has absolute value at most `1`. -/
theorem IsMetricCode.abs_apply_le_one {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (j k : Fin n) :
    |f j (τ k)| ≤ 1 := by
  have h := (f j).abs_apply_le_norm_mul_dist (τ k)
  rw [hcode.norm_fun_eq_one j, hcode.dist_eq_one k, mul_one] at h
  exact h

/-- Every pairing `f j (τ k)` in an `(n, θ)`-metric code lies in `[-1, 1]`. -/
theorem IsMetricCode.apply_mem_Icc {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (j k : Fin n) :
    f j (τ k) ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (hcode.abs_apply_le_one j k)

/-- Every off-diagonal pairing `f j (τ k)` (`j ≠ k`) in an `(n, θ)`-metric code lies in
`[-1, Real.cos θ]`. -/
theorem IsMetricCode.apply_mem_Icc_cos {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) {j k : Fin n} (hjk : j ≠ k) :
    f j (τ k) ∈ Set.Icc (-1 : ℝ) (Real.cos θ) :=
  ⟨(hcode.apply_mem_Icc j k).1, hcode.apply_le_cos hjk⟩

/-- Both `τ` and `f` in an `(n, θ)`-metric code are injective whenever `Real.cos θ < 1`. -/
theorem IsMetricCode.injective_of_cos_lt_one {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ}
    {θ : ℝ} {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (hcos : Real.cos θ < 1) :
    Function.Injective τ ∧ Function.Injective f := by
  refine ⟨?_, ?_⟩
  · intro j k hjk
    by_contra hne
    have hle := hcode.apply_le_cos hne
    rw [← hjk, hcode.apply_self j] at hle
    linarith
  · intro j k hjk
    by_contra hne
    have hle := hcode.apply_le_cos hne
    rw [hjk, hcode.apply_self k] at hle
    linarith

/-- Reindexing along an equivalence `e : Fin m ≃ Fin n` preserves `IsMetricCode`. -/
theorem IsMetricCode.comp_equiv {M : Type*} [MetricSpace M] {m₀ : M} {m n : ℕ} {θ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ f τ) (e : Fin m ≃ Fin n) :
    IsMetricCode m₀ θ (f ∘ e) (τ ∘ e) :=
  ⟨fun j ↦ hcode.norm_fun_eq_one (e j),
   fun j ↦ hcode.dist_eq_one (e j),
   fun j ↦ hcode.apply_self (e j),
   fun _ _ hjk ↦ hcode.apply_le_cos (e.injective.ne hjk)⟩

/-- Monotonicity of `IsMetricCode` in the threshold `Real.cos θ`. -/
theorem IsMetricCode.mono_cos {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ₁ θ₂ : ℝ}
    {f : Fin n → PointedLipschitzFun M m₀} {τ : Fin n → M}
    (hcode : IsMetricCode m₀ θ₁ f τ) (hcos : Real.cos θ₁ ≤ Real.cos θ₂) :
    IsMetricCode m₀ θ₂ f τ :=
  ⟨hcode.norm_fun_eq_one, hcode.dist_eq_one, hcode.apply_self,
   fun _ _ hjk ↦ (hcode.apply_le_cos hjk).trans hcos⟩

/-- Existence of an `(n, θ)`-metric code in a pointed metric space `(M, m₀)`. -/
@[expose]
def AdmitsMetricCode (M : Type*) [MetricSpace M] (m₀ : M) (n : ℕ) (θ : ℝ) : Prop :=
  ∃ (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M), IsMetricCode m₀ θ f τ

/-- Definitional unfolding of `AdmitsMetricCode`. -/
theorem admitsMetricCode_def (M : Type*) [MetricSpace M] (m₀ : M) (n : ℕ) (θ : ℝ) :
    AdmitsMetricCode M m₀ n θ ↔
      ∃ (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M), IsMetricCode m₀ θ f τ :=
  Iff.rfl

@[simp, grind =]
theorem admitsMetricCode_iff (M : Type*) [MetricSpace M] (m₀ : M) (n : ℕ) (θ : ℝ) :
    AdmitsMetricCode M m₀ n θ ↔
      ∃ (f : Fin n → PointedLipschitzFun M m₀) (τ : Fin n → M), IsMetricCode m₀ θ f τ :=
  Iff.rfl

/-- Every pointed metric space `(M, m₀)` admits the empty `0`-point metric code. -/
theorem admitsMetricCode_zero (M : Type*) [MetricSpace M] (m₀ : M) (θ : ℝ) :
    AdmitsMetricCode M m₀ 0 θ :=
  ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- Supremum of cardinalities `n` for which `(M, m₀)` admits an `(n, θ)`-metric code. -/
@[expose]
noncomputable def metricCodeMax (M : Type*) [MetricSpace M] (m₀ : M) (θ : ℝ) : ℕ :=
  sSup {n : ℕ | AdmitsMetricCode M m₀ n θ}

/-- Definitional formula for `metricCodeMax`. -/
theorem metricCodeMax_def (M : Type*) [MetricSpace M] (m₀ : M) (θ : ℝ) :
    metricCodeMax M m₀ θ = sSup {n : ℕ | AdmitsMetricCode M m₀ n θ} := rfl

/-- Upper-bound elimination principle for `metricCodeMax`: if every admissible metric code size
in `(M, m₀)` at angle `θ` is at most `B`, then `metricCodeMax M m₀ θ ≤ B`. -/
theorem metricCodeMax_le {M : Type*} [MetricSpace M] {m₀ : M} {B : ℕ} {θ : ℝ}
    (hB : ∀ n : ℕ, AdmitsMetricCode M m₀ n θ → n ≤ B) :
    metricCodeMax M m₀ θ ≤ B :=
  csSup_le ⟨0, admitsMetricCode_zero M m₀ θ⟩ hB

/-- Any admissible metric code size gives a lower bound on `metricCodeMax` whenever the set of
admissible code sizes is bounded above. -/
theorem le_metricCodeMax {M : Type*} [MetricSpace M] {m₀ : M} {n : ℕ} {θ : ℝ}
    (hbdd : BddAbove {k : ℕ | AdmitsMetricCode M m₀ k θ})
    (hadm : AdmitsMetricCode M m₀ n θ) :
    n ≤ metricCodeMax M m₀ θ :=
  le_csSup hbdd hadm

/-- The nonlinear kissing number of a pointed metric space `(M, m₀)`, corresponding to the
metric code problem at `θ = π / 3`. -/
@[expose]
noncomputable def nonlinearKissingNumber (M : Type*) [MetricSpace M] (m₀ : M) : ℕ :=
  metricCodeMax M m₀ (Real.pi / 3)

/-- Definitional formula for `nonlinearKissingNumber`. -/
theorem nonlinearKissingNumber_def (M : Type*) [MetricSpace M] (m₀ : M) :
    nonlinearKissingNumber M m₀ = metricCodeMax M m₀ (Real.pi / 3) := rfl

end MetricCode

/-! ### 3. Concrete Witnesses on `(ℝ, 0)` -/

section RealWitnesses

/-- Concrete `(2, π / 3)`-metric code on `(ℝ, 0)` formed by the pair `(id, -id)` and `(1, -1)`.
-/
theorem isMetricCode_realWitness :
    IsMetricCode (0 : ℝ) (Real.pi / 3)
      ![PointedLipschitzFun.idReal, -PointedLipschitzFun.idReal] ![(1 : ℝ), -1] := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases j <;> simp [PointedLipschitzFun.norm_idReal]
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · rw [Real.cos_pi_div_three]
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · simp; norm_num
    · simp; norm_num
    · exact (hjk rfl).elim

/-- The pointed metric space `(ℝ, 0)` admits a `(2, π / 3)`-metric code. -/
theorem admitsMetricCode_real_two_pi_div_three :
    AdmitsMetricCode ℝ 0 2 (Real.pi / 3) :=
  ⟨![PointedLipschitzFun.idReal, -PointedLipschitzFun.idReal], ![(1 : ℝ), -1],
    isMetricCode_realWitness⟩

private lemma card_le_two_of_admitsMetricCode_real {n : ℕ}
    (hadm : AdmitsMetricCode ℝ 0 n (Real.pi / 3)) : n ≤ 2 := by
  obtain ⟨f, τ, hcode⟩ := hadm
  have hcos_lt : Real.cos (Real.pi / 3) < 1 := by rw [Real.cos_pi_div_three]; norm_num
  have hinj : Function.Injective τ := (hcode.injective_of_cos_lt_one hcos_lt).1
  let sgn : Fin n → Bool := fun j ↦ decide (0 ≤ τ j)
  have hsgn_inj : Function.Injective sgn := by
    intro j k hjk
    have habs (i : Fin n) : |τ i| = 1 := by
      simpa [Real.dist_eq] using hcode.dist_eq_one i
    have hval : τ j = τ k := by
      by_cases hj : 0 ≤ τ j
      · have hk : 0 ≤ τ k := by simpa [sgn, hj] using hjk.symm
        rw [← abs_of_nonneg hj, ← abs_of_nonneg hk, habs j, habs k]
      · have hk : ¬ 0 ≤ τ k := by simpa [sgn, hj] using hjk.symm
        have hj' : τ j < 0 := lt_of_not_ge hj
        have hk' : τ k < 0 := lt_of_not_ge hk
        linarith [abs_of_neg hj', abs_of_neg hk', habs j, habs k]
    exact hinj hval
  simpa using Fintype.card_le_of_injective sgn hsgn_inj

/-- The nonlinear kissing number of `(ℝ, 0)` equals `2`. -/
theorem nonlinearKissingNumber_real_eq_two :
    nonlinearKissingNumber ℝ 0 = 2 := by
  have hbdd : BddAbove {k : ℕ | AdmitsMetricCode ℝ 0 k (Real.pi / 3)} :=
    ⟨2, fun _ hk ↦ card_le_two_of_admitsMetricCode_real hk⟩
  refine le_antisymm (metricCodeMax_le fun _ hk ↦ card_le_two_of_admitsMetricCode_real hk) ?_
  exact le_metricCodeMax hbdd admitsMetricCode_real_two_pi_div_three

/-- Negative non-tautology witness on `(ℝ, 0)`: the pair `(![0], ![1])` fails `IsMetricCode`
because `‖(0 : PointedLipschitzFun ℝ 0)‖ ≠ 1` and `(0 : PointedLipschitzFun ℝ 0) 1 ≠ 1`. -/
theorem not_isMetricCode_zero_real :
    ¬ IsMetricCode (0 : ℝ) (Real.pi / 3) ![(0 : PointedLipschitzFun ℝ 0)] ![(1 : ℝ)] := by
  intro hcode
  have hnorm := hcode.norm_fun_eq_one 0
  simp at hnorm

end RealWitnesses

end Papers.arxiv_2411_05047

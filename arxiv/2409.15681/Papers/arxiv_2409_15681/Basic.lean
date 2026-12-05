module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Alvarez Avendaño, Breitner
   Ocampo, Pedro Rizzo, "El Teorema de Gelfand Naimark desde una perspectiva Categ\'orica The
   Gelfand--Naimark Theorem from a Categorical Perspective", arXiv:2409.15681,
   https://arxiv.org/abs/2409.15681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.ContinuousMap.Units

/-!
# Basic Theory of Complex $C^*$-Algebras and Spectra

Formalization of Section 2 (`$C^*$-algebras`) of *El Teorema de Gelfand Naimark desde una
perspectiva Categ\'orica / The Gelfand--Naimark Theorem from a Categorical Perspective*
(`arXiv:2409.15681`) under standard Lean axioms, using Mathlib's `CStarAlgebra`,
`CommCStarAlgebra`, `NonUnitalCommCStarAlgebra`, `spectrum`, `resolventSet`, and `spectralRadius`.

## Main declarations

* `complexCommCStarAlgebra`, `continuousMapCommCStarAlgebra`, `continuousMap_one_apply`,
  `zeroAtInftyNonUnitalCommCStarAlgebra`, `boundedLinearMapCStarAlgebra`,
  `matrixCStarAlgebra`, `matrix_not_comm`: concrete examples of commutative, non-unital, and
  non-commutative complex $C^*$-algebras.
* `norm_star_eq`, `isometry_star`, `star_one_eq`, `norm_one_eq_one`: basic involution and unit
  norm identities.
* `geometric_series_isUnit`, `geometric_series_hasSum_unit_inv`, `geometric_series_unit_inv_eq`:
  invertibility of $1 - a$ and absolute convergence of the geometric series $\sum a^n$ when
  $\|a\| < 1$.
* `isUnit_of_norm_sub_lt`, `isOpen_units_set`, `isUnit_smul_one_sub_of_norm_lt`: perturbation of
  units, openness of the unit group, and exterior invertibility of $\lambda \cdot 1 - a$ for
  $\|a\| < \|\lambda\|$.
* `invMonoidHom`, `invContinuousMonoidHom`, `inv_monoidHom_and_continuous`,
  `continuousOn_ringInverse_units`: continuity of inversion as a group endomorphism of the unit
  group of a commutative unital $C^*$-algebra.
* `matrix_mem_spectrum_iff_exists_nonzero_mulVec`, `continuousMap_spectrum_eq_range`,
  `spectrum_polynomial_aeval`, `resolventSet_isOpen`, `spectrum_isClosed`, `spectrum_isBounded`,
  `spectrum_isCompact`, `resolventFn`, `coe_resolventFn`, `continuous_resolventFn`,
  `resolventFn_sub_resolventFn`, `norm_resolvent_le_of_norm_lt`, `hasDerivAt_resolvent`,
  `resolvent_tendsto_cobounded`, `spectrum_nonempty`: spectral theory, polynomial spectral mapping,
  compactness, resolvent map, and nonemptiness of the spectrum.
* `starAlgHom_norm_le`, `starAlgHom_continuous`, `gelfandMazurStarAlgEquiv`,
  `isometry_gelfandMazurStarAlgEquiv`, `gelfandMazurStarAlgEquiv_norm_map`: continuity of
  characters and the Gelfand--Mazur isometric $*$-isomorphism onto $\mathbb{C}$.
* `continuousMap_spectralRadius_eq_norm`, `continuousMap_toReal_spectralRadius_eq_norm`,
  `spectralRadius_formula`, `starAlgEquiv_isometry`, `starAlgEquiv_norm_map`,
  `cstarAlgebra_norm_unique`, `cstarAlgebra_norm_unique_of_eq`,
  `matrix_two_nilpotent_spectralRadius_lt_norm`: spectral radius formula, uniqueness of the
  $C^*$-norm, and non-commutative strict inequality witness.

## Source correspondence

* Section 2:
  * `\label{def*algebra}`, `\label{defC*algebra}`: Mathlib `StarRing`/`StarModule`/`CStarAlgebra`
    and `norm_star_eq`, `isometry_star`, `star_one_eq`, `norm_one_eq_one`
  * Example 2.3: `complexCommCStarAlgebra`
  * Example 2.4: `continuousMapCommCStarAlgebra`, `continuousMap_one_apply`
  * Example 2.5: `zeroAtInftyNonUnitalCommCStarAlgebra`
  * Example 2.6: `boundedLinearMapCStarAlgebra`, `matrixCStarAlgebra`, `matrix_not_comm`
  * `\label{lemma_inverses_form}`: `geometric_series_isUnit`, `geometric_series_hasSum_unit_inv`,
    `geometric_series_unit_inv_eq`
  * `\label{espectroacotado}`: `isUnit_of_norm_sub_lt`, `isOpen_units_set`,
    `isUnit_smul_one_sub_of_norm_lt`
  * `\label{funct_inv_cont}`: `invMonoidHom`, `invContinuousMonoidHom`,
    `inv_monoidHom_and_continuous`, `continuousOn_ringInverse_units`
  * `\label{def_Resolvente_Espectro}`: Mathlib `resolventSet`, `spectrum`, plus
    `matrix_mem_spectrum_iff_exists_nonzero_mulVec` and `continuousMap_spectrum_eq_range`
  * `\label{TeoremaEspectroPoli}`: `spectrum_polynomial_aeval`
  * `\label{espectrocompacto}`: `spectrum_isBounded`, `resolventSet_isOpen`, `spectrum_isClosed`,
    `spectrum_isCompact`
  * Resolvent function: `resolventFn`, `coe_resolventFn`, `continuous_resolventFn`,
    `resolventFn_sub_resolventFn`
  * `\label{espectronovacio}`: `norm_resolvent_le_of_norm_lt`, `hasDerivAt_resolvent`,
    `resolvent_tendsto_cobounded`, `spectrum_nonempty`
  * $*$-homomorphisms and `\label{GMazur}`: `starAlgHom_norm_le`, `starAlgHom_continuous`,
    `gelfandMazurStarAlgEquiv`, `isometry_gelfandMazurStarAlgEquiv`,
    `gelfandMazurStarAlgEquiv_norm_map`
  * `\label{rad_norma_C}`: `continuousMap_spectralRadius_eq_norm`,
    `continuousMap_toReal_spectralRadius_eq_norm`
  * `\label{radius_formula_theorem}`: `spectralRadius_formula`, `starAlgEquiv_isometry`,
    `starAlgEquiv_norm_map`, `cstarAlgebra_norm_unique`, `cstarAlgebra_norm_unique_of_eq`,
    `matrix_two_nilpotent_spectralRadius_lt_norm`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_15681

open Filter Topology
open scoped ENNReal NNReal Polynomial ZeroAtInfty

section BasicProperties

/-- The involution on any (possibly non-unital) complex $C^*$-algebra is norm-preserving. -/
theorem norm_star_eq {A : Type*} [NonUnitalCStarAlgebra A] (a : A) : ‖star a‖ = ‖a‖ :=
  norm_star a

/-- The involution on any (possibly non-unital) complex $C^*$-algebra is an isometry. -/
theorem isometry_star (A : Type*) [NonUnitalCStarAlgebra A] : Isometry (star : A → A) :=
  star_isometry

/-- The multiplicative identity in a unital complex $C^*$-algebra is self-adjoint. -/
theorem star_one_eq {A : Type*} [CStarAlgebra A] : star (1 : A) = 1 :=
  star_one A

/-- In a nontrivial unital complex $C^*$-algebra, the multiplicative identity has norm `1`. -/
theorem norm_one_eq_one (A : Type*) [CStarAlgebra A] [Nontrivial A] : ‖(1 : A)‖ = 1 :=
  CStarRing.norm_one

end BasicProperties

section Examples

/-- The complex numbers $\mathbb{C}$ form a commutative unital $C^*$-algebra under complex
conjugation and the modulus. -/
@[instance_reducible] noncomputable def complexCommCStarAlgebra : CommCStarAlgebra ℂ :=
  inferInstance

/-- Continuous complex-valued functions `C(X, ℂ)` on a compact topological space `X` form a
commutative unital $C^*$-algebra under the supremum norm and pointwise conjugation. -/
@[instance_reducible] noncomputable def continuousMapCommCStarAlgebra (X : Type*)
    [TopologicalSpace X] [CompactSpace X] : CommCStarAlgebra C(X, ℂ) :=
  inferInstance

/-- The multiplicative unit of `C(X, ℂ)` is the constant function `1`. -/
theorem continuousMap_one_apply {X : Type*} [TopologicalSpace X] (x : X) :
    (1 : C(X, ℂ)) x = 1 :=
  rfl

/-- Continuous complex-valued functions vanishing at infinity `C₀(X, ℂ)` on a topological space
`X` form a (possibly non-unital) commutative $C^*$-algebra. -/
@[instance_reducible] noncomputable def zeroAtInftyNonUnitalCommCStarAlgebra (X : Type*)
    [TopologicalSpace X] : NonUnitalCommCStarAlgebra C₀(X, ℂ) :=
  inferInstance

/-- The bounded linear operators `H →L[ℂ] H` on a complex Hilbert space `H` form a unital
$C^*$-algebra under operator composition, the operator norm, and the Hilbert-space adjoint. -/
@[instance_reducible] noncomputable def boundedLinearMapCStarAlgebra (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    CStarAlgebra (H →L[ℂ] H) :=
  inferInstance

open scoped Matrix.Norms.L2Operator in
/-- Square complex matrices `Matrix (Fin n) (Fin n) ℂ` equipped with the $L^2$ operator norm and
conjugate transpose form a unital $C^*$-algebra. -/
@[instance_reducible] noncomputable def matrixCStarAlgebra (n : ℕ) :
    CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.instCStarAlgebra

/-- For $n \ge 2$, the matrix $C^*$-algebra `Matrix (Fin n) (Fin n) ℂ` is non-commutative. -/
theorem matrix_not_comm {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A * B ≠ B * A := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  refine ⟨Matrix.single i₀ i₁ (1 : ℂ), Matrix.single i₁ i₀ (1 : ℂ), fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h i₀) i₀
  simp [Matrix.mul_apply, Matrix.single_apply, i₀, i₁] at h00

end Examples

section UnitsAndGeometricSeries

/-- If `a` is an element of a commutative unital $C^*$-algebra with `‖a‖ < 1`, then `1 - a` is a
unit, the geometric series converges absolutely (`Summable (fun n ↦ ‖a ^ n‖)`), and
`∑' n, a ^ n` converges to the inverse of `Units.oneSub a h`. -/
theorem geometric_series_isUnit {A : Type*} [CommCStarAlgebra A] {a : A} (h : ‖a‖ < 1) :
    IsUnit (1 - a) ∧ Summable (fun n : ℕ ↦ ‖a ^ n‖) ∧
      HasSum (fun n : ℕ ↦ a ^ n) (↑(Units.oneSub a h)⁻¹) := by
  refine ⟨isUnit_one_sub_of_norm_lt_one h, summable_norm_geometric_of_norm_lt_one h, ?_⟩
  simpa [← Ring.inverse_unit (Units.oneSub a h), Units.val_oneSub] using
    hasSum_geom_series_inverse a h

/-- For `‖a‖ < 1`, the geometric series `∑ n, a ^ n` sums to the inverse of any unit witness
for `1 - a`. -/
theorem geometric_series_hasSum_unit_inv {A : Type*} [CommCStarAlgebra A] {a : A} (h : ‖a‖ < 1)
    (hu : IsUnit (1 - a)) : HasSum (fun n : ℕ ↦ a ^ n) (↑hu.unit⁻¹) := by
  have hEq : hu.unit = Units.oneSub a h := Units.ext hu.unit_spec
  rw [hEq]
  exact (geometric_series_isUnit h).2.2

/-- For `‖a‖ < 1`, the inverse of any unit witness for `1 - a` equals `∑' n : ℕ, a ^ n`. -/
theorem geometric_series_unit_inv_eq {A : Type*} [CommCStarAlgebra A] {a : A} (h : ‖a‖ < 1)
    (hu : IsUnit (1 - a)) : (↑hu.unit⁻¹ : A) = ∑' n : ℕ, a ^ n :=
  (geometric_series_hasSum_unit_inv h hu).tsum_eq.symm

/-- Perturbation of units: if `a` is a unit and `b` satisfies `‖(a : A) - b‖ < (‖(↑a⁻¹ : A)‖)⁻¹`,
then `b` is a unit, the Neumann series `∑ n, (↑a⁻¹ * (↑a - b)) ^ n * ↑a⁻¹` converges absolutely,
and it sums to `b⁻¹`. -/
theorem isUnit_of_norm_sub_lt {A : Type*} [CommCStarAlgebra A] {a : Aˣ} {b : A}
    (h : ‖(a : A) - b‖ < (‖(↑a⁻¹ : A)‖)⁻¹) :
    IsUnit b ∧ Summable (fun n : ℕ ↦ ‖(↑a⁻¹ * ((a : A) - b)) ^ n * ↑a⁻¹‖) ∧
      ∀ (hb : IsUnit b),
        HasSum (fun n : ℕ ↦ (↑a⁻¹ * ((a : A) - b)) ^ n * ↑a⁻¹) (↑hb.unit⁻¹) := by
  have hpos : 0 < ‖(↑a⁻¹ : A)‖ := by
    by_contra! hle
    have hz : (↑a⁻¹ : A) = 0 := norm_le_zero_iff.mp hle
    have hlt : ‖(a : A) - b‖ < 0 := by simpa [hz] using h
    exact (norm_nonneg ((a : A) - b)).not_gt hlt
  have hlt : ‖↑a⁻¹ * ((a : A) - b)‖ < 1 := calc
    ‖↑a⁻¹ * ((a : A) - b)‖ ≤ ‖(↑a⁻¹ : A)‖ * ‖(a : A) - b‖ := norm_mul_le _ _
    _ < ‖(↑a⁻¹ : A)‖ * (‖(↑a⁻¹ : A)‖)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  let u₁ : Aˣ := Units.oneSub (↑a⁻¹ * ((a : A) - b)) hlt
  let u : Aˣ := a * u₁
  have hu_val : (u : A) = b := by
    calc
      (u : A) = (a : A) * (1 - ↑a⁻¹ * ((a : A) - b)) := rfl
      _ = (a : A) - ((a : A) * ↑a⁻¹) * ((a : A) - b) := by
        rw [mul_sub, mul_one, mul_assoc]
      _ = b := by simp
  refine ⟨⟨u, hu_val⟩, ?_, fun hb ↦ ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_mul_le _ _) ?_
    exact (geometric_series_isUnit hlt).2.1.mul_right ‖(↑a⁻¹ : A)‖
  · have hEq : hb.unit = u := Units.ext (hb.unit_spec.trans hu_val.symm)
    have hinv : (↑hb.unit⁻¹ : A) = ↑u₁⁻¹ * ↑a⁻¹ := by
      rw [hEq, mul_inv_rev, Units.val_mul]
    rw [hinv]
    exact (geometric_series_isUnit hlt).2.2.mul_right (↑a⁻¹ : A)

/-- The set of invertible elements in a commutative unital $C^*$-algebra is open. -/
theorem isOpen_units_set (A : Type*) [CommCStarAlgebra A] : IsOpen {x : A | IsUnit x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨a, rfl⟩
  rcases subsingleton_or_nontrivial A with _ | _
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [Subsingleton.elim y (a : A)]
    exact a.isUnit
  · have hpos : 0 < (‖(↑a⁻¹ : A)‖)⁻¹ := inv_pos.mpr (Units.norm_pos a⁻¹)
    refine ⟨(‖(↑a⁻¹ : A)‖)⁻¹, hpos, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    exact (isUnit_of_norm_sub_lt hy).1

/-- Exterior invertibility: if `a` and `z : ℂ` satisfy `‖a‖ < ‖z‖`, then `z • (1 : A) - a` is a
unit, the series `∑ n, z⁻¹ • (z⁻¹ • a) ^ n` converges absolutely, and it sums to the inverse
of `z • (1 : A) - a`. -/
theorem isUnit_smul_one_sub_of_norm_lt {A : Type*} [CommCStarAlgebra A] {a : A} {z : ℂ}
    (h : ‖a‖ < ‖z‖) :
    IsUnit (z • (1 : A) - a) ∧ Summable (fun n : ℕ ↦ ‖z⁻¹ • (z⁻¹ • a) ^ n‖) ∧
      ∀ (hu : IsUnit (z • (1 : A) - a)),
        HasSum (fun n : ℕ ↦ z⁻¹ • (z⁻¹ • a) ^ n) (↑hu.unit⁻¹) := by
  have hz_pos : 0 < ‖z‖ := (norm_nonneg a).trans_lt h
  have hz : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hlt : ‖z⁻¹ • a‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc
      ‖z‖⁻¹ * ‖a‖ < ‖z‖⁻¹ * ‖z‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hz_pos.ne'
  let u₁ : Aˣ := Units.oneSub (z⁻¹ • a) hlt
  let zu : Aˣ := Units.map (algebraMap ℂ A).toMonoidHom (Units.mk0 z hz)
  let u : Aˣ := zu * u₁
  have hzu_val : (zu : A) = z • (1 : A) := by
    simp [zu, Algebra.algebraMap_eq_smul_one]
  have hzu_inv : (↑zu⁻¹ : A) = z⁻¹ • (1 : A) := by
    simp [zu, Algebra.algebraMap_eq_smul_one]
  have hu_val : (u : A) = z • (1 : A) - a := by
    calc
      (u : A) = z • (1 - z⁻¹ • a) := by simp [u, hzu_val, u₁]
      _ = z • (1 : A) - a := by simp [smul_sub, smul_smul, hz]
  refine ⟨⟨u, hu_val⟩, ?_, fun hu ↦ ?_⟩
  · have hnorm : (fun n : ℕ ↦ ‖z⁻¹ • (z⁻¹ • a) ^ n‖) =
        fun n : ℕ ↦ ‖z⁻¹‖ * ‖(z⁻¹ • a) ^ n‖ := by
      ext n
      rw [norm_smul]
    rw [hnorm]
    exact (geometric_series_isUnit hlt).2.1.mul_left ‖z⁻¹‖
  · have hEq : hu.unit = u := Units.ext (hu.unit_spec.trans hu_val.symm)
    have hinv : (↑hu.unit⁻¹ : A) = z⁻¹ • (↑u₁⁻¹ : A) := by
      rw [hEq, mul_inv_rev, Units.val_mul, hzu_inv, mul_smul_comm, mul_one]
    rw [hinv]
    exact (geometric_series_isUnit hlt).2.2.const_smul z⁻¹

end UnitsAndGeometricSeries

section InversionContinuity

/-- The group inversion homomorphism `a ↦ a⁻¹` on the units `Aˣ` of a commutative unital
$C^*$-algebra. -/
def invMonoidHom (A : Type*) [CommCStarAlgebra A] : Aˣ →* Aˣ where
  toFun := Inv.inv
  map_one' := inv_one
  map_mul' := mul_inv

@[simp]
theorem invMonoidHom_apply {A : Type*} [CommCStarAlgebra A] (a : Aˣ) :
    invMonoidHom A a = a⁻¹ :=
  rfl

/-- In a commutative unital $C^*$-algebra, group inversion on `Aˣ` is a continuous group
homomorphism. -/
theorem inv_monoidHom_and_continuous (A : Type*) [CommCStarAlgebra A] :
    Continuous (Inv.inv : Aˣ → Aˣ) ∧ Continuous (invMonoidHom A) :=
  ⟨continuous_inv, continuous_inv⟩

/-- The group inversion map `a ↦ a⁻¹` bundled as a continuous group homomorphism `Aˣ →ₜ* Aˣ`. -/
def invContinuousMonoidHom (A : Type*) [CommCStarAlgebra A] : Aˣ →ₜ* Aˣ where
  toMonoidHom := invMonoidHom A
  continuous_toFun := (inv_monoidHom_and_continuous A).1

/-- Applying `invContinuousMonoidHom` to a unit returns its inverse. -/
@[simp]
theorem invContinuousMonoidHom_apply {A : Type*} [CommCStarAlgebra A] (a : Aˣ) :
    invContinuousMonoidHom A a = a⁻¹ :=
  rfl

/-- In a commutative unital $C^*$-algebra, `Ring.inverse` is continuous on the open set of
invertible elements with respect to the ambient norm topology. -/
theorem continuousOn_ringInverse_units (A : Type*) [CommCStarAlgebra A] :
    ContinuousOn (Ring.inverse : A → A) {x : A | IsUnit x} := by
  intro x hx
  exact (NormedRing.inverse_continuousAt hx.unit).continuousWithinAt

end InversionContinuity

section SpectrumAndResolvent

/-- The spectrum of a square complex matrix `M` consists precisely of its eigenvalues. -/
theorem matrix_mem_spectrum_iff_exists_nonzero_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ M ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ Matrix.mulVec (M - z • (1 : Matrix (Fin n) (Fin n) ℂ)) v = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rw [← neg_sub M (z • (1 : Matrix (Fin n) (Fin n) ℂ)), IsUnit.neg_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]

/-- For a continuous function `f : C(X, ℂ)` on a topological space `X`, the spectrum of `f`
coincides with the range of `f`. -/
theorem continuousMap_spectrum_eq_range {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) :
    spectrum ℂ f = Set.range f :=
  ContinuousMap.spectrum_eq_range f

/-- Polynomial spectral mapping theorem in any commutative unital $C^*$-algebra (including the
trivial zero algebra). -/
theorem spectrum_polynomial_aeval {A : Type*} [CommCStarAlgebra A] (a : A) (p : ℂ[X]) :
    spectrum ℂ (Polynomial.aeval a p) = (fun z ↦ Polynomial.eval z p) '' spectrum ℂ a := by
  rcases subsingleton_or_nontrivial A with _ | _
  · simp [spectrum.of_subsingleton]
  · exact spectrum.map_polynomial_aeval a p

/-- The resolvent set of an element in a commutative unital $C^*$-algebra is open in
$\mathbb{C}$. -/
theorem resolventSet_isOpen {A : Type*} [CommCStarAlgebra A] (a : A) :
    IsOpen (resolventSet ℂ a) :=
  spectrum.isOpen_resolventSet a

/-- The spectrum of an element in a commutative unital $C^*$-algebra is closed in $\mathbb{C}$. -/
theorem spectrum_isClosed {A : Type*} [CommCStarAlgebra A] (a : A) :
    IsClosed (spectrum ℂ a) :=
  spectrum.isClosed a

/-- The spectrum of an element in a commutative unital $C^*$-algebra is bounded in
$\mathbb{C}$. -/
theorem spectrum_isBounded {A : Type*} [CommCStarAlgebra A] (a : A) :
    Bornology.IsBounded (spectrum ℂ a) :=
  spectrum.isBounded a

/-- The spectrum of an element in a commutative unital $C^*$-algebra is compact in
$\mathbb{C}$. -/
theorem spectrum_isCompact {A : Type*} [CommCStarAlgebra A] (a : A) :
    IsCompact (spectrum ℂ a) :=
  spectrum.isCompact a

/-- The resolvent function `z ↦ (z • 1 - a)⁻¹` mapping the resolvent set `resolventSet ℂ a` into
the unit group `Aˣ`. -/
noncomputable def resolventFn {A : Type*} [CommCStarAlgebra A] (a : A) :
    resolventSet ℂ a → Aˣ :=
  fun z ↦ (spectrum.mem_resolventSet_iff.mp z.2).unit⁻¹

@[simp]
theorem coe_resolventFn {A : Type*} [CommCStarAlgebra A] (a : A) (z : resolventSet ℂ a) :
    (resolventFn a z : A) = _root_.resolvent a z.1 :=
  (spectrum.resolvent_eq z.2).symm

@[simp]
theorem resolventFn_inv {A : Type*} [CommCStarAlgebra A] (a : A) (z : resolventSet ℂ a) :
    (resolventFn a z)⁻¹ = (spectrum.mem_resolventSet_iff.mp z.2).unit :=
  inv_inv _

/-- The resolvent function `resolventFn a : resolventSet ℂ a → Aˣ` is continuous. -/
theorem continuous_resolventFn {A : Type*} [CommCStarAlgebra A] (a : A) :
    Continuous (resolventFn a) := by
  have hval : Continuous (fun z : resolventSet ℂ a ↦ (resolventFn a z : A)) := by
    simp_rw [coe_resolventFn, _root_.resolvent]
    refine ContinuousOn.comp_continuous (continuousOn_ringInverse_units A) ?_ fun z ↦ z.2
    exact (continuous_algebraMap ℂ A).comp continuous_subtype_val |>.sub continuous_const
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  simp_rw [resolventFn_inv]
  have hfun : (fun z : resolventSet ℂ a ↦
      ((spectrum.mem_resolventSet_iff.mp z.2).unit : A)) =
      fun z : resolventSet ℂ a ↦ algebraMap ℂ A z.1 - a := by
    ext z
    exact (spectrum.mem_resolventSet_iff.mp z.2).unit_spec
  rw [hfun]
  exact (continuous_algebraMap ℂ A).comp continuous_subtype_val |>.sub continuous_const

/-- The resolvent identity for `resolventFn a`. -/
theorem resolventFn_sub_resolventFn {A : Type*} [CommCStarAlgebra A] (a : A)
    (w z : resolventSet ℂ a) :
    (resolventFn a w : A) - (resolventFn a z : A) =
      (z.1 - w.1) • ((resolventFn a w : A) * (resolventFn a z : A)) := by
  have hw_spec : ((spectrum.mem_resolventSet_iff.mp w.2).unit : A) = algebraMap ℂ A w.1 - a :=
    (spectrum.mem_resolventSet_iff.mp w.2).unit_spec
  have hz_spec : ((spectrum.mem_resolventSet_iff.mp z.2).unit : A) = algebraMap ℂ A z.1 - a :=
    (spectrum.mem_resolventSet_iff.mp z.2).unit_spec
  have hw_mul : (resolventFn a w : A) * (algebraMap ℂ A w.1 - a) = 1 := by
    rw [← hw_spec, resolventFn, Units.inv_mul]
  have hz_mul : (algebraMap ℂ A z.1 - a) * (resolventFn a z : A) = 1 := by
    rw [← hz_spec, resolventFn, Units.mul_inv]
  have hdiff : (algebraMap ℂ A z.1 - a) - (algebraMap ℂ A w.1 - a) = (z.1 - w.1) • (1 : A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  calc
    (resolventFn a w : A) - (resolventFn a z : A)
        = (resolventFn a w : A) * 1 - 1 * (resolventFn a z : A) := by
          rw [mul_one, one_mul]
    _ = (resolventFn a w : A) * ((algebraMap ℂ A z.1 - a) * (resolventFn a z : A)) -
          ((resolventFn a w : A) * (algebraMap ℂ A w.1 - a)) * (resolventFn a z : A) := by
          rw [hz_mul, hw_mul]
    _ = (resolventFn a w : A) * ((algebraMap ℂ A z.1 - a) - (algebraMap ℂ A w.1 - a)) *
          (resolventFn a z : A) := by
          ring
    _ = (resolventFn a w : A) * ((z.1 - w.1) • (1 : A)) * (resolventFn a z : A) := by
          rw [hdiff]
    _ = (z.1 - w.1) • ((resolventFn a w : A) * (resolventFn a z : A)) := by
          simp

/-- Norm bound on the resolvent exterior to the disk of radius `‖a‖`. -/
theorem norm_resolvent_le_of_norm_lt {A : Type*} [CommCStarAlgebra A] {a : A} {z : ℂ}
    (h : ‖a‖ < ‖z‖) : ‖_root_.resolvent a z‖ ≤ (‖z‖ - ‖a‖)⁻¹ := by
  have hz_pos : 0 < ‖z‖ := (norm_nonneg a).trans_lt h
  obtain ⟨hu, hsum_norm, hsum⟩ := isUnit_smul_one_sub_of_norm_lt h
  have hres : _root_.resolvent a z = ↑hu.unit⁻¹ := by
    rw [_root_.resolvent, Algebra.algebraMap_eq_smul_one, ← Ring.inverse_unit hu.unit,
      hu.unit_spec]
  rw [hres]
  have hle : ‖(↑hu.unit⁻¹ : A)‖ ≤ ∑' n : ℕ, ‖z⁻¹ • (z⁻¹ • a) ^ n‖ := by
    rw [← (hsum hu).tsum_eq]
    exact norm_tsum_le_tsum_norm hsum_norm
  have hq : ‖z‖⁻¹ * ‖a‖ < 1 := by
    calc
      ‖z‖⁻¹ * ‖a‖ < ‖z‖⁻¹ * ‖z‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hz_pos.ne'
  have hpow : ∀ n : ℕ, ‖z⁻¹ • (z⁻¹ • a) ^ n‖ ≤ ‖z‖⁻¹ * (‖z‖⁻¹ * ‖a‖) ^ n := by
    intro n
    rw [norm_smul, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases n with
    | zero =>
      simp only [pow_zero]
      rcases subsingleton_or_nontrivial A with _ | _
      · simp [Subsingleton.elim (1 : A) 0]
      · rw [norm_one]
    | succ m =>
      simpa [norm_smul, norm_inv] using norm_pow_le' (z⁻¹ • a) m.succ_pos
  have hsum_r : Summable (fun n : ℕ ↦ ‖z‖⁻¹ * (‖z‖⁻¹ * ‖a‖) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left _
  have hgeom : (∑' n : ℕ, ‖z⁻¹ • (z⁻¹ • a) ^ n‖) ≤ ‖z‖⁻¹ * (1 - ‖z‖⁻¹ * ‖a‖)⁻¹ := by
    calc
      (∑' n : ℕ, ‖z⁻¹ • (z⁻¹ • a) ^ n‖) ≤ ∑' n : ℕ, ‖z‖⁻¹ * (‖z‖⁻¹ * ‖a‖) ^ n :=
        hsum_norm.tsum_le_tsum hpow hsum_r
      _ = ‖z‖⁻¹ * (1 - ‖z‖⁻¹ * ‖a‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq]
  have hid : ‖z‖⁻¹ * (1 - ‖z‖⁻¹ * ‖a‖)⁻¹ = (‖z‖ - ‖a‖)⁻¹ := by
    rw [← mul_inv_rev]
    congr 1
    rw [sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ hz_pos.ne', one_mul]
  exact hle.trans (hgeom.trans_eq hid)

/-- The resolvent map `z ↦ resolvent a z` is complex-differentiable on the resolvent set with
derivative `-(resolvent a z ^ 2)`. -/
theorem hasDerivAt_resolvent {A : Type*} [CommCStarAlgebra A] {a : A} {z : ℂ}
    (hz : z ∈ resolventSet ℂ a) :
    HasDerivAt (_root_.resolvent a) (-_root_.resolvent a z ^ 2) z :=
  spectrum.hasDerivAt_resolvent_const_left hz

/-- The resolvent map tends to `0` as `‖z‖ → ∞`. -/
theorem resolvent_tendsto_cobounded {A : Type*} [CommCStarAlgebra A] (a : A) :
    Tendsto (_root_.resolvent a) (Bornology.cobounded ℂ) (𝓝 0) :=
  spectrum.resolvent_tendsto_cobounded a

/-- Every element in a nontrivial commutative unital $C^*$-algebra has nonempty spectrum. -/
theorem spectrum_nonempty {A : Type*} [CommCStarAlgebra A] [Nontrivial A] (a : A) :
    (spectrum ℂ a).Nonempty :=
  spectrum.nonempty a

end SpectrumAndResolvent

section GelfandMazur

/-- Every unital $*$-homomorphism `A →⋆ₐ[ℂ] ℂ` on a unital $C^*$-algebra is norm-contractive. -/
theorem starAlgHom_norm_le {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] ℂ) (a : A) :
    ‖φ a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le φ a

/-- Every unital $*$-homomorphism `A →⋆ₐ[ℂ] ℂ` on a unital $C^*$-algebra is continuous. -/
theorem starAlgHom_continuous {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] ℂ) :
    Continuous φ :=
  AlgHom.toContinuousLinearMap φ.toAlgHom |>.continuous

/-- Gelfand--Mazur theorem: any nontrivial unital $C^*$-algebra in which every nonzero element is
invertible is $*$-isomorphic to $\mathbb{C}$. -/
noncomputable def gelfandMazurStarAlgEquiv {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) : A ≃⋆ₐ[ℂ] ℂ :=
  let hA : ∀ {a : A}, IsUnit a ↔ a ≠ 0 := fun {a} ↦ ⟨IsUnit.ne_zero, hdiv a⟩
  let e : ℂ ≃ₐ[ℂ] A := NormedRing.algEquivComplexOfComplete hA
  { toFun := e.symm
    invFun := e
    left_inv := e.right_inv
    right_inv := e.left_inv
    map_mul' := e.symm.map_mul
    map_add' := e.symm.map_add
    map_smul' := fun z a ↦ map_smul e.symm z a
    map_star' := fun a ↦ by
      have ha : a = e (e.symm a) := (e.apply_symm_apply a).symm
      have he : ∀ z : ℂ, e z = z • (1 : A) := fun z ↦ by
        simp [e, Algebra.algebraMap_eq_smul_one]
      have hstar : star a = e (star (e.symm a)) := by
        rw [he, ← star_one A, ← star_smul, ← he, ← ha]
      calc
        e.symm (star a) = e.symm (e (star (e.symm a))) := by rw [hstar]
        _ = star (e.symm a) := e.symm_apply_apply _ }

/-- The inverse of `gelfandMazurStarAlgEquiv hdiv` embeds `ℂ` into `A` via scalar
multiplication of `1`. -/
@[simp]
theorem gelfandMazurStarAlgEquiv_symm_apply {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (z : ℂ) :
    (gelfandMazurStarAlgEquiv hdiv).symm z = z • (1 : A) := by
  let hA : ∀ {a : A}, IsUnit a ↔ a ≠ 0 := fun {a} ↦ ⟨IsUnit.ne_zero, hdiv a⟩
  let e : ℂ ≃ₐ[ℂ] A := NormedRing.algEquivComplexOfComplete hA
  change e z = z • (1 : A)
  calc
    e z = e (z • (1 : ℂ)) := by simp
    _ = z • e (1 : ℂ) := map_smul e z 1
    _ = z • (1 : A) := by rw [map_one]

/-- The Gelfand--Mazur $*$-equivalence `gelfandMazurStarAlgEquiv hdiv` is an isometry. -/
theorem isometry_gelfandMazurStarAlgEquiv {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    Isometry (gelfandMazurStarAlgEquiv hdiv) :=
  StarAlgEquiv.isometry (gelfandMazurStarAlgEquiv hdiv)

/-- The Gelfand--Mazur $*$-equivalence preserves norms:
`‖gelfandMazurStarAlgEquiv hdiv a‖ = ‖a‖`. -/
theorem gelfandMazurStarAlgEquiv_norm_map {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (a : A) :
    ‖gelfandMazurStarAlgEquiv hdiv a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (gelfandMazurStarAlgEquiv hdiv) a

end GelfandMazur

section SpectralRadiusAndNormUniqueness

/-- For a continuous function `f : C(X, ℂ)` on a compact space `X`, the spectral radius equals
`‖f‖₊`. -/
theorem continuousMap_spectralRadius_eq_norm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) : spectralRadius ℂ f = ‖f‖₊ :=
  IsStarNormal.spectralRadius_eq_nnNorm f

/-- Real-valued version of `continuousMap_spectralRadius_eq_norm`:
`(spectralRadius ℂ f).toReal = ‖f‖`. -/
theorem continuousMap_toReal_spectralRadius_eq_norm {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (f : C(X, ℂ)) : (spectralRadius ℂ f).toReal = ‖f‖ := by
  simp [continuousMap_spectralRadius_eq_norm f]

/-- Gelfand's spectral radius formula in a commutative unital $C^*$-algebra, together with its
real `gelfandRadius` and `Filter.liminf` formulations and the self-adjoint equality
`r(a) = ‖a‖`. -/
theorem spectralRadius_formula {A : Type*} [CommCStarAlgebra A] (a : A) :
    Tendsto (fun n : ℕ ↦ (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 (spectralRadius ℂ a)) ∧
      Tendsto (fun n : ℕ ↦ ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (gelfandRadius a)) ∧
      (spectralRadius ℂ a).toReal = gelfandRadius a ∧
      Filter.liminf (fun n : ℕ ↦ ‖a ^ n‖ ^ (1 / (n : ℝ))) Filter.atTop = gelfandRadius a ∧
      (IsSelfAdjoint a → spectralRadius ℂ a = ‖a‖₊) := by
  have h1 := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius a
  have h2 : Tendsto (fun n : ℕ ↦ ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (gelfandRadius a)) := by
    simpa only [one_div] using tendsto_gelfandRadius a
  have h3 : (spectralRadius ℂ a).toReal = gelfandRadius a := by
    rw [spectrum.spectralRadius_eq_gelfandRadius a, ENNReal.toReal_ofReal (gelfandRadius_nonneg a)]
  refine ⟨h1, h2, h3, h2.liminf_eq, fun ha ↦ ha.spectralRadius_eq_nnNorm⟩

/-- Any unital $*$-algebra equivalence between unital $C^*$-algebras is an isometry. -/
theorem starAlgEquiv_isometry {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A ≃⋆ₐ[ℂ] B) : Isometry φ :=
  StarAlgEquiv.isometry φ

/-- Any unital $*$-algebra equivalence between unital $C^*$-algebras preserves norms. -/
theorem starAlgEquiv_norm_map {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A ≃⋆ₐ[ℂ] B) (a : A) : ‖φ a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map φ a

private def WithCStar {A : Type*} (_ : CStarAlgebra A) : Type _ :=
  A

private noncomputable instance {A : Type*} (c : CStarAlgebra A) : CStarAlgebra (WithCStar c) :=
  c

private lemma star_eq_of_heq {A : Type*} {r₁ r₂ : Ring A}
    {sr₁ : let _ := r₁; StarRing A} {sr₂ : let _ := r₂; StarRing A}
    (hr : r₁ = r₂) (hs : HEq sr₁ sr₂) :
    sr₁.toStar = sr₂.toStar := by
  subst hr
  cases eq_of_heq hs
  rfl

private lemma smul_eq_of_heq {A : Type*} {r₁ r₂ : Ring A}
    {a₁ : let _ := r₁; Algebra ℂ A} {a₂ : let _ := r₂; Algebra ℂ A}
    (hr : r₁ = r₂) (ha : HEq a₁ a₂) :
    a₁.toSMul = a₂.toSMul := by
  subst hr
  cases eq_of_heq ha
  rfl

/-- Uniqueness of the $C^*$-norm: two `CStarAlgebra` structures on `A` sharing the underlying
`Ring`, `Star`, and `SMul ℂ A` operations induce the exact same norm. -/
theorem cstarAlgebra_norm_unique_of_eq {A : Type*} (c₁ c₂ : CStarAlgebra A)
    (hRing : c₁.toRing = c₂.toRing) (hStar : c₁.toStar = c₂.toStar)
    (hSMul : c₁.toSMul = c₂.toSMul) (a : A) :
    @norm A c₁.toNorm a = @norm A c₂.toNorm a := by
  let φ : WithCStar c₁ ≃⋆ₐ[ℂ] WithCStar c₂ :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ congrFun₂ (congrArg (fun r : Ring A ↦ r.mul) hRing) x y
      map_add' := fun x y ↦ congrFun₂ (congrArg (fun r : Ring A ↦ r.add) hRing) x y
      map_smul' := fun z x ↦ congrFun₂ (congrArg (@SMul.smul ℂ A) hSMul) z x
      map_star' := fun x ↦ congrFun (congrArg (@Star.star A) hStar) x }
  let a₁ : WithCStar c₁ := a
  exact (StarAlgEquiv.norm_map φ a₁).symm

/-- Uniqueness of the $C^*$-norm: if `A` carries `Ring`, `StarRing`, and `Algebra ℂ A` structures
and `c₁, c₂ : CStarAlgebra A` share those underlying `toRing`, `toStarRing`, and `toAlgebra`
fields, then `c₁` and `c₂` induce the same norm on `A`. -/
theorem cstarAlgebra_norm_unique {A : Type*} [r : Ring A] [sr : StarRing A] [alg : Algebra ℂ A]
    (c₁ c₂ : CStarAlgebra A) (hR₁ : c₁.toRing = r) (hR₂ : c₂.toRing = r)
    (hS₁ : HEq c₁.toStarRing sr) (hS₂ : HEq c₂.toStarRing sr)
    (hA₁ : HEq c₁.toAlgebra alg) (hA₂ : HEq c₂.toAlgebra alg) (a : A) :
    @norm A c₁.toNorm a = @norm A c₂.toNorm a := by
  have hRing : c₁.toRing = c₂.toRing := hR₁.trans hR₂.symm
  have hStar : c₁.toStar = c₂.toStar := star_eq_of_heq hRing (hS₁.trans hS₂.symm)
  have hSMul : c₁.toSMul = c₂.toSMul := smul_eq_of_heq hRing (hA₁.trans hA₂.symm)
  exact cstarAlgebra_norm_unique_of_eq c₁ c₂ hRing hStar hSMul a

/-- The spectral radius of any element in a unital $C^*$-algebra is at most its norm. -/
theorem spectralRadius_le_nnnorm {A : Type*} [CStarAlgebra A] (a : A) :
    spectralRadius ℂ a ≤ ‖a‖₊ :=
  spectralRadius_le_nnNorm a

/-- Any scalar `z` with `spectralRadius ℂ a < ‖z‖₊` lies in the resolvent set of `a`. -/
theorem mem_resolventSet_of_spectralRadius_lt {A : Type*} [CStarAlgebra A] {a : A} {z : ℂ}
    (h : spectralRadius ℂ a < ‖z‖₊) : z ∈ resolventSet ℂ a :=
  spectrum.mem_resolventSet_of_spectralRadius_lt h

open scoped Matrix.Norms.L2Operator in
/-- In the non-commutative $C^*$-algebra `Matrix (Fin 2) (Fin 2) ℂ`, the nilpotent matrix
`!![0, 1; 0, 0]` has spectral radius `0` strictly smaller than its operator norm `1`. -/
theorem matrix_two_nilpotent_spectralRadius_lt_norm :
    let a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    spectralRadius ℂ a = 0 ∧ ‖a‖ = 1 ∧ spectralRadius ℂ a < ‖a‖₊ := by
  intro a
  have ha2 : a ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, sq, Matrix.mul_apply]
  have hspec_rad : spectralRadius ℂ a = 0 := by
    have hpow := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius a
    have hzero : Tendsto (fun n : ℕ ↦ (‖a ^ (n + 2)‖₊ : ℝ≥0∞) ^ (1 / ((n + 2 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hconst : (fun n : ℕ ↦ (‖a ^ (n + 2)‖₊ : ℝ≥0∞) ^ (1 / ((n + 2 : ℕ) : ℝ))) =
          fun _ ↦ (0 : ℝ≥0∞) := by
        ext n
        have han : a ^ (n + 2) = 0 := by
          rw [pow_add, ha2, mul_zero]
        rw [han, nnNorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (by positivity)]
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpow.comp (tendsto_add_atTop_nat 2)) hzero
  have ha_norm : ‖a‖ = 1 := by
    have ha_star_a : star a * a = Matrix.diagonal ![0, (1 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [a, Matrix.mul_apply, Matrix.star_apply]
    have hsq : ‖a‖ ^ 2 = 1 := by
      calc
        ‖a‖ ^ 2 = ‖a‖ * ‖a‖ := sq ‖a‖
        _ = ‖star a * a‖ := CStarRing.norm_star_mul_self.symm
        _ = ‖(Matrix.diagonal ![0, (1 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)‖ := by rw [ha_star_a]
        _ = ‖(![0, (1 : ℂ)] : Fin 2 → ℂ)‖ := Matrix.l2_opNorm_diagonal _
        _ = 1 := by
          rw [Pi.norm_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
          simp
    nlinarith [norm_nonneg a]
  refine ⟨hspec_rad, ha_norm, ?_⟩
  simp [hspec_rad, ← NNReal.coe_lt_coe, ha_norm]

end SpectralRadiusAndNormUniqueness

end Papers.arxiv_2409_15681

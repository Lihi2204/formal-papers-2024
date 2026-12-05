module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Hermoso, Juan Gerardo Alcázar,
   "Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric
   Consequences", arXiv:2410.18867 (v1), https://arxiv.org/abs/2410.18867. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.RationalNormalCurve
public import PaperLib.RingTheory.Derivation.PolynomialWronskian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonzero Constant Wronskians of Polynomials and Geometric Consequences

This module formalizes Section 2 (`\label{back}` and `\label{geom}`) of
*Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric Consequences*
by Carlos Hermoso and Juan Gerardo Alcázar (`arXiv:2410.18867v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_18867.example_poly_wronskian_neg_eight`: explicit cubic/quadratic/linear
  triple over any commutative ring with Wronskian `-8`.
* `Papers.arxiv_2410_18867.proposition1_distinct_degrees`: column-operation reduction of a
  linearly independent polynomial tuple to pairwise distinct degrees preserving the Wronskian,
  linear span, and supremum degree.
* `Papers.arxiv_2410_18867.proposition2_wronskian_degree`: nonvanishing and exact degree
  `∑ i, d i - n.choose 2` of the Wronskian of distinct-degree polynomials in characteristic zero.
* `Papers.arxiv_2410_18867.corollary3_strictAnti_degrees`: rigidity `d i = n - 1 - i` for
  strictly decreasing degrees with nonzero constant Wronskian.
* `Papers.arxiv_2410_18867.theorem4_constant_wronskian_iff`: matrix characterization of
  linearly independent polynomial tuples having nonzero constant Wronskian.
* `Papers.arxiv_2410_18867.theorem5_degree_eq_and_hyperplane`: degree criterion `d = n - 1`
  and affine hyperplane containment when `W p ≠ 0`.
* `Papers.arxiv_2410_18867.corollary6_hyperplane_of_constant_wronskian`: affine hyperplane
  containment for any polynomial curve with constant Wronskian (possibly zero).
* `Papers.arxiv_2410_18867.remark7_hyperplane_converse_false`: explicit space cubic lying in
  an affine plane whose Wronskian `12 * X ^ 2` is nonconstant.
* `Papers.arxiv_2410_18867.rationalNormalCurveAffine`,
  `Papers.arxiv_2410_18867.rationalNormalCurveAffine_eq_moment_tail`,
  `Papers.arxiv_2410_18867.theorem8_hodograph_iff_affine_rationalNormalCurve`: affine
  parametrization `t ↦ (t, t ^ 2, …, t ^ n)` of the rational normal curve, moment-tail bridge,
  and characterization of curves whose hodograph has nonzero constant Wronskian as affine images
  of the rational normal curve.
* `Papers.arxiv_2410_18867.planarSpeedSq`, `Papers.arxiv_2410_18867.spaceBinormalNormSq`,
  `Papers.arxiv_2410_18867.theorem9_planar_curvature_counterexample`,
  `Papers.arxiv_2410_18867.theorem9_space_torsion_counterexample`,
  `Papers.arxiv_2410_18867.theorem9_planar_repaired_wronskian`,
  `Papers.arxiv_2410_18867.theorem9_planar_repaired_curvature`,
  `Papers.arxiv_2410_18867.theorem9_planar_witness`,
  `Papers.arxiv_2410_18867.theorem9_space_repaired_wronskian`,
  `Papers.arxiv_2410_18867.theorem9_space_repaired_torsion`,
  `Papers.arxiv_2410_18867.theorem9_space_witness`: counterexamples, repaired theorems, and
  joint non-vacuity witnesses for complex nonvanishing of curvature and torsion.
* `Papers.arxiv_2410_18867.remark10_reparametrization`,
  `Papers.arxiv_2410_18867.remark10_reparametrization_ne`: failure of reparametrization
  covariance under `t ↦ t ^ 2`, sign correction `W(y) = 2 ≠ -2`, and invariance under translations
  `t ↦ t + α`.

## Source correspondence

All references are to `Constant_Wronskian.tex`
(`arXiv:2410.18867v1`):

* Section 2 (`\label{back}`, lines 174–314):
  * Inline example (lines 190–196): `example_poly_wronskian_neg_eight`.
  * Proposition 1 (`\label{prop1}`, lines 201–203): `proposition1_distinct_degrees`.
  * Proposition 2 (`\label{propdeg}`, lines 223–228): `proposition2_wronskian_degree`.
  * Corollary 3 (`\label{cor1}`, lines 238–240): `corollary3_strictAnti_degrees`.
  * Theorem 4 (`\label{th-main}`, lines 260–277): `theorem4_constant_wronskian_iff`.
* Subsection 2.1 (`\label{geom}`, lines 316–374):
  * Theorem 5 (`\label{before}`, lines 320–322): `theorem5_degree_eq_and_hyperplane`.
  * Corollary 6 (`\label{now}`, lines 324–326): `corollary6_hyperplane_of_constant_wronskian`.
  * Remark 7 (lines 332–334): `remark7_hyperplane_converse_false`.
  * Theorem 8 (`\label{th2}`, lines 353–355): `rationalNormalCurveAffine`,
    `rationalNormalCurveAffine_eq_moment_tail`, `theorem8_hodograph_iff_affine_rationalNormalCurve`.
  * Theorem 9 (`\label{th3}`, lines 363–369): `theorem9_planar_curvature_counterexample`,
    `theorem9_space_torsion_counterexample`, `theorem9_planar_repaired_wronskian`,
    `theorem9_planar_repaired_curvature`, `theorem9_planar_witness`,
    `theorem9_space_repaired_wronskian`, `theorem9_space_repaired_torsion`,
    `theorem9_space_witness`.
  * Remark 10 (lines 371–373): `remark10_reparametrization`, `remark10_reparametrization_ne`.

## Formalization Notes

1. **Theorem 9 (`\label{th3}`, `arXiv:2410.18867v1`, Section 2.1, lines 363–369)**:
   The theorem asserts that a polynomial curve in `ℝ²` (resp. `ℝ³`) with no real or complex points
   of vanishing curvature (resp. torsion) is an affine image of the rational normal curve. However,
   nonvanishing of curvature `W(x')² / ‖x'‖⁶` (resp. torsion `W(x') / ‖x' × x''‖²`) at all
   non-isotropic complex points where the denominator is nonzero does not force the hodograph
   Wronskian `W(x')` to be constant: complex roots of `W(x')` can coincide with isotropic roots
   of `‖x'‖²` (resp. `‖x' × x''‖²`). For instance:
   * In `ℝ²`, `x(t) = (t - t³ / 3, t²)` has `W(x') = 2(1 + t²)` and `‖x'‖² = (1 + t²)²`, so its
     complex curvature squared `4 / (1 + z²)⁴` is nonzero at every non-isotropic point `z ≠ ±i`
     and strictly positive on `ℝ`, yet `x` has degree `3` and is not an affine image (even up to
     polynomial reparametrization) of `(t, t²)` (`theorem9_planar_curvature_counterexample`).
   * In `ℝ³`, `x(t) = (t - t³ / 3, t², t + 2t³ / 3 + t⁵ / 5)` has `W(x') = 12(1 + t²)²` and
     `‖x' × x''‖² = 4(1 + t²)²(t² + 2)(t⁴ + t² + 1)`, so its complex torsion
     `3 / ((z² + 2)(z⁴ + z² + 1))` is nonzero at every non-isotropic point and strictly positive
     on `ℝ`, yet `x` has degree `5` and is not an affine image (even up to polynomial
     reparametrization) of `(t, t², t³)` (`theorem9_space_torsion_counterexample`).
   Adding the hypothesis that no complex isotropic denominator root also annihilates `W(x')`
   — equivalently, nonvanishing curvature/torsion at non-isotropic complex points together with
   nonvanishing of `W(x')` at complex isotropic roots — yields the sharp repaired statements
   `theorem9_planar_repaired_wronskian`, `theorem9_planar_repaired_curvature`,
   `theorem9_space_repaired_wronskian`, and `theorem9_space_repaired_torsion`, proved jointly
   inhabited on the rational normal curve in `theorem9_planar_witness` and `theorem9_space_witness`.
2. **Remark 10 (`arXiv:2410.18867v1`, Section 2.1, line 372)**:
   For `y(t) = (t, t² - t, t² + 1)`, the source states `W(y(t)) = -2`, whereas the determinant
   with rows `y, y', y''` evaluates to `+2` (`remark10_reparametrization`,
   `remark10_reparametrization_ne`, consistent with the chain rule
   `W(y ∘ φ)(t) = (φ'(t))³ W(y)(φ(t)) = 8t³ · 2 = 16t³` for `φ(t) = t²`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2410_18867

/-! ### Helper identities for low-order Wronskians, linear combinations, and hyperplanes -/

private lemma wronskian_fin_three {K : Type*} [CommRing K] (p : Fin 3 → K[X]) :
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p =
      (p 0 * ((p 1).derivative * (p 2).derivative.derivative -
          (p 2).derivative * (p 1).derivative.derivative) -
        p 1 * ((p 0).derivative * (p 2).derivative.derivative -
          (p 2).derivative * (p 0).derivative.derivative)) +
        p 2 * ((p 0).derivative * (p 1).derivative.derivative -
          (p 1).derivative * (p 0).derivative.derivative) := by
  rw [← Derivation.det_wronskianMatrix, Matrix.det_fin_three]
  simp only [Derivation.wronskianMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Function.iterate_zero_apply, Function.iterate_succ_apply', Polynomial.derivative'_apply]
  ring

private lemma sum_smul_sum_C_mul_X_pow {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (A : Matrix (Fin n) (Fin n) K) :
    (∑ i : Fin n, c i • ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1) =
      ∑ j : Fin n, (∑ i : Fin n, c i * A i j) • (Polynomial.X ^ j.1 : K[X]) := by
  simp_rw [Polynomial.smul_eq_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [map_sum, map_mul, Finset.sum_mul, mul_assoc]

private lemma exists_hyperplane_of_linearMap_const {K : Type*} [Field K] {n : ℕ}
    (φ : (Fin n → K) →ₗ[K] K) (v₀ : Fin n → K) (hv₀ : φ v₀ = 1)
    (y : K → Fin n → K) (κ : K) (hy : ∀ t : K, φ (y t) = κ) :
    ∃ H : AffineSubspace K (Fin n → K),
      H ≠ ⊤ ∧ Nonempty H ∧ Module.finrank K H.direction + 1 = n ∧
      Set.range y ⊆ (H : Set (Fin n → K)) := by
  let H : AffineSubspace K (Fin n → K) := AffineSubspace.mk' (y 0) (LinearMap.ker φ)
  have hmem0 : y 0 ∈ H := AffineSubspace.self_mem_mk' (y 0) (LinearMap.ker φ)
  have hne : Nonempty H := ⟨y 0, hmem0⟩
  have hsub : Set.range y ⊆ (H : Set (Fin n → K)) := by
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub,
      hy t, hy 0, sub_self]
  have hdir : H.direction = LinearMap.ker φ :=
    AffineSubspace.direction_mk' (y 0) (LinearMap.ker φ)
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨c • v₀, by rw [map_smul, hv₀, smul_eq_mul, mul_one]⟩
  have hfinrank : Module.finrank K H.direction + 1 = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun, ← hdir] at hrk
    omega
  have htop : H ≠ ⊤ := by
    intro hH
    have hd : H.direction = ⊤ := by rw [hH, AffineSubspace.direction_top]
    rw [hd, finrank_top, Module.finrank_fin_fun] at hfinrank
    omega
  exact ⟨H, htop, hne, hfinrank, hsub⟩

/-! ### Constant nonzero Wronskians of polynomials -/

/-- Over any commutative ring `K`, the triple `![X ^ 2 + X, 2 * X ^ 2, X - 2]` has Wronskian `-8`.
-/
theorem example_poly_wronskian_neg_eight (K : Type*) [CommRing K] :
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
      ![Polynomial.X ^ 2 + Polynomial.X, 2 * Polynomial.X ^ 2, Polynomial.X - 2] = -8 := by
  rw [wronskian_fin_three]
  simp
  ring

/-- Over any field `K`, any `K`-linearly independent tuple `p : Fin n → K[X]` can be transformed
into a tuple `q : Fin n → K[X]` of nonzero polynomials with pairwise distinct degrees, preserving
the supremum degree, the Wronskian, and the `K`-linear span. -/
theorem proposition1_distinct_degrees {K : Type*} [Field K] {n : ℕ} {p : Fin n → K[X]}
    (hp : LinearIndependent K p) :
    ∃ q : Fin n → K[X],
      Finset.univ.sup (fun i ↦ (q i).degree) = Finset.univ.sup (fun i ↦ (p i).degree) ∧
      (∀ i, q i ≠ 0) ∧
      Function.Injective (fun i ↦ (q i).natDegree) ∧
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q =
        (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p ∧
      Submodule.span K (Set.range q) = Submodule.span K (Set.range p) :=
  Polynomial.exists_distinct_degree_wronskian_eq hp

/-- Over a field `K` of characteristic zero, if `q : Fin n → K[X]` has pairwise distinct degrees
`(q i).degree = (d i : WithBot ℕ)`, then the Wronskian of `q` is nonzero and has degree
`∑ i, d i - n.choose 2`. -/
theorem proposition2_wronskian_degree {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : Fin n → K[X]} {d : Fin n → ℕ} (hd : ∀ i, (q i).degree = (d i : WithBot ℕ))
    (hinj : Function.Injective d) :
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q ≠ 0 ∧
      ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q).natDegree =
        ∑ i, d i - n.choose 2 ∧
      ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q).degree =
        ((∑ i, d i - n.choose 2 : ℕ) : WithBot ℕ) :=
  ⟨Polynomial.wronskian_ne_zero_of_injective hd hinj,
    Polynomial.natDegree_wronskian_of_injective hd hinj,
    Polynomial.degree_wronskian_of_injective hd hinj⟩

/-- Over a field `K` of characteristic zero, if `q : Fin n → K[X]` has strictly decreasing degrees
`(q i).degree = (d i : WithBot ℕ)` and nonzero constant Wronskian `C c`, then `d i = n - 1 - i`
for every `i : Fin n`. -/
theorem corollary3_strictAnti_degrees {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : Fin n → K[X]} {d : Fin n → ℕ} (hd : ∀ i, (q i).degree = (d i : WithBot ℕ))
    (hanti : StrictAnti d) {c : K} (hc : c ≠ 0)
    (hw : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian q = Polynomial.C c) :
    ∀ i : Fin n, d i = n - 1 - i.1 :=
  Polynomial.strictAnti_natDegree_eq_of_wronskian_eq_C hd hanti hc hw

/-- Over a field `K` of characteristic zero, a `K`-linearly independent tuple `p : Fin n → K[X]`
has a nonzero constant Wronskian if and only if `[p₀, …, p_{n-1}]ᵀ = A [1, X, …, X^{n-1}]ᵀ` for
some nonsingular matrix `A : Matrix (Fin n) (Fin n) K`. -/
theorem theorem4_constant_wronskian_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : Fin n → K[X]} (hp : LinearIndependent K p) :
    (∃ c : K, c ≠ 0 ∧
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c) ↔
      ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧
        ∀ i : Fin n, p i = ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 :=
  Polynomial.exists_C_ne_zero_wronskian_iff hp

/-! ### Geometric consequences and rational normal curves -/

/-- Over a field `K` of characteristic zero, for `1 ≤ n` and `p : Fin n → K[X]` with nonzero
Wronskian, the Wronskian is a nonzero constant if and only if the maximum degree `d` of the
components equals `n - 1`; moreover, in that case the parametrized curve
`t ↦ (p₀(t), …, p_{n-1}(t))` lies in an affine hyperplane of `K ^ n`. -/
theorem theorem5_degree_eq_and_hyperplane {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (p : Fin n → K[X])
    (hw : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p ≠ 0) :
    ((∃ c : K, c ≠ 0 ∧
        (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c) ↔
      Finset.univ.sup (fun i ↦ (p i).natDegree) = n - 1) ∧
    ((∃ c : K, c ≠ 0 ∧
        (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c) →
      ∃ H : AffineSubspace K (Fin n → K),
        H ≠ ⊤ ∧ Nonempty H ∧ Module.finrank K H.direction + 1 = n ∧
        Set.range (fun t : K ↦ fun i : Fin n ↦ (p i).eval t) ⊆ (H : Set (Fin n → K))) := by
  have hp : LinearIndependent K p := (Polynomial.wronskian_derivative'_ne_zero_iff p).mp hw
  have hiff :
      (∃ c : K, c ≠ 0 ∧
        (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c) ↔
      Finset.univ.sup (fun i ↦ (p i).natDegree) = n - 1 := by
    rw [theorem4_constant_wronskian_iff hp]
    constructor
    · rintro ⟨A, hA, hpA⟩
      have hle : Finset.univ.sup (fun i ↦ (p i).natDegree) ≤ n - 1 := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [hpA i]
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        exact (Polynomial.natDegree_C_mul_X_pow_le (A i j) j.1).trans (Nat.le_pred_of_lt j.isLt)
      refine le_antisymm hle ?_
      by_contra! hlt
      let k : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      obtain ⟨B, hBA⟩ : ∃ B : Matrix (Fin n) (Fin n) K, B * A = 1 :=
        ⟨A⁻¹, Matrix.nonsing_inv_mul A hA⟩
      have hsum_eq : (∑ i : Fin n, B k i • p i) = Polynomial.X ^ (n - 1) := by
        calc
          (∑ i : Fin n, B k i • p i)
            = ∑ i : Fin n, B k i • ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hpA i]
          _ = ∑ j : Fin n, (∑ i : Fin n, B k i * A i j) • (Polynomial.X ^ j.1 : K[X]) :=
                sum_smul_sum_C_mul_X_pow (B k) A
          _ = ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) K) k j • (Polynomial.X ^ j.1 : K[X]) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Matrix.mul_apply, hBA]
          _ = Polynomial.X ^ (n - 1) := by
                rw [Finset.sum_eq_single k
                  (fun j _ hj ↦ by rw [Matrix.one_apply_ne hj.symm, zero_smul])
                  (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)]
                simp [k]
      have hcoeff0 : (∑ i : Fin n, B k i • p i).coeff (n - 1) = 0 := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hdeg_i : (p i).natDegree < n - 1 :=
          (Finset.le_sup (f := fun j : Fin n ↦ (p j).natDegree) (Finset.mem_univ i)).trans_lt hlt
        rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_i, mul_zero]
      have hcoeff1 : (Polynomial.X ^ (n - 1) : K[X]).coeff (n - 1) = 1 :=
        Polynomial.coeff_X_pow_self (n - 1)
      rw [hsum_eq, hcoeff1] at hcoeff0
      exact one_ne_zero hcoeff0
    · intro hsup
      have hp_lt : ∀ i : Fin n, (p i).natDegree < n := fun i ↦ by
        have hle : (p i).natDegree ≤ Finset.univ.sup (fun j : Fin n ↦ (p j).natDegree) :=
          Finset.le_sup (f := fun j : Fin n ↦ (p j).natDegree) (Finset.mem_univ i)
        omega
      let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n ↦ (p i).coeff j.1
      have hpA : ∀ i : Fin n, p i = ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
        intro i
        rw [(p i).as_sum_range_C_mul_X_pow' (hp_lt i),
          ← Fin.sum_univ_eq_sum_range
            (fun j : ℕ ↦ Polynomial.C ((p i).coeff j) * Polynomial.X ^ j) n]
        rfl
      refine ⟨A, ?_, hpA⟩
      rw [isUnit_iff_ne_zero, ← Matrix.nonsingular_iff_det_ne_zero,
        ← Matrix.linearIndependent_row_iff, Fintype.linearIndependent_iff]
      intro c hc
      have hsum : (∑ i : Fin n, c i • p i) = 0 := by
        calc
          (∑ i : Fin n, c i • p i)
            = ∑ i : Fin n, c i • ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hpA i]
          _ = ∑ j : Fin n, (∑ i : Fin n, c i * A i j) • (Polynomial.X ^ j.1 : K[X]) :=
                sum_smul_sum_C_mul_X_pow c A
          _ = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                have hcj : (∑ i : Fin n, c i * A i j) = 0 := by
                  simpa [smul_eq_mul] using congrFun hc j
                rw [hcj, zero_smul]
      exact Fintype.linearIndependent_iff.mp hp c hsum
  refine ⟨hiff, fun hconst ↦ ?_⟩
  obtain ⟨A, hA, hpA⟩ := (theorem4_constant_wronskian_iff hp).mp hconst
  obtain ⟨B, hBA⟩ : ∃ B : Matrix (Fin n) (Fin n) K, B * A = 1 :=
    ⟨A⁻¹, Matrix.nonsing_inv_mul A hA⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let φ : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x ↦ ∑ i : Fin n, B i₀ i * x i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum] }
  have hy : ∀ t : K, φ (fun i : Fin n ↦ (p i).eval t) = 1 := by
    intro t
    change (∑ i : Fin n, B i₀ i * (p i).eval t) = 1
    calc
      (∑ i : Fin n, B i₀ i * (p i).eval t)
        = ∑ i : Fin n, B i₀ i * ∑ j : Fin n, A i j * t ^ j.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hpA i, ← Polynomial.coe_evalRingHom, map_sum]
            refine congrArg (B i₀ i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      _ = ∑ j : Fin n, (∑ i : Fin n, B i₀ i * A i j) * t ^ j.1 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) K) i₀ j * t ^ j.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Matrix.mul_apply, hBA]
      _ = 1 := by
            rw [Finset.sum_eq_single i₀
              (fun j _ hj ↦ by rw [Matrix.one_apply_ne hj.symm, zero_mul])
              (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
            simp [i₀]
  exact exists_hyperplane_of_linearMap_const φ (fun i ↦ (p i).eval 0) (hy 0)
    (fun t i ↦ (p i).eval t) 1 hy

/-- Over a field `K` of characteristic zero, if `1 ≤ n` and `p : Fin n → K[X]` has a constant
Wronskian (possibly zero), then the parametrized curve `t ↦ (p₀(t), …, p_{n-1}(t))` is contained in
an affine hyperplane of `K ^ n`. -/
theorem corollary6_hyperplane_of_constant_wronskian {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (p : Fin n → K[X])
    (hw : ∃ c : K, (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p =
      Polynomial.C c) :
    ∃ H : AffineSubspace K (Fin n → K),
      H ≠ ⊤ ∧ Nonempty H ∧ Module.finrank K H.direction + 1 = n ∧
      Set.range (fun t : K ↦ fun i : Fin n ↦ (p i).eval t) ⊆ (H : Set (Fin n → K)) := by
  obtain ⟨c, hc⟩ := hw
  by_cases hc0 : c = 0
  · rw [hc0, map_zero] at hc
    have hnot_li : ¬ LinearIndependent K p := by
      rw [← Polynomial.wronskian_derivative'_ne_zero_iff]
      exact not_not.mpr hc
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨α, hα_sum, i₀, hi₀⟩ := hnot_li
    let φ : (Fin n → K) →ₗ[K] K :=
      { toFun := fun x ↦ ∑ i : Fin n, α i * x i
        map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum] }
    let v₀ : Fin n → K := Pi.single i₀ (α i₀)⁻¹
    have hv₀ : φ v₀ = 1 := by
      change (∑ i : Fin n, α i * (Pi.single i₀ (α i₀)⁻¹ : Fin n → K) i) = 1
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        (fun hi₀_mem ↦ absurd (Finset.mem_univ i₀) hi₀_mem)]
      simp [mul_inv_cancel₀ hi₀]
    have hy : ∀ t : K, φ (fun i : Fin n ↦ (p i).eval t) = 0 := by
      intro t
      change (∑ i : Fin n, α i * (p i).eval t) = 0
      have heval : (∑ i : Fin n, α i • p i).eval t = 0 := by rw [hα_sum, Polynomial.eval_zero]
      rw [← Polynomial.coe_evalRingHom, map_sum] at heval
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul] at heval
      exact heval
    exact exists_hyperplane_of_linearMap_const φ v₀ hv₀ (fun t i ↦ (p i).eval t) 0 hy
  · have hw_ne : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p ≠ 0 := by
      rw [hc]
      exact Polynomial.C_ne_zero.mpr hc0
    exact (theorem5_degree_eq_and_hyperplane hn p hw_ne).2 ⟨c, hc0, hc⟩

/-- The space cubic `y(t) = (t ^ 3, t ^ 3 + t ^ 2, t ^ 2 - 2)` lies in the affine plane
`x₀ - x₁ + x₂ = -2`, yet its Wronskian is `12 * X ^ 2`, which is nonconstant in characteristic
zero. -/
theorem remark7_hyperplane_converse_false (K : Type*) [Field K] [CharZero K] :
    let y : Fin 3 → K[X] := ![Polynomial.X ^ 3, Polynomial.X ^ 3 + Polynomial.X ^ 2,
      Polynomial.X ^ 2 - 2]
    (∀ t : K, (y 0).eval t - (y 1).eval t + (y 2).eval t = -2) ∧
    (∃ H : AffineSubspace K (Fin 3 → K),
      H ≠ ⊤ ∧ Nonempty H ∧ Module.finrank K H.direction + 1 = 3 ∧
      Set.range (fun t : K ↦ fun i : Fin 3 ↦ (y i).eval t) ⊆ (H : Set (Fin 3 → K))) ∧
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y = 12 * Polynomial.X ^ 2 ∧
    ∀ c : K, (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y ≠ Polynomial.C c := by
  intro y
  have heq : ∀ t : K, (y 0).eval t - (y 1).eval t + (y 2).eval t = -2 := by
    intro t
    simp [y]
    ring
  let φ : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun x ↦ x 0 - x 1 + x 2
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun r a ↦ by simp [smul_eq_mul]; ring }
  have hv₀ : φ ![1, 0, 0] = 1 := by simp [φ]
  have hH := exists_hyperplane_of_linearMap_const φ ![1, 0, 0] hv₀
    (fun t i ↦ (y i).eval t) (-2) heq
  have hw : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y =
      12 * Polynomial.X ^ 2 := by
    rw [wronskian_fin_three]
    simp [y, Polynomial.C_ofNat]
    ring
  have hneC : ∀ c : K,
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y ≠ Polynomial.C c := by
    intro c hc
    have hdeg :
        ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y).natDegree = 2 := by
      rw [hw]
      have h12 : (12 : K[X]) = Polynomial.C (12 : K) :=
        (map_ofNat (Polynomial.C : K →+* K[X]) 12).symm
      rw [h12, Polynomial.natDegree_C_mul_X_pow 2 (a := (12 : K)) (by norm_num)]
    rw [hc, Polynomial.natDegree_C] at hdeg
    exact absurd hdeg (by norm_num)
  exact ⟨heq, hH, hw, hneC⟩

/-- The standard affine rational normal curve parametrization `t ↦ (t, t ^ 2, …, t ^ n)` in
`K ^ n`. -/
@[expose]
def rationalNormalCurveAffine (K : Type*) [CommRing K] (n : ℕ) (t : K) : Fin n → K :=
  fun i ↦ t ^ (i.1 + 1)

/-- Definitional expansion of `rationalNormalCurveAffine`. -/
theorem rationalNormalCurveAffine_def (K : Type*) [CommRing K] (n : ℕ) (t : K) :
    rationalNormalCurveAffine K n t = fun i ↦ t ^ (i.1 + 1) :=
  rfl

/-- Coordinate evaluation of `rationalNormalCurveAffine`. -/
@[simp, grind =]
theorem rationalNormalCurveAffine_apply (K : Type*) [CommRing K] (n : ℕ) (t : K) (i : Fin n) :
    rationalNormalCurveAffine K n t i = t ^ (i.1 + 1) :=
  rfl

/-- The affine rational normal curve parametrization `rationalNormalCurveAffine K n t` coincides
with the tail `Fin.tail` of the homogeneous rational normal monomials at `![1, t]`. -/
theorem rationalNormalCurveAffine_eq_moment_tail (K : Type*) [CommRing K] (n : ℕ) (t : K) :
    rationalNormalCurveAffine K n t =
      Fin.tail (Projectivization.rationalNormalMonomials n ![1, t]) := by
  ext i
  simp [Fin.tail]

private lemma exists_poly_rep_of_affineEquiv {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (x : Fin n → K[X]) (Φ : (Fin n → K) ≃ᵃ[K] (Fin n → K)) (u : K[X])
    (hΦ : ∀ t : K, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine K n (u.eval t))) :
    ∃ (M : Matrix (Fin n) (Fin n) K) (b : Fin n → K), IsUnit M.det ∧
      ∀ i : Fin n,
        x i = (∑ j : Fin n, Polynomial.C (M i j) * u ^ (j.1 + 1)) + Polynomial.C (b i) := by
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) := Φ.linear
  let b : Fin n → K := Φ 0
  let M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' L.toLinearMap
  have hM_mul : M * LinearMap.toMatrix' L.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : L.toLinearMap * L.symm.toLinearMap = LinearMap.id := by
      ext v i
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨M, b, Matrix.isUnit_det_of_right_inverse hM_mul, fun i ↦ Polynomial.funext fun t ↦ ?_⟩
  have ht := congrFun (hΦ t) i
  have hΦt : Φ (rationalNormalCurveAffine K n (u.eval t)) =
      L (rationalNormalCurveAffine K n (u.eval t)) + b := by
    have h := Φ.map_vadd (0 : Fin n → K) (rationalNormalCurveAffine K n (u.eval t))
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  have hLt : L (rationalNormalCurveAffine K n (u.eval t)) =
      M *ᵥ rationalNormalCurveAffine K n (u.eval t) := by
    have htoLin : Matrix.toLin' M = L.toLinearMap := Matrix.toLin'_toMatrix' L.toLinearMap
    exact (DFunLike.congr_fun htoLin (rationalNormalCurveAffine K n (u.eval t))).symm
  rw [ht, hΦt, Pi.add_apply, hLt, Matrix.mulVec, dotProduct, ← Polynomial.coe_evalRingHom,
    map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      rationalNormalCurveAffine_apply]
  · rw [Polynomial.coe_evalRingHom, Polynomial.eval_C]

/-- Over a field `K` of characteristic zero, a polynomial curve `x : Fin n → K[X]` has hodograph
`x'` with nonzero constant Wronskian if and only if `x(t)` is an affine isomorphism image of the
rational normal curve `t ↦ (t, t ^ 2, …, t ^ n)`. -/
theorem theorem8_hodograph_iff_affine_rationalNormalCurve {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (x : Fin n → K[X]) :
    (∃ c : K, c ≠ 0 ∧
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun i ↦ (x i).derivative) = Polynomial.C c) ↔
      ∃ Φ : (Fin n → K) ≃ᵃ[K] (Fin n → K),
        ∀ t : K, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine K n t) := by
  let dx : Fin n → K[X] := fun i ↦ (x i).derivative
  constructor
  · rintro ⟨c, hc, hw⟩
    have hw_ne : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian dx ≠ 0 := by
      rw [hw]
      exact Polynomial.C_ne_zero.mpr hc
    have hli : LinearIndependent K dx := (Polynomial.wronskian_derivative'_ne_zero_iff dx).mp hw_ne
    obtain ⟨A, hA, hdxA⟩ := (theorem4_constant_wronskian_iff hli).mp ⟨c, hc, hw⟩
    let d : Fin n → K := fun j ↦ (((j.1 + 1 : ℕ) : K))⁻¹
    have hd_ne : ∀ j : Fin n, d j ≠ 0 := fun j ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1))
    obtain ⟨M, hM_det, hM_ij⟩ :
        ∃ M : Matrix (Fin n) (Fin n) K, IsUnit M.det ∧ ∀ i j : Fin n, M i j = A i j * d j := by
      refine ⟨A * Matrix.diagonal d, ?_, fun i j ↦ by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]⟩
      rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero hA.ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd_ne j)
    let L : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      { toFun := fun v ↦ M *ᵥ v
        invFun := fun v ↦ M⁻¹ *ᵥ v
        map_add' := fun u v ↦ Matrix.mulVec_add M u v
        map_smul' := fun r v ↦ Matrix.mulVec_smul M r v
        left_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec] }
    let b : Fin n → K := fun i ↦ (x i).coeff 0
    let Φ : (Fin n → K) ≃ᵃ[K] (Fin n → K) := L.toAffineEquiv.trans (AffineEquiv.vaddConst K b)
    refine ⟨Φ, fun t ↦ funext fun i ↦ ?_⟩
    have hxi :
        x i = (∑ j : Fin n, Polynomial.C (M i j) * Polynomial.X ^ (j.1 + 1)) +
          Polynomial.C (b i) := by
      have hderiv_eq : (x i).derivative =
          ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 := hdxA i
      have hint : x i = PaperLib.Polynomial.antideriv (x i).derivative + Polynomial.C (b i) := by
        have h := PaperLib.Polynomial.antideriv_derivative (x i)
        dsimp only [b]
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact eq_add_of_sub_eq h.symm
      rw [hint, hderiv_eq, ← PaperLib.Polynomial.antiderivLinearMap_apply, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PaperLib.Polynomial.antiderivLinearMap_apply, ← Polynomial.smul_eq_C_mul,
        PaperLib.Polynomial.antideriv_smul, PaperLib.Polynomial.antideriv_X_pow, smul_smul,
        hM_ij i j, Polynomial.smul_eq_C_mul]
      congr 2
      simp [d]
    have hΦ_eval : Φ (rationalNormalCurveAffine K n t) i =
        (∑ j : Fin n, M i j * t ^ (j.1 + 1)) + b i := by
      change (L (rationalNormalCurveAffine K n t) + b) i = _
      simp [L, Matrix.mulVec, dotProduct]
    rw [hxi, hΦ_eval, ← Polynomial.coe_evalRingHom, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    · rw [Polynomial.coe_evalRingHom, Polynomial.eval_C]
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨M, b, hM_det, hx_poly⟩ :=
      exists_poly_rep_of_affineEquiv x Φ Polynomial.X (fun t ↦ by simpa using hΦ t)
    let d : Fin n → K := fun j ↦ ((j.1 + 1 : ℕ) : K)
    have hd_ne : ∀ j : Fin n, d j ≠ 0 := fun j ↦
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1)
    obtain ⟨A, hA_det, hA_ij⟩ :
        ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧ ∀ i j : Fin n, A i j = M i j * d j := by
      refine ⟨M * Matrix.diagonal d, ?_, fun i j ↦ by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]⟩
      rw [isUnit_iff_ne_zero, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero hM_det.ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd_ne j)
    have hdxA : ∀ i : Fin n,
        dx i = ∑ j : Fin n, Polynomial.C (A i j) * Polynomial.X ^ j.1 := by
      intro i
      dsimp [dx]
      rw [hx_poly i, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
        Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, ← hA_ij i j]
    have hli : LinearIndependent K dx := by
      have hrow : LinearIndependent K A.row :=
        Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hA_det.ne_zero)
      rw [Fintype.linearIndependent_iff] at hrow ⊢
      intro c hc
      refine hrow c (funext fun j ↦ ?_)
      have hsum :
          (∑ k : Fin n, (∑ i : Fin n, c i * A i k) • (Polynomial.X ^ k.1 : K[X])) = 0 := by
        calc
          (∑ k : Fin n, (∑ i : Fin n, c i * A i k) • (Polynomial.X ^ k.1 : K[X]))
            = ∑ i : Fin n, c i • ∑ k : Fin n, Polynomial.C (A i k) * Polynomial.X ^ k.1 :=
                (sum_smul_sum_C_mul_X_pow c A).symm
          _ = ∑ i : Fin n, c i • dx i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← hdxA i]
          _ = 0 := hc
      have hX : LinearIndependent K (fun k : Fin n ↦ (Polynomial.X ^ k.1 : K[X])) := by
        rw [Fintype.linearIndependent_iff]
        intro a ha k
        have hcoeff := congrArg (Polynomial.lcoeff K k.1) ha
        rw [map_zero, map_sum] at hcoeff
        simp only [map_smul, Polynomial.lcoeff_apply, smul_eq_mul,
          Polynomial.coeff_X_pow, Fin.val_inj] at hcoeff
        simpa using hcoeff
      simpa [smul_eq_mul] using Fintype.linearIndependent_iff.mp hX _ hsum j
    exact (theorem4_constant_wronskian_iff hli).mpr ⟨A, hA_det, hdxA⟩

/-! ### Curvature, torsion, complex isotropic roots, and reparametrization -/

/-- Squared Euclidean speed polynomial `(x₀')² + (x₁')²` of a planar polynomial curve
`x : Fin 2 → K[X]`. -/
@[expose]
noncomputable def planarSpeedSq {K : Type*} [CommRing K] (x : Fin 2 → K[X]) : K[X] :=
  (x 0).derivative ^ 2 + (x 1).derivative ^ 2

/-- Definitional expansion of `planarSpeedSq`. -/
theorem planarSpeedSq_def {K : Type*} [CommRing K] (x : Fin 2 → K[X]) :
    planarSpeedSq x = (x 0).derivative ^ 2 + (x 1).derivative ^ 2 :=
  rfl

/-- Evaluation of `planarSpeedSq` at a parameter value. -/
@[simp, grind =]
theorem planarSpeedSq_eval {K : Type*} [CommRing K] (x : Fin 2 → K[X]) (t : K) :
    (planarSpeedSq x).eval t = (x 0).derivative.eval t ^ 2 + (x 1).derivative.eval t ^ 2 := by
  simp [planarSpeedSq_def]

/-- Squared Euclidean norm polynomial `‖x' × x''‖²` of the binormal vector of a space polynomial
curve `x : Fin 3 → K[X]`. -/
@[expose]
noncomputable def spaceBinormalNormSq {K : Type*} [CommRing K] (x : Fin 3 → K[X]) : K[X] :=
  ((x 1).derivative * (x 2).derivative.derivative -
      (x 2).derivative * (x 1).derivative.derivative) ^ 2 +
    ((x 2).derivative * (x 0).derivative.derivative -
      (x 0).derivative * (x 2).derivative.derivative) ^ 2 +
    ((x 0).derivative * (x 1).derivative.derivative -
      (x 1).derivative * (x 0).derivative.derivative) ^ 2

/-- Definitional expansion of `spaceBinormalNormSq`. -/
theorem spaceBinormalNormSq_def {K : Type*} [CommRing K] (x : Fin 3 → K[X]) :
    spaceBinormalNormSq x =
      ((x 1).derivative * (x 2).derivative.derivative -
          (x 2).derivative * (x 1).derivative.derivative) ^ 2 +
        ((x 2).derivative * (x 0).derivative.derivative -
          (x 0).derivative * (x 2).derivative.derivative) ^ 2 +
        ((x 0).derivative * (x 1).derivative.derivative -
          (x 1).derivative * (x 0).derivative.derivative) ^ 2 :=
  rfl

/-- Evaluation of `spaceBinormalNormSq` at a parameter value. -/
@[simp, grind =]
theorem spaceBinormalNormSq_eval {K : Type*} [CommRing K] (x : Fin 3 → K[X]) (t : K) :
    (spaceBinormalNormSq x).eval t =
      ((x 1).derivative.eval t * (x 2).derivative.derivative.eval t -
          (x 2).derivative.eval t * (x 1).derivative.derivative.eval t) ^ 2 +
        ((x 2).derivative.eval t * (x 0).derivative.derivative.eval t -
          (x 0).derivative.eval t * (x 2).derivative.derivative.eval t) ^ 2 +
        ((x 0).derivative.eval t * (x 1).derivative.derivative.eval t -
          (x 1).derivative.eval t * (x 0).derivative.derivative.eval t) ^ 2 := by
  simp [spaceBinormalNormSq_def]

private lemma not_affine_rationalNormalCurve_reparam {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ[X]) {i₀ : Fin n} (hi₀ : n < (x i₀).natDegree)
    (hmax : ∀ i : Fin n, (x i).natDegree < 2 * n) :
    ¬ ∃ (Φ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (u : ℝ[X]),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ n (u.eval t)) := by
  rintro ⟨Φ, u, hΦ⟩
  obtain ⟨M, b, hM_det, hx_poly⟩ := exists_poly_rep_of_affineEquiv x Φ u hΦ
  rcases Nat.lt_trichotomy u.natDegree 1 with hd0 | hd1 | hd2
  · have hu0 : u.natDegree = 0 := Nat.lt_one_iff.mp hd0
    have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu0
    have hdeg0 : (x i₀).natDegree = 0 := by
      rw [hx_poly i₀, huC]
      have hconst :
          (∑ j : Fin n, Polynomial.C (M i₀ j) * Polynomial.C (u.coeff 0) ^ (j.1 + 1)) +
            Polynomial.C (b i₀) =
          Polynomial.C
            ((∑ j : Fin n, M i₀ j * u.coeff 0 ^ (j.1 + 1)) + b i₀) := by
        simp [map_add, map_sum, map_mul, map_pow]
      rw [hconst, Polynomial.natDegree_C]
    omega
  · have hle : (x i₀).natDegree ≤ n := by
      rw [hx_poly i₀]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_pow_le).trans (by rw [hd1, mul_one]; exact j.isLt)
    omega
  · have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hd2
      omega
    let jLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    have hcol : ∃ i₁ : Fin n, M i₁ jLast ≠ 0 := by
      by_contra! hzero
      exact hM_det.ne_zero (Matrix.det_eq_zero_of_column_eq_zero jLast hzero)
    obtain ⟨i₁, hi₁⟩ := hcol
    let P : ℝ[X] := Polynomial.C (M i₁ jLast) * u ^ n
    let R : ℝ[X] :=
      (∑ j ∈ Finset.univ.erase jLast, Polynomial.C (M i₁ j) * u ^ (j.1 + 1)) +
        Polynomial.C (b i₁)
    have hx_split : x i₁ = P + R := by
      rw [hx_poly i₁, ← Finset.add_sum_erase Finset.univ
        (fun j : Fin n ↦ Polynomial.C (M i₁ j) * u ^ (j.1 + 1)) (Finset.mem_univ jLast)]
      have hjL : jLast.1 + 1 = n := Nat.sub_add_cancel (by omega)
      simp only [P, R, hjL]
      ring
    have hP_deg : P.natDegree = n * u.natDegree := by
      rw [Polynomial.natDegree_C_mul hi₁, Polynomial.natDegree_pow, mul_comm]
    have hR_deg : R.natDegree < P.natDegree := by
      rw [hP_deg]
      have hpos : 0 < n * u.natDegree := Nat.mul_pos (by omega) (by omega)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by simpa using hpos))
      refine (Polynomial.natDegree_sum_le_of_forall_le (Finset.univ.erase jLast)
        (fun j ↦ Polynomial.C (M i₁ j) * u ^ (j.1 + 1))
        (n := (n - 1) * u.natDegree) fun j hj ↦ ?_).trans_lt ?_
      · have hj_ne : j ≠ jLast := Finset.ne_of_mem_erase hj
        have hj_lt : j.1 < n - 1 := by
          have h1 : j.1 ≠ n - 1 := fun h ↦ hj_ne (Fin.ext h)
          have h2 := j.isLt
          omega
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_pow_le).trans
          (Nat.mul_le_mul_right u.natDegree (Nat.succ_le_of_lt hj_lt))
      · exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by omega) Nat.one_pos) (by omega)
    have hxi₁_deg : (x i₁).natDegree = n * u.natDegree := by
      rw [hx_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt hR_deg, hP_deg]
    have hd2' : 2 ≤ u.natDegree := hd2
    have hge : 2 * n ≤ (x i₁).natDegree := by
      rw [hxi₁_deg, mul_comm 2 n]
      exact Nat.mul_le_mul_left n hd2'
    have hlt := hmax i₁
    omega

private lemma cubic_counterexample_deriv :
    (Polynomial.X - Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3).derivative =
      1 - Polynomial.X ^ 2 := by
  rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C_mul_X_pow]
  have h1 : (1 / 3 * ((3 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h1, map_one, one_mul]

/-- Planar counterexample showing that nonvanishing of complex curvature at all non-isotropic
points and strict positivity of real curvature do not imply affine equivalence to `(t, t ^ 2)`:
for `x(t) = (t - t ^ 3 / 3, t ^ 2)`, the complex roots `±i` of `W(x') = 2(1 + t ^ 2)` cancel
against the isotropic roots of `‖x'‖² = (1 + t ^ 2) ^ 2`. -/
theorem theorem9_planar_curvature_counterexample :
    let x : Fin 2 → ℝ[X] :=
      ![Polynomial.X - Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3, Polynomial.X ^ 2]
    let Wdx := (Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ (x i).derivative)
    Wdx = 2 * (1 + Polynomial.X ^ 2) ∧
    planarSpeedSq x = (1 + Polynomial.X ^ 2) ^ 2 ∧
    (∀ z : ℂ, ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      ((Wdx.map (algebraMap ℝ ℂ)).eval z) ^ 2 /
        ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ^ 3 = 4 / (1 + z ^ 2) ^ 4 ∧
      ((Wdx.map (algebraMap ℝ ℂ)).eval z) ^ 2 /
        ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ^ 3 ≠ 0) ∧
    (∀ t : ℝ, 0 < (planarSpeedSq x).eval t ∧
      0 < Wdx.eval t / Real.sqrt ((planarSpeedSq x).eval t) ^ 3) ∧
    (¬ ∃ Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 2 t)) ∧
    (¬ ∃ (Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (u : ℝ[X]),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 2 (u.eval t))) := by
  intro x Wdx
  have hdx0 : (x 0).derivative = 1 - Polynomial.X ^ 2 := cubic_counterexample_deriv
  have hdx1 : (x 1).derivative = 2 * Polynomial.X := by
    dsimp [x]
    simp only [Polynomial.derivative_X_pow, map_natCast]
    ring
  have hW : Wdx = 2 * (1 + Polynomial.X ^ 2) := by
    have hfn : (fun i : Fin 2 ↦ (x i).derivative) = ![1 - Polynomial.X ^ 2, 2 * Polynomial.X] := by
      refine funext fun i ↦ ?_
      fin_cases i
      · exact hdx0
      · exact hdx1
    dsimp [Wdx]
    rw [hfn, Derivation.wronskian_pair]
    simp
    ring
  have hs : planarSpeedSq x = (1 + Polynomial.X ^ 2) ^ 2 := by
    rw [planarSpeedSq_def, hdx0, hdx1]
    ring
  have hC : ∀ z : ℂ, ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      ((Wdx.map (algebraMap ℝ ℂ)).eval z) ^ 2 /
        ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ^ 3 = 4 / (1 + z ^ 2) ^ 4 ∧
      ((Wdx.map (algebraMap ℝ ℂ)).eval z) ^ 2 /
        ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ^ 3 ≠ 0 := by
    intro z hz
    have hz1 : (1 + z ^ 2 : ℂ) ≠ 0 := fun h0 ↦ hz (by rw [hs]; simp [h0])
    have hval : ((Wdx.map (algebraMap ℝ ℂ)).eval z) ^ 2 /
        ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ^ 3 = 4 / (1 + z ^ 2) ^ 4 := by
      rw [hW, hs]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
      field_simp
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    exact div_ne_zero (by norm_num) (pow_ne_zero 4 hz1)
  have hR : ∀ t : ℝ, 0 < (planarSpeedSq x).eval t ∧
      0 < Wdx.eval t / Real.sqrt ((planarSpeedSq x).eval t) ^ 3 := by
    intro t
    have hs_eval : (planarSpeedSq x).eval t = (1 + t ^ 2) ^ 2 := by rw [hs]; simp
    have hW_eval : Wdx.eval t = 2 * (1 + t ^ 2) := by rw [hW]; simp
    have hpos1 : 0 < 1 + t ^ 2 := by positivity
    refine ⟨by rw [hs_eval]; positivity, ?_⟩
    rw [hs_eval, hW_eval, Real.sqrt_sq hpos1.le]
    have hdiv : 2 * (1 + t ^ 2) / (1 + t ^ 2) ^ 3 = 2 / (1 + t ^ 2) ^ 2 := by field_simp
    rw [hdiv]
    positivity
  have hdeg0 : (x 0).natDegree = 3 := by
    have h0 : x 0 = Polynomial.C (-(1 / 3 : ℝ)) * Polynomial.X ^ 3 + Polynomial.X := by
      simp only [x, Matrix.cons_val_zero, map_neg]
      ring
    rw [h0, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow 3 _ (by norm_num)
    · rw [Polynomial.natDegree_C_mul_X_pow 3 _ (by norm_num), Polynomial.natDegree_X]
      norm_num
  have hdeg1 : (x 1).natDegree = 2 := by simp [x]
  have hnot_reparam :
      ¬ ∃ (Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (u : ℝ[X]),
        ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 2 (u.eval t)) := by
    refine not_affine_rationalNormalCurve_reparam (by decide) x (i₀ := 0) (by omega) fun i ↦ ?_
    fin_cases i
    · exact hdeg0.symm ▸ by decide
    · exact hdeg1.symm ▸ by decide
  have hnot_direct :
      ¬ ∃ Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ),
        ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 2 t) := by
    rintro ⟨Φ, hΦ⟩
    exact hnot_reparam ⟨Φ, Polynomial.X, fun t ↦ by simpa using hΦ t⟩
  exact ⟨hW, hs, hC, hR, hnot_direct, hnot_reparam⟩

/-- Space counterexample showing that nonvanishing of complex torsion at all non-isotropic points
and strict positivity of real torsion do not imply affine equivalence to `(t, t ^ 2, t ^ 3)`:
for `x(t) = (t - t ^ 3 / 3, t ^ 2, t + 2t ^ 3 / 3 + t ^ 5 / 5)`, the complex roots `±i` of
`W(x') = 12(1 + t ^ 2) ^ 2` cancel against the isotropic roots of `‖x' × x''‖²`. -/
theorem theorem9_space_torsion_counterexample :
    let x : Fin 3 → ℝ[X] :=
      ![Polynomial.X - Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 3,
        Polynomial.X ^ 2,
        Polynomial.X + Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 3 +
          Polynomial.C (1 / 5 : ℝ) * Polynomial.X ^ 5]
    let Wdx := (Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ (x i).derivative)
    Wdx = 12 * (1 + Polynomial.X ^ 2) ^ 2 ∧
    spaceBinormalNormSq x =
      4 * (1 + Polynomial.X ^ 2) ^ 2 * (Polynomial.X ^ 2 + 2) *
        (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) ∧
    (∀ z : ℂ, ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      (Wdx.map (algebraMap ℝ ℂ)).eval z /
        ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z =
        3 / ((z ^ 2 + 2) * (z ^ 4 + z ^ 2 + 1)) ∧
      (Wdx.map (algebraMap ℝ ℂ)).eval z /
        ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    (∀ t : ℝ, 0 < (spaceBinormalNormSq x).eval t ∧
      0 < Wdx.eval t / (spaceBinormalNormSq x).eval t) ∧
    (¬ ∃ Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 3 t)) ∧
    (¬ ∃ (Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (u : ℝ[X]),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 3 (u.eval t))) := by
  intro x Wdx
  have hdx0 : (x 0).derivative = 1 - Polynomial.X ^ 2 := cubic_counterexample_deriv
  have hdx1 : (x 1).derivative = 2 * Polynomial.X := by
    dsimp [x]
    simp only [Polynomial.derivative_X_pow, map_natCast]
    ring
  have hdx2 : (x 2).derivative = (1 + Polynomial.X ^ 2) ^ 2 := by
    dsimp [x]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow]
    have h23 : (2 / 3 * ((3 : ℕ) : ℝ)) = 2 := by norm_num
    have h15 : (1 / 5 * ((5 : ℕ) : ℝ)) = 1 := by norm_num
    have hC2 : Polynomial.C (2 : ℝ) = 2 := map_ofNat Polynomial.C 2
    rw [h23, h15, map_one, one_mul, hC2]
    ring
  have hd2 : ((1 + Polynomial.X ^ 2 : ℝ[X]) ^ 2).derivative =
      4 * Polynomial.X * (1 + Polynomial.X ^ 2) := by
    rw [Polynomial.derivative_pow]
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X_pow,
      map_natCast]
    ring
  have hdd2 : ((1 + Polynomial.X ^ 2 : ℝ[X]) ^ 2).derivative.derivative =
      4 + 12 * Polynomial.X ^ 2 := by
    rw [hd2]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, map_natCast]
    ring
  have hW : Wdx = 12 * (1 + Polynomial.X ^ 2) ^ 2 := by
    dsimp [Wdx]
    rw [wronskian_fin_three]
    rw [hdx0, hdx1, hdx2, hdd2, hd2]
    simp
    ring
  have hN : spaceBinormalNormSq x =
      4 * (1 + Polynomial.X ^ 2) ^ 2 * (Polynomial.X ^ 2 + 2) *
        (Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) := by
    rw [spaceBinormalNormSq_def, hdx0, hdx1, hdx2, hd2]
    simp
    ring
  have hC : ∀ z : ℂ, ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      (Wdx.map (algebraMap ℝ ℂ)).eval z /
        ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z =
        3 / ((z ^ 2 + 2) * (z ^ 4 + z ^ 2 + 1)) ∧
      (Wdx.map (algebraMap ℝ ℂ)).eval z /
        ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro z hz
    have hz1 : (1 + z ^ 2 : ℂ) ≠ 0 := fun h0 ↦ hz (by rw [hN]; simp [h0])
    have hz2 : (z ^ 2 + 2 : ℂ) ≠ 0 := fun h0 ↦ hz (by rw [hN]; simp [h0])
    have hz4 : (z ^ 4 + z ^ 2 + 1 : ℂ) ≠ 0 := fun h0 ↦ hz (by rw [hN]; simp [h0])
    have hval : (Wdx.map (algebraMap ℝ ℂ)).eval z /
        ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z =
        3 / ((z ^ 2 + 2) * (z ^ 4 + z ^ 2 + 1)) := by
      have hnum : (Wdx.map (algebraMap ℝ ℂ)).eval z = 12 * (1 + z ^ 2) ^ 2 := by
        rw [hW]
        simp
      have hden : ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z =
          4 * (1 + z ^ 2) ^ 2 * (z ^ 2 + 2) * (z ^ 4 + z ^ 2 + 1) := by
        rw [hN]
        simp
      rw [hnum, hden]
      field_simp
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    exact div_ne_zero (by norm_num) (mul_ne_zero hz2 hz4)
  have hR : ∀ t : ℝ, 0 < (spaceBinormalNormSq x).eval t ∧
      0 < Wdx.eval t / (spaceBinormalNormSq x).eval t := by
    intro t
    have hN_eval : (spaceBinormalNormSq x).eval t =
        4 * (1 + t ^ 2) ^ 2 * (t ^ 2 + 2) * (t ^ 4 + t ^ 2 + 1) := by
      rw [hN]
      simp
    have hW_eval : Wdx.eval t = 12 * (1 + t ^ 2) ^ 2 := by rw [hW]; simp
    have hpos1 : 0 < 1 + t ^ 2 := by positivity
    have hpos2 : 0 < t ^ 2 + 2 := by positivity
    have hpos4 : 0 < t ^ 4 + t ^ 2 + 1 := by positivity
    refine ⟨by rw [hN_eval]; positivity, ?_⟩
    rw [hN_eval, hW_eval]
    have hdiv : 12 * (1 + t ^ 2) ^ 2 / (4 * (1 + t ^ 2) ^ 2 * (t ^ 2 + 2) * (t ^ 4 + t ^ 2 + 1)) =
        3 / ((t ^ 2 + 2) * (t ^ 4 + t ^ 2 + 1)) := by
      field_simp
      ring
    rw [hdiv]
    positivity
  have hdeg0 : (x 0).natDegree = 3 := by
    have h0 : x 0 = Polynomial.C (-(1 / 3 : ℝ)) * Polynomial.X ^ 3 + Polynomial.X := by
      simp only [x, Matrix.cons_val_zero, map_neg]
      ring
    rw [h0, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow 3 _ (by norm_num)
    · rw [Polynomial.natDegree_C_mul_X_pow 3 _ (by norm_num), Polynomial.natDegree_X]
      norm_num
  have hdeg1 : (x 1).natDegree = 2 := by simp [x]
  have hdeg2 : (x 2).natDegree = 5 := by
    have h2 : x 2 = Polynomial.C (1 / 5 : ℝ) * Polynomial.X ^ 5 +
        (Polynomial.X + Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 3) := by
      dsimp [x]
      ring
    have hlt2 : (Polynomial.X + Polynomial.C (2 / 3 : ℝ) * Polynomial.X ^ 3).natDegree < 5 := by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_X_pow_le _ 3).trans_lt (by norm_num)
    rw [h2, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow 5 _ (by norm_num)
    · rwa [Polynomial.natDegree_C_mul_X_pow 5 _ (by norm_num)]
  have hnot_reparam :
      ¬ ∃ (Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (u : ℝ[X]),
        ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 3 (u.eval t)) := by
    refine not_affine_rationalNormalCurve_reparam (by decide) x (i₀ := 2) (by omega) fun i ↦ ?_
    fin_cases i
    · exact hdeg0.symm ▸ by decide
    · exact hdeg1.symm ▸ by decide
    · exact hdeg2.symm ▸ by decide
  have hnot_direct :
      ¬ ∃ Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 3 t) := by
    rintro ⟨Φ, hΦ⟩
    exact hnot_reparam ⟨Φ, Polynomial.X, fun t ↦ by simpa using hΦ t⟩
  exact ⟨hW, hN, hC, hR, hnot_direct, hnot_reparam⟩

private lemma exists_C_ne_zero_of_complex_eval_ne_zero (P : ℝ[X])
    (hP : ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ P = Polynomial.C c := by
  have hP_map_ne : P.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have hz := hP 0
    rw [h0, Polynomial.eval_zero] at hz
    exact hz rfl
  have hdeg0 : (P.map (algebraMap ℝ ℂ)).natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < (P.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_eq_natDegree hP_map_ne]
      exact_mod_cast Nat.pos_of_ne_zero hpos
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
    exact hP z hz
  have hP_deg0 : P.natDegree = 0 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)) P]
    exact hdeg0
  have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP_deg0
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc
    have hz := hP 0
    rw [hPC, hc, map_zero, Polynomial.map_zero, Polynomial.eval_zero] at hz
    exact hz rfl
  exact ⟨P.coeff 0, hc0, hPC⟩

private lemma theorem9_repaired_wronskian_aux {n : ℕ} (x : Fin n → ℝ[X])
    (hw : ∀ z : ℂ,
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∃ Φ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ n t) :=
  (theorem8_hodograph_iff_affine_rationalNormalCurve x).mp
    (exists_C_ne_zero_of_complex_eval_ne_zero _ hw)

/-- Repaired planar theorem (Wronskian form): if a planar polynomial curve `x : Fin 2 → ℝ[X]` has
hodograph Wronskian nonvanishing across all of `ℂ`, then `x` is an affine image of
`t ↦ (t, t ^ 2)`. -/
theorem theorem9_planar_repaired_wronskian (x : Fin 2 → ℝ[X])
    (hw : ∀ z : ℂ,
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∃ Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 2 t) :=
  theorem9_repaired_wronskian_aux x hw

/-- Repaired planar theorem (curvature form): if a planar polynomial curve `x : Fin 2 → ℝ[X]` has
nonvanishing complex curvature at all non-isotropic points and no complex isotropic root of
`planarSpeedSq x` also annihilates the hodograph Wronskian, then `x` is an affine image of
`t ↦ (t, t ^ 2)`. -/
theorem theorem9_planar_repaired_curvature (x : Fin 2 → ℝ[X])
    (hκ : ∀ z : ℂ, ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ^ 2 /
      ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ^ 3 ≠ 0)
    (hiso : ∀ z : ℂ, ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z = 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∃ Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 2 t) := by
  refine theorem9_planar_repaired_wronskian x fun z hz ↦ ?_
  by_cases hsp : ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z = 0
  · exact hiso z hsp hz
  · have hdiv := hκ z hsp
    simp [hz] at hdiv

/-- Joint non-vacuity witness for `theorem9_planar_repaired_curvature`: the standard planar
rational normal curve `x(t) = (t, t ^ 2)` satisfies both `hκ` and `hiso` jointly (and has affine
equivalence `Φ` to `rationalNormalCurveAffine ℝ 2`). -/
theorem theorem9_planar_witness :
    let x : Fin 2 → ℝ[X] := ![Polynomial.X, Polynomial.X ^ 2]
    (∀ z : ℂ, ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ^ 2 /
      ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z ^ 3 ≠ 0) ∧
    (∀ z : ℂ, ((planarSpeedSq x).map (algebraMap ℝ ℂ)).eval z = 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    ∃ Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 2 t) := by
  intro x
  have hW : (Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ (x i).derivative) = Polynomial.C 2 := by
    have hfn : (fun i : Fin 2 ↦ (x i).derivative) = ![1, 2 * Polynomial.X] := by
      refine funext fun i ↦ ?_
      fin_cases i
      · simp [x]
      · simp [x]; ring
    rw [hfn, Derivation.wronskian_pair]
    simp [Polynomial.C_ofNat]
  have hWev : ∀ z : ℂ,
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro z
    rw [hW]
    simp
  refine ⟨fun z hz ↦ ?_, fun z _ ↦ hWev z, ?_⟩
  · exact div_ne_zero (pow_ne_zero 2 (hWev z)) (pow_ne_zero 3 hz)
  · exact theorem9_planar_repaired_curvature x
      (fun z hz ↦ div_ne_zero (pow_ne_zero 2 (hWev z)) (pow_ne_zero 3 hz))
      (fun z _ ↦ hWev z)

/-- Repaired space theorem (Wronskian form): if a space polynomial curve `x : Fin 3 → ℝ[X]` has
hodograph Wronskian nonvanishing across all of `ℂ`, then `x` is an affine image of
`t ↦ (t, t ^ 2, t ^ 3)`. -/
theorem theorem9_space_repaired_wronskian (x : Fin 3 → ℝ[X])
    (hw : ∀ z : ℂ,
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∃ Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 3 t) :=
  theorem9_repaired_wronskian_aux x hw

/-- Repaired space theorem (torsion form): if a space polynomial curve `x : Fin 3 → ℝ[X]` has
nonvanishing complex torsion at all non-isotropic points and no complex isotropic root of
`spaceBinormalNormSq x` also annihilates the hodograph Wronskian, then `x` is an affine image of
`t ↦ (t, t ^ 2, t ^ 3)`. -/
theorem theorem9_space_repaired_torsion (x : Fin 3 → ℝ[X])
    (hτ : ∀ z : ℂ, ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z /
      ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hiso : ∀ z : ℂ, ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z = 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∃ Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 3 t) := by
  refine theorem9_space_repaired_wronskian x fun z hz ↦ ?_
  by_cases hbin : ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z = 0
  · exact hiso z hbin hz
  · have hdiv := hτ z hbin
    simp [hz] at hdiv

/-- Joint non-vacuity witness for `theorem9_space_repaired_torsion`: the standard space rational
normal curve `x(t) = (t, t ^ 2, t ^ 3)` satisfies both `hτ` and `hiso` jointly (and has affine
equivalence `Φ` to `rationalNormalCurveAffine ℝ 3`). -/
theorem theorem9_space_witness :
    let x : Fin 3 → ℝ[X] := ![Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 3]
    (∀ z : ℂ, ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z /
      ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    (∀ z : ℂ, ((spaceBinormalNormSq x).map (algebraMap ℝ ℂ)).eval z = 0 →
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    ∃ Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
      ∀ t : ℝ, (fun i ↦ (x i).eval t) = Φ (rationalNormalCurveAffine ℝ 3 t) := by
  intro x
  have hW : (Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ (x i).derivative) = Polynomial.C 12 := by
    rw [wronskian_fin_three]
    dsimp only [x]
    simp [Polynomial.C_ofNat]
    ring
  have hWev : ∀ z : ℂ,
      (((Polynomial.derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun i ↦ (x i).derivative)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    intro z
    rw [hW]
    simp
  refine ⟨fun z hz ↦ div_ne_zero (hWev z) hz, fun z _ ↦ hWev z, ?_⟩
  exact theorem9_space_repaired_torsion x
    (fun z hz ↦ div_ne_zero (hWev z) hz) (fun z _ ↦ hWev z)

/-- Reparametrization behavior of polynomial Wronskians: over any commutative ring `K`,
`y(t) = (t, t ^ 2 - t, t ^ 2 + 1)` has Wronskian `2`, whereas reparametrizing by `t ^ 2` gives
Wronskian `16 * t ^ 3`, and reparametrizing any polynomial tuple by an affine shift `t + α` commutes
with the Wronskian (preserving constant Wronskians). -/
theorem remark10_reparametrization (K : Type*) [CommRing K] :
    let y : Fin 3 → K[X] :=
      ![Polynomial.X, Polynomial.X ^ 2 - Polynomial.X, Polynomial.X ^ 2 + 1]
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y = 2 ∧
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
      (fun i ↦ (y i).comp (Polynomial.X ^ 2)) = 16 * Polynomial.X ^ 3 ∧
    (∀ {n : ℕ} (p : Fin n → K[X]) (α : K),
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun i ↦ (p i).comp (Polynomial.X + Polynomial.C α)) =
      ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p).comp
        (Polynomial.X + Polynomial.C α)) ∧
    (∀ {n : ℕ} (p : Fin n → K[X]) (α c : K),
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c →
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun i ↦ (p i).comp (Polynomial.X + Polynomial.C α)) = Polynomial.C c) := by
  intro y
  have hy1 : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y = 2 := by
    rw [wronskian_fin_three]
    simp [y]
    ring
  have hy2 : (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
      (fun i ↦ (y i).comp (Polynomial.X ^ 2)) = 16 * Polynomial.X ^ 3 := by
    let z : Fin 3 → K[X] :=
      ![Polynomial.X ^ 2, Polynomial.X ^ 4 - Polynomial.X ^ 2, Polynomial.X ^ 4 + 1]
    have hcomp : (fun i ↦ (y i).comp (Polynomial.X ^ 2)) = z := by
      refine funext fun i ↦ ?_
      fin_cases i <;> simp [y, z] <;> ring
    have hz0 : z 0 = Polynomial.X ^ 2 := rfl
    have hz1 : z 1 = Polynomial.X ^ 4 - Polynomial.X ^ 2 := rfl
    have hz2 : z 2 = Polynomial.X ^ 4 + 1 := rfl
    rw [hcomp, wronskian_fin_three, hz0, hz1, hz2]
    simp [map_ofNat]
    ring
  have hshift : ∀ {n : ℕ} (p : Fin n → K[X]) (α : K),
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun i ↦ (p i).comp (Polynomial.X + Polynomial.C α)) =
      ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p).comp
        (Polynomial.X + Polynomial.C α) := by
    intro n p α
    let D : Derivation K K[X] K[X] := Polynomial.derivative'
    let φ : K[X] →+* K[X] := Polynomial.compRingHom (Polynomial.X + Polynomial.C α)
    have hintertwine : ∀ a : K[X], φ (D a) = D (φ a) := by
      intro a
      simp [D, φ, Polynomial.derivative_comp]
    exact (D.map_wronskian D φ hintertwine p).symm
  have hconst : ∀ {n : ℕ} (p : Fin n → K[X]) (α c : K),
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian p = Polynomial.C c →
      (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
        (fun i ↦ (p i).comp (Polynomial.X + Polynomial.C α)) = Polynomial.C c := by
    intro n p α c hp
    rw [hshift p α, hp, Polynomial.C_comp]
  exact ⟨hy1, hy2, hshift, hconst⟩

/-- Over any characteristic-zero commutative ring `K`, `y(t) = (t, t ^ 2 - t, t ^ 2 + 1)`
satisfies `W(y) ≠ -2` (verifying the sign correction to the printed `-2`) and
`W(y ∘ X ^ 2) ≠ (W y).comp (X ^ 2)`. -/
theorem remark10_reparametrization_ne (K : Type*) [CommRing K] [CharZero K] :
    let y : Fin 3 → K[X] :=
      ![Polynomial.X, Polynomial.X ^ 2 - Polynomial.X, Polynomial.X ^ 2 + 1]
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y ≠ -2 ∧
    (Polynomial.derivative' : Derivation K K[X] K[X]).wronskian
      (fun i ↦ (y i).comp (Polynomial.X ^ 2)) ≠
      ((Polynomial.derivative' : Derivation K K[X] K[X]).wronskian y).comp
        (Polynomial.X ^ 2) := by
  intro y
  have h := remark10_reparametrization K
  refine ⟨fun hneg ↦ ?_, fun hcomp ↦ ?_⟩
  · have hev := congrArg (fun f : K[X] ↦ f.eval 0) (h.1.symm.trans hneg)
    simp only [Polynomial.eval_ofNat, Polynomial.eval_neg] at hev
    have h4 : ((4 : ℕ) : K) = (0 : K) := by
      push_cast
      linear_combination hev
    exact (Nat.cast_ne_zero.mpr (by decide : 4 ≠ 0)) h4
  · have hev := congrArg (fun f : K[X] ↦ f.eval 0) (h.2.1.symm.trans hcomp)
    rw [h.1] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Polynomial.eval_comp] at hev
    have h2 : ((2 : ℕ) : K) = (0 : K) := by
      simpa using hev.symm
    exact (Nat.cast_ne_zero.mpr (by decide : 2 ≠ 0)) h2

end Papers.arxiv_2410_18867

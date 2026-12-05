module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "On the monogenity of totally
   complex pure octic fields", arXiv:2402.09293 (v1), https://arxiv.org/abs/2402.09293. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2402_09293.PureOcticBasis
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative Quartic Index Forms, Unit Reduction, and Quartic Thue Parametrization

This module formalizes Section 3 and the relative quartic index form and conic-parametrization
reductions of Section 4 of Gaál's study of totally complex pure octic fields `K = ℚ(α)`
(`α = m^(1/8)`, `m < 0`):

1. General transition-determinant characterization of single-generator power bases in free finite
   commutative algebras.
2. The quadratic integer subring `ℤ_M = ℤ[α^4] ⊆ 𝓞 K`, its isomorphism with
   `QuadraticAlgebra ℤ m 0`, and its identification with the ring of integers
   `𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)` of `M = ℚ(√m)` under `IsPureOcticMonogenicParam m`.
3. Explicit determination of the unit group `H` of `ℤ[√m]`: `{±1}` for `m < -1` and
   `{±1, ±i}` for `m = -1`.
4. Relative power integral bases `(1, δ, δ^2, δ^3)` of `𝓞 K` over `ℤ_M`, the bridge from absolute
   power integral bases (`IsRingMonogenizer γ → IsRelativeMonogenizer α γ`), invariance under
   `ℤ_M`-equivalence, and the Gaál–Pohst relative quartic index form criterion
   `N_{M/ℚ}(F(Q₁(X, Y, Z), Q₂(X, Y, Z))) = ±1`.
5. Pure octic specialization `f(x) = x^4 - √m`, proving that `4√m` cannot divide a nonzero
   difference of units in `H` and hence `V = Q₂(X, Y, Z) = Y^2 - X Z = 0` and
   `U = Q₁(X, Y, Z) = X^2 - √m Z^2 ∈ H`, together with the `Z = 0` consequence `Y = 0 ∧ X ∈ H`.
6. Parametric conic identities `(2 Q - P) R = -Q^2`, `S X = -P^2 + 2 P Q - Q^2`,
   `S Y = -P Q + Q^2`, `S Z = -Q^2`, the universal quartic Thue identity
   `A^4 - √m B^4 = S^2 U`, and the coordinate bound `max(|a₁|, |b₁|, |a₂|, |b₂|) < 10^101`
   whenever `S` is a unit in `ℤ_M` and coordinates of `γ` are `< 10^200`.

## Main declarations

* `Papers.arxiv_2402_09293.adjoin_singleton_eq_top_iff_isUnit_det`: power-basis transition
  determinant criterion for free finite commutative algebras.
* `Papers.arxiv_2402_09293.quadIntSubalgebra`,
  `Papers.arxiv_2402_09293.quadToOctic`,
  `Papers.arxiv_2402_09293.quadIntSubalgebraEquiv`,
  `Papers.arxiv_2402_09293.quadRingOfIntegersEquiv`: quadratic integer subring `ℤ[α^4]` and
  canonical `ℤ`-algebra equivalences with `QuadraticAlgebra ℤ m 0` and `𝓞 ℚ(√m)`.
* `Papers.arxiv_2402_09293.isUnit_quadraticAlgebra_iff_of_lt_neg_one`,
  `Papers.arxiv_2402_09293.isUnit_quadraticAlgebra_neg_one_iff`: unit classifications in `ℤ[√m]`.
* `Papers.arxiv_2402_09293.IsRelativeMonogenizer`,
  `Papers.arxiv_2402_09293.RelGeneratorEquiv`,
  `Papers.arxiv_2402_09293.isRelativeMonogenizer_of_isRingMonogenizer`,
  `Papers.arxiv_2402_09293.relIntBasis`: relative power integral bases of `𝓞 K` over `ℤ_M`.
* `Papers.arxiv_2402_09293.quartic_relative_index_norm_eq_pos_or_neg_one`,
  `Papers.arxiv_2402_09293.isRelativeMonogenizer_pureOctic_iff`: Gaál–Pohst relative quartic
  index form criterion and pure octic `V = 0` characterization.
* `Papers.arxiv_2402_09293.conic_param_identities`,
  `Papers.arxiv_2402_09293.quartic_thue_from_param`,
  `Papers.arxiv_2402_09293.thue_coords_lt_pow_101_of_isUnit`: conic parametrization, quartic Thue
  equation, and `< 10^101` coordinate bound for unit scale factors `S`.

## Source correspondence

Corresponds to Section 3 and Section 4 of `main.tex`
(`arXiv:2402.09293v1`):
* Section 2 quadratic integer basis (`main.tex:162-166`): `quadRingOfIntegersEquiv`.
* Section 3 relative reduction and units (`main.tex:199-221`):
  `isRelativeMonogenizer_of_isRingMonogenizer`, `RelGeneratorEquiv.isRelativeMonogenizer_iff`,
  `isUnit_quadraticAlgebra_iff_of_lt_neg_one`, `isUnit_quadraticAlgebra_neg_one_iff`.
* Lemma 4 (`\label{l1}`, `main.tex:252-266`) and Equations (3)–(8) (`\label{res}`,
  `\label{fuv}`–`\label{possible}`, `main.tex:257-293`):
  `quartic_relative_index_norm_eq_pos_or_neg_one`, `isUnit_pureOcticResolvent_iff`,
  `isRelativeMonogenizer_pureOctic_iff`, `pureOctic_Z_eq_zero_imp`.
* Equations (9)–(14) (`\label{q0}`–`\label{ab}`, `main.tex:300-346`) and coordinate bound
  Equation (15) (`\label{kicsi}`, `main.tex:348-367`): `conic_param_identities`,
  `exists_int_conic_param_of_pureOctic`, `det_pqCoeffMatrix`, `quartic_thue_from_param`,
  `thue_coords_lt_pow_101_of_isUnit`.

## Formalization Notes

In `main.tex:323-336`, the source claims that after clearing denominators in
`S X = -P^2 + 2 P Q - Q^2`, `S Y = -P Q + Q^2`, `S Z = -Q^2`, the algebraic integer `S ∈ ℤ_M`
always divides `det = -1` and is therefore a unit in `M`. This fails when `ℤ_M` has nontrivial
class group (`h_M > 1`, e.g. `m = -5`), where `(P, Q)` can generate a non-principal ideal whose
square is `(S)`. See `Papers/arxiv_2402_09293/Counterexample.lean` and
`README.md#formalization-notes`.
-/

public section

open scoped NumberField QuadraticAlgebra
open Polynomial Matrix PaperLib

namespace Papers.arxiv_2402_09293

/-! ### General criterion for power bases of free finite algebras via transition determinants -/

section PowerBasisTransition

/-- In a free commutative `R`-algebra `S` of finite positive rank `n` with basis `b`, an element
`δ : S` whose powers `1, δ, ..., δ^(n-1)` have transition matrix `M` in `b` generates `S` as an
`R`-algebra if and only if `M.det` is a unit in `R`. -/
theorem adjoin_singleton_eq_top_iff_isUnit_det {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin n) R S) (δ : S) (M : Matrix (Fin n) (Fin n) R)
    (hpow : ∀ j : Fin n, δ ^ (j : ℕ) = ∑ i : Fin n, M i j • b i) :
    Algebra.adjoin R ({δ} : Set S) = ⊤ ↔ IsUnit M.det := by
  by_cases hsub : Subsingleton R
  · have : Subsingleton R := hsub
    have : Subsingleton S := Module.subsingleton R S
    constructor
    · intro htop
      exact isUnit_of_subsingleton M.det
    · intro hunit
      rw [eq_top_iff]
      intro x hx
      rw [Subsingleton.elim x 0]
      exact zero_mem _
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
    let _ : Module.Free R S := Module.Free.of_basis b
    let _ : Module.Finite R S := Module.Finite.of_basis b
    constructor
    · intro htop
      let χ : R[X] := (Algebra.lmul R S δ).charpoly
      have hmonic : χ.Monic := LinearMap.charpoly_monic _
      have hdeg : χ.natDegree = n := by
        rw [LinearMap.charpoly_natDegree, Module.finrank_eq_card_basis b, Fintype.card_fin]
      have hne1 : χ ≠ 1 := by
        intro h1
        rw [h1, natDegree_one] at hdeg
        omega
      have hroot : aeval δ χ = 0 := Algebra.aeval_self_charpoly_lmul δ
      have hex : ∀ k : Fin n, ∃ p : R[X], p.natDegree < n ∧ aeval δ p = b k := by
        intro k
        have hmem : b k ∈ Algebra.adjoin R ({δ} : Set S) := by
          rw [htop]
          trivial
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
        obtain ⟨Q, hQ⟩ := hmem
        change aeval δ Q = b k at hQ
        refine ⟨Q %ₘ χ, ?_, ?_⟩
        · rw [← hdeg]
          exact Polynomial.natDegree_modByMonic_lt Q hmonic hne1
        · rw [Polynomial.aeval_modByMonic_eq_self_of_root hroot, hQ]
      choose P hP_deg hP_eval using hex
      let N : Matrix (Fin n) (Fin n) R := fun j k ↦ (P k).coeff (j : ℕ)
      have hMN : M * N = 1 := by
        ext i k
        have hbk : b k = ∑ i' : Fin n, (M * N) i' k • b i' := by
          calc
            b k = aeval δ (P k) := (hP_eval k).symm
            _ = ∑ j ∈ Finset.range n, (P k).coeff j • δ ^ j :=
                Polynomial.aeval_eq_sum_range' (hP_deg k) δ
            _ = ∑ j : Fin n, N j k • δ ^ (j : ℕ) := (Fin.sum_univ_eq_sum_range _ n).symm
            _ = ∑ j : Fin n, N j k • ∑ i' : Fin n, M i' j • b i' := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hpow j]
            _ = ∑ i' : Fin n, (∑ j : Fin n, M i' j * N j k) • b i' := by
                simp_rw [Finset.smul_sum, smul_smul, mul_comm (N _ k)]
                rw [Finset.sum_comm]
                simp_rw [← Finset.sum_smul]
            _ = ∑ i' : Fin n, (M * N) i' k • b i' := rfl
        have hrepr := congrArg (fun x ↦ b.equivFun x i) hbk
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Module.Basis.equivFun_self] at hrepr
        rw [Matrix.one_apply]
        by_cases hik : i = k
        · subst hik
          simpa using hrepr.symm
        · have hki : k ≠ i := Ne.symm hik
          simpa [hik, hki] using hrepr.symm
      have hdet1 : M.det * N.det = 1 := by
        rw [← Matrix.det_mul, hMN, Matrix.det_one]
      exact ⟨⟨M.det, N.det, hdet1, by rw [mul_comm]; exact hdet1⟩, rfl⟩
    · intro hunit
      have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
      have hb_mem : ∀ k : Fin n, b k ∈ Algebra.adjoin R ({δ} : Set S) := by
        intro k
        have hbk : ∑ j : Fin n, (M⁻¹ j k) • δ ^ (j : ℕ) = b k := by
          calc
            ∑ j : Fin n, (M⁻¹ j k) • δ ^ (j : ℕ) =
                ∑ j : Fin n, (M⁻¹ j k) • ∑ i : Fin n, M i j • b i := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hpow j]
            _ = ∑ i : Fin n, (∑ j : Fin n, M i j * M⁻¹ j k) • b i := by
                simp_rw [Finset.smul_sum, smul_smul, mul_comm (M⁻¹ _ k)]
                rw [Finset.sum_comm]
                simp_rw [← Finset.sum_smul]
            _ = ∑ i : Fin n, (M * M⁻¹) i k • b i := rfl
            _ = ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) R) i k • b i := by rw [hMinv]
            _ = b k := by simp [Matrix.one_apply]
        rw [← hbk]
        refine Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _ ?_ _
        exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R δ) (j : ℕ)
      rw [eq_top_iff]
      intro x _hx
      rw [← b.sum_repr x]
      exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (hb_mem i) _

end PowerBasisTransition

/-! ### Quadratic subfield integers `ℤ[√m]` and unit classifications -/

section QuadraticSubringAndUnits

/-- Norm formula in `QuadraticAlgebra ℤ m 0`: `z.norm = z.re^2 - m * z.im^2`. -/
@[simp]
theorem quadraticAlgebra_norm_eq (m : ℤ) (z : QuadraticAlgebra ℤ m 0) :
    z.norm = z.re ^ 2 - m * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- For `m < -1`, the units of `ℤ[√m] = QuadraticAlgebra ℤ m 0` are precisely `{1, -1}`. -/
theorem isUnit_quadraticAlgebra_iff_of_lt_neg_one {m : ℤ} (hm : m < -1)
    (z : QuadraticAlgebra ℤ m 0) :
    IsUnit z ↔ z = 1 ∨ z = -1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff, quadraticAlgebra_norm_eq]
  constructor
  · rintro (h1 | hneg1)
    · have him0 : z.im = 0 := by
        by_contra him
        have hsq : 1 ≤ z.im ^ 2 := by
          rcases lt_or_gt_of_ne him with hlt | hgt <;> nlinarith
        nlinarith [sq_nonneg z.re]
      rw [him0] at h1
      rcases sq_eq_one_iff.mp (by linarith : z.re ^ 2 = 1) with hre1 | hre_neg1
      · left; ext <;> simp [hre1, him0]
      · right; ext <;> simp [hre_neg1, him0]
    · exfalso
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · rintro (rfl | rfl) <;> simp

/-- For `m = -1`, the units of `ℤ[i] = QuadraticAlgebra ℤ (-1) 0` are `{1, -1, ω, -ω}`. -/
theorem isUnit_quadraticAlgebra_neg_one_iff (z : QuadraticAlgebra ℤ (-1) 0) :
    IsUnit z ↔
      z = 1 ∨ z = -1 ∨ z = QuadraticAlgebra.omega ∨ z = -QuadraticAlgebra.omega := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff, quadraticAlgebra_norm_eq]
  constructor
  · rintro (h1 | hneg1)
    · have hsum : z.re ^ 2 + z.im ^ 2 = 1 := by linarith
      by_cases him0 : z.im = 0
      · rw [him0] at hsum
        rcases sq_eq_one_iff.mp (by linarith : z.re ^ 2 = 1) with hre | hre
        · left; ext <;> simp [hre, him0]
        · right; left; ext <;> simp [hre, him0]
      · have him_ge : 1 ≤ z.im ^ 2 := by
          rcases lt_or_gt_of_ne him0 with hlt | hgt <;> nlinarith
        have hre0 : z.re = 0 := by
          have hre2 : z.re ^ 2 ≤ 0 := by linarith
          nlinarith [sq_nonneg z.re]
        rw [hre0] at hsum
        rcases sq_eq_one_iff.mp (by linarith : z.im ^ 2 = 1) with him | him
        · right; right; left; ext <;> simp [hre0, him]
        · right; right; right; ext <;> simp [hre0, him]
    · exfalso
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Every unit `u` in `QuadraticAlgebra ℤ m 0` for `m < 0` has norm `1`. -/
theorem norm_eq_one_of_isUnit_of_neg {m : ℤ} (hm : m < 0) {u : QuadraticAlgebra ℤ m 0}
    (hu : IsUnit u) : u.norm = 1 := by
  by_cases hm1 : m = -1
  · subst hm1
    rcases (isUnit_quadraticAlgebra_neg_one_iff u).mp hu with rfl | rfl | rfl | rfl <;>
      simp [quadraticAlgebra_norm_eq]
  · have hlt : m < -1 := by omega
    rcases (isUnit_quadraticAlgebra_iff_of_lt_neg_one hlt u).mp hu with rfl | rfl <;> simp

/-- Every negative integer `m < 0` is non-square in `ℤ`. -/
theorem not_isSquare_of_neg {m : ℤ} (hm : m < 0) : ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  nlinarith [sq_nonneg r]

/-- The quadratic integer subalgebra `ℤ_M = ℤ[α^4] ⊆ 𝓞 K`. -/
def quadIntSubalgebra {K : Type*} [Field K] (α : 𝓞 K) : Subalgebra ℤ (𝓞 K) :=
  Algebra.adjoin ℤ ({α ^ 4} : Set (𝓞 K))

/-- Defining equation for `quadIntSubalgebra`. -/
theorem quadIntSubalgebra_def {K : Type*} [Field K] (α : 𝓞 K) :
    quadIntSubalgebra α = Algebra.adjoin ℤ ({α ^ 4} : Set (𝓞 K)) := by
  unfold quadIntSubalgebra
  rfl

/-- Canonical `ℤ`-algebra homomorphism `QuadraticAlgebra ℤ m 0 →ₐ[ℤ] 𝓞 K` sending `ω ↦ α^4`. -/
def quadToOctic {K : Type*} [Field K] {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) :
    QuadraticAlgebra ℤ m 0 →ₐ[ℤ] 𝓞 K :=
  QuadraticAlgebra.lift ⟨α ^ 4, by
    have h8 := pow_eight_eq_intCast hmin
    rw [zero_smul, add_zero, zsmul_one]
    calc
      α ^ 4 * α ^ 4 = α ^ 8 := by ring
      _ = (m : 𝓞 K) := h8⟩

/-- Evaluation formula for `quadToOctic`: `z ↦ z.re + z.im * α^4`. -/
@[simp]
theorem quadToOctic_apply {K : Type*} [Field K] {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) (z : QuadraticAlgebra ℤ m 0) :
    quadToOctic hmin z = (z.re : 𝓞 K) + (z.im : 𝓞 K) * α ^ 4 := by
  unfold quadToOctic
  simp [QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]

/-- `quadToOctic` sends `ω` to `α^4`. -/
theorem quadToOctic_omega {K : Type*} [Field K] {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) :
    quadToOctic hmin QuadraticAlgebra.omega = α ^ 4 := by
  simp

/-- `quadToOctic hmin` is injective whenever `minpoly ℤ α = X^8 - C m`. -/
theorem quadToOctic_injective {K : Type*} [Field K] [NumberField K] {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) :
    Function.Injective (quadToOctic hmin) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [quadToOctic_apply] at hz
  let P : ℤ[X] := C z.re + C z.im * X ^ 4
  have haeval : aeval α P = 0 := by
    simpa [P, algebraMap_int_eq, eq_intCast] using hz
  have hdvd : (X ^ 8 - C m : ℤ[X]) ∣ P := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd α.isIntegral haeval
  have hdeg_lt : P.degree < (X ^ 8 - C m : ℤ[X]).degree := by
    rw [degree_X_pow_sub_C (by decide) m]
    refine (Polynomial.degree_add_le (C z.re) (C z.im * X ^ 4)).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_C_le.trans_lt (by decide)
    · refine (Polynomial.degree_mul_le (C z.im) (X ^ 4)).trans_lt ?_
      refine (add_le_add_left Polynomial.degree_C_le _).trans_lt ?_
      rw [zero_add, degree_X_pow]
      decide
  have hP0 : P = 0 := by
    by_contra hne
    exact not_le_of_gt hdeg_lt (Polynomial.degree_le_of_dvd hdvd hne)
  have hre : z.re = 0 := by
    have hc0 : P.coeff 0 = 0 := by simp [hP0]
    simpa [P] using hc0
  have him : z.im = 0 := by
    have hc4 : P.coeff 4 = 0 := by simp [hP0]
    simp only [P, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, ite_true] at hc4
    have hc4' : 0 + z.im * 1 = 0 := by simpa using hc4
    omega
  exact QuadraticAlgebra.ext hre him

/-- Range of `quadToOctic hmin` equals `quadIntSubalgebra α`. -/
theorem range_quadToOctic {K : Type*} [Field K] {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m) :
    (quadToOctic hmin).range = quadIntSubalgebra α := by
  unfold quadToOctic quadIntSubalgebra
  exact QuadraticAlgebra.range_lift _

/-- Canonical `ℤ`-algebra isomorphism `QuadraticAlgebra ℤ m 0 ≃ₐ[ℤ] quadIntSubalgebra α`. -/
noncomputable def quadIntSubalgebraEquiv {K : Type*} [Field K] [NumberField K]
    {m : ℤ} {α : 𝓞 K} (hmin : minpoly ℤ α = X ^ 8 - C m) :
    QuadraticAlgebra ℤ m 0 ≃ₐ[ℤ] quadIntSubalgebra α :=
  (AlgEquiv.ofInjective (quadToOctic hmin) (quadToOctic_injective hmin)).trans
    (Subalgebra.equivOfEq _ _ (range_quadToOctic hmin))

/-- Coercion of `quadIntSubalgebraEquiv hmin z` into `𝓞 K` equals `quadToOctic hmin z`. -/
@[simp]
theorem coe_quadIntSubalgebraEquiv {K : Type*} [Field K] [NumberField K]
    {m : ℤ} {α : 𝓞 K} (hmin : minpoly ℤ α = X ^ 8 - C m) (z : QuadraticAlgebra ℤ m 0) :
    (quadIntSubalgebraEquiv hmin z : 𝓞 K) = quadToOctic hmin z := by
  unfold quadIntSubalgebraEquiv
  rfl

/-- For `m < 0`, `m` is not a square in `ℤ`, packaged as `Fact (¬ IsSquare m)`. -/
theorem fact_not_isSquare_of_neg {m : ℤ} (hm_neg : m < 0) : Fact (¬ IsSquare m) :=
  ⟨not_isSquare_of_neg hm_neg⟩

/-- Canonical `ℤ`-algebra isomorphism between the ring of integers `𝓞 (QuadraticAlgebra ℚ m 0)`
of the quadratic subfield `M = ℚ(√m)` and `quadIntSubalgebra α = ℤ[α^4]` under
`[Fact (¬ IsSquare m)]` and `IsPureOcticMonogenicParam m`. -/
noncomputable def quadRingOfIntegersEquiv {K : Type*} [Field K] [NumberField K]
    {m : ℤ} [Fact (¬ IsSquare m)] {α : 𝓞 K}
    (hm_param : NumberField.IsPureOcticMonogenicParam m)
    (hmin : minpoly ℤ α = X ^ 8 - C m) :
    𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0) ≃ₐ[ℤ] quadIntSubalgebra α := by
  have hm' := (NumberField.isPureOcticMonogenicParam_iff m).mp hm_param
  exact (QuadraticAlgebra.ringOfIntegersEquiv hm'.2.2.1 hm'.2.2.2).trans
    (quadIntSubalgebraEquiv hmin)

end QuadraticSubringAndUnits

/-! ### Relative power integral bases over `ℤ_M` and Gaál–Pohst relative quartic index form -/

section RelativeMonogenizer

/-- An algebraic integer `δ : 𝓞 K` generates a **relative power integral basis** of `K` over the
quadratic subfield `M = ℚ(α^4)` if `𝓞 K = ℤ_M[δ]` where `ℤ_M = quadIntSubalgebra α = ℤ[α^4]`. -/
def IsRelativeMonogenizer {K : Type*} [Field K] (α δ : 𝓞 K) : Prop :=
  Algebra.adjoin (quadIntSubalgebra α) ({δ} : Set (𝓞 K)) = ⊤

/-- Defining equation for `IsRelativeMonogenizer`. -/
theorem isRelativeMonogenizer_def {K : Type*} [Field K] (α δ : 𝓞 K) :
    IsRelativeMonogenizer α δ ↔
      Algebra.adjoin (quadIntSubalgebra α) ({δ} : Set (𝓞 K)) = ⊤ := by
  unfold IsRelativeMonogenizer
  rfl

/-- Simp characterization of `IsRelativeMonogenizer`. -/
@[simp]
theorem isRelativeMonogenizer_iff {K : Type*} [Field K] (α δ : 𝓞 K) :
    IsRelativeMonogenizer α δ ↔
      Algebra.adjoin (quadIntSubalgebra α) ({δ} : Set (𝓞 K)) = ⊤ := by
  unfold IsRelativeMonogenizer
  rfl

/-- Two elements `δ₁, δ₂ : 𝓞 K` are `ℤ_M`-equivalent if `δ₂ = W + ε δ₁` for some `W ∈ ℤ_M` and
unit `ε ∈ ℤ_Mˣ`. -/
def RelGeneratorEquiv {K : Type*} [Field K] (α δ₁ δ₂ : 𝓞 K) : Prop :=
  ∃ (W : quadIntSubalgebra α) (ε : (quadIntSubalgebra α)ˣ),
    δ₂ = (W : 𝓞 K) + ((ε : quadIntSubalgebra α) : 𝓞 K) * δ₁

/-- Defining equation for `RelGeneratorEquiv`. -/
theorem relGeneratorEquiv_def {K : Type*} [Field K] (α δ₁ δ₂ : 𝓞 K) :
    RelGeneratorEquiv α δ₁ δ₂ ↔
      ∃ (W : quadIntSubalgebra α) (ε : (quadIntSubalgebra α)ˣ),
        δ₂ = (W : 𝓞 K) + ((ε : quadIntSubalgebra α) : 𝓞 K) * δ₁ := by
  unfold RelGeneratorEquiv
  rfl

/-- Simp characterization of `RelGeneratorEquiv`. -/
@[simp]
theorem relGeneratorEquiv_iff {K : Type*} [Field K] (α δ₁ δ₂ : 𝓞 K) :
    RelGeneratorEquiv α δ₁ δ₂ ↔
      ∃ (W : quadIntSubalgebra α) (ε : (quadIntSubalgebra α)ˣ),
        δ₂ = (W : 𝓞 K) + ((ε : quadIntSubalgebra α) : 𝓞 K) * δ₁ := by
  unfold RelGeneratorEquiv
  rfl

/-- Reflexivity of `RelGeneratorEquiv`. -/
theorem RelGeneratorEquiv.refl {K : Type*} [Field K] (α δ : 𝓞 K) : RelGeneratorEquiv α δ δ :=
  ⟨0, 1, by simp⟩

/-- Symmetry of `RelGeneratorEquiv`. -/
theorem RelGeneratorEquiv.symm {K : Type*} [Field K] {α δ₁ δ₂ : 𝓞 K}
    (h : RelGeneratorEquiv α δ₁ δ₂) :
    RelGeneratorEquiv α δ₂ δ₁ := by
  rw [relGeneratorEquiv_iff] at h ⊢
  rcases h with ⟨W, ε, rfl⟩
  refine ⟨-(↑(ε⁻¹) * W), ε⁻¹, ?_⟩
  have hmul : (((ε⁻¹ : (quadIntSubalgebra α)ˣ) : quadIntSubalgebra α) : 𝓞 K) *
      (((ε : (quadIntSubalgebra α)ˣ) : quadIntSubalgebra α) : 𝓞 K) = 1 := by
    exact_mod_cast ε.inv_mul
  push_cast
  linear_combination -hmul * δ₁

/-- `RelGeneratorEquiv` preserves `IsRelativeMonogenizer`. -/
theorem RelGeneratorEquiv.isRelativeMonogenizer_iff {K : Type*} [Field K] {α δ₁ δ₂ : 𝓞 K}
    (h : RelGeneratorEquiv α δ₁ δ₂) :
    IsRelativeMonogenizer α δ₁ ↔ IsRelativeMonogenizer α δ₂ := by
  have hle : ∀ {x y : 𝓞 K}, RelGeneratorEquiv α x y →
      Algebra.adjoin (quadIntSubalgebra α) ({y} : Set (𝓞 K)) ≤
        Algebra.adjoin (quadIntSubalgebra α) ({x} : Set (𝓞 K)) := by
    intro x y hxy
    rw [relGeneratorEquiv_iff] at hxy
    rcases hxy with ⟨W, ε, rfl⟩
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hW : (W : 𝓞 K) = algebraMap (quadIntSubalgebra α) (𝓞 K) W := rfl
    have hε : (((ε : (quadIntSubalgebra α)ˣ) : quadIntSubalgebra α) : 𝓞 K) =
        algebraMap (quadIntSubalgebra α) (𝓞 K) (ε : quadIntSubalgebra α) := rfl
    rw [hW, hε]
    exact add_mem (Subalgebra.algebraMap_mem _ W)
      (mul_mem (Subalgebra.algebraMap_mem _ _)
        (Algebra.self_mem_adjoin_singleton (quadIntSubalgebra α) x))
  rw [Papers.arxiv_2402_09293.isRelativeMonogenizer_iff,
    Papers.arxiv_2402_09293.isRelativeMonogenizer_iff,
    le_antisymm (hle h) (hle h.symm)]

/-- Every generator `γ` of an absolute power integral basis of `K` (`IsRingMonogenizer γ`) also
generates a relative power integral basis of `K` over `M` (`IsRelativeMonogenizer α γ`). -/
theorem isRelativeMonogenizer_of_isRingMonogenizer {K : Type*} [Field K] (α : 𝓞 K) {γ : 𝓞 K}
    (hγ : TauCeti.NumberField.IsRingMonogenizer γ) :
    IsRelativeMonogenizer α γ := by
  rw [isRelativeMonogenizer_iff, eq_top_iff]
  intro x _hx
  have hxZ : x ∈ Algebra.adjoin ℤ ({γ} : Set (𝓞 K)) := by
    rw [TauCeti.NumberField.isRingMonogenizer_def.mp hγ]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hxZ
  obtain ⟨P, hP⟩ := hxZ
  change aeval γ P = x at hP
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨P.map (algebraMap ℤ (quadIntSubalgebra α)), ?_⟩
  change aeval γ (P.map (algebraMap ℤ (quadIntSubalgebra α))) = x
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    ← IsScalarTower.algebraMap_eq ℤ (quadIntSubalgebra α) (𝓞 K), ← Polynomial.aeval_def, hP]

private theorem eq_pureOcticSplitEval_of_basis {K : Type*} [Field K] [NumberField K]
    {m : ℤ} {α : 𝓞 K} (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) (x : 𝓞 K) :
    let b8 := pureOcticIntBasis hmin hmono
    x = pureOcticSplitEval α (b8.repr x 0) (b8.repr x 1) (b8.repr x 2) (b8.repr x 3)
      (b8.repr x 4) (b8.repr x 5) (b8.repr x 6) (b8.repr x 7) := by
  intro b8
  conv_lhs => rw [← b8.sum_repr x]
  rw [Fin.sum_univ_eight, pureOcticSplitEval_eq_quartic]
  simp only [b8, pureOcticIntBasis_apply, zsmul_eq_mul]
  norm_num
  ring

/-- Under `IsRingMonogenizer α` and `minpoly ℤ α = X^8 - C m`, `(1, α, α^2, α^3)` is a basis of
`𝓞 K` as a free module over `quadIntSubalgebra α`. -/
noncomputable def relIntBasis {K : Type*} [Field K] [NumberField K] {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) :
    Module.Basis (Fin 4) (quadIntSubalgebra α) (𝓞 K) := by
  let e := quadIntSubalgebraEquiv hmin
  let b8 := pureOcticIntBasis hmin hmono
  let e_pi : 𝓞 K ≃ₗ[quadIntSubalgebra α] (Fin 4 → quadIntSubalgebra α) :=
    { toFun := fun γ i ↦ e ⟨b8.repr γ ⟨i.1, by omega⟩, b8.repr γ ⟨i.1 + 4, by omega⟩⟩
      map_add' := fun x y ↦ by
        ext1 i
        change e ⟨b8.repr (x + y) ⟨i.1, by omega⟩, b8.repr (x + y) ⟨i.1 + 4, by omega⟩⟩ =
          e ⟨b8.repr x ⟨i.1, by omega⟩, b8.repr x ⟨i.1 + 4, by omega⟩⟩ +
            e ⟨b8.repr y ⟨i.1, by omega⟩, b8.repr y ⟨i.1 + 4, by omega⟩⟩
        rw [← map_add e]
        congr 1
        ext <;> simp
      map_smul' := fun r x ↦ by
        ext1 i
        obtain ⟨z, rfl⟩ := e.surjective r
        have hmul : (e z : 𝓞 K) * x =
            quadToOctic hmin ⟨z.re * b8.repr x 0 + m * z.im * b8.repr x 4,
              z.re * b8.repr x 4 + z.im * b8.repr x 0⟩ +
            quadToOctic hmin ⟨z.re * b8.repr x 1 + m * z.im * b8.repr x 5,
              z.re * b8.repr x 5 + z.im * b8.repr x 1⟩ * α +
            quadToOctic hmin ⟨z.re * b8.repr x 2 + m * z.im * b8.repr x 6,
              z.re * b8.repr x 6 + z.im * b8.repr x 2⟩ * α ^ 2 +
            quadToOctic hmin ⟨z.re * b8.repr x 3 + m * z.im * b8.repr x 7,
              z.re * b8.repr x 7 + z.im * b8.repr x 3⟩ * α ^ 3 := by
          have hx := eq_pureOcticSplitEval_of_basis hmin hmono x
          have h8 := pow_eight_eq_intCast hmin
          rw [coe_quadIntSubalgebraEquiv, quadToOctic_apply]
          conv_lhs => rw [hx]
          rw [pureOcticSplitEval_eq_quartic]
          simp only [quadToOctic_apply, Int.cast_add, Int.cast_mul]
          linear_combination
            ((z.im : 𝓞 K) * (b8.repr x 4 : 𝓞 K) +
              (z.im : 𝓞 K) * (b8.repr x 5 : 𝓞 K) * α +
              (z.im : 𝓞 K) * (b8.repr x 6 : 𝓞 K) * α ^ 2 +
              (z.im : 𝓞 K) * (b8.repr x 7 : 𝓞 K) * α ^ 3) * h8
        have hsplit : (e z : 𝓞 K) * x =
            pureOcticSplitEval α
              (z.re * b8.repr x 0 + m * z.im * b8.repr x 4)
              (z.re * b8.repr x 1 + m * z.im * b8.repr x 5)
              (z.re * b8.repr x 2 + m * z.im * b8.repr x 6)
              (z.re * b8.repr x 3 + m * z.im * b8.repr x 7)
              (z.re * b8.repr x 4 + z.im * b8.repr x 0)
              (z.re * b8.repr x 5 + z.im * b8.repr x 1)
              (z.re * b8.repr x 6 + z.im * b8.repr x 2)
              (z.re * b8.repr x 7 + z.im * b8.repr x 3) := by
          rw [hmul, pureOcticSplitEval_eq_quartic]
          simp [quadToOctic_apply]
        have hc_self := eq_pureOcticSplitEval_of_basis hmin hmono ((e z : 𝓞 K) * x)
        obtain ⟨_, _, _, _, _, _, _, _, _, huniq⟩ :=
          exists_unique_pureOcticSplitCoords hmin hmono ((e z : 𝓞 K) * x)
        rcases huniq _ _ _ _ _ _ _ _ hsplit with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
        rcases huniq _ _ _ _ _ _ _ _ hc_self with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
        have hsmul_eq : (e z • x : 𝓞 K) = (e z : 𝓞 K) * x := Subalgebra.smul_def (e z) x
        change e ⟨b8.repr (e z • x) ⟨i.1, by omega⟩, b8.repr (e z • x) ⟨i.1 + 4, by omega⟩⟩ =
          e z * e ⟨b8.repr x ⟨i.1, by omega⟩, b8.repr x ⟨i.1 + 4, by omega⟩⟩
        rw [hsmul_eq, ← map_mul e]
        congr 1
        fin_cases i <;> ext <;> dsimp <;> linarith
      invFun := fun f ↦ ∑ i : Fin 4, (f i : 𝓞 K) * α ^ (i : ℕ)
      left_inv := fun γ ↦ by
        change ∑ i : Fin 4,
            ((e ⟨b8.repr γ ⟨i.1, by omega⟩, b8.repr γ ⟨i.1 + 4, by omega⟩⟩ :
              quadIntSubalgebra α) : 𝓞 K) * α ^ (i : ℕ) = γ
        rw [Fin.sum_univ_four]
        simp only [e, coe_quadIntSubalgebraEquiv, quadToOctic_apply]
        conv_rhs => rw [eq_pureOcticSplitEval_of_basis hmin hmono γ]
        rw [pureOcticSplitEval_eq_quartic]
        norm_num
        ring
      right_inv := fun f ↦ by
        ext1 i
        let z : Fin 4 → QuadraticAlgebra ℤ m 0 := fun j ↦ e.symm (f j)
        have hf : ∀ j : Fin 4, (f j : 𝓞 K) = quadToOctic hmin (z j) := by
          intro j
          rw [← coe_quadIntSubalgebraEquiv hmin, AlgEquiv.apply_symm_apply]
        let S : 𝓞 K := ∑ j : Fin 4, (f j : 𝓞 K) * α ^ (j : ℕ)
        have hS : S = pureOcticSplitEval α (z 0).re (z 1).re (z 2).re (z 3).re
            (z 0).im (z 1).im (z 2).im (z 3).im := by
          simp only [S, Fin.sum_univ_four, hf, quadToOctic_apply, pureOcticSplitEval_eq_quartic]
          norm_num
        have hS_b := eq_pureOcticSplitEval_of_basis hmin hmono S
        obtain ⟨_, _, _, _, _, _, _, _, _, huniq⟩ := exists_unique_pureOcticSplitCoords hmin hmono S
        rcases huniq _ _ _ _ _ _ _ _ hS with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
        rcases huniq _ _ _ _ _ _ _ _ hS_b with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
        change e ⟨b8.repr S ⟨i.1, by omega⟩, b8.repr S ⟨i.1 + 4, by omega⟩⟩ = f i
        have hfi : f i = e (z i) := (AlgEquiv.apply_symm_apply e (f i)).symm
        rw [hfi]
        congr 1
        fin_cases i <;> ext <;> dsimp <;> linarith }
  exact Module.Basis.ofRepr
    (e_pi.trans
      (Finsupp.linearEquivFunOnFinite (quadIntSubalgebra α) (quadIntSubalgebra α) (Fin 4)).symm)

/-- `relIntBasis` evaluates on `i : Fin 4` to `α^i`. -/
@[simp]
theorem relIntBasis_apply {K : Type*} [Field K] [NumberField K] {m : ℤ} {α : 𝓞 K}
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α) (i : Fin 4) :
    relIntBasis hmin hmono i = α ^ (i : ℕ) := by
  unfold relIntBasis
  change (∑ j : Fin 4, ((Finsupp.single i (1 : quadIntSubalgebra α) j : quadIntSubalgebra α) :
    𝓞 K) * α ^ (j : ℕ)) = α ^ (i : ℕ)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hju hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **General Gaál–Pohst Relative Quartic Index Form Theorem**:
In any commutative `R`-algebra `S` with relative power basis `(1, α, α^2, α^3)` where
`α^4 + a₁ α^3 + a₂ α^2 + a₃ α + a₄ = 0`, an element `δ = X α + Y α^2 + Z α^3` generates `S` as an
`R`-algebra if and only if `F(Q₁(X, Y, Z), Q₂(X, Y, Z))` is a unit in `R`. -/
theorem adjoin_quartic_eq_top_iff_isUnit_resolvent {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    (a₁ a₂ a₃ a₄ X Y Z : R) (α : S)
    (b : Module.Basis (Fin 4) R S) (hb : ∀ i : Fin 4, b i = α ^ (i : ℕ))
    (hα : α ^ 4 + a₁ • α ^ 3 + a₂ • α ^ 2 + a₃ • α + a₄ • (1 : S) = 0) :
    Algebra.adjoin R ({X • α + Y • α ^ 2 + Z • α ^ 3} : Set S) = ⊤ ↔
      IsUnit (NumberField.quarticResolventCubic a₁ a₂ a₃ a₄
        (NumberField.quarticIndexQuad1 a₁ a₂ a₃ a₄ X Y Z)
        (NumberField.quarticIndexQuad2 a₁ a₂ X Y Z)) := by
  rw [← NumberField.det_quarticRelativeTransitionMatrix_eq_quarticResolventCubic]
  refine adjoin_singleton_eq_top_iff_isUnit_det (by decide) b
    (X • α + Y • α ^ 2 + Z • α ^ 3)
    (NumberField.quarticRelativeTransitionMatrix a₁ a₂ a₃ a₄ X Y Z) ?_
  intro j
  simp_rw [hb]
  exact NumberField.quarticRelativeTransitionMatrix_pow_eq a₁ a₂ a₃ a₄ X Y Z α hα j

/-- **Gaál–Pohst Relative Quartic Norm Equation over `QuadraticAlgebra ℤ m 0`**:
If `(1, α, α^2, α^3)` is a `QuadraticAlgebra ℤ m 0`-basis of an algebra `S` with
`α^4 + a₁ α^3 + a₂ α^2 + a₃ α + a₄ = 0` and `δ = X α + Y α^2 + Z α^3` generates `S` over
`QuadraticAlgebra ℤ m 0`, then `U = Q₁(X, Y, Z)` and `V = Q₂(X, Y, Z)` satisfy
`N_{M/ℚ}(F(U, V)) = ±1`. -/
theorem quartic_relative_index_norm_eq_pos_or_neg_one {S : Type*}
    {m : ℤ} [CommRing S] [Algebra (QuadraticAlgebra ℤ m 0) S]
    (a₁ a₂ a₃ a₄ X Y Z : QuadraticAlgebra ℤ m 0) (α : S)
    (b : Module.Basis (Fin 4) (QuadraticAlgebra ℤ m 0) S)
    (hb : ∀ i : Fin 4, b i = α ^ (i : ℕ))
    (hα : α ^ 4 + a₁ • α ^ 3 + a₂ • α ^ 2 + a₃ • α + a₄ • (1 : S) = 0)
    (hgen : Algebra.adjoin (QuadraticAlgebra ℤ m 0)
      ({X • α + Y • α ^ 2 + Z • α ^ 3} : Set S) = ⊤) :
    let U := NumberField.quarticIndexQuad1 a₁ a₂ a₃ a₄ X Y Z
    let V := NumberField.quarticIndexQuad2 a₁ a₂ X Y Z
    Algebra.norm ℤ (NumberField.quarticResolventCubic a₁ a₂ a₃ a₄ U V) = 1 ∨
      Algebra.norm ℤ (NumberField.quarticResolventCubic a₁ a₂ a₃ a₄ U V) = -1 := by
  intro U V
  have hu := (adjoin_quartic_eq_top_iff_isUnit_resolvent a₁ a₂ a₃ a₄ X Y Z α b hb hα).mp hgen
  change Algebra.norm ℤ (NumberField.quarticResolventCubic a₁ a₂ a₃ a₄ U V) = 1 ∨
    Algebra.norm ℤ (NumberField.quarticResolventCubic a₁ a₂ a₃ a₄ U V) = -1
  rw [Algebra.norm_quadraticAlgebra_apply]
  exact Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu)

end RelativeMonogenizer

/-! ### Pure octic `V = 0` reduction over `ℤ[√m]` (`m < 0`) -/

section PureOcticUnitReduction

/-- For `m < 0`, a product `U * (U^2 + 4 ω V^2)` in `QuadraticAlgebra ℤ m 0` is a unit if and only
if `U` is a unit and `V = 0`. -/
theorem isUnit_pureOcticResolvent_iff {m : ℤ} (hm : m < 0)
    (U V : QuadraticAlgebra ℤ m 0) :
    IsUnit (NumberField.quarticResolventCubic 0 0 0 (-QuadraticAlgebra.omega) U V) ↔
      IsUnit U ∧ V = 0 := by
  rw [NumberField.quarticResolventCubic_pure, IsUnit.mul_iff]
  constructor
  · rintro ⟨hU, hε⟩
    refine ⟨hU, ?_⟩
    set ε : QuadraticAlgebra ℤ m 0 := U ^ 2 + 4 * QuadraticAlgebra.omega * V ^ 2
    have hdiff : 4 * QuadraticAlgebra.omega * V ^ 2 = ε - U ^ 2 := by
      simp [ε]
    have hre4 : (4 * QuadraticAlgebra.omega * V ^ 2).re = 8 * m * V.re * V.im := by
      simp [sq]
      ring
    have him4 : (4 * QuadraticAlgebra.omega * V ^ 2).im = 4 * (V.re ^ 2 + m * V.im ^ 2) := by
      simp [sq]
      ring
    have hbdd : -2 ≤ (ε - U ^ 2).re ∧ (ε - U ^ 2).re ≤ 2 ∧
        -2 ≤ (ε - U ^ 2).im ∧ (ε - U ^ 2).im ≤ 2 := by
      by_cases hm1 : m = -1
      · subst hm1
        rcases (isUnit_quadraticAlgebra_neg_one_iff U).mp hU with rfl | rfl | rfl | rfl <;>
          rcases (isUnit_quadraticAlgebra_neg_one_iff ε).mp hε with h | h | h | h <;>
          rw [h] <;> simp [sq]
      · have hlt : m < -1 := by omega
        rcases (isUnit_quadraticAlgebra_iff_of_lt_neg_one hlt U).mp hU with rfl | rfl <;>
          rcases (isUnit_quadraticAlgebra_iff_of_lt_neg_one hlt ε).mp hε with h | h <;>
          rw [h] <;> simp [sq]
    have hre_eq : (ε - U ^ 2).re = 8 * (m * V.re * V.im) := by
      rw [← hdiff, hre4]
      ring
    have him_eq : (ε - U ^ 2).im = 4 * (V.re ^ 2 + m * V.im ^ 2) := by rw [← hdiff, him4]
    have hprod0 : m * V.re * V.im = 0 := by omega
    have hsum0 : V.re ^ 2 + m * V.im ^ 2 = 0 := by omega
    have hre_or_im : V.re = 0 ∨ V.im = 0 := by
      rcases mul_eq_zero.mp hprod0 with hmre | him
      · left
        exact (mul_eq_zero.mp hmre).resolve_left (by omega)
      · right
        exact him
    rcases hre_or_im with hre0 | him0
    · rw [hre0] at hsum0
      have him2 : V.im ^ 2 = 0 := by nlinarith
      exact QuadraticAlgebra.ext hre0 (sq_eq_zero_iff.mp him2)
    · rw [him0] at hsum0
      have hre2 : V.re ^ 2 = 0 := by linarith
      exact QuadraticAlgebra.ext (sq_eq_zero_iff.mp hre2) him0
  · rintro ⟨hU, rfl⟩
    refine ⟨hU, ?_⟩
    simpa using hU.pow 2

/-- **Pure Octic Relative Power Integral Basis Characterization**:
For `m < 0` with `IsRingMonogenizer α` (`minpoly ℤ α = X^8 - C m`), an element
`δ = X α + Y α^2 + Z α^3` (`X, Y, Z : QuadraticAlgebra ℤ m 0`) generates a relative power integral
basis of `𝓞 K` over `ℤ[α^4]` if and only if `X^2 - ω Z^2` is a unit in `ℤ[√m]` and
`Y^2 - X Z = 0`. -/
theorem isRelativeMonogenizer_pureOctic_iff {K : Type*} [Field K] [NumberField K]
    {m : ℤ} {α : 𝓞 K} (hm : m < 0)
    (hmin : minpoly ℤ α = X ^ 8 - C m)
    (hmono : TauCeti.NumberField.IsRingMonogenizer α)
    (X Y Z : QuadraticAlgebra ℤ m 0) :
    IsRelativeMonogenizer α
      (quadToOctic hmin X * α + quadToOctic hmin Y * α ^ 2 + quadToOctic hmin Z * α ^ 3) ↔
      IsUnit (X ^ 2 - QuadraticAlgebra.omega * Z ^ 2) ∧ Y ^ 2 - X * Z = 0 := by
  let e := quadIntSubalgebraEquiv hmin
  let b := relIntBasis hmin hmono
  have hδ : quadToOctic hmin X * α + quadToOctic hmin Y * α ^ 2 + quadToOctic hmin Z * α ^ 3 =
      (e X) • α + (e Y) • α ^ 2 + (e Z) • α ^ 3 := by
    change _ = (e X : 𝓞 K) * α + (e Y : 𝓞 K) * α ^ 2 + (e Z : 𝓞 K) * α ^ 3
    simp only [e, coe_quadIntSubalgebraEquiv]
  have hα4 : α ^ 4 + (0 : quadIntSubalgebra α) • α ^ 3 + (0 : quadIntSubalgebra α) • α ^ 2 +
      (0 : quadIntSubalgebra α) • α + (-e QuadraticAlgebra.omega) • (1 : 𝓞 K) = 0 := by
    change α ^ 4 + (0 : 𝓞 K) * α ^ 3 + (0 : 𝓞 K) * α ^ 2 +
      (0 : 𝓞 K) * α + (-(e QuadraticAlgebra.omega : 𝓞 K)) * 1 = 0
    dsimp [e]
    rw [coe_quadIntSubalgebraEquiv, quadToOctic_omega]
    ring
  rw [isRelativeMonogenizer_iff, hδ,
    adjoin_quartic_eq_top_iff_isUnit_resolvent 0 0 0 (-e QuadraticAlgebra.omega)
      (e X) (e Y) (e Z) α b (relIntBasis_apply hmin hmono) hα4]
  have hmap : NumberField.quarticResolventCubic 0 0 0 (-e QuadraticAlgebra.omega)
      (NumberField.quarticIndexQuad1 0 0 0 (-e QuadraticAlgebra.omega) (e X) (e Y) (e Z))
      (NumberField.quarticIndexQuad2 0 0 (e X) (e Y) (e Z)) =
      e (NumberField.quarticResolventCubic 0 0 0 (-QuadraticAlgebra.omega)
        (X ^ 2 - QuadraticAlgebra.omega * Z ^ 2) (Y ^ 2 - X * Z)) := by
    rw [NumberField.quarticIndexQuad1_pure, NumberField.quarticIndexQuad2_pure,
      NumberField.quarticResolventCubic_pure, NumberField.quarticResolventCubic_pure]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  have hisUnit_e : ∀ w : QuadraticAlgebra ℤ m 0, IsUnit (e w) ↔ IsUnit w :=
    fun w ↦ ⟨fun hw ↦ by simpa using hw.map e.symm.toMonoidHom, fun hw ↦ hw.map e.toMonoidHom⟩
  rw [hmap, hisUnit_e, isUnit_pureOcticResolvent_iff hm]

/-- When `Z = 0` in the pure octic relative index equations `IsUnit (X^2 - ω Z^2)` and
`Y^2 - X Z = 0` (`m < 0`), necessarily `Y = 0` and `IsUnit X`. -/
theorem pureOctic_Z_eq_zero_imp {m : ℤ} (hm : m < 0) {X Y Z : QuadraticAlgebra ℤ m 0}
    (hU : IsUnit (X ^ 2 - QuadraticAlgebra.omega * Z ^ 2))
    (hV : Y ^ 2 - X * Z = 0) (hZ : Z = 0) :
    IsUnit X ∧ Y = 0 := by
  subst hZ
  simp only [sq, mul_zero, sub_zero] at hU hV
  have hX : IsUnit X := (IsUnit.mul_iff.mp hU).1
  have hYnorm : Y.norm * Y.norm = 0 := by
    rw [← map_mul, hV, QuadraticAlgebra.norm_zero]
  have hY0 : Y.re ^ 2 - m * Y.im ^ 2 = 0 := by
    simpa [quadraticAlgebra_norm_eq] using mul_eq_zero.mp hYnorm
  have hYre : Y.re = 0 := by
    have : Y.re ^ 2 ≤ 0 := by nlinarith [sq_nonneg Y.im]
    nlinarith [sq_nonneg Y.re]
  have hYim : Y.im = 0 := by
    rw [hYre] at hY0
    have : Y.im ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp this
  exact ⟨hX, QuadraticAlgebra.ext hYre hYim⟩

end PureOcticUnitReduction

/-! ### Conic parametrization, quartic Thue equation, and unit-scale coordinate bound -/

section ConicAndThueParametrization

/-- Coefficient matrix of `(P^2, P Q, Q^2)` in `S X = -P^2 + 2 P Q - Q^2`,
`S Y = -P Q + Q^2`, `S Z = -Q^2`. -/
def pqCoeffMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 2, -1;
      0, -1, 1;
      0, 0, -1]

/-- The coefficient matrix `pqCoeffMatrix` has determinant `-1`. -/
theorem det_pqCoeffMatrix : pqCoeffMatrix.det = -1 := by
  decide

/-- Over any commutative ring, if `Y^2 - X Z = 0`, setting `R₀ = Z`, `P = X - Z`, `Q = Y - Z`, and
`S = 2 Q - P` yields `(2 Q - P) R₀ = -Q^2`, `S X = -P^2 + 2 P Q - Q^2`, `S Y = -P Q + Q^2`, and
`S Z = -Q^2`. -/
theorem conic_param_identities {R : Type*} [CommRing R] {X Y Z : R} (hV : Y ^ 2 - X * Z = 0) :
    let P := X - Z
    let Q := Y - Z
    let S := 2 * Q - P
    (2 * Q - P) * Z = -Q ^ 2 ∧
      S * X = -P ^ 2 + 2 * P * Q - Q ^ 2 ∧
      S * Y = -P * Q + Q ^ 2 ∧
      S * Z = -Q ^ 2 := by
  refine ⟨by linear_combination hV, by linear_combination hV,
    by linear_combination hV, by linear_combination hV⟩

/-- For any `m < 0` and `(X, Y, Z)` in `QuadraticAlgebra ℤ m 0` satisfying
`IsUnit (X^2 - ω Z^2)` and `Y^2 - X Z = 0`, there exist `S, P, Q : QuadraticAlgebra ℤ m 0` with
`S ≠ 0` satisfying `S X = -P^2 + 2 P Q - Q^2`, `S Y = -P Q + Q^2`, and `S Z = -Q^2`. -/
theorem exists_int_conic_param_of_pureOctic {m : ℤ} (hm : m < 0)
    {X Y Z : QuadraticAlgebra ℤ m 0}
    (hU : IsUnit (X ^ 2 - QuadraticAlgebra.omega * Z ^ 2))
    (hV : Y ^ 2 - X * Z = 0) :
    ∃ S P Q : QuadraticAlgebra ℤ m 0,
      S ≠ 0 ∧
      S * X = -P ^ 2 + 2 * P * Q - Q ^ 2 ∧
      S * Y = -P * Q + Q ^ 2 ∧
      S * Z = -Q ^ 2 := by
  let P := X - Z
  let Q := Y - Z
  let S := 2 * Q - P
  obtain ⟨_, hSX, hSY, hSZ⟩ := conic_param_identities hV
  refine ⟨S, P, Q, ?_, hSX, hSY, hSZ⟩
  intro hS0
  have hdiff_sq : (X - Z) ^ 2 = 0 := by
    have h1 : (X - Z) ^ 2 = S * (S - 4 * Y) + 4 * (Y ^ 2 - X * Z) := by
      dsimp [S, P, Q]
      ring
    rw [hS0, hV] at h1
    simpa using h1
  have hXZ_norm : (X - Z).norm * (X - Z).norm = 0 := by
    rw [← map_mul, ← sq, hdiff_sq, QuadraticAlgebra.norm_zero]
  have hXZ0 : (X - Z).re ^ 2 - m * (X - Z).im ^ 2 = 0 := by
    simpa [quadraticAlgebra_norm_eq] using mul_eq_zero.mp hXZ_norm
  have hre : (X - Z).re = 0 := by
    have : (X - Z).re ^ 2 ≤ 0 := by nlinarith [sq_nonneg (X - Z).im]
    nlinarith [sq_nonneg (X - Z).re]
  have him : (X - Z).im = 0 := by
    rw [hre] at hXZ0
    have : (X - Z).im ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp this
  have hXZ : X = Z := sub_eq_zero.mp (QuadraticAlgebra.ext hre him)
  rw [hXZ, show Z ^ 2 - QuadraticAlgebra.omega * Z ^ 2 =
      (1 - QuadraticAlgebra.omega) * Z ^ 2 by ring] at hU
  have h1ω : IsUnit (1 - QuadraticAlgebra.omega : QuadraticAlgebra ℤ m 0) :=
    (IsUnit.mul_iff.mp hU).1
  have hn1 := norm_eq_one_of_isUnit_of_neg hm h1ω
  simp only [quadraticAlgebra_norm_eq, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one,
    QuadraticAlgebra.im_omega] at hn1
  omega

/-- **Universal Quartic Relative Thue Identity**:
Whenever `S X = -P^2 + 2 P Q - Q^2` and `S Z = -Q^2` in a commutative ring `R`, setting `A = P - Q`
and `B = Q` (`P = A + B`) gives both
`P^4 - 4 P^3 Q + 6 P^2 Q^2 - 4 P Q^3 + (1 - s) Q^4 = S^2 (X^2 - s Z^2)` and
`A^4 - s B^4 = S^2 (X^2 - s Z^2)`. -/
theorem quartic_thue_from_param {R : Type*} [CommRing R] {s S P Q X Z : R}
    (hSX : S * X = -P ^ 2 + 2 * P * Q - Q ^ 2)
    (hSZ : S * Z = -Q ^ 2) :
    P ^ 4 - 4 * P ^ 3 * Q + 6 * P ^ 2 * Q ^ 2 - 4 * P * Q ^ 3 + (1 - s) * Q ^ 4 =
        S ^ 2 * (X ^ 2 - s * Z ^ 2) ∧
      (P - Q) ^ 4 - s * Q ^ 4 = S ^ 2 * (X ^ 2 - s * Z ^ 2) := by
  have h1 : P ^ 4 - 4 * P ^ 3 * Q + 6 * P ^ 2 * Q ^ 2 - 4 * P * Q ^ 3 + (1 - s) * Q ^ 4 =
      S ^ 2 * (X ^ 2 - s * Z ^ 2) := by
    linear_combination
      (P ^ 2 - 2 * P * Q + Q ^ 2 - S * X) * hSX + s * (S * Z - Q ^ 2) * hSZ
  refine ⟨h1, ?_⟩
  calc
    (P - Q) ^ 4 - s * Q ^ 4 =
        P ^ 4 - 4 * P ^ 3 * Q + 6 * P ^ 2 * Q ^ 2 - 4 * P * Q ^ 3 + (1 - s) * Q ^ 4 := by ring
    _ = S ^ 2 * (X ^ 2 - s * Z ^ 2) := h1

/-- Complex absolute value `|x + y √m| = √(x^2 - m y^2)` on `QuadraticAlgebra ℤ m 0` (`m < 0`). -/
noncomputable def quadComplexAbs (m : ℤ) (z : QuadraticAlgebra ℤ m 0) : ℝ :=
  Real.sqrt ((z.norm : ℤ) : ℝ)

private theorem norm_nonneg_of_neg {m : ℤ} (hm : m < 0) (z : QuadraticAlgebra ℤ m 0) :
    0 ≤ z.norm := by
  rw [quadraticAlgebra_norm_eq]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private theorem quadComplexAbs_nonneg (m : ℤ) (z : QuadraticAlgebra ℤ m 0) :
    0 ≤ quadComplexAbs m z :=
  Real.sqrt_nonneg _

private theorem quadComplexAbs_sq {m : ℤ} (hm : m < 0) (z : QuadraticAlgebra ℤ m 0) :
    quadComplexAbs m z ^ 2 = (z.re : ℝ) ^ 2 - (m : ℝ) * (z.im : ℝ) ^ 2 := by
  unfold quadComplexAbs
  have hn : (0 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast norm_nonneg_of_neg hm z
  rw [Real.sq_sqrt hn, quadraticAlgebra_norm_eq]
  push_cast
  ring

private theorem quadComplexAbs_mul {m : ℤ} (hm : m < 0) (z w : QuadraticAlgebra ℤ m 0) :
    quadComplexAbs m (z * w) = quadComplexAbs m z * quadComplexAbs m w := by
  unfold quadComplexAbs
  have hz : (0 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast norm_nonneg_of_neg hm z
  rw [map_mul, Int.cast_mul, Real.sqrt_mul hz]

private theorem quadComplexAbs_neg (m : ℤ) (z : QuadraticAlgebra ℤ m 0) :
    quadComplexAbs m (-z) = quadComplexAbs m z := by
  unfold quadComplexAbs
  rw [QuadraticAlgebra.norm_neg]

private theorem quadComplexAbs_add_le {m : ℤ} (hm : m < 0) (z w : QuadraticAlgebra ℤ m 0) :
    quadComplexAbs m (z + w) ≤ quadComplexAbs m z + quadComplexAbs m w := by
  have h1 := quadComplexAbs_nonneg m z
  have h2 := quadComplexAbs_nonneg m w
  have hrhs : 0 ≤ quadComplexAbs m z + quadComplexAbs m w := add_nonneg h1 h2
  rw [← Real.sqrt_sq hrhs]
  unfold quadComplexAbs
  apply Real.sqrt_le_sqrt
  have hcs : ((z.re : ℝ) * w.re - (m : ℝ) * z.im * w.im) ≤
      Real.sqrt (z.norm : ℝ) * Real.sqrt (w.norm : ℝ) := by
    by_cases hneg : (z.re : ℝ) * w.re - (m : ℝ) * z.im * w.im ≤ 0
    · exact hneg.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hpos : 0 ≤ (z.re : ℝ) * w.re - (m : ℝ) * z.im * w.im := le_of_not_ge hneg
      rw [← Real.sqrt_mul (by exact_mod_cast norm_nonneg_of_neg hm z),
        ← Real.sqrt_sq hpos]
      apply Real.sqrt_le_sqrt
      simp only [quadraticAlgebra_norm_eq, Int.cast_sub, Int.cast_pow, Int.cast_mul]
      have hmR : (m : ℝ) < 0 := by exact_mod_cast hm
      nlinarith [sq_nonneg ((z.re : ℝ) * w.im - z.im * w.re)]
  have hsqz := quadComplexAbs_sq hm z
  have hsqw := quadComplexAbs_sq hm w
  unfold quadComplexAbs at hsqz hsqw
  have hzw : ((z + w).norm : ℝ) =
      (z.re : ℝ) ^ 2 - (m : ℝ) * (z.im : ℝ) ^ 2 +
        ((w.re : ℝ) ^ 2 - (m : ℝ) * (w.im : ℝ) ^ 2) +
        2 * ((z.re : ℝ) * w.re - (m : ℝ) * z.im * w.im) := by
    simp only [quadraticAlgebra_norm_eq, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring
  nlinarith

/-- **Unit-Scale Thue Coordinate Bound (`< 10^101`)**:
For `-5000 < m < 0`, if `X, Y, Z : QuadraticAlgebra ℤ m 0` have coordinates bounded by `< 10^200`
and `S, P, Q : QuadraticAlgebra ℤ m 0` satisfy `IsUnit S`, `S X = -P^2 + 2 P Q - Q^2`,
`S Y = -P Q + Q^2`, and `S Z = -Q^2`, then `max(|P|, |Q|) ≤ √(6 c₀)` and `A = P - Q`, `B = Q`
satisfy `max(|A.re|, |A.im|, |B.re|, |B.im|) < 10^101`. -/
theorem thue_coords_lt_pow_101_of_isUnit {m : ℤ} (hlo : -5000 < m) (hhi : m < 0)
    {X Y Z S P Q : QuadraticAlgebra ℤ m 0}
    (hXre : |X.re| < 10 ^ 200) (hXim : |X.im| < 10 ^ 200)
    (hYre : |Y.re| < 10 ^ 200) (hYim : |Y.im| < 10 ^ 200)
    (hZre : |Z.re| < 10 ^ 200) (hZim : |Z.im| < 10 ^ 200)
    (hS : IsUnit S)
    (hSX : S * X = -P ^ 2 + 2 * P * Q - Q ^ 2)
    (hSY : S * Y = -P * Q + Q ^ 2)
    (hSZ : S * Z = -Q ^ 2) :
    let c₀ : ℝ := (1 + Real.sqrt 5000) * (10 : ℝ) ^ 200
    let A := P - Q
    let B := Q
    quadComplexAbs m P ≤ Real.sqrt (6 * c₀) ∧
      quadComplexAbs m Q ≤ Real.sqrt (6 * c₀) ∧
      |A.re| < 10 ^ 101 ∧ |A.im| < 10 ^ 101 ∧ |B.re| < 10 ^ 101 ∧ |B.im| < 10 ^ 101 := by
  intro c₀ A B
  have hc0_pos : 0 < c₀ := by
    dsimp [c₀]
    positivity
  have hSabs : quadComplexAbs m S = 1 := by
    unfold quadComplexAbs
    rw [norm_eq_one_of_isUnit_of_neg hhi hS]
    simp
  have hub : ∀ w : QuadraticAlgebra ℤ m 0, |w.re| < 10 ^ 200 → |w.im| < 10 ^ 200 →
      quadComplexAbs m w ≤ c₀ := by
    intro w hwre hwim
    have h1 : |(w.re : ℝ)| ≤ (10 : ℝ) ^ 200 := by exact_mod_cast hwre.le
    have h2 : |(w.im : ℝ)| ≤ (10 : ℝ) ^ 200 := by exact_mod_cast hwim.le
    have hmR : -(m : ℝ) ≤ 5000 := by
      have : -m ≤ 5000 := by omega
      exact_mod_cast this
    have hsq1 : (w.re : ℝ) ^ 2 ≤ ((10 : ℝ) ^ 200) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (w.im : ℝ) ^ 2 ≤ ((10 : ℝ) ^ 200) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hnorm_le : (w.norm : ℝ) ≤ 5001 * ((10 : ℝ) ^ 200) ^ 2 := by
      rw [quadraticAlgebra_norm_eq]
      push_cast
      have hm_pos : 0 ≤ -(m : ℝ) := by
        have : 0 ≤ -m := by omega
        exact_mod_cast this
      nlinarith
    have hc0_sq : 5001 * ((10 : ℝ) ^ 200) ^ 2 ≤ c₀ ^ 2 := by
      have hs5000 : (0 : ℝ) ≤ Real.sqrt 5000 := Real.sqrt_nonneg 5000
      have hs_sq : Real.sqrt 5000 ^ 2 = 5000 := Real.sq_sqrt (by norm_num)
      dsimp [c₀]
      nlinarith
    rw [← Real.sqrt_sq hc0_pos.le]
    exact Real.sqrt_le_sqrt (hnorm_le.trans hc0_sq)
  have hX_le := hub X hXre hXim
  have hY_le := hub Y hYre hYim
  have hZ_le := hub Z hZre hZim
  have hQ2_le : quadComplexAbs m Q ^ 2 ≤ c₀ := by
    have h := congrArg (quadComplexAbs m) hSZ
    rw [quadComplexAbs_mul hhi, hSabs, one_mul, quadComplexAbs_neg, sq,
      quadComplexAbs_mul hhi, ← sq] at h
    linarith
  have hPQ_le : quadComplexAbs m (P * Q) ≤ 2 * c₀ := by
    have heq : P * Q = Q ^ 2 + (-(S * Y)) := by linear_combination hSY
    calc
      quadComplexAbs m (P * Q) = quadComplexAbs m (Q ^ 2 + -(S * Y)) := by rw [heq]
      _ ≤ quadComplexAbs m (Q ^ 2) + quadComplexAbs m (-(S * Y)) :=
          quadComplexAbs_add_le hhi _ _
      _ = quadComplexAbs m Q ^ 2 + quadComplexAbs m Y := by
          rw [sq, quadComplexAbs_mul hhi, ← sq, quadComplexAbs_neg,
            quadComplexAbs_mul hhi, hSabs, one_mul]
      _ ≤ 2 * c₀ := by linarith
  have hP2_le : quadComplexAbs m P ^ 2 ≤ 6 * c₀ := by
    have heq : P ^ 2 = -(S * X) + (P * Q + (P * Q + -(Q ^ 2))) := by
      linear_combination hSX
    have hpowP : quadComplexAbs m P ^ 2 = quadComplexAbs m (P ^ 2) := by
      rw [sq, ← quadComplexAbs_mul hhi, ← sq]
    have htri1 := quadComplexAbs_add_le hhi (-(S * X)) (P * Q + (P * Q + -(Q ^ 2)))
    have htri2 := quadComplexAbs_add_le hhi (P * Q) (P * Q + -(Q ^ 2))
    have htri3 := quadComplexAbs_add_le hhi (P * Q) (-(Q ^ 2))
    have hSX_abs : quadComplexAbs m (-(S * X)) = quadComplexAbs m X := by
      rw [quadComplexAbs_neg, quadComplexAbs_mul hhi, hSabs, one_mul]
    have hQ2_abs : quadComplexAbs m (-(Q ^ 2)) = quadComplexAbs m Q ^ 2 := by
      rw [quadComplexAbs_neg, sq, quadComplexAbs_mul hhi, ← sq]
    rw [hpowP, heq]
    linarith
  have hP_le : quadComplexAbs m P ≤ Real.sqrt (6 * c₀) := by
    rw [← Real.sqrt_sq (quadComplexAbs_nonneg m P)]
    exact Real.sqrt_le_sqrt hP2_le
  have hQ_le : quadComplexAbs m Q ≤ Real.sqrt (6 * c₀) := by
    rw [← Real.sqrt_sq (quadComplexAbs_nonneg m Q)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hA2_le : quadComplexAbs m A ^ 2 ≤ c₀ := by
    have hSA : S * X = -A ^ 2 := by
      dsimp [A]
      linear_combination hSX
    have h := congrArg (quadComplexAbs m) hSA
    rw [quadComplexAbs_mul hhi, hSabs, one_mul, quadComplexAbs_neg, sq,
      quadComplexAbs_mul hhi, ← sq] at h
    linarith
  have hB2_le : quadComplexAbs m B ^ 2 ≤ c₀ := hQ2_le
  have hsqrt_c0_lt : Real.sqrt c₀ < (10 : ℝ) ^ 101 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 101)]
    apply Real.sqrt_lt_sqrt hc0_pos.le
    have hs5000_lt : Real.sqrt 5000 < 71 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 71)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpow : ((10 : ℝ) ^ 101) ^ 2 = 100 * (10 : ℝ) ^ 200 := by
      rw [← pow_mul, show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, ← pow_add]
    rw [hpow]
    dsimp [c₀]
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 200 by positivity]
  have hA_lt : quadComplexAbs m A < (10 : ℝ) ^ 101 := by
    calc
      quadComplexAbs m A = Real.sqrt (quadComplexAbs m A ^ 2) :=
        (Real.sqrt_sq (quadComplexAbs_nonneg m A)).symm
      _ ≤ Real.sqrt c₀ := Real.sqrt_le_sqrt hA2_le
      _ < (10 : ℝ) ^ 101 := hsqrt_c0_lt
  have hB_lt : quadComplexAbs m B < (10 : ℝ) ^ 101 := by
    calc
      quadComplexAbs m B = Real.sqrt (quadComplexAbs m B ^ 2) :=
        (Real.sqrt_sq (quadComplexAbs_nonneg m B)).symm
      _ ≤ Real.sqrt c₀ := Real.sqrt_le_sqrt hB2_le
      _ < (10 : ℝ) ^ 101 := hsqrt_c0_lt
  have hcoord : ∀ w : QuadraticAlgebra ℤ m 0, quadComplexAbs m w < (10 : ℝ) ^ 101 →
      |w.re| < 10 ^ 101 ∧ |w.im| < 10 ^ 101 := by
    intro w hw
    have hw_sq : (w.re : ℝ) ^ 2 - (m : ℝ) * (w.im : ℝ) ^ 2 < ((10 : ℝ) ^ 101) ^ 2 := by
      rw [← quadComplexAbs_sq hhi]
      exact pow_lt_pow_left₀ hw (quadComplexAbs_nonneg m w) (by decide)
    have hm_le : (m : ℝ) ≤ -1 := by
      have : m ≤ -1 := by omega
      exact_mod_cast this
    have hre_sq : |(w.re : ℝ)| ^ 2 < ((10 : ℝ) ^ 101) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (w.im : ℝ)]
    have him_sq : |(w.im : ℝ)| ^ 2 < ((10 : ℝ) ^ 101) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (w.re : ℝ), sq_nonneg (w.im : ℝ)]
    have hre_lt : |(w.re : ℝ)| < (10 : ℝ) ^ 101 := by
      by_contra hge
      have hge' : (10 : ℝ) ^ 101 ≤ |(w.re : ℝ)| := le_of_not_gt hge
      have := pow_le_pow_left₀ (by positivity) hge' 2
      linarith
    have him_lt : |(w.im : ℝ)| < (10 : ℝ) ^ 101 := by
      by_contra hge
      have hge' : (10 : ℝ) ^ 101 ≤ |(w.im : ℝ)| := le_of_not_gt hge
      have := pow_le_pow_left₀ (by positivity) hge' 2
      linarith
    exact ⟨by exact_mod_cast hre_lt, by exact_mod_cast him_lt⟩
  obtain ⟨hAre, hAim⟩ := hcoord A hA_lt
  obtain ⟨hBre, hBim⟩ := hcoord B hB_lt
  exact ⟨hP_le, hQ_le, hAre, hAim, hBre, hBim⟩

end ConicAndThueParametrization

end Papers.arxiv_2402_09293

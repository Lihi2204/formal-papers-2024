module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, Christopher S. Jackson,
   "Solving the $KP$ problem with the Global Cartan Decomposition", arXiv:2404.02358 (v1),
   https://arxiv.org/abs/2404.02358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SymmetricPair
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.SpecialFunctions.Exponential
public import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative

/-!
# Cartan Decompositions, Adjoint Cos/Sin Expansions, and KAK Maurer--Cartan Forms

This module develops the general Lie-algebraic and differential-geometric machinery for global
Cartan $G = KAK$ decompositions over complete normed associative algebras `R` (reusing
`LieAlgebra.IsSymmetricDecomposition` from `PaperLib.Geometry.Lie.SymmetricPair`,
`TauCeti.Lie.continuousCommutator`, and `TauCeti.hasFDerivAt_exp`):

1. **Cartan conjugation and projection**: anti-involutive conjugation $\chi$, the Cartan projection
   $\pi(U) = U^\chi U$, and $\pi(k e^{i\Theta} c) = e^{2 c^{-1}(i\Theta)c}$.
2. **Adjoint hyperbolic and trigonometric operators**: `adCosh`, `adSinh`, `adCos`, and `adSin`,
   their series expansions, Euler conjugation identity
   $e^{i\Theta} X e^{-i\Theta} = \cos(\mathrm{ad}_\Theta)(X) + i\sin(\mathrm{ad}_\Theta)(X)$,
   Cartan parity preservation under `IsSymmetricDecomposition`, and eigenvalue evaluation formulas.
3. **$KAK$ Maurer--Cartan splitting**: derivative of $\exp(a(t))$ for commuting derivatives, and
   the exact Maurer--Cartan decomposition of $U'(t) U(t)^{-1}$ for $U(t) = k(t) e^{i\Theta(t)} c(t)$
   into $\mathfrak{k}$ and $\mathfrak{p}$ components.

## Main declarations

* `Papers.arxiv_2404_02358.cartanProj`, `cartanProj_kak`, `cartanProj_kak_exp`
* `Papers.arxiv_2404_02358.adCosh`, `adSinh`, `adCos`, `adSin`
* `Papers.arxiv_2404_02358.adCosh_add_adSinh`, `exp_I_smul_conj`
* `Papers.arxiv_2404_02358.adCos_mem_of_symmetric`, `I_smul_adSin_mem_of_symmetric`
* `Papers.arxiv_2404_02358.adCos_of_commutator_sq`, `adSin_of_commutator_sq`
* `Papers.arxiv_2404_02358.hasDerivAt_exp_of_commute`
* `Papers.arxiv_2404_02358.hasDerivAt_kak_maurerCartan`,
  `hasDerivAt_kak_maurerCartan_I_smul`, `kak_maurerCartan_proj_decomp`

## Source correspondence

Formalizes Sections 2.3, 2.4, 2.7, and Appendices A, B, C of `arXiv:2404.02358v1`
(`main.tex`):
* `eqn:cartancommrelations`, : Cartan decomposition and Lie triple property.
* `eqn-u-kak`, `eqn:duuinvkak1`, `eqn:dUUsinhcosh`, `eqn:general:maurercartan`:
  $KAK$ Maurer--Cartan splitting and $\mathfrak{k}/\mathfrak{p}$ projections (`L1569-L1573`).
* `eqn:econjsinhcosh`, `eqn:cosadthetaXexpansion`, `eqn:sinadthetaXexpansion`:
  adjoint Euler formula and series expansions.

## Formalization Notes

* Line 307 (`eqn-u-kak`) writes $q e^{-ic^{-1}\Theta c}$ instead of $q e^{ic^{-1}\Theta c}$
  (cf. lines 470, 1453, 1703).
* Line 433 writes $\sinh(\mathrm{ad}_{i\Theta}) = \sin(\mathrm{ad}_\Theta)$, omitting the factor
  $i$ (cf. lines 316, 488, 1488, 1808).
* Line 1780 writes $\Theta \in \mathfrak{k}$ instead of $\Theta \in \mathfrak{p}$
  (or $i\Theta \in \mathfrak{p}$).
-/

public section

open Complex NormedSpace Topology
open scoped ContDiff Matrix Nat

namespace Papers.arxiv_2404_02358

/-! ### 1. Cartan Conjugation and Cartan Projection -/

section CartanProjection

/-- Cartan projection $\pi(U) = U^\chi U$ associated with a conjugation map `chi`. -/
def cartanProj {G : Type*} [Mul G] (chi : G → G) (U : G) : G := chi U * U

/-- Definitional unfolding of `cartanProj`. -/
theorem cartanProj_def {G : Type*} [Mul G] (chi : G → G) (U : G) :
    cartanProj chi U = chi U * U := by rfl

/-- Evaluation rule for `cartanProj`. -/
@[simp, grind =]
theorem cartanProj_apply {G : Type*} [Mul G] (chi : G → G) (U : G) :
    cartanProj chi U = chi U * U := by rfl

/-- In a group with an anti-multiplicative Cartan conjugation `chi`, a `KAK` element `k * a * c`
with `chi k = k⁻¹`, `chi c = c⁻¹`, and `chi a = a` projects to `c⁻¹ * (a * a) * c`. -/
theorem cartanProj_kak {G : Type*} [Group G] (chi : G → G)
    (hchi_mul : ∀ x y : G, chi (x * y) = chi y * chi x)
    {k a c : G} (hk : chi k = k⁻¹) (ha : chi a = a) (hc : chi c = c⁻¹) :
    cartanProj chi (k * a * c) = c⁻¹ * (a * a) * c := by
  rw [cartanProj_apply, hchi_mul, hchi_mul, hk, ha, hc]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Exponential version of the Cartan projection for `U = k * exp x * c` in a complete normed
ring, yielding `π(k exp(x) c) = exp (2 • (c⁻¹ * x * c))`. -/
theorem cartanProj_kak_exp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (chi : R → R) (hchi_mul : ∀ x y : R, chi (x * y) = chi y * chi x)
    (k c : Rˣ) (x : R)
    (hk : chi k = (k⁻¹ : Rˣ)) (hc : chi c = (c⁻¹ : Rˣ)) (hx : chi (exp x) = exp x) :
    cartanProj chi ((k : R) * exp x * (c : R)) =
      exp ((2 : ℝ) • ((c⁻¹ : Rˣ) * x * (c : R))) := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  rw [cartanProj_apply, hchi_mul, hchi_mul, hk, hx, hc]
  have hcancel : ((c⁻¹ : Rˣ) : R) * (exp x * ((k⁻¹ : Rˣ) : R)) * ((k : R) * exp x * (c : R)) =
      ((c⁻¹ : Rˣ) : R) * (exp x * exp x) * (c : R) := by
    calc ((c⁻¹ : Rˣ) : R) * (exp x * ((k⁻¹ : Rˣ) : R)) * ((k : R) * exp x * (c : R))
        = ((c⁻¹ : Rˣ) : R) * exp x * (((k⁻¹ : Rˣ) : R) * (k : R)) * exp x * (c : R) := by
          simp only [mul_assoc]
      _ = ((c⁻¹ : Rˣ) : R) * (exp x * exp x) * (c : R) := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
  rw [hcancel]
  have hexp2 : exp x * exp x = exp ((2 : ℝ) • x) := by
    rw [← exp_add_of_commute (Commute.refl x), two_smul]
  have hconj := exp_units_conj c⁻¹ ((2 : ℝ) • x)
  rw [inv_inv] at hconj
  rw [hexp2, ← hconj]
  simp only [smul_mul_assoc, mul_smul_comm]

/-- Matrix Cartan anti-involution $U^\chi = S^{-1} U^{\dagger} S$ for an invertible matrix `S`
(such as $e^{i J_z \pi}$ in `SU(2)`). -/
def matrixCartanChi {n : Type*} [Fintype n] [DecidableEq n] (S : (Matrix n n ℂ)ˣ)
    (U : Matrix n n ℂ) : Matrix n n ℂ :=
  ((S⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * Uᴴ * (S : Matrix n n ℂ)

/-- Definitional unfolding of `matrixCartanChi`. -/
theorem matrixCartanChi_def {n : Type*} [Fintype n] [DecidableEq n] (S : (Matrix n n ℂ)ˣ)
    (U : Matrix n n ℂ) :
    matrixCartanChi S U = ((S⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * Uᴴ * (S : Matrix n n ℂ) := by
  rfl

/-- Anti-multiplicativity $(U V)^\chi = V^\chi U^\chi$ for `matrixCartanChi`. -/
theorem matrixCartanChi_mul {n : Type*} [Fintype n] [DecidableEq n]
    (S : (Matrix n n ℂ)ˣ) (U V : Matrix n n ℂ) :
    matrixCartanChi S (U * V) = matrixCartanChi S V * matrixCartanChi S U := by
  rw [matrixCartanChi, Matrix.conjTranspose_mul, matrixCartanChi, matrixCartanChi]
  simp only [mul_assoc]
  congr 2
  rw [← mul_assoc (S : Matrix n n ℂ), Units.mul_inv, one_mul]

/-- For a unitary matrix commuting with `S`, `matrixCartanChi S k = star k`. -/
theorem matrixCartanChi_eq_star_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    (S : (Matrix n n ℂ)ˣ) {k : Matrix n n ℂ} (hcomm : Commute (S : Matrix n n ℂ) k)
    (hk : k ∈ Matrix.unitaryGroup n ℂ) :
    matrixCartanChi S k = star k := by
  have hmul : k * star k = 1 := Matrix.mem_unitaryGroup_iff.mp hk
  have hmul' : star k * k = 1 := Matrix.mem_unitaryGroup_iff'.mp hk
  have hk_star : (S : Matrix n n ℂ) * star k = star k * (S : Matrix n n ℂ) := by
    calc (S : Matrix n n ℂ) * star k
        = star k * (k * (S : Matrix n n ℂ)) * star k := by
          rw [← mul_assoc, hmul', one_mul]
      _ = star k * ((S : Matrix n n ℂ) * k) * star k := by
          rw [← hcomm.eq]
      _ = star k * (S : Matrix n n ℂ) := by
          simp only [mul_assoc, hmul, mul_one]
  rw [matrixCartanChi, ← Matrix.star_eq_conjTranspose, mul_assoc, ← hk_star, ← mul_assoc,
    Units.inv_mul, one_mul]

end CartanProjection

/-! ### 2. Adjoint Hyperbolic and Trigonometric Operators -/

section AdjointTrigReal

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Hyperbolic cosine of the adjoint operator $\cosh(\mathrm{ad}_a) : R \to_L R$, defined by
$\frac{1}{2}(e^{\mathrm{ad}_a} + e^{-\mathrm{ad}_a})$. -/
noncomputable def adCosh (a : R) : R →L[ℝ] R :=
  ((2 : ℝ)⁻¹) • (exp (TauCeti.Lie.continuousCommutator ℝ a) +
    exp (-TauCeti.Lie.continuousCommutator ℝ a))

/-- Hyperbolic sine of the adjoint operator $\sinh(\mathrm{ad}_a) : R \to_L R$, defined by
$\frac{1}{2}(e^{\mathrm{ad}_a} - e^{-\mathrm{ad}_a})$. -/
noncomputable def adSinh (a : R) : R →L[ℝ] R :=
  ((2 : ℝ)⁻¹) • (exp (TauCeti.Lie.continuousCommutator ℝ a) -
    exp (-TauCeti.Lie.continuousCommutator ℝ a))

omit [CompleteSpace R] in
theorem adCosh_def (a : R) :
    adCosh a = ((2 : ℝ)⁻¹) • (exp (TauCeti.Lie.continuousCommutator ℝ a) +
      exp (-TauCeti.Lie.continuousCommutator ℝ a)) := by rfl

omit [CompleteSpace R] in
theorem adSinh_def (a : R) :
    adSinh a = ((2 : ℝ)⁻¹) • (exp (TauCeti.Lie.continuousCommutator ℝ a) -
      exp (-TauCeti.Lie.continuousCommutator ℝ a)) := by rfl

/-- `adCosh a x + adSinh a x = exp a * x * exp (-a)`. -/
theorem adCosh_add_adSinh (a x : R) :
    adCosh a x + adSinh a x = exp a * x * exp (-a) := by
  have hsum : adCosh a x + adSinh a x = exp (TauCeti.Lie.continuousCommutator ℝ a) x := by
    simp only [adCosh, adSinh, smul_apply, add_apply, sub_apply]
    module
  rw [hsum, TauCeti.Lie.exp_continuousCommutator_apply]

/-- `adCosh a x - adSinh a x = exp (-a) * x * exp a`. -/
theorem adCosh_sub_adSinh (a x : R) :
    adCosh a x - adSinh a x = exp (-a) * x * exp a := by
  have hdiff : adCosh a x - adSinh a x = exp (-TauCeti.Lie.continuousCommutator ℝ a) x := by
    simp only [adCosh, adSinh, smul_apply, add_apply, sub_apply]
    module
  have hneg : -TauCeti.Lie.continuousCommutator ℝ a = TauCeti.Lie.continuousCommutator ℝ (-a) := by
    ext y
    simp only [neg_apply, TauCeti.Lie.continuousCommutator_apply, neg_mul, mul_neg]
    abel
  rw [hdiff, hneg, TauCeti.Lie.exp_continuousCommutator_apply, neg_neg]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private lemma neg_clm_pow {𝕂 : Type*} [CommRing 𝕂] [Module 𝕂 R]
    [ContinuousConstSMul 𝕂 R] (T : R →L[𝕂] R) :
    ∀ n : ℕ, (-T) ^ n = (-1 : 𝕂) ^ n • T ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, neg_clm_pow T n]
    ext y
    simp only [mul_apply_eq_comp, neg_apply, smul_apply, map_neg]
    rw [← neg_one_smul 𝕂 (((-1 : 𝕂) ^ n) • _), smul_smul, mul_comm (-1 : 𝕂),
      ← mul_apply_eq_comp (T ^ n) T y, ← pow_succ T n]

omit [NormedAlgebra ℝ R] in
private lemma exp_commutator_hasSum {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
    [ContinuousSMul ℚ 𝕂] [NormedAlgebra 𝕂 R] (T : R →L[𝕂] R) (x : R) :
    HasSum (fun n : ℕ ↦ ((n ! : 𝕂)⁻¹) • ((T ^ n) x)) (exp T x) := by
  have hmem : T ∈ Metric.eball (0 : R →L[𝕂] R) (expSeries 𝕂 (R →L[𝕂] R)).radius := by
    rw [expSeries_radius_eq_top, Metric.mem_eball]
    exact edist_lt_top T 0
  have h := (expSeries_hasSum_exp_of_mem_ball' (𝕂 := 𝕂) T hmem).map
    (ContinuousLinearMap.apply 𝕂 R x) (ContinuousLinearMap.apply 𝕂 R x).continuous
  refine h.congr_fun fun n ↦ ?_
  rw [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply]

omit [NormedAlgebra ℝ R] in
private lemma adCosh_general_hasSum {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
    [ContinuousSMul ℚ 𝕂] [NormedAlgebra 𝕂 R] (T : R →L[𝕂] R) (x : R) :
    HasSum (fun n : ℕ ↦ (((2 * n)! : 𝕂)⁻¹) • ((T ^ (2 * n)) x))
      (((2 : 𝕂)⁻¹) • (exp T x + exp (-T) x)) := by
  have hp := exp_commutator_hasSum T x
  have hm := (exp_commutator_hasSum (-T) x).congr_fun
    (g := fun n : ℕ ↦ (((-1 : 𝕂) ^ n * (n ! : 𝕂)⁻¹) • ((T ^ n) x))) fun n ↦ by
    rw [neg_clm_pow T n, smul_apply, smul_smul, mul_comm ((-1 : 𝕂) ^ n)]
  have havg := ((hp.add hm).const_smul (2 : 𝕂)⁻¹)
  exact ((Nat.divModEquiv 2).symm.hasSum_iff.mpr havg).prod_fiberwise
    (g := fun k : ℕ ↦ (((2 * k)! : 𝕂)⁻¹) • ((T ^ (2 * k)) x)) fun k ↦ by
    simp only [Function.comp_def, Nat.divModEquiv_symm_apply]
    convert hasSum_fintype (_ : Fin 2 → R) using 1
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero, mul_comm k 2]
    have heven : (-1 : 𝕂) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : 𝕂) ^ (2 * k + 1) = -1 := by rw [pow_succ, heven, one_mul]
    rw [heven, hodd]
    module

/-- Even power series expansion of `adCosh a x`. -/
theorem adCosh_hasSum (a x : R) :
    HasSum (fun n : ℕ ↦ (((2 * n)! : ℝ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℝ a ^ (2 * n)) x)) (adCosh a x) := by
  simpa only [adCosh, smul_apply, add_apply] using
    adCosh_general_hasSum (TauCeti.Lie.continuousCommutator ℝ a) x

omit [NormedAlgebra ℝ R] in
private lemma adSinh_general_hasSum {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
    [ContinuousSMul ℚ 𝕂] [NormedAlgebra 𝕂 R] (T : R →L[𝕂] R) (x : R) :
    HasSum (fun n : ℕ ↦ (((2 * n + 1)! : 𝕂)⁻¹) • ((T ^ (2 * n + 1)) x))
      (((2 : 𝕂)⁻¹) • (exp T x - exp (-T) x)) := by
  have hp := exp_commutator_hasSum T x
  have hm := (exp_commutator_hasSum (-T) x).congr_fun
    (g := fun n : ℕ ↦ (((-1 : 𝕂) ^ n * (n ! : 𝕂)⁻¹) • ((T ^ n) x))) fun n ↦ by
    rw [neg_clm_pow T n, smul_apply, smul_smul, mul_comm ((-1 : 𝕂) ^ n)]
  have havg := ((hp.sub hm).const_smul (2 : 𝕂)⁻¹)
  exact ((Nat.divModEquiv 2).symm.hasSum_iff.mpr havg).prod_fiberwise
    (g := fun k : ℕ ↦ (((2 * k + 1)! : 𝕂)⁻¹) • ((T ^ (2 * k + 1)) x)) fun k ↦ by
    simp only [Function.comp_def, Nat.divModEquiv_symm_apply]
    convert hasSum_fintype (_ : Fin 2 → R) using 1
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero, mul_comm k 2]
    have heven : (-1 : 𝕂) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : 𝕂) ^ (2 * k + 1) = -1 := by rw [pow_succ, heven, one_mul]
    rw [heven, hodd]
    module

/-- Odd power series expansion of `adSinh a x`. -/
theorem adSinh_hasSum (a x : R) :
    HasSum (fun n : ℕ ↦ (((2 * n + 1)! : ℝ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℝ a ^ (2 * n + 1)) x)) (adSinh a x) := by
  simpa only [adSinh, smul_apply, sub_apply] using
    adSinh_general_hasSum (TauCeti.Lie.continuousCommutator ℝ a) x

section SymmetricParity

attribute [local instance 100] LieRing.ofAssociativeRing

omit [CompleteSpace R] in
private lemma commutator_pow_two_mem_left
    {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P) {a : R} (ha : a ∈ P) :
    ∀ n : ℕ, ∀ x ∈ K, ((TauCeti.Lie.continuousCommutator ℝ a ^ (2 * n)) x) ∈ K
  | 0, x, hx => by simpa using hx
  | n + 1, x, hx => by
    rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, pow_two]
    simp only [mul_apply_eq_comp]
    have h1 : TauCeti.Lie.continuousCommutator ℝ a ((TauCeti.Lie.continuousCommutator ℝ a ^
        (2 * n)) x) ∈ P := by
      have ih := commutator_pow_two_mem_left h ha n x hx
      rw [TauCeti.Lie.continuousCommutator_apply]
      exact h.lie_mem_right_of_mem_right ha ih
    rw [TauCeti.Lie.continuousCommutator_apply]
    exact h.lie_mem_left ha h1

omit [CompleteSpace R] in
private lemma commutator_pow_two_succ_mem_right
    {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P) {a : R} (ha : a ∈ P) (n : ℕ) {x : R}
    (hx : x ∈ K) :
    ((TauCeti.Lie.continuousCommutator ℝ a ^ (2 * n + 1)) x) ∈ P := by
  rw [show 2 * n + 1 = 1 + 2 * n by ring, pow_add, pow_one, mul_apply_eq_comp,
    TauCeti.Lie.continuousCommutator_apply]
  exact h.lie_mem_right_of_mem_right ha (commutator_pow_two_mem_left h ha n x hx)

/-- Under a symmetric decomposition `(K, P)` with closed subspaces, `adCosh a` preserves `K`
for `a ∈ P`. -/
theorem adCosh_mem_of_symmetric {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P) (hK : IsClosed (K : Set R))
    {a x : R} (ha : a ∈ P) (hx : x ∈ K) :
    adCosh a x ∈ K := by
  have hs := adCosh_hasSum a x
  rw [← hs.tsum_eq]
  exact tsum_mem hK fun n ↦ K.smul_mem (((2 * n)! : ℝ)⁻¹)
    (commutator_pow_two_mem_left h ha n x hx)

/-- Under a symmetric decomposition `(K, P)` with closed subspaces, `adSinh a` maps `K` into `P`
for `a ∈ P`. -/
theorem adSinh_mem_of_symmetric {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P) (hP : IsClosed (P : Set R))
    {a x : R} (ha : a ∈ P) (hx : x ∈ K) :
    adSinh a x ∈ P := by
  have hs := adSinh_hasSum a x
  rw [← hs.tsum_eq]
  exact tsum_mem hP fun n ↦ P.smul_mem (((2 * n + 1)! : ℝ)⁻¹)
    (commutator_pow_two_succ_mem_right h ha n hx)

end SymmetricParity

end AdjointTrigReal

section AdjointTrigComplex

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Cosine of the adjoint operator $\cos(\mathrm{ad}_\Theta) : R \to_L R$ over $\mathbb{C}$. -/
noncomputable def adCos (Θ : R) : R →L[ℂ] R :=
  ((2 : ℂ)⁻¹) • (exp (I • TauCeti.Lie.continuousCommutator ℂ Θ) +
    exp (-(I • TauCeti.Lie.continuousCommutator ℂ Θ)))

/-- Sine of the adjoint operator $\sin(\mathrm{ad}_\Theta) : R \to_L R$ over $\mathbb{C}$. -/
noncomputable def adSin (Θ : R) : R →L[ℂ] R :=
  ((2 * I : ℂ)⁻¹) • (exp (I • TauCeti.Lie.continuousCommutator ℂ Θ) -
    exp (-(I • TauCeti.Lie.continuousCommutator ℂ Θ)))

omit [CompleteSpace R] in
theorem adCos_def (Θ : R) :
    adCos Θ = ((2 : ℂ)⁻¹) • (exp (I • TauCeti.Lie.continuousCommutator ℂ Θ) +
      exp (-(I • TauCeti.Lie.continuousCommutator ℂ Θ))) := by rfl

omit [CompleteSpace R] in
theorem adSin_def (Θ : R) :
    adSin Θ = ((2 * I : ℂ)⁻¹) • (exp (I • TauCeti.Lie.continuousCommutator ℂ Θ) -
      exp (-(I • TauCeti.Lie.continuousCommutator ℂ Θ))) := by rfl

private lemma exp_I_smul_commutator_eq (Θ X : R) :
    exp (I • TauCeti.Lie.continuousCommutator ℂ Θ) X =
      exp (TauCeti.Lie.continuousCommutator ℝ (I • Θ)) X := by
  have hpow : ∀ n : ℕ, ((I • TauCeti.Lie.continuousCommutator ℂ Θ) ^ n) X =
      ((TauCeti.Lie.continuousCommutator ℝ (I • Θ)) ^ n) X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [smul_apply, TauCeti.Lie.continuousCommutator_apply,
        smul_mul_assoc, mul_smul_comm, smul_sub]
  have hs1 := exp_commutator_hasSum (I • TauCeti.Lie.continuousCommutator ℂ Θ) X
  have hs2 := exp_commutator_hasSum (TauCeti.Lie.continuousCommutator ℝ (I • Θ)) X
  have hEq : (fun n : ℕ ↦ ((n ! : ℂ)⁻¹) •
      (((I • TauCeti.Lie.continuousCommutator ℂ Θ) ^ n) X)) =
      fun n : ℕ ↦ ((n ! : ℝ)⁻¹) •
        (((TauCeti.Lie.continuousCommutator ℝ (I • Θ)) ^ n) X) := by
    ext n
    rw [hpow n, ← Complex.coe_smul]
    simp
  rw [hEq] at hs1
  exact hs1.unique hs2

private lemma exp_neg_I_smul_commutator_eq (Θ X : R) :
    exp (-(I • TauCeti.Lie.continuousCommutator ℂ Θ)) X =
      exp (-TauCeti.Lie.continuousCommutator ℝ (I • Θ)) X := by
  have hpow : ∀ n : ℕ, ((-(I • TauCeti.Lie.continuousCommutator ℂ Θ)) ^ n) X =
      ((-TauCeti.Lie.continuousCommutator ℝ (I • Θ)) ^ n) X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [neg_apply, smul_apply, TauCeti.Lie.continuousCommutator_apply,
        smul_mul_assoc, mul_smul_comm, smul_sub]
  have hs1 := exp_commutator_hasSum (-(I • TauCeti.Lie.continuousCommutator ℂ Θ)) X
  have hs2 := exp_commutator_hasSum (-TauCeti.Lie.continuousCommutator ℝ (I • Θ)) X
  have hEq : (fun n : ℕ ↦ ((n ! : ℂ)⁻¹) •
      (((-(I • TauCeti.Lie.continuousCommutator ℂ Θ)) ^ n) X)) =
      fun n : ℕ ↦ ((n ! : ℝ)⁻¹) •
        (((-TauCeti.Lie.continuousCommutator ℝ (I • Θ)) ^ n) X) := by
    ext n
    rw [hpow n, ← Complex.coe_smul]
    simp
  rw [hEq] at hs1
  exact hs1.unique hs2

/-- Relation `adCos Θ X = adCosh (I • Θ) X` connecting `cos(ad_Θ)` and `cosh(ad_{iΘ})`. -/
theorem adCos_eq_adCosh_I_smul (Θ X : R) :
    adCos Θ X = adCosh (I • Θ) X := by
  simp only [adCos, adCosh, smul_apply, add_apply,
    exp_I_smul_commutator_eq, exp_neg_I_smul_commutator_eq]
  rw [show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.coe_smul]

/-- Relation `I • adSin Θ X = adSinh (I • Θ) X` connecting `i sin(ad_Θ)` and `sinh(ad_{iΘ})`. -/
theorem I_smul_adSin_eq_adSinh_I_smul (Θ X : R) :
    I • adSin Θ X = adSinh (I • Θ) X := by
  simp only [adSin, adSinh, smul_apply, sub_apply,
    exp_I_smul_commutator_eq, exp_neg_I_smul_commutator_eq, smul_smul]
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul,
    show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.coe_smul]

/-- **Euler adjoint formula** (`eqn:econjsinhcosh`, `L1479`, `L1767`):
$e^{i\Theta} X e^{-i\Theta} = \cos(\mathrm{ad}_\Theta)(X) + i\sin(\mathrm{ad}_\Theta)(X)$. -/
theorem exp_I_smul_conj (Θ X : R) :
    exp (I • Θ) * X * exp (-(I • Θ)) = adCos Θ X + I • adSin Θ X := by
  rw [adCos_eq_adCosh_I_smul, I_smul_adSin_eq_adSinh_I_smul, adCosh_add_adSinh]

/-- Alternating even series expansion of `adCos Θ X` (`eqn:cosadthetaXexpansion`). -/
theorem adCos_hasSum (Θ X : R) :
    HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n * ((2 * n)! : ℂ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℂ Θ ^ (2 * n)) X)) (adCos Θ X) := by
  have hs := adCosh_general_hasSum (I • TauCeti.Lie.continuousCommutator ℂ Θ) X
  refine hs.congr_fun fun n ↦ ?_
  rw [smul_pow, pow_mul Complex.I 2 n, Complex.I_sq, smul_apply, smul_smul, mul_comm]

/-- Alternating odd series expansion of `adSin Θ X` (`eqn:sinadthetaXexpansion`). -/
theorem adSin_hasSum (Θ X : R) :
    HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n * ((2 * n + 1)! : ℂ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℂ Θ ^ (2 * n + 1)) X)) (adSin Θ X) := by
  have hs := (adSinh_general_hasSum (I • TauCeti.Lie.continuousCommutator ℂ Θ) X).const_smul
    (I⁻¹ : ℂ)
  have hrhs : (I⁻¹ : ℂ) • ((2 : ℂ)⁻¹ •
      (exp (I • TauCeti.Lie.continuousCommutator ℂ Θ) X -
        exp (-(I • TauCeti.Lie.continuousCommutator ℂ Θ)) X)) = adSin Θ X := by
    simp only [adSin, smul_apply, sub_apply, smul_smul, mul_inv_rev]
  rw [hrhs] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [smul_pow, pow_succ (I : ℂ) (2 * n), pow_mul Complex.I 2 n, Complex.I_sq,
    smul_apply, smul_smul, smul_smul]
  have hscalar : (I⁻¹ : ℂ) * ((2 * n + 1)! : ℂ)⁻¹ * ((-1 : ℂ) ^ n * I) =
      (-1 : ℂ) ^ n * ((2 * n + 1)! : ℂ)⁻¹ := by
    calc (I⁻¹ : ℂ) * ((2 * n + 1)! : ℂ)⁻¹ * ((-1 : ℂ) ^ n * I)
        = (I⁻¹ * I) * ((-1 : ℂ) ^ n * ((2 * n + 1)! : ℂ)⁻¹) := by ring
      _ = (-1 : ℂ) ^ n * ((2 * n + 1)! : ℂ)⁻¹ := by
          rw [inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  rw [hscalar]

/-- Eigenvalue evaluation of `adCos`: if `ad_Θ^2(X) = μ^2 • X`, then `adCos Θ X = cos μ • X`. -/
theorem adCos_of_commutator_sq {Θ X : R} {μ : ℂ}
    (hsq : (TauCeti.Lie.continuousCommutator ℂ Θ ^ 2) X = (μ ^ 2) • X) :
    adCos Θ X = Complex.cos μ • X := by
  have hpow : ∀ n : ℕ, (TauCeti.Lie.continuousCommutator ℂ Θ ^ (2 * n)) X =
      (μ ^ (2 * n)) • X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, mul_apply_eq_comp,
        ih, map_smul, hsq, smul_smul, pow_add, mul_comm (μ ^ 2)]
  have hs := (adCos_hasSum Θ X).congr_fun
    (g := fun n : ℕ ↦ (((-1 : ℂ) ^ n * μ ^ (2 * n) / ((2 * n)! : ℂ))) • X) fun n ↦ by
    rw [hpow n, smul_smul]
    congr 1
    ring
  have hcos : HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n * μ ^ (2 * n) / ((2 * n)! : ℂ)) • X)
      (Complex.cos μ • X) :=
    (Complex.hasSum_cos μ).smul_const X
  exact hs.unique hcos

/-- Eigenvalue evaluation of `adSin`: if `ad_Θ^2(X) = μ^2 • X` with `μ ≠ 0`, then
`adSin Θ X = (Complex.sin μ / μ) • ad_Θ(X)`. -/
theorem adSin_of_commutator_sq {Θ X : R} {μ : ℂ} (hμ : μ ≠ 0)
    (hsq : (TauCeti.Lie.continuousCommutator ℂ Θ ^ 2) X = (μ ^ 2) • X) :
    adSin Θ X = (Complex.sin μ / μ) • TauCeti.Lie.continuousCommutator ℂ Θ X := by
  have hpow : ∀ n : ℕ, (TauCeti.Lie.continuousCommutator ℂ Θ ^ (2 * n + 1)) X =
      (μ ^ (2 * n)) • TauCeti.Lie.continuousCommutator ℂ Θ X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomm : TauCeti.Lie.continuousCommutator ℂ Θ ^ (2 * (n + 1) + 1) =
          TauCeti.Lie.continuousCommutator ℂ Θ ^ (2 * n + 1) *
            TauCeti.Lie.continuousCommutator ℂ Θ ^ 2 := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add]
      rw [hcomm, mul_apply_eq_comp, hsq, map_smul, ih, smul_smul, mul_comm (μ ^ 2),
        show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
  have hs := (adSin_hasSum Θ X).congr_fun
    (g := fun n : ℕ ↦
      (((-1 : ℂ) ^ n * μ ^ (2 * n + 1) / ((2 * n + 1)! : ℂ)) / μ) •
        TauCeti.Lie.continuousCommutator ℂ Θ X) fun n ↦ by
    rw [hpow n, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp [hμ]
  have hsin : HasSum (fun n : ℕ ↦
      (((-1 : ℂ) ^ n * μ ^ (2 * n + 1) / ((2 * n + 1)! : ℂ)) / μ) •
        TauCeti.Lie.continuousCommutator ℂ Θ X)
      ((Complex.sin μ / μ) • TauCeti.Lie.continuousCommutator ℂ Θ X) :=
    ((Complex.hasSum_sin μ).div_const μ).smul_const (TauCeti.Lie.continuousCommutator ℂ Θ X)
  exact hs.unique hsin

/-- Kernel case of `adCos` and `adSin`: if `ad_Θ(X) = 0`, then `adCos Θ X = X` and
`adSin Θ X = 0`. -/
theorem adCos_of_commutator_eq_zero {Θ X : R}
    (h0 : TauCeti.Lie.continuousCommutator ℂ Θ X = 0) :
    adCos Θ X = X := by
  have hsq : (TauCeti.Lie.continuousCommutator ℂ Θ ^ 2) X = ((0 : ℂ) ^ 2) • X := by
    rw [pow_two, mul_apply_eq_comp, h0, map_zero, zero_pow two_ne_zero, zero_smul]
  simpa using adCos_of_commutator_sq hsq

theorem adSin_of_commutator_eq_zero {Θ X : R}
    (h0 : TauCeti.Lie.continuousCommutator ℂ Θ X = 0) :
    adSin Θ X = 0 := by
  have hpow : ∀ n : ℕ, (TauCeti.Lie.continuousCommutator ℂ Θ ^ (2 * n + 1)) X = 0 := by
    intro n
    rw [pow_add, pow_one, mul_apply_eq_comp, h0, map_zero]
  have hs := (adSin_hasSum Θ X).congr_fun (g := fun _ : ℕ ↦ (0 : R)) fun n ↦ by
    rw [hpow n, smul_zero]
  exact hs.unique hasSum_zero

/-- Real-angle eigenvalue specialization of `adCos`. -/
theorem adCos_of_commutator_sq_real {Θ X : R} {θ : ℝ}
    (hsq : (TauCeti.Lie.continuousCommutator ℂ Θ ^ 2) X = ((θ : ℂ) ^ 2) • X) :
    adCos Θ X = (Real.cos θ : ℂ) • X := by
  simpa [Complex.ofReal_cos] using adCos_of_commutator_sq hsq

/-- Real-angle eigenvalue specialization of `adSin`. -/
theorem adSin_of_commutator_sq_real {Θ X : R} {θ : ℝ} (hθ : θ ≠ 0)
    (hsq : (TauCeti.Lie.continuousCommutator ℂ Θ ^ 2) X = ((θ : ℂ) ^ 2) • X) :
    adSin Θ X = ((Real.sin θ / θ : ℝ) : ℂ) • TauCeti.Lie.continuousCommutator ℂ Θ X := by
  have hc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  simpa [Complex.ofReal_sin] using adSin_of_commutator_sq hc hsq

section SymmetricComplexParity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Under a symmetric decomposition `(K, P)` with closed subspaces, `adCos Θ X ∈ K` whenever
`I • Θ ∈ P` and `X ∈ K`. -/
theorem adCos_mem_of_symmetric {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P) (hK : IsClosed (K : Set R))
    {Θ X : R} (hΘ : I • Θ ∈ P) (hX : X ∈ K) :
    adCos Θ X ∈ K := by
  rw [adCos_eq_adCosh_I_smul]
  exact adCosh_mem_of_symmetric h hK hΘ hX

/-- Under a symmetric decomposition `(K, P)` with closed subspaces, `I • adSin Θ X ∈ P` whenever
`I • Θ ∈ P` and `X ∈ K`. -/
theorem I_smul_adSin_mem_of_symmetric {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P) (hP : IsClosed (P : Set R))
    {Θ X : R} (hΘ : I • Θ ∈ P) (hX : X ∈ K) :
    I • adSin Θ X ∈ P := by
  rw [I_smul_adSin_eq_adSinh_I_smul]
  exact adSinh_mem_of_symmetric h hP hΘ hX

end SymmetricComplexParity

end AdjointTrigComplex

/-! ### 3. Commuting Exponential Derivative and KAK Maurer--Cartan Splitting -/

section MaurerCartanKAK

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Derivative of `s ↦ exp (a s)` when `a'(t)` commutes with `a(t)`. -/
theorem hasDerivAt_exp_of_commute {a : ℝ → R} {a' : R} {t : ℝ}
    (ha : HasDerivAt a a' t) (hcomm : Commute (a t) a') :
    HasDerivAt (fun s ↦ exp (a s)) (exp (a t) * a') t := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  have hexp : HasDerivAt (fun s ↦ exp (a s)) (TauCeti.expFDeriv ℝ (a t) a') t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (a t)).comp_hasDerivAt t ha
  have hdexp : TauCeti.expFDeriv ℝ (a t) a' = exp (a t) * a' := by
    rw [TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor,
      TauCeti.Lie.banachDexpFactor_apply_eq_integral]
    congr 1
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        exp (-(s • a t)) * a' * exp (s • a t) = a' := fun s _ ↦ by
      have hc : Commute (exp (s • a t)) a' := (hcomm.smul_left s).exp_left
      rw [mul_assoc, ← hc.eq, ← mul_assoc, ← exp_add_of_commute
        ((Commute.refl (a t)).smul_left s |>.neg_left |>.smul_right s),
        neg_add_cancel, NormedSpace.exp_zero, one_mul]
    exact (intervalIntegral.integral_congr hcongr).trans (by simp)
  rwa [hdexp] at hexp

/-- **KAK Maurer--Cartan splitting (`eqn:dUUsinhcosh`):**
for `U s = k s * exp (a s) * c s` with `a'(t)` commuting with `a(t)`, the velocity `U'(t)` equals
`k(t) * (k(t)⁻¹ * k'(t) + adCosh (a t) (c'(t) * c(t)⁻¹) + a'(t) +
adSinh (a t) (c'(t) * c(t)⁻¹)) * k(t)⁻¹ * U(t)`. -/
theorem hasDerivAt_kak_maurerCartan {k c : ℝ → Rˣ} {a : ℝ → R} {k' c' a' : R} {t : ℝ}
    (hk : HasDerivAt (fun s ↦ (k s : R)) k' t)
    (ha : HasDerivAt a a' t) (hcomm : Commute (a t) a')
    (hc : HasDerivAt (fun s ↦ (c s : R)) c' t) :
    let U : ℝ → R := fun s ↦ (k s : R) * exp (a s) * (c s : R)
    HasDerivAt U
      ((k t : R) * (((k t)⁻¹ : Rˣ) * k' +
        adCosh (a t) (c' * ((c t)⁻¹ : Rˣ)) +
        (a' + adSinh (a t) (c' * ((c t)⁻¹ : Rˣ)))) * ((k t)⁻¹ : Rˣ) * U t) t := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  intro U
  have hexp := hasDerivAt_exp_of_commute ha hcomm
  have hprod : HasDerivAt U
      ((k' * exp (a t) + (k t : R) * (exp (a t) * a')) * (c t : R) +
        (k t : R) * exp (a t) * c') t :=
    (hk.mul hexp).mul hc
  refine hprod.congr_deriv (Eq.symm ?_)
  have hexp_inv : exp (-(a t)) * exp (a t) = 1 := by
    rw [← exp_add_of_commute (Commute.refl (a t)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have had : exp (a t) * (c' * ((c t)⁻¹ : Rˣ)) * exp (-(a t)) =
      adCosh (a t) (c' * ((c t)⁻¹ : Rˣ)) + adSinh (a t) (c' * ((c t)⁻¹ : Rˣ)) :=
    (adCosh_add_adSinh (a t) (c' * ((c t)⁻¹ : Rˣ))).symm
  dsimp only [U]
  calc (k t : R) * (((k t)⁻¹ : Rˣ) * k' +
          adCosh (a t) (c' * ((c t)⁻¹ : Rˣ)) +
          (a' + adSinh (a t) (c' * ((c t)⁻¹ : Rˣ)))) * ((k t)⁻¹ : Rˣ) *
          ((k t : R) * exp (a t) * (c t : R))
      = (k t : R) * (((k t)⁻¹ : Rˣ) * k' + a' +
          (adCosh (a t) (c' * ((c t)⁻¹ : Rˣ)) + adSinh (a t) (c' * ((c t)⁻¹ : Rˣ)))) *
          ((((k t)⁻¹ : Rˣ) * (k t : R)) * exp (a t) * (c t : R)) := by
        simp only [mul_assoc]; congr 2; abel
    _ = (k t : R) * (((k t)⁻¹ : Rˣ) * k' + a' +
          (exp (a t) * (c' * ((c t)⁻¹ : Rˣ)) * exp (-(a t)))) *
          (exp (a t) * (c t : R)) := by
        rw [← had, Units.inv_mul, one_mul]
    _ = ((k t : R) * ((k t)⁻¹ : Rˣ)) * k' * exp (a t) * (c t : R) +
          (k t : R) * a' * exp (a t) * (c t : R) +
          (k t : R) * exp (a t) * (c' * ((c t)⁻¹ : Rˣ)) * (exp (-(a t)) * exp (a t)) *
            (c t : R) := by
        noncomm_ring
    _ = (k' * exp (a t) + (k t : R) * (exp (a t) * a')) * (c t : R) +
          (k t : R) * exp (a t) * c' := by
        rw [Units.mul_inv, one_mul, hexp_inv, mul_one]
        have hc_inv : c' * ((c t)⁻¹ : Rˣ) * (c t : R) = c' := by
          rw [mul_assoc, Units.inv_mul, mul_one]
        have ha_comm : a' * exp (a t) = exp (a t) * a' := hcomm.exp_left.symm.eq
        calc k' * exp (a t) * (c t : R) +
              (k t : R) * a' * exp (a t) * (c t : R) +
              (k t : R) * exp (a t) * (c' * ((c t)⁻¹ : Rˣ)) * (c t : R)
            = k' * exp (a t) * (c t : R) +
              (k t : R) * (a' * exp (a t)) * (c t : R) +
              (k t : R) * exp (a t) * (c' * ((c t)⁻¹ : Rˣ) * (c t : R)) := by
                simp only [mul_assoc]
          _ = (k' * exp (a t) + (k t : R) * (exp (a t) * a')) * (c t : R) +
              (k t : R) * exp (a t) * c' := by
                rw [ha_comm, hc_inv]; noncomm_ring

end MaurerCartanKAK

section MaurerCartanKAKComplex

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Alternative $KAK$ factorization `k * exp (I • Θ) * c = (k * c) * exp (I • (c⁻¹ * Θ * c))`
(`eqn-u-kak` repaired sign, `L470`, `L1453`). -/
theorem kak_eq_mul_exp_conj (k c : Rˣ) (Θ : R) :
    (k : R) * exp (I • Θ) * (c : R) =
      ((k * c : Rˣ) : R) * exp (I • (((c⁻¹ : Rˣ) : R) * Θ * (c : R))) := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  have hsmul : I • (((c⁻¹ : Rˣ) : R) * Θ * (c : R)) =
      ((c⁻¹ : Rˣ) : R) * (I • Θ) * (c : R) := by
    simp only [smul_mul_assoc, mul_smul_comm]
  have hconj := exp_units_conj c⁻¹ (I • Θ)
  rw [inv_inv] at hconj
  rw [hsmul, hconj]
  simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]

/-- **Complex-generator $KAK$ Maurer--Cartan splitting (`eqn:duuinvkak1`,
`eqn:general:maurercartan`):** for `U s = k s * exp (I • Θ s) * c s` with
`Commute (Θ t) Θ'`, the derivative `U'(t)` equals
`k(t) * (k(t)⁻¹ * k'(t) + cos(ad_{Θ(t)})(c'(t) c(t)⁻¹) +
i * (Θ'(t) + sin(ad_{Θ(t)})(c'(t) c(t)⁻¹))) * k(t)⁻¹ * U(t)`. -/
theorem hasDerivAt_kak_maurerCartan_I_smul {k c : ℝ → Rˣ} {Θ : ℝ → R} {k' c' Θ' : R} {t : ℝ}
    (hk : HasDerivAt (fun s ↦ (k s : R)) k' t)
    (hΘ : HasDerivAt Θ Θ' t) (hcomm : Commute (Θ t) Θ')
    (hc : HasDerivAt (fun s ↦ (c s : R)) c' t) :
    let U : ℝ → R := fun s ↦ (k s : R) * exp (I • Θ s) * (c s : R)
    HasDerivAt U
      ((k t : R) * (((k t)⁻¹ : Rˣ) * k' +
        adCos (Θ t) (c' * ((c t)⁻¹ : Rˣ)) +
        I • (Θ' + adSin (Θ t) (c' * ((c t)⁻¹ : Rˣ)))) * ((k t)⁻¹ : Rˣ) * U t) t := by
  intro U
  have ha : HasDerivAt (fun s ↦ I • Θ s) (I • Θ') t := hΘ.const_smul I
  have hacomm : Commute (I • Θ t) (I • Θ') := (hcomm.smul_left I).smul_right I
  have hmc := hasDerivAt_kak_maurerCartan hk ha hacomm hc
  refine hmc.congr_deriv ?_
  rw [← adCos_eq_adCosh_I_smul, ← I_smul_adSin_eq_adSinh_I_smul, smul_add]

section SymmetricMaurerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Symmetric/antisymmetric projections of the $KAK$ Maurer--Cartan form (`L1569-L1573`):**
under a symmetric decomposition `(K, P)` with closed `K` and `P`, when `k⁻¹ k' ∈ K`,
`c' c⁻¹ ∈ K`, `I • Θ ∈ P`, `I • Θ' ∈ P`, and conjugation by `k` preserves `K` and `P`,
the Cartan involution projections `(1 + ι)/2` and `(1 - ι)/2` extract the vertical (`∈ K`) and
horizontal (`∈ P`) Maurer--Cartan components cleanly. -/
theorem kak_maurerCartan_proj_decomp {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    (hK : IsClosed (K : Set R)) (hP : IsClosed (P : Set R))
    (k : Rˣ) {Θ Θ' vk vc : R}
    (hvk : vk ∈ K) (hvc : vc ∈ K) (hΘ : I • Θ ∈ P) (hΘ' : I • Θ' ∈ P)
    (hkK : ∀ x ∈ K, (k : R) * x * ((k⁻¹ : Rˣ) : R) ∈ K)
    (hkP : ∀ y ∈ P, (k : R) * y * ((k⁻¹ : Rˣ) : R) ∈ P) :
    let ωK := (k : R) * (vk + adCos Θ vc) * ((k⁻¹ : Rˣ) : R)
    let ωP := (k : R) * (I • (Θ' + adSin Θ vc)) * ((k⁻¹ : Rˣ) : R)
    let dUU := (k : R) * (vk + adCos Θ vc + I • (Θ' + adSin Θ vc)) * ((k⁻¹ : Rˣ) : R)
    have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero
    ωK ∈ K ∧ ωP ∈ P ∧
      h.involution.fixedProj h2 dUU = ωK ∧
      h.involution.antiFixedProj h2 dUU = ωP := by
  intro ωK ωP dUU h2
  have h_cos : adCos Θ vc ∈ K := adCos_mem_of_symmetric h hK hΘ hvc
  have h_sin : I • adSin Θ vc ∈ P := I_smul_adSin_mem_of_symmetric h hP hΘ hvc
  have hK_inner : vk + adCos Θ vc ∈ K := K.add_mem hvk h_cos
  have hP_inner : I • (Θ' + adSin Θ vc) ∈ P := by
    rw [smul_add]
    exact P.add_mem hΘ' h_sin
  have hωK : ωK ∈ K := hkK _ hK_inner
  have hωP : ωP ∈ P := hkP _ hP_inner
  have hdUU : dUU = ωK + ωP := by
    dsimp [dUU, ωK, ωP]
    noncomm_ring
  have hσ_fix : h.involution.toLieHom.fixedSubalgebra = K :=
    h.fixedSubalgebra_involution h2
  have hσ_anti : h.involution.antiFixedSubmodule = P :=
    h.antiFixedSubmodule_involution h2
  have hωK_fix : ωK ∈ h.involution.toLieHom.fixedSubalgebra := by
    rw [hσ_fix]; exact hωK
  have hωP_anti : ωP ∈ h.involution.antiFixedSubmodule := by
    rw [hσ_anti]; exact hωP
  refine ⟨hωK, hωP, ?_, ?_⟩
  · rw [hdUU, map_add,
      LieEquiv.fixedProj_apply_of_mem_fixedSubalgebra h2 hωK_fix,
      LieEquiv.fixedProj_apply_of_mem_antiFixedSubmodule h2 hωP_anti, add_zero]
  · rw [hdUU, map_add,
      LieEquiv.antiFixedProj_apply_of_mem_fixedSubalgebra h2 hωK_fix,
      LieEquiv.antiFixedProj_apply_of_mem_antiFixedSubmodule h2 hωP_anti, zero_add]

end SymmetricMaurerCartan

end MaurerCartanKAKComplex

end Papers.arxiv_2404_02358

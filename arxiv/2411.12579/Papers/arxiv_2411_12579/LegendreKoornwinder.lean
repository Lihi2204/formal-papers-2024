module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Defant, Daniel Galicer, Martín
   Mansilla, Mieczysław Mastyło, Santiago Muro, "Ryll-Wojtaszczyk Formulas for bihomogeneous
   polynomials on the sphere", arXiv:2411.12579 (v2), https://arxiv.org/abs/2411.12579v2, DOI:
   https://doi.org/10.1016/j.jfa.2026.111360. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.UnitaryInvariance
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

/-!
# `(p, q)`-Legendre Polynomials, Zonal Spherical Harmonics, and Koornwinder's Jacobi Identity

Formalizes under standard Lean axioms the `(p, q)`-Legendre polynomial `L_{n, p, q}` in `n ≥ 2`
complex variables, its radial disk profile `L_{n, p, q}^⋄`, its characterization as the unique
`(p, q)`-biharmonic polynomial normalized at `e₁` and invariant under the unitary stabilizer
`U_n(e₁)`, the zonal characterization of `U_n(ξ)`-invariant spherical harmonics in
`ℋ_{p, q}(S^{2n-1})`, and Koornwinder's explicit representation of `L_{n, p, q}^⋄(r e^{i θ})` in
terms of the classical Jacobi polynomial `P_{min(p, q)}^{(n - 2, |p - q|)}(2 r² - 1)`.

## Inner product convention

In the source paper, the complex inner product `⟨z, ξ⟩ = ∑_r z_r conj(ξ_r)` is linear in its first
argument and conjugate-linear in its second argument, whereas Mathlib's `inner ℂ ξ z` is
conjugate-linear in its first argument and linear in its second argument. Accordingly, every
occurrence of the source pairing `⟨z, ξ⟩` (in particular `⟨z, e₁⟩ = z₀` and `⟨η, ξ⟩`) is
represented uniformly by `inner ℂ ξ z`.

## Main declarations

* `Papers.arxiv_2411_12579.legendreCoeff`, `Papers.arxiv_2411_12579.legendreCoeff_def`,
  `Papers.arxiv_2411_12579.legendreCoeff_zero`, `Papers.arxiv_2411_12579.legendreCoeff_succ`
* `Papers.arxiv_2411_12579.tailNormSqPoly`, `Papers.arxiv_2411_12579.legendreMvPoly`,
  `Papers.arxiv_2411_12579.legendrePolyFun`, `Papers.arxiv_2411_12579.legendrePolyFun_apply`,
  `Papers.arxiv_2411_12579.firstUnitSphereVec`
* `Papers.arxiv_2411_12579.legendreDiamond`, `Papers.arxiv_2411_12579.legendreDiamond_def`,
  `Papers.arxiv_2411_12579.legendreDiamond_one`,
  `Papers.arxiv_2411_12579.continuous_legendreDiamond`,
  `Papers.arxiv_2411_12579.legendreDiamond_apply_eq_legendrePolyFun`,
  `Papers.arxiv_2411_12579.legendreDiamond_im_ne_zero`
* `Papers.arxiv_2411_12579.unitaryStabilizer`,
  `Papers.arxiv_2411_12579.mem_unitaryStabilizer_iff`,
  `Papers.arxiv_2411_12579.legendreMvPoly_mem_biharmonicSubmodule`,
  `Papers.arxiv_2411_12579.legendrePolyFun_unitaryStabilizer_invariant`,
  `Papers.arxiv_2411_12579.legendreMvPoly_unitaryStabilizer_invariant`,
  `Papers.arxiv_2411_12579.legendrePolyFun_firstUnitSphereVec`,
  `Papers.arxiv_2411_12579.eq_smul_legendreMvPoly_of_unitaryStabilizer_invariant`,
  `Papers.arxiv_2411_12579.existsUnique_legendreMvPoly`
* `Papers.arxiv_2411_12579.biharmonicSphere_stabilizer_invariant_iff`
* `Papers.arxiv_2411_12579.legendreDiamond_eq_jacobiPoly`,
  `Papers.arxiv_2411_12579.legendreDiamond_two_two_one_witness`

## Source correspondence

* `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
  * Equation (8): `legendreCoeff`, `legendreMvPoly`, `legendrePolyFun`
  * Proposition 4.1: `legendreMvPoly_mem_biharmonicSubmodule`,
    `legendreMvPoly_unitaryStabilizer_invariant`, `legendrePolyFun_firstUnitSphereVec`,
    `eq_smul_legendreMvPoly_of_unitaryStabilizer_invariant`, `existsUnique_legendreMvPoly`
  * Equation (10): `legendreDiamond`, `legendreDiamond_apply_eq_legendrePolyFun`,
    `legendreDiamond_im_ne_zero`
  * Corollary 4.2: `biharmonicSphere_stabilizer_invariant_iff`
  * Theorem 4.6: `legendreDiamond_eq_jacobiPoly`

## Formalization notes

* In Equation (10) (`arXiv:2411.12579v2`, line 1278), the codomain of `L_{n, p, q}^⋄` is written
  as `ℝ`, whereas for `p ≠ q` its values carry the phase factor `e^{i (p - q) θ} ∈ ℂ` (as shown in
  Theorem 4.6); `legendreDiamond` is typed `ℂ → ℂ` and `legendreDiamond_im_ne_zero`
  witnesses `‖i / 2‖ < 1` with `(legendreDiamond 2 1 0 (i / 2)).im = 1 / 2 ≠ 0`.
-/

public section

noncomputable section

open Metric MvPolynomial
open scoped ComplexConjugate Matrix Nat

namespace Papers.arxiv_2411_12579

/-! ### Section 1: `(p, q)`-Legendre Polynomial and Disk Profile -/

/-- Coefficients `c_j(n, p, q)` of the `(p, q)`-Legendre polynomial in `n` complex variables:
`(-1)^j * p! * q! * (n - 2)! / (j! * (p - j)! * (q - j)! * (j + n - 2)!)`. -/
def legendreCoeff (n p q j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (p.factorial * q.factorial * (n - 2).factorial : ℝ) /
    (j.factorial * (p - j).factorial * (q - j).factorial * (j + n - 2).factorial : ℝ)

/-- Definitional formula for `legendreCoeff`. -/
theorem legendreCoeff_def (n p q j : ℕ) :
    legendreCoeff n p q j =
      (-1 : ℝ) ^ j * (p.factorial * q.factorial * (n - 2).factorial : ℝ) /
        (j.factorial * (p - j).factorial * (q - j).factorial * (j + n - 2).factorial : ℝ) := by
  rfl

/-- Initial value `legendreCoeff n p q 0 = 1`. -/
@[simp, grind =]
theorem legendreCoeff_zero (n p q : ℕ) : legendreCoeff n p q 0 = 1 := by
  rw [legendreCoeff_def, zero_add]
  have hne : ((p.factorial * q.factorial * (n - 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.sub_zero, Nat.cast_one]
  push_cast at hne ⊢; exact div_self hne

/-- Two-term recurrence for `legendreCoeff`: for `2 ≤ n` and `j < min p q`,
`c_{j+1} = -((p - j) * (q - j)) / ((j + 1) * (j + n - 1)) * c_j`. -/
theorem legendreCoeff_succ {n p q j : ℕ} (hn : 2 ≤ n) (hj : j < min p q) :
    legendreCoeff n p q (j + 1) =
      -(((p - j : ℕ) : ℝ) * ((q - j : ℕ) : ℝ)) /
        (((j + 1 : ℕ) : ℝ) * ((j + n - 1 : ℕ) : ℝ)) * legendreCoeff n p q j := by
  have hp : p - j = (p - (j + 1)) + 1 := by omega
  have hq : q - j = (q - (j + 1)) + 1 := by omega
  rw [legendreCoeff_def, legendreCoeff_def, pow_succ,
    show j + 1 + n - 2 = (j + n - 2) + 1 by omega, show j + n - 1 = (j + n - 2) + 1 by omega,
    Nat.factorial_succ j, Nat.factorial_succ (j + n - 2),
    show (p - j).factorial = (p - j) * (p - (j + 1)).factorial by
      conv_lhs => rw [hp, Nat.factorial_succ]
      rw [← hp],
    show (q - j).factorial = (q - j) * (q - (j + 1)).factorial by
      conv_lhs => rw [hq, Nat.factorial_succ]
      rw [← hq]]
  have hp_ne : ((p - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : ((q - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjn_ne : ((j + n - 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : (j.factorial : ℝ) ≠ 0 ∧ ((p - (j + 1)).factorial : ℝ) ≠ 0 ∧
      ((q - (j + 1)).factorial : ℝ) ≠ 0 ∧ ((j + n - 2).factorial : ℝ) ≠ 0 :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  push_cast at hp_ne hq_ne hj1_ne hjn_ne ⊢
  field_simp [hp_ne, hq_ne, hj1_ne, hjn_ne, hfac.1, hfac.2.1, hfac.2.2.1, hfac.2.2.2]

/-- Tail Hermitian norm-squared polynomial `∑_{r ≠ 0} z_r w_r` in
`MvPolynomial (Fin n ⊕ Fin n) ℂ`. -/
def tailNormSqPoly (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ r : Fin n with r.1 ≠ 0, X (Sum.inl r) * X (Sum.inr r)

/-- Definitional formula for `tailNormSqPoly`. -/
theorem tailNormSqPoly_def (n : ℕ) :
    tailNormSqPoly n = ∑ r : Fin n with r.1 ≠ 0, X (Sum.inl r) * X (Sum.inr r) := by rfl

/-- Formal `(p, q)`-Legendre polynomial `L_{n, p, q}` in
`MvPolynomial (Fin n ⊕ Fin n) ℂ` (`n ≥ 2`). -/
def legendreMvPoly (n p q : ℕ) (hn : 2 ≤ n) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ j ∈ Finset.range (min p q + 1),
    C (legendreCoeff n p q j : ℂ) * X (Sum.inl ⟨0, by omega⟩) ^ (p - j) *
      X (Sum.inr ⟨0, by omega⟩) ^ (q - j) * tailNormSqPoly n ^ j

/-- Definitional formula for `legendreMvPoly`. -/
theorem legendreMvPoly_def (n p q : ℕ) (hn : 2 ≤ n) :
    legendreMvPoly n p q hn =
      ∑ j ∈ Finset.range (min p q + 1),
        C (legendreCoeff n p q j : ℂ) * X (Sum.inl ⟨0, by omega⟩) ^ (p - j) *
          X (Sum.inr ⟨0, by omega⟩) ^ (q - j) * tailNormSqPoly n ^ j := by rfl

/-- The `(p, q)`-Legendre polynomial function `L_{n, p, q} : ℂⁿ → ℂ` (`n ≥ 2`). -/
def legendrePolyFun (n p q : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  evalComplexConj z (legendreMvPoly n p q hn)

/-- Definitional formula for `legendrePolyFun`. -/
theorem legendrePolyFun_def (n p q : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    legendrePolyFun n p q hn z = evalComplexConj z (legendreMvPoly n p q hn) := by rfl

@[simp, grind =]
theorem evalComplexConj_tailNormSqPoly {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    evalComplexConj z (tailNormSqPoly n) = (∑ r : Fin n with r.1 ≠ 0, ‖z r‖ ^ 2 : ℂ) := by
  rw [tailNormSqPoly_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, evalComplexConj_X_inl, evalComplexConj_X_inr, Complex.star_def, Complex.mul_conj]
  exact_mod_cast Complex.normSq_eq_norm_sq (z r)

/-- Explicit coordinate expansion of `legendrePolyFun`. -/
theorem legendrePolyFun_apply (n p q : ℕ) (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    legendrePolyFun n p q hn z =
      ∑ j ∈ Finset.range (min p q + 1),
        (legendreCoeff n p q j : ℂ) * (z ⟨0, by omega⟩) ^ (p - j) *
          star (z ⟨0, by omega⟩) ^ (q - j) * (∑ r : Fin n with r.1 ≠ 0, ‖z r‖ ^ 2 : ℂ) ^ j := by
  have hC (c : ℂ) : evalComplexConj z (C c) = c := by rw [← algebraMap_eq, AlgHom.commutes]; rfl
  rw [legendrePolyFun_def, legendreMvPoly_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [map_mul, map_pow, hC, evalComplexConj_X_inl, evalComplexConj_X_inr,
      evalComplexConj_tailNormSqPoly]

/-- First standard basis unit vector `e₁ = (1, 0, …, 0)` on the complex unit sphere `S^{2n-1}`. -/
def firstUnitSphereVec (n : ℕ) (hn : 2 ≤ n) : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩

/-- Definitional formula for `firstUnitSphereVec`. -/
theorem firstUnitSphereVec_def (n : ℕ) (hn : 2 ≤ n) :
    firstUnitSphereVec n hn = ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩ := by rfl

@[simp, grind =]
theorem inner_firstUnitSphereVec_apply {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (firstUnitSphereVec n hn : EuclideanSpace ℂ (Fin n)) z = z ⟨0, by omega⟩ := by
  simp [firstUnitSphereVec_def, EuclideanSpace.inner_single_left]

/-- Radial disk profile `L_{n, p, q}^⋄ : ℂ → ℂ` of the `(p, q)`-Legendre polynomial. -/
def legendreDiamond (n p q : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (min p q + 1),
    (legendreCoeff n p q j : ℂ) * w ^ (p - j) * star w ^ (q - j) * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ j

/-- Definitional formula for `legendreDiamond`. -/
theorem legendreDiamond_def (n p q : ℕ) (w : ℂ) :
    legendreDiamond n p q w =
      ∑ j ∈ Finset.range (min p q + 1),
        (legendreCoeff n p q j : ℂ) * w ^ (p - j) * star w ^ (q - j) *
          ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ j := by rfl

/-- Normalization `legendreDiamond n p q 1 = 1`. -/
@[simp, grind =]
theorem legendreDiamond_one (n p q : ℕ) : legendreDiamond n p q 1 = 1 := by
  rw [legendreDiamond_def, Finset.sum_eq_single 0 (fun j _ hj0 ↦ by simp [zero_pow hj0]) (by simp)]
  simp

/-- Continuity of `legendreDiamond n p q : ℂ → ℂ`. -/
@[continuity, fun_prop]
theorem continuous_legendreDiamond (n p q : ℕ) : Continuous (legendreDiamond n p q) := by
  unfold legendreDiamond; fun_prop

/-- On the complex unit sphere `S^{2n-1}`, `L_{n, p, q}^⋄(⟪e₁, ζ⟫_ℂ) = L_{n, p, q}(ζ)`. -/
theorem legendreDiamond_apply_eq_legendrePolyFun {n : ℕ} (hn : 2 ≤ n) (p q : ℕ)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    legendreDiamond n p q (inner ℂ (firstUnitSphereVec n hn : EuclideanSpace ℂ (Fin n)) ζ.1) =
      legendrePolyFun n p q hn ζ.1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  rw [inner_firstUnitSphereVec_apply, legendreDiamond_def, legendrePolyFun_apply]
  have hnorm : ∑ r : Fin n, ‖ζ.1 r‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere ζ, one_pow]
  have hsplit :
      ‖ζ.1 i0‖ ^ 2 + ∑ r : Fin n with r.1 ≠ 0, ‖ζ.1 r‖ ^ 2 = ∑ r : Fin n, ‖ζ.1 r‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; congr 2; ext r; simp [i0, Fin.ext_iff]
  have htail : ((1 - ‖ζ.1 i0‖ ^ 2 : ℝ) : ℂ) = ∑ r : Fin n with r.1 ≠ 0, (‖ζ.1 r‖ ^ 2 : ℂ) := by
    rw [show 1 - ‖ζ.1 i0‖ ^ 2 = ∑ r : Fin n with r.1 ≠ 0, ‖ζ.1 r‖ ^ 2 by linarith]; push_cast; rfl
  exact Finset.sum_congr rfl fun j _ ↦ by rw [htail]

/-! ### Section 2: Stabilizer Subgroup and Existence of the `(p, q)`-Legendre Polynomial -/

/-- Subgroup `U_n(ξ)` of unitary matrices fixing a unit vector `ξ ∈ S^{2n-1} ⊂ ℂⁿ`. -/
def unitaryStabilizer (n : ℕ) (ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {U | unitaryEuclideanEquiv U ξ.1 = ξ.1}
  one_mem' := by simp
  mul_mem' {U V} hU hV := by
    change unitaryEuclideanEquiv (U * V) ξ.1 = ξ.1
    rw [unitaryEuclideanEquiv_mul]
    change unitaryEuclideanEquiv U (unitaryEuclideanEquiv V ξ.1) = ξ.1; rw [hV, hU]
  inv_mem' {U} hU := by
    change unitaryEuclideanEquiv U⁻¹ ξ.1 = ξ.1
    rw [← unitaryEuclideanEquiv_symm]; exact (unitaryEuclideanEquiv U).symm_apply_eq.mpr hU.symm

@[simp, grind =]
theorem mem_unitaryStabilizer_iff {n : ℕ} {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    {U : Matrix.unitaryGroup (Fin n) ℂ} :
    U ∈ unitaryStabilizer n ξ ↔ unitaryEuclideanEquiv U ξ.1 = ξ.1 := Iff.rfl

/-- Evaluation of `legendrePolyFun` at `e₁` equals `1`. -/
@[simp, grind =]
theorem legendrePolyFun_firstUnitSphereVec {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    legendrePolyFun n p q hn (firstUnitSphereVec n hn).1 = 1 := by
  rw [← legendreDiamond_apply_eq_legendrePolyFun, inner_firstUnitSphereVec_apply,
    show (firstUnitSphereVec n hn).1 ⟨0, by omega⟩ = 1 by simp [firstUnitSphereVec_def],
    legendreDiamond_one]

@[simp, grind =]
theorem evalComplexConj_firstUnitSphereVec_legendreMvPoly {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    evalComplexConj (firstUnitSphereVec n hn).1 (legendreMvPoly n p q hn) = 1 :=
  legendrePolyFun_firstUnitSphereVec hn p q

private lemma isBihomogeneous_tailNormSqPoly (n : ℕ) : IsBihomogeneous 1 1 (tailNormSqPoly n) := by
  rw [tailNormSqPoly_def, ← mem_bihomogeneousSubmodule_iff]
  refine Submodule.sum_mem _ fun r _ ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
  simpa using (isBihomogeneous_X_inl r).mul (isBihomogeneous_X_inr r)

private lemma isBihomogeneous_pow_aux {n j k : ℕ} {Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hQ : IsBihomogeneous j k Q) : ∀ e : ℕ, IsBihomogeneous (e * j) (e * k) (Q ^ e)
  | 0 => by simpa using isBihomogeneous_C n 1
  | e + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact (isBihomogeneous_pow_aux hQ e).mul hQ

private lemma isBihomogeneous_legendreTerm {n : ℕ} (hn : 2 ≤ n) (p q j : ℕ) (hj : j ≤ min p q) :
    IsBihomogeneous p q
      (X (Sum.inl (⟨0, by omega⟩ : Fin n)) ^ (p - j) *
        X (Sum.inr (⟨0, by omega⟩ : Fin n)) ^ (q - j) * tailNormSqPoly n ^ j) := by
  let i0 : Fin n := ⟨0, by omega⟩
  have h1 : IsBihomogeneous (p - j) 0 (X (Sum.inl i0) ^ (p - j)) := by
    simpa using isBihomogeneous_pow_aux (isBihomogeneous_X_inl i0) (p - j)
  have h2 : IsBihomogeneous 0 (q - j) (X (Sum.inr i0) ^ (q - j)) := by
    simpa using isBihomogeneous_pow_aux (isBihomogeneous_X_inr i0) (q - j)
  have h3 : IsBihomogeneous j j (tailNormSqPoly n ^ j) := by
    simpa using isBihomogeneous_pow_aux (isBihomogeneous_tailNormSqPoly n) j
  have h123 := (h1.mul h2).mul h3
  rwa [add_zero, zero_add, Nat.sub_add_cancel (hj.trans (min_le_left p q)),
    Nat.sub_add_cancel (hj.trans (min_le_right p q))] at h123

/-- `legendreMvPoly n p q hn` is `(p, q)`-bihomogeneous. -/
theorem isBihomogeneous_legendreMvPoly {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    IsBihomogeneous p q (legendreMvPoly n p q hn) := by
  rw [legendreMvPoly_def, ← mem_bihomogeneousSubmodule_iff]
  refine Submodule.sum_mem _ fun j hj ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
  have hterm := isBihomogeneous_legendreTerm hn p q j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [mul_assoc (C _), mul_assoc (C _)]
  simpa using (isBihomogeneous_C n (legendreCoeff n p q j : ℂ)).mul hterm

private lemma pderiv_pow_eq {σ : Type*} (i : σ) (Q : MvPolynomial σ ℂ) :
    ∀ j : ℕ, pderiv i (Q ^ j) = C (j : ℂ) * Q ^ (j - 1) * pderiv i Q
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, pderiv_mul, pderiv_pow_eq i Q j, Nat.add_sub_cancel]
    cases j with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ Q k]; push_cast; simp only [map_add, map_one]; ring

private lemma pderiv_tailNormSqPoly {n : ℕ} (r : Fin n) :
    pderiv (Sum.inl r) (tailNormSqPoly n) = (if r.1 ≠ 0 then X (Sum.inr r) else 0) ∧
      pderiv (Sum.inr r) (tailNormSqPoly n) = (if r.1 ≠ 0 then X (Sum.inl r) else 0) := by
  rw [tailNormSqPoly_def, map_sum, map_sum]
  by_cases hr0 : r.1 ≠ 0
  · refine ⟨?_, ?_⟩ <;> rw [ite_eq_left hr0, Finset.sum_eq_single r]
    · simp
    · intro s _ hne; rw [pderiv_mul, pderiv_X_of_ne (by simpa using hne), pderiv_X_of_ne (by simp)]
      simp
    · intro hnr; exact (hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩)).elim
    · simp
    · intro s _ hne; rw [pderiv_mul, pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simpa using hne)]
      simp
    · intro hnr; exact (hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩)).elim
  · rw [ite_eq_right hr0, ite_eq_right hr0]; push Not at hr0
    refine ⟨Finset.sum_eq_zero fun s hs ↦ ?_, Finset.sum_eq_zero fun s hs ↦ ?_⟩
    · have hne : s ≠ r := fun h ↦ (Finset.mem_filter.mp hs).2 (h ▸ hr0)
      rw [pderiv_mul, pderiv_X_of_ne (by simpa using hne), pderiv_X_of_ne (by simp)]; simp
    · have hne : s ≠ r := fun h ↦ (Finset.mem_filter.mp hs).2 (h ▸ hr0)
      rw [pderiv_mul, pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simpa using hne)]; simp

private lemma complexLaplacian_tailNormSqPoly_pow {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    complexLaplacian n (tailNormSqPoly n ^ j) =
      C ((j * (j + n - 2) : ℕ) : ℂ) * tailNormSqPoly n ^ (j - 1) := by
  rcases j with _ | j
  · simp
  · rw [complexLaplacian_apply, Nat.add_sub_cancel]
    have hterm (r : Fin n) :
        pderiv (Sum.inl r) (pderiv (Sum.inr r) (tailNormSqPoly n ^ (j + 1))) =
          if r.1 ≠ 0 then C ((j + 1 : ℕ) : ℂ) * tailNormSqPoly n ^ j +
            C ((j + 1 : ℕ) : ℂ) * C (j : ℂ) * tailNormSqPoly n ^ (j - 1) *
              (X (Sum.inl r) * X (Sum.inr r))
          else 0 := by
      rw [pderiv_pow_eq, Nat.add_sub_cancel, (pderiv_tailNormSqPoly r).2]
      split_ifs with hr0
      · rw [pderiv_mul, pderiv_C_mul, pderiv_pow_eq, (pderiv_tailNormSqPoly r).1,
          ite_eq_left hr0, pderiv_X_self, mul_one]; ring
      · simp
    simp_rw [hterm]
    have hfilt : (Finset.univ.filter fun r : Fin n ↦ r.1 ≠ 0).card = n - 1 := by
      have h1 : (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ =
          Finset.univ.filter fun r : Fin n ↦ r.1 ≠ 0 := by ext r; simp [Fin.ext_iff]
      rw [← h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hcard : ∑ r : Fin n, (if r.1 ≠ 0 then
        C ((j + 1 : ℕ) : ℂ) * tailNormSqPoly n ^ j else 0) =
        C (((n - 1) * (j + 1) : ℕ) : ℂ) * tailNormSqPoly n ^ j := by
      rw [← Finset.sum_filter, Finset.sum_const, hfilt, nsmul_eq_mul, ← C_eq_natCast,
        Nat.cast_mul, map_mul]; ring
    have hsum2 : ∑ r : Fin n, (if r.1 ≠ 0 then
        C ((j + 1 : ℕ) : ℂ) * C (j : ℂ) * tailNormSqPoly n ^ (j - 1) *
          (X (Sum.inl r) * X (Sum.inr r)) else 0) =
        C (((j + 1) * j : ℕ) : ℂ) * tailNormSqPoly n ^ j := by
      rw [← Finset.sum_filter, ← Finset.mul_sum, ← tailNormSqPoly_def]
      rcases j with _ | k
      · simp
      · rw [Nat.add_sub_cancel, mul_assoc (C _ * C _), ← pow_succ, Nat.cast_mul, map_mul]
    have hsplit : ∑ r : Fin n, (if r.1 ≠ 0 then C ((j + 1 : ℕ) : ℂ) * tailNormSqPoly n ^ j +
          C ((j + 1 : ℕ) : ℂ) * C (j : ℂ) * tailNormSqPoly n ^ (j - 1) *
            (X (Sum.inl r) * X (Sum.inr r)) else (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ)) =
        (∑ r : Fin n, if r.1 ≠ 0 then C ((j + 1 : ℕ) : ℂ) * tailNormSqPoly n ^ j else 0) +
        (∑ r : Fin n, if r.1 ≠ 0 then C ((j + 1 : ℕ) : ℂ) * C (j : ℂ) * tailNormSqPoly n ^ (j - 1) *
          (X (Sum.inl r) * X (Sum.inr r)) else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    rw [hsplit, hcard, hsum2, ← add_mul, ← map_add]; congr 2
    exact_mod_cast (show (n - 1) * (j + 1) + (j + 1) * j = (j + 1) * (j + 1 + n - 2) by
      rw [show j + 1 + n - 2 = j + (n - 1) by omega]; ring)

private lemma complexLaplacian_legendreTerm {n : ℕ} (hn : 2 ≤ n) (a b j : ℕ) :
    let i0 : Fin n := ⟨0, by omega⟩
    complexLaplacian n (X (Sum.inl i0) ^ a * X (Sum.inr i0) ^ b * tailNormSqPoly n ^ j) =
      C ((a * b : ℕ) : ℂ) *
          (X (Sum.inl i0) ^ (a - 1) * X (Sum.inr i0) ^ (b - 1) * tailNormSqPoly n ^ j) +
        C ((j * (j + n - 2) : ℕ) : ℂ) *
          (X (Sum.inl i0) ^ a * X (Sum.inr i0) ^ b * tailNormSqPoly n ^ (j - 1)) := by
  intro i0
  let P0 : MvPolynomial (Fin n ⊕ Fin n) ℂ := X (Sum.inl i0) ^ a * X (Sum.inr i0) ^ b
  let Q : MvPolynomial (Fin n ⊕ Fin n) ℂ := tailNormSqPoly n ^ j
  have hp0_ne (r : Fin n) (hr : r ≠ i0) :
      pderiv (Sum.inl r) P0 = 0 ∧ pderiv (Sum.inr r) P0 = 0 :=
    ⟨by dsimp [P0]; rw [pderiv_mul, pderiv_pow_eq, pderiv_X_of_ne (by simpa using hr.symm),
        pderiv_pow_eq, pderiv_X_of_ne (by simp)]; simp,
     by dsimp [P0]; rw [pderiv_mul, pderiv_pow_eq, pderiv_X_of_ne (by simp),
        pderiv_pow_eq, pderiv_X_of_ne (by simpa using hr.symm)]; simp⟩
  have hQ0 : pderiv (Sum.inl i0) Q = 0 ∧ pderiv (Sum.inr i0) Q = 0 := by
    dsimp only [Q]; have hi0 : ¬(i0.1 ≠ 0) := by simp [i0]
    rw [pderiv_pow_eq, (pderiv_tailNormSqPoly i0).1, ite_eq_right hi0,
      pderiv_pow_eq, (pderiv_tailNormSqPoly i0).2, ite_eq_right hi0]; simp
  have hsum : complexLaplacian n (P0 * Q) =
      pderiv (Sum.inl i0) (pderiv (Sum.inr i0) P0) * Q + P0 * complexLaplacian n Q := by
    rw [complexLaplacian_apply, complexLaplacian_apply, Finset.mul_sum]
    have hsplit (r : Fin n) : pderiv (Sum.inl r) (pderiv (Sum.inr r) (P0 * Q)) =
        (if r = i0 then pderiv (Sum.inl i0) (pderiv (Sum.inr i0) P0) * Q else 0) +
          P0 * pderiv (Sum.inl r) (pderiv (Sum.inr r) Q) := by
      by_cases hr : r = i0
      · subst hr
        rw [ite_eq_left rfl, pderiv_mul, hQ0.2, mul_zero, add_zero, pderiv_mul, hQ0.1, mul_zero,
          add_zero, map_zero, mul_zero, add_zero]
      · obtain ⟨h1, h2⟩ := hp0_ne r hr
        rw [ite_eq_right hr, zero_add, pderiv_mul, h2, zero_mul, zero_add, pderiv_mul, h1,
          zero_mul, zero_add]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
  change complexLaplacian n (P0 * Q) = _
  rw [hsum, complexLaplacian_tailNormSqPoly_pow hn j]
  have hp0_lap : pderiv (Sum.inl i0) (pderiv (Sum.inr i0) P0) =
      C ((a * b : ℕ) : ℂ) * (X (Sum.inl i0) ^ (a - 1) * X (Sum.inr i0) ^ (b - 1)) := by
    dsimp only [P0]
    rw [pderiv_mul, pderiv_pow_eq (Sum.inr i0) (X (Sum.inl i0)), pderiv_X_of_ne (by simp),
      mul_zero, zero_mul, zero_add, pderiv_pow_eq, pderiv_X_self, mul_one,
      pderiv_mul, pderiv_C_mul, pderiv_pow_eq (Sum.inl i0) (X (Sum.inr i0)),
      pderiv_X_of_ne (by simp), mul_zero, mul_zero, mul_zero, add_zero,
      pderiv_pow_eq, pderiv_X_self, mul_one]; push_cast; rw [map_mul]; ring
  rw [hp0_lap]; dsimp only [P0, Q]; ring

private lemma complexLaplacian_sum_legendreTerm {n p q : ℕ} (hn : 2 ≤ n) (c : ℕ → ℂ) :
    let i0 : Fin n := ⟨0, by omega⟩
    complexLaplacian n
        (∑ j ∈ Finset.range (min p q + 1),
          C (c j) * X (Sum.inl i0) ^ (p - j) * X (Sum.inr i0) ^ (q - j) * tailNormSqPoly n ^ j) =
      ∑ j ∈ Finset.range (min p q),
        C (c j * (((p - j) * (q - j) : ℕ) : ℂ) +
            c (j + 1) * (((j + 1) * (j + 1 + n - 2) : ℕ) : ℂ)) *
          X (Sum.inl i0) ^ (p - 1 - j) * X (Sum.inr i0) ^ (q - 1 - j) * tailNormSqPoly n ^ j := by
  intro i0; let m := min p q; rw [map_sum]
  let T (j : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    X (Sum.inl i0) ^ (p - 1 - j) * X (Sum.inr i0) ^ (q - 1 - j) * tailNormSqPoly n ^ j
  let A (j : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ := C (c j * (((p - j) * (q - j) : ℕ) : ℂ)) * T j
  let B (j : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    if j = 0 then 0 else C (c j * ((j * (j + n - 2) : ℕ) : ℂ)) * T (j - 1)
  have hstep : ∀ j ∈ Finset.range (m + 1),
      complexLaplacian n (C (c j) *
        X (Sum.inl i0) ^ (p - j) * X (Sum.inr i0) ^ (q - j) * tailNormSqPoly n ^ j) =
      A j + B j := fun j _ ↦ by
    rw [show C (c j) * X (Sum.inl i0) ^ (p - j) *
          X (Sum.inr i0) ^ (q - j) * tailNormSqPoly n ^ j =
        c j • (X (Sum.inl i0) ^ (p - j) * X (Sum.inr i0) ^ (q - j) * tailNormSqPoly n ^ j) by
        rw [Algebra.smul_def, algebraMap_eq]; ring,
      map_smul, complexLaplacian_legendreTerm hn (p - j) (q - j) j,
      smul_add, Algebra.smul_def, Algebra.smul_def, algebraMap_eq]
    congr 1
    · dsimp only [A, T]
      rw [show p - j - 1 = p - 1 - j by omega, show q - j - 1 = q - 1 - j by omega, map_mul]; ring
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp [B]
      · dsimp only [B, T]
        rw [ite_eq_right hj0, show p - 1 - (j - 1) = p - j by omega,
          show q - 1 - (j - 1) = q - j by omega, map_mul]; ring
  change ∑ j ∈ Finset.range (m + 1),
    complexLaplacian n (C (c j) *
      X (Sum.inl i0) ^ (p - j) * X (Sum.inr i0) ^ (q - j) * tailNormSqPoly n ^ j) = _
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hAm : A m = 0 := by
    have h0 : (p - m) * (q - m) = 0 := by
      rcases min_cases p q with ⟨h, _⟩ | ⟨h, _⟩ <;> [simp [m, h]; simp [m, h]]
    dsimp only [A]; rw [h0]; simp
  rw [Finset.sum_range_succ A m, hAm, add_zero, Finset.sum_range_succ' B m,
    show B 0 = 0 by simp [B], add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [A, B, T]; rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, map_add]; ring

/-- The `(p, q)`-Legendre polynomial belongs to `biharmonicSubmodule n p q` (`n ≥ 2`). -/
theorem legendreMvPoly_mem_biharmonicSubmodule {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    legendreMvPoly n p q hn ∈ biharmonicSubmodule n p q := by
  rw [mem_biharmonicSubmodule_iff]
  refine ⟨isBihomogeneous_legendreMvPoly hn p q, ?_⟩
  rw [legendreMvPoly_def,
    complexLaplacian_sum_legendreTerm hn (fun j ↦ (legendreCoeff n p q j : ℂ))]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjm : j < min p q := Finset.mem_range.mp hj
  suffices hc : (legendreCoeff n p q j : ℂ) * (((p - j) * (q - j) : ℕ) : ℂ) +
      (legendreCoeff n p q (j + 1) : ℂ) * (((j + 1) * (j + 1 + n - 2) : ℕ) : ℂ) = 0 by
    rw [hc, map_zero, zero_mul, zero_mul, zero_mul]
  rw [show j + 1 + n - 2 = j + n - 1 by omega]
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjn_ne : ((j + n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact_mod_cast (show legendreCoeff n p q j * (((p - j) * (q - j) : ℕ) : ℝ) +
      legendreCoeff n p q (j + 1) * (((j + 1) * (j + n - 1) : ℕ) : ℝ) = 0 by
    rw [legendreCoeff_succ hn hjm]; push_cast at hj1_ne hjn_ne ⊢; field_simp [hj1_ne, hjn_ne]; ring)

private lemma eq_zero_of_evalComplexConj_eq_zero {n : ℕ} [NeZero n] {d : ℕ}
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : P.IsHomogeneous d)
    (h : ∀ z : EuclideanSpace ℂ (Fin n), evalComplexConj z P = 0) : P = 0 :=
  hP.eq_zero_of_complexSphereEval_eq_zero (by ext ζ; simp [h ζ.1])

private lemma stabilizer_first_col_row {n : ℕ} (hn : 2 ≤ n) {A : Matrix.unitaryGroup (Fin n) ℂ}
    (hA : A ∈ unitaryStabilizer n (firstUnitSphereVec n hn)) :
    let i0 : Fin n := ⟨0, by omega⟩
    A.1 i0 i0 = 1 ∧ ∀ r : Fin n, r ≠ i0 → A.1 r i0 = 0 ∧ A.1 i0 r = 0 := by
  intro i0
  have hcol : ∀ r : Fin n, A.1 r i0 = if r = i0 then 1 else 0 := fun r ↦ by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v r) (mem_unitaryStabilizer_iff.mp hA)
    rw [unitaryEuclideanEquiv_apply, firstUnitSphereVec_def, Finset.sum_eq_single i0
      (fun s _ hne ↦ by simp [i0] at hne; simp [hne]) (by simp)] at h
    simpa [i0] using h
  refine ⟨by rw [hcol, ite_eq_left rfl], fun r hr ↦ ⟨by rw [hcol, ite_eq_right hr], ?_⟩⟩
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i0 i0)
    (Matrix.mem_unitaryGroup_iff.mp A.2)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hentry
  have hsplit := Finset.add_sum_erase Finset.univ (fun s : Fin n ↦ A.1 i0 s * star (A.1 i0 s))
    (Finset.mem_univ i0)
  rw [hcol i0, ite_eq_left rfl, star_one, mul_one, hentry] at hsplit
  have hsum0 : ∑ s ∈ Finset.univ.erase i0, ‖A.1 i0 s‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hsplit
    simp only [Complex.add_re, Complex.one_re, Complex.re_sum] at hre
    have hterm : ∀ s : Fin n, (A.1 i0 s * star (A.1 i0 s)).re = ‖A.1 i0 s‖ ^ 2 := fun s ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hre; linarith
  have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg ‖A.1 i0 s‖)).mp hsum0 r
    (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)

/-- Pointwise stabilizer invariance of `legendrePolyFun` under `unitaryStabilizer n e₁`. -/
theorem legendrePolyFun_unitaryStabilizer_invariant {n : ℕ} (hn : 2 ≤ n) (p q : ℕ)
    {A : Matrix.unitaryGroup (Fin n) ℂ}
    (hA : A ∈ unitaryStabilizer n (firstUnitSphereVec n hn)) (z : EuclideanSpace ℂ (Fin n)) :
    legendrePolyFun n p q hn (unitaryEuclideanEquiv A z) = legendrePolyFun n p q hn z := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨h00, hrc⟩ := stabilizer_first_col_row hn hA
  have hz0 : unitaryEuclideanEquiv A z i0 = z i0 := by
    rw [unitaryEuclideanEquiv_apply, Finset.sum_eq_single i0 (fun s _ hs ↦ by
      rw [(hrc s hs).2, zero_mul]) (by simp), h00, one_mul]
  have hnorm : ∑ r : Fin n, ‖unitaryEuclideanEquiv A z r‖ ^ 2 = ∑ r : Fin n, ‖z r‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
      (unitaryEuclideanEquiv A).norm_map]
  have h1 : ‖unitaryEuclideanEquiv A z i0‖ ^ 2 +
      ∑ r : Fin n with r.1 ≠ 0, ‖unitaryEuclideanEquiv A z r‖ ^ 2 =
      ∑ r : Fin n, ‖unitaryEuclideanEquiv A z r‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; congr 2; ext r; simp [i0, Fin.ext_iff]
  have h2 : ‖z i0‖ ^ 2 + ∑ r : Fin n with r.1 ≠ 0, ‖z r‖ ^ 2 = ∑ r : Fin n, ‖z r‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; congr 2; ext r; simp [i0, Fin.ext_iff]
  have htail : (∑ r : Fin n with r.1 ≠ 0, ‖unitaryEuclideanEquiv A z r‖ ^ 2) =
      ∑ r : Fin n with r.1 ≠ 0, ‖z r‖ ^ 2 := by rw [hz0] at h1; linarith
  rw [legendrePolyFun_apply, legendrePolyFun_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ * (unitaryEuclideanEquiv A z i0) ^ _ * star (unitaryEuclideanEquiv A z i0) ^ _ * _ = _
  rw [hz0, (by exact_mod_cast htail :
    (∑ r : Fin n with r.1 ≠ 0, (‖unitaryEuclideanEquiv A z r‖ ^ 2 : ℂ)) =
      ∑ r : Fin n with r.1 ≠ 0, (‖z r‖ ^ 2 : ℂ))]

/-- Polynomial stabilizer invariance of `legendreMvPoly` under `unitaryStabilizer n e₁`. -/
theorem legendreMvPoly_unitaryStabilizer_invariant {n : ℕ} (hn : 2 ≤ n) (p q : ℕ)
    {A : Matrix.unitaryGroup (Fin n) ℂ}
    (hA : A ∈ unitaryStabilizer n (firstUnitSphereVec n hn)) :
    unitaryPolyComp A (legendreMvPoly n p q hn) = legendreMvPoly n p q hn := by
  have : NeZero n := ⟨by omega⟩
  have hbi1 := mem_bihomogeneousSubmodule_iff.mp (unitaryPolyComp_mem_bihomogeneousSubmodule A
    (mem_bihomogeneousSubmodule_iff.mpr (isBihomogeneous_legendreMvPoly hn p q)))
  have hhom := hbi1.isHomogeneous.sub (isBihomogeneous_legendreMvPoly hn p q).isHomogeneous
  refine sub_eq_zero.mp (eq_zero_of_evalComplexConj_eq_zero hhom fun z ↦ ?_)
  rw [map_sub, evalComplexConj_unitaryPolyComp, sub_eq_zero]
  exact legendrePolyFun_unitaryStabilizer_invariant hn p q hA z

/-! ### Section 3: Uniqueness and Characterization of the `(p, q)`-Legendre Polynomial -/

private def joinHeadTail {n : ℕ} (z₀ : ℂ) (z' : EuclideanSpace ℂ (Fin (n - 1))) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun r : Fin n ↦ if hr : r.1 = 0 then z₀ else z' ⟨r.1 - 1, by omega⟩

private def tailProj {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin (n - 1)) :=
  WithLp.toLp 2 fun u : Fin (n - 1) ↦ z ⟨u.1 + 1, by omega⟩

private def headTailEquiv {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] ℂ × EuclideanSpace ℂ (Fin (n - 1)) where
  toFun z := (z ⟨0, by omega⟩, tailProj z)
  invFun p := joinHeadTail p.1 p.2
  map_add' _ _ := Prod.ext rfl (by ext u; rfl)
  map_smul' _ _ := Prod.ext rfl (by ext u; rfl)
  left_inv z := by
    ext r; by_cases hr : r.1 = 0
    · simp only [joinHeadTail, PiLp.toLp_apply, hr, ↓reduceDIte]; exact congrArg z (Fin.ext hr.symm)
    · simp only [joinHeadTail, PiLp.toLp_apply, hr, ↓reduceDIte, tailProj]
      exact congrArg z (Fin.ext (by dsimp only; omega))
  right_inv p := Prod.ext (by simp [joinHeadTail]) (by ext u; simp [tailProj, joinHeadTail])

private lemma norm_sq_eq_head_add_tailProj {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ‖z ⟨0, by omega⟩‖ ^ 2 + ‖tailProj z‖ ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  exact Finset.sum_bij (fun r hr ↦ (⟨r.1 - 1, by
      have : r.1 ≠ 0 := by simpa [i0, Fin.ext_iff] using (Finset.mem_erase.mp hr).1
      omega⟩ : Fin (n - 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ h ↦ Fin.ext <| by
      have : r₁.1 ≠ 0 := by simpa [i0, Fin.ext_iff] using (Finset.mem_erase.mp hr₁).1
      have : r₂.1 ≠ 0 := by simpa [i0, Fin.ext_iff] using (Finset.mem_erase.mp hr₂).1
      have hv := congrArg Fin.val h; dsimp only at hv; omega)
    (fun u _ ↦ ⟨⟨u.1 + 1, by omega⟩,
      Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩, Fin.ext (by simp)⟩)
    (fun r hr ↦ by
      have : r.1 ≠ 0 := by simpa [i0, Fin.ext_iff] using (Finset.mem_erase.mp hr).1
      exact congrArg (fun x ↦ ‖z x‖ ^ 2) (Fin.ext (by dsimp only; omega)))

private def blockDiagEquiv {n : ℕ} (hn : 2 ≤ n)
    (e' : EuclideanSpace ℂ (Fin (n - 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n - 1))) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearEquiv := (headTailEquiv hn).trans
    ((LinearEquiv.refl ℂ ℂ).prodCongr e'.toLinearEquiv |>.trans (headTailEquiv hn).symm)
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_head_add_tailProj hn,
      norm_sq_eq_head_add_tailProj hn]
    have h1 := (headTailEquiv hn).apply_symm_apply (z ⟨0, by omega⟩, e' (tailProj z))
    have h0 : ((headTailEquiv hn).symm (z ⟨0, by omega⟩, e' (tailProj z))) ⟨0, by omega⟩ =
        z ⟨0, by omega⟩ := congrArg Prod.fst h1
    have ht : tailProj ((headTailEquiv hn).symm (z ⟨0, by omega⟩, e' (tailProj z))) =
        e' (tailProj z) := congrArg Prod.snd h1
    change ‖((headTailEquiv hn).symm (z ⟨0, by omega⟩, e' (tailProj z))) ⟨0, by omega⟩‖ ^ 2 +
      ‖tailProj ((headTailEquiv hn).symm (z ⟨0, by omega⟩, e' (tailProj z)))‖ ^ 2 = _
    rw [h0, ht, e'.norm_map]

private lemma exists_stabilizer_joinHeadTail {n : ℕ} (hn : 2 ≤ n)
    (e' : EuclideanSpace ℂ (Fin (n - 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n - 1))) :
    ∃ A ∈ unitaryStabilizer n (firstUnitSphereVec n hn),
      ∀ (z₀ : ℂ) (z' : EuclideanSpace ℂ (Fin (n - 1))),
        unitaryEuclideanEquiv A (joinHeadTail z₀ z') = joinHeadTail z₀ (e' z') := by
  obtain ⟨A, hA⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (blockDiagEquiv hn e')
  have hAe : unitaryEuclideanEquiv A = blockDiagEquiv hn e' := by
    rw [unitaryEuclideanEquiv_def, hA]
  refine ⟨A, ?_, fun z₀ z' ↦ ?_⟩
  · rw [mem_unitaryStabilizer_iff, hAe]
    let i0 : Fin n := ⟨0, by omega⟩
    have htail0 : tailProj (firstUnitSphereVec n hn).1 = 0 := by
      ext u; change (firstUnitSphereVec n hn).1 ⟨u.1 + 1, by omega⟩ = 0
      rw [firstUnitSphereVec_def]
      have hne : (⟨u.1 + 1, by omega⟩ : Fin n) ≠ i0 := by simp [i0, Fin.ext_iff]
      exact Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℂ) hne 1
    change joinHeadTail ((firstUnitSphereVec n hn).1 i0) (e' (tailProj _)) = _
    rw [htail0, map_zero, ← (headTailEquiv hn).symm_apply_apply (firstUnitSphereVec n hn).1]
    rfl
  · rw [hAe]
    have hp : headTailEquiv hn (joinHeadTail z₀ z') = (z₀, z') :=
      (headTailEquiv hn).apply_symm_apply (z₀, z')
    change (headTailEquiv hn).symm
      (((LinearEquiv.refl ℂ ℂ).prodCongr e'.toLinearEquiv)
        (headTailEquiv hn (joinHeadTail z₀ z'))) =
      joinHeadTail z₀ (e' z')
    rw [hp]; rfl

private lemma exists_tail_isometry_norm_single {m : ℕ} (hm : 1 ≤ m)
    (z' : EuclideanSpace ℂ (Fin m)) :
    ∃ e' : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m),
      e' z' = EuclideanSpace.single ⟨0, hm⟩ (‖z'‖ : ℂ) := by
  by_cases hz : z' = 0
  · subst hz; exact ⟨1, by ext r; simp⟩
  · have hnorm_pos : 0 < ‖z'‖ := norm_pos_iff.mpr hz
    let u : sphere (0 : EuclideanSpace ℂ (Fin m)) 1 :=
      ⟨(‖z'‖⁻¹ : ℝ) • z', by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']⟩
    let e0 : sphere (0 : EuclideanSpace ℂ (Fin m)) 1 := ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩
    obtain ⟨A', hA'⟩ := (isPretransitive_unitaryGroup_sphere m).exists_smul_eq u e0
    refine ⟨unitaryEuclideanEquiv A', ?_⟩
    have hv := congrArg Subtype.val hA'
    simp only [unitaryGroup_smul_sphere_eq, coe_unitarySphereHomeomorph_apply, u, e0] at hv
    have hsm : (‖z'‖⁻¹ : ℝ) • z' = ((‖z'‖⁻¹ : ℝ) : ℂ) • z' := by ext r; simp
    rw [hsm, map_smul] at hv
    have hsmul := congrArg ((‖z'‖ : ℂ) • ·) hv
    rw [smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'), one_smul] at hsmul
    rw [hsmul]; ext r; simp

private def phaseComplexIsometry (m : ℕ) (θ : ℝ) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun z := Complex.exp ((θ : ℂ) * Complex.I) • z
  invFun z := Complex.exp (-((θ : ℂ) * Complex.I)) • z
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv z := by simp [smul_smul, ← Complex.exp_add]
  right_inv z := by simp [smul_smul, ← Complex.exp_add]
  norm_map' z := by
    change ‖Complex.exp ((θ : ℂ) * Complex.I) • z‖ = ‖z‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma evalComplexConj_monomial_eq {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (s : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    evalComplexConj v (monomial s c) =
      c * (∏ r : Fin n, v r ^ s (Sum.inl r)) * ∏ r : Fin n, star (v r) ^ s (Sum.inr r) := by
  have hC : evalComplexConj v (C c) = c := by rw [← algebraMap_eq, AlgHom.commutes]; rfl
  rw [monomial_eq, map_mul, hC, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_sum_type, map_mul, map_prod, map_prod, mul_assoc]
  congr 2 <;> refine Finset.prod_congr rfl fun r _ ↦ ?_
  · rw [map_pow, evalComplexConj_X_inl]
  · rw [map_pow, evalComplexConj_X_inr]

private lemma evalComplexConj_scale {n p q : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBihomogeneous p q P) (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    evalComplexConj (c • v) P = c ^ p * star c ^ q * evalComplexConj v P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hp, hq⟩ := hP s hs
  rw [evalComplexConj_monomial_eq, evalComplexConj_monomial_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, star_mul', mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [show ∑ r : Fin n, s (Sum.inl r) = p from hp,
    show ∑ r : Fin n, s (Sum.inr r) = q from hq]; ring

private lemma evalComplexConj_joinHeadTail_monomial {n p q : ℕ} (hn : 2 ≤ n)
    (z₀ w : ℂ) {s : (Fin n ⊕ Fin n) →₀ ℕ} (hp : holoDeg s = p) (hq : antiHoloDeg s = q)
    (c : ℂ) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    evalComplexConj (joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w)) (monomial s c) =
      if s (Sum.inl i0) + s (Sum.inl i1) = p ∧ s (Sum.inr i0) + s (Sum.inr i1) = q then
        c * z₀ ^ s (Sum.inl i0) * star z₀ ^ s (Sum.inr i0) *
          w ^ s (Sum.inl i1) * star w ^ s (Sum.inr i1)
      else 0 := by
  intro i0 i1; rw [evalComplexConj_monomial_eq]
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsplit_deg (f : Fin n → ℕ) :
      ∑ r : Fin n, f r = f i0 + f i1 + ∑ r : Fin n with r ≠ i0 ∧ r ≠ i1, f r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
      add_assoc]
    have hfeq : ((Finset.univ.erase i0).erase i1 : Finset (Fin n)) =
        Finset.univ.filter (fun r ↦ r ≠ i0 ∧ r ≠ i1) := by ext r; simp [and_comm]
    rw [hfeq]
  have hcoord (r : Fin n) (hr0 : r ≠ i0) (hr1 : r ≠ i1) :
      joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w) r = 0 := by
    have hr0_val : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
    have hr1_val : (⟨r.1 - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨0, by omega⟩ := fun h ↦
      hr1 (Fin.ext (by have := congrArg Fin.val h; dsimp [i1] at *; omega))
    simp only [joinHeadTail, PiLp.toLp_apply, hr0_val, ↓reduceDIte, EuclideanSpace.single]
    exact Pi.single_eq_of_ne (M := fun _ : Fin (n - 1) ↦ ℂ) hr1_val w
  have hcoord0 : joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w) i0 = z₀ := by
    simp [joinHeadTail, i0]
  have hcoord1 : joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w) i1 = w := by
    simp [joinHeadTail, i1]
  by_cases hsum : s (Sum.inl i0) + s (Sum.inl i1) = p ∧ s (Sum.inr i0) + s (Sum.inr i1) = q
  · rw [ite_eq_left hsum]
    have hrest_inl : ∀ r : Fin n, r ≠ i0 → r ≠ i1 → s (Sum.inl r) = 0 := fun r hr0 hr1 ↦ by
      have hd := hp; rw [holoDeg_def, hsplit_deg (fun r ↦ s (Sum.inl r)), hsum.1] at hd
      have hz : ∑ u : Fin n with u ≠ i0 ∧ u ≠ i1, s (Sum.inl u) = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hz) r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0, hr1⟩)
    have hrest_inr : ∀ r : Fin n, r ≠ i0 → r ≠ i1 → s (Sum.inr r) = 0 := fun r hr0 hr1 ↦ by
      have hd := hq; rw [antiHoloDeg_def, hsplit_deg (fun r ↦ s (Sum.inr r)), hsum.2] at hd
      have hz : ∑ u : Fin n with u ≠ i0 ∧ u ≠ i1, s (Sum.inr u) = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hz) r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0, hr1⟩)
    have hprod1 : (∏ r : Fin n,
        joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w) r ^ s (Sum.inl r)) =
        z₀ ^ s (Sum.inl i0) * w ^ s (Sum.inl i1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
        hcoord0, hcoord1, Finset.prod_eq_one fun r hr ↦ by
          rw [hrest_inl r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            (Finset.mem_erase.mp hr).1, pow_zero], mul_one]
    have hprod2 : (∏ r : Fin n,
        star (joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w) r) ^ s (Sum.inr r)) =
        star z₀ ^ s (Sum.inr i0) * star w ^ s (Sum.inr i1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
        hcoord0, hcoord1, Finset.prod_eq_one fun r hr ↦ by
          rw [hrest_inr r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            (Finset.mem_erase.mp hr).1, pow_zero], mul_one]
    rw [hprod1, hprod2]; ring
  · rw [ite_eq_right hsum]
    have hex : (∃ r : Fin n, r ≠ i0 ∧ r ≠ i1 ∧ s (Sum.inl r) ≠ 0) ∨
        (∃ r : Fin n, r ≠ i0 ∧ r ≠ i1 ∧ s (Sum.inr r) ≠ 0) := by
      by_contra hall; push Not at hall; apply hsum
      have hz1 : ∑ r : Fin n with r ≠ i0 ∧ r ≠ i1, s (Sum.inl r) = 0 := Finset.sum_eq_zero
        fun r hr ↦ hall.1 r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
      have hz2 : ∑ r : Fin n with r ≠ i0 ∧ r ≠ i1, s (Sum.inr r) = 0 := Finset.sum_eq_zero
        fun r hr ↦ hall.2 r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
      have hp' := hp; rw [holoDeg_def, hsplit_deg (fun r ↦ s (Sum.inl r)), hz1, add_zero] at hp'
      have hq' := hq; rw [antiHoloDeg_def, hsplit_deg (fun r ↦ s (Sum.inr r)), hz2, add_zero] at hq'
      exact ⟨hp', hq'⟩
    rcases hex with ⟨r, hr0, hr1, hsr⟩ | ⟨r, hr0, hr1, hsr⟩
    · have hp0 : (∏ u : Fin n,
          joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w) u ^ s (Sum.inl u)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hcoord r hr0 hr1, zero_pow hsr])
      rw [hp0, mul_zero, zero_mul]
    · have hp0 : (∏ u : Fin n,
          star (joinHeadTail z₀ (EuclideanSpace.single ⟨0, by omega⟩ w) u) ^ s (Sum.inr u)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hcoord r hr0 hr1, star_zero, zero_pow hsr])
      rw [hp0, mul_zero]

private lemma poly_eq_of_eval_exp_eq {P₁ P₂ : Polynomial ℂ}
    (h : ∀ θ : ℝ, P₁.eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      P₂.eval (Complex.exp ((θ : ℂ) * Complex.I))) : P₁ = P₂ := by
  let D := P₁ - P₂
  let θ (k : ℕ) : ℝ := Real.pi / ((k : ℝ) + 1)
  have hθ_inj : Function.Injective fun k : ℕ ↦ Complex.exp (((θ k : ℝ) : ℂ) * Complex.I) := by
    intro a b hab
    have hcos_eq : Real.cos (θ a) = Real.cos (θ b) := by
      simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hab
    have hmem (k : ℕ) : θ k ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hθ_eq : θ a = θ b := Real.injOn_cos (hmem a) (hmem b) hcos_eq
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [θ] at hθ_eq
    have hmul : ((a : ℝ) + 1) = ((b : ℝ) + 1) := by
      have := (div_eq_div_iff ha1 hb1).mp hθ_eq
      nlinarith [Real.pi_pos]
    exact Nat.cast_injective (by linarith : (a : ℝ) = b)
  let roots : Finset ℂ := (Finset.range (D.natDegree + 1)).map
    ⟨fun k : ℕ ↦ Complex.exp (((θ k : ℝ) : ℂ) * Complex.I), hθ_inj⟩
  have hD0 : D = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D roots
    (fun z hz ↦ by
      rcases Finset.mem_map.mp hz with ⟨k, _, rfl⟩
      simp only [D, Polynomial.eval_sub, sub_eq_zero]
      exact h (θ k))
    (by simp [roots])
  exact sub_eq_zero.mp hD0

private lemma eq_sum_tailNormSqPoly_of_stabilizer_invariant {n p q : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : IsBihomogeneous p q P)
    (hinv : ∀ A ∈ unitaryStabilizer n (firstUnitSphereVec n hn),
      ∀ z : EuclideanSpace ℂ (Fin n),
        evalComplexConj (unitaryEuclideanEquiv A z) P = evalComplexConj z P) :
    ∃ c : ℕ → ℂ, P = ∑ j ∈ Finset.range (min p q + 1),
      C (c j) * X (Sum.inl ⟨0, by omega⟩) ^ (p - j) *
        X (Sum.inr ⟨0, by omega⟩) ^ (q - j) * tailNormSqPoly n ^ j := by
  classical
  have : NeZero n := ⟨by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let S (j : ℕ) : Finset ((Fin n ⊕ Fin n) →₀ ℕ) := P.support.filter fun s ↦
    s (Sum.inl i0) = p - j ∧ s (Sum.inr i0) = q - j ∧ s (Sum.inl i1) = j ∧ s (Sum.inr i1) = j
  let c : ℕ → ℂ := fun j ↦ ∑ s ∈ S j, P.coeff s
  refine ⟨c, ?_⟩
  set Q : MvPolynomial (Fin n ⊕ Fin n) ℂ := ∑ j ∈ Finset.range (min p q + 1),
    C (c j) * X (Sum.inl i0) ^ (p - j) * X (Sum.inr i0) ^ (q - j) * tailNormSqPoly n ^ j
  have hQbi : IsBihomogeneous p q Q := by
    rw [← mem_bihomogeneousSubmodule_iff]
    refine Submodule.sum_mem _ fun j hj ↦ mem_bihomogeneousSubmodule_iff.mpr ?_
    have hmul := (isBihomogeneous_C n (c j)).mul
      (isBihomogeneous_legendreTerm hn p q j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    rwa [zero_add, zero_add, ← mul_assoc, ← mul_assoc] at hmul
  refine sub_eq_zero.mp (eq_zero_of_evalComplexConj_eq_zero
    (hP.isHomogeneous.sub hQbi.isHomogeneous) fun z ↦ ?_)
  rw [map_sub, sub_eq_zero]
  let z' := tailProj z
  have hz_split : z = joinHeadTail (z i0) z' := ((headTailEquiv hn).left_inv z).symm
  have hnorm_z' : ‖z'‖ ^ 2 = ∑ r : Fin n with r.1 ≠ 0, ‖z r‖ ^ 2 := by
    have h1 := norm_sq_eq_head_add_tailProj hn z
    have h2 : ‖z‖ ^ 2 = ‖z i0‖ ^ 2 + ∑ r : Fin n with r.1 ≠ 0, ‖z r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hfeq : Finset.univ.erase i0 = Finset.univ.filter (fun r : Fin n ↦ r.1 ≠ 0) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        exact ⟨fun h heq ↦ h (Fin.ext heq), fun h heq ↦ h (heq ▸ rfl)⟩
      rw [hfeq]
    linarith
  obtain ⟨e', he'⟩ := exists_tail_isometry_norm_single (by omega : 1 ≤ n - 1) z'
  obtain ⟨A, hA_mem, hA_app⟩ := exists_stabilizer_joinHeadTail hn e'
  have hred1 : evalComplexConj z P =
      evalComplexConj (joinHeadTail (z i0) (EuclideanSpace.single ⟨0, by omega⟩ (‖z'‖ : ℂ))) P := by
    conv_lhs => rw [hz_split]
    rw [← hinv A hA_mem, hA_app, he']
  let F : Polynomial ℂ := ∑ s ∈ P.support,
    if s (Sum.inl i0) + s (Sum.inl i1) = p ∧ s (Sum.inr i0) + s (Sum.inr i1) = q then
      Polynomial.C (P.coeff s * (z i0) ^ s (Sum.inl i0) * star (z i0) ^ s (Sum.inr i0) *
        (‖z'‖ : ℂ) ^ (s (Sum.inl i1) + s (Sum.inr i1))) *
        Polynomial.X ^ (q + s (Sum.inl i1) - s (Sum.inr i1))
    else 0
  have hF_eval : ∀ θ : ℝ, F.eval (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((q : ℂ) * ((θ : ℂ) * Complex.I)) *
        evalComplexConj (joinHeadTail (z i0) (EuclideanSpace.single ⟨0, by omega⟩ (‖z'‖ : ℂ))) P :=
    fun θ ↦ by
      obtain ⟨Aθ, hAθ_mem, hAθ_app⟩ :=
        exists_stabilizer_joinHeadTail hn (phaseComplexIsometry (n - 1) θ)
      have hsm : phaseComplexIsometry (n - 1) θ (EuclideanSpace.single ⟨0, by omega⟩ (‖z'‖ : ℂ)) =
          EuclideanSpace.single ⟨0, by omega⟩ (Complex.exp ((θ : ℂ) * Complex.I) * (‖z'‖ : ℂ)) := by
        ext u; simp only [phaseComplexIsometry, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
        by_cases hu : u = ⟨0, by omega⟩ <;> simp [hu]
      have hinv_θ : evalComplexConj (joinHeadTail (z i0)
          (EuclideanSpace.single ⟨0, by omega⟩ (‖z'‖ : ℂ))) P =
          evalComplexConj (joinHeadTail (z i0)
            (EuclideanSpace.single ⟨0, by omega⟩
              (Complex.exp ((θ : ℂ) * Complex.I) * (‖z'‖ : ℂ)))) P := by
        rw [← hsm, ← hAθ_app, hinv Aθ hAθ_mem]
      rw [hinv_θ]
      conv_rhs => arg 2; rw [P.as_sum, map_sum]
      rw [Finset.mul_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [evalComplexConj_joinHeadTail_monomial hn (z i0) _ (hP s hs).1 (hP s hs).2 (P.coeff s)]
      split_ifs with hsum
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hst : star (Complex.exp ((θ : ℂ) * Complex.I) * (‖z'‖ : ℂ)) =
            Complex.exp (-((θ : ℂ) * Complex.I)) * (‖z'‖ : ℂ) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
            Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_comm]
        rw [hst, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← Complex.exp_nat_mul]
        have hle : s (Sum.inr i1) ≤ q + s (Sum.inl i1) := by omega
        have hexp : Complex.exp (((q + s (Sum.inl i1) - s (Sum.inr i1) : ℕ) : ℂ) *
            ((θ : ℂ) * Complex.I)) =
            Complex.exp ((q : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp ((s (Sum.inl i1) : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp ((s (Sum.inr i1) : ℂ) * -((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, Nat.cast_sub hle, Nat.cast_add]; congr 1; ring
        rw [hexp, pow_add]; ring
      · simp
  have hF_eq : F = Polynomial.C
      (evalComplexConj (joinHeadTail (z i0) (EuclideanSpace.single ⟨0, by omega⟩ (‖z'‖ : ℂ))) P) *
      Polynomial.X ^ q := poly_eq_of_eval_exp_eq fun θ ↦ by
    rw [hF_eval θ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.exp_nat_mul, mul_comm]
  have hcoeff_q := congrArg (fun R : Polynomial ℂ ↦ R.coeff q) hF_eq
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, F,
    Polynomial.finsetSum_coeff] at hcoeff_q
  rw [hred1, ← hcoeff_q]
  have hs_coeff (s : (Fin n ⊕ Fin n) →₀ ℕ) (hs : s ∈ P.support) :
      (if s (Sum.inl i0) + s (Sum.inl i1) = p ∧ s (Sum.inr i0) + s (Sum.inr i1) = q then
        Polynomial.C (P.coeff s * (z i0) ^ s (Sum.inl i0) * star (z i0) ^ s (Sum.inr i0) *
          (‖z'‖ : ℂ) ^ (s (Sum.inl i1) + s (Sum.inr i1))) *
          Polynomial.X ^ (q + s (Sum.inl i1) - s (Sum.inr i1))
      else 0).coeff q =
      if ∃ j ≤ min p q, s ∈ S j then
        P.coeff s * (z i0) ^ (p - s (Sum.inl i1)) * star (z i0) ^ (q - s (Sum.inl i1)) *
          ((‖z'‖ ^ 2 : ℝ) : ℂ) ^ s (Sum.inl i1)
      else 0 := by
    by_cases hsum : s (Sum.inl i0) + s (Sum.inl i1) = p ∧ s (Sum.inr i0) + s (Sum.inr i1) = q
    · rw [ite_eq_left hsum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases heq1 : q = q + s (Sum.inl i1) - s (Sum.inr i1)
      · have hs12 : s (Sum.inl i1) = s (Sum.inr i1) := by omega
        have hexS : ∃ j ≤ min p q, s ∈ S j :=
          ⟨s (Sum.inl i1), le_min (by omega) (by omega),
            Finset.mem_filter.mpr ⟨hs, by omega, by omega, rfl, hs12.symm⟩⟩
        rw [ite_eq_left heq1, mul_one, ite_eq_left hexS,
          show (‖z'‖ : ℂ) ^ (s (Sum.inl i1) + s (Sum.inr i1)) =
            ((‖z'‖ ^ 2 : ℝ) : ℂ) ^ s (Sum.inl i1) by
            rw [← hs12, ← two_mul, pow_mul]; push_cast; rfl,
          show s (Sum.inl i0) = p - s (Sum.inl i1) by omega,
          show s (Sum.inr i0) = q - s (Sum.inl i1) by omega]
      · have hnoS : ¬∃ j ≤ min p q, s ∈ S j := fun ⟨_, _, hsS⟩ ↦ by
          obtain ⟨_, _, _, _, h4⟩ := Finset.mem_filter.mp hsS; omega
        rw [ite_eq_right heq1, mul_zero, ite_eq_right hnoS]
    · rw [ite_eq_right hsum, Polynomial.coeff_zero, ite_eq_right fun ⟨j', hj', hsS⟩ ↦ by
        obtain ⟨_, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hsS
        have := hj'.trans (min_le_left p q); have := hj'.trans (min_le_right p q)
        exact hsum ⟨by omega, by omega⟩]
  rw [Finset.sum_congr rfl hs_coeff]
  have hC (a : ℂ) : evalComplexConj z (C a) = a := by rw [← algebraMap_eq, AlgHom.commutes]; rfl
  have hQ_eval : evalComplexConj z Q = ∑ j ∈ Finset.range (min p q + 1),
      c j * (z i0) ^ (p - j) * star (z i0) ^ (q - j) * ((‖z'‖ ^ 2 : ℝ) : ℂ) ^ j := by
    dsimp only [Q]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, hC, evalComplexConj_X_inl, evalComplexConj_X_inr,
      evalComplexConj_tailNormSqPoly]
    congr 2; rw [hnorm_z']; push_cast; rfl
  rw [hQ_eval]; symm
  calc ∑ j ∈ Finset.range (min p q + 1),
        c j * (z i0) ^ (p - j) * star (z i0) ^ (q - j) * ((‖z'‖ ^ 2 : ℝ) : ℂ) ^ j
    _ = ∑ j ∈ Finset.range (min p q + 1), ∑ s ∈ S j,
          P.coeff s * (z i0) ^ (p - s (Sum.inl i1)) * star (z i0) ^ (q - s (Sum.inl i1)) *
            ((‖z'‖ ^ 2 : ℝ) : ℂ) ^ s (Sum.inl i1) :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [c]; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.2.2.1]
    _ = ∑ s ∈ (Finset.range (min p q + 1)).biUnion S,
          P.coeff s * (z i0) ^ (p - s (Sum.inl i1)) * star (z i0) ^ (q - s (Sum.inl i1)) *
            ((‖z'‖ ^ 2 : ℝ) : ℂ) ^ s (Sum.inl i1) :=
        (Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <|
          ((Finset.mem_filter.mp hu₁).2.2.2.1).symm.trans (Finset.mem_filter.mp hu₂).2.2.2.1).symm
    _ = _ := by
        rw [← Finset.sum_filter]; congr 1; ext s
        simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter]
        exact ⟨fun ⟨j, hj, hS⟩ ↦ ⟨(Finset.mem_filter.mp hS).1, j, hj, hS⟩,
          fun ⟨_, j, hj, hS⟩ ↦ ⟨j, hj, hS⟩⟩

private lemma coeff_legendreTerm_eq_zero_of_sum_eq_zero {n a b m : ℕ} (hn : 2 ≤ n) {d : ℕ → ℂ}
    (h0 : ∑ j ∈ Finset.range m,
      C (d j) * X (Sum.inl (⟨0, by omega⟩ : Fin n)) ^ (a - j) *
        X (Sum.inr (⟨0, by omega⟩ : Fin n)) ^ (b - j) * tailNormSqPoly n ^ j = 0)
    {j : ℕ} (hj : j < m) : d j = 0 := by
  let i1 : Fin n := ⟨1, by omega⟩
  have heval : ∀ t : ℝ, ∑ k ∈ Finset.range m, d k * ((t : ℂ) ^ 2) ^ k = 0 := fun t ↦ by
    let z : EuclideanSpace ℂ (Fin n) :=
      joinHeadTail 1 (EuclideanSpace.single ⟨0, by omega⟩ (t : ℂ))
    have hz0 : z ⟨0, by omega⟩ = 1 := by simp [z, joinHeadTail]
    have hztail : (∑ r : Fin n with r.1 ≠ 0, ‖z r‖ ^ 2 : ℂ) = (t : ℂ) ^ 2 := by
      rw [Finset.sum_eq_single i1]
      · have hz1 : z i1 = (t : ℂ) := by simp [z, joinHeadTail, i1]
        rw [hz1, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
        push_cast; rfl
      · intro r hr hne
        have hr0 : r.1 ≠ 0 := (Finset.mem_filter.mp hr).2
        have hr1 : (⟨r.1 - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨0, by omega⟩ := fun h ↦
          hne (Fin.ext (by have := congrArg Fin.val h; dsimp [i1] at *; omega))
        have hzr : z r = 0 := by
          simp only [z, joinHeadTail, PiLp.toLp_apply, hr0, ↓reduceDIte, EuclideanSpace.single]
          exact Pi.single_eq_of_ne (M := fun _ : Fin (n - 1) ↦ ℂ) hr1 (t : ℂ)
        simp [hzr]
      · intro hni1; exact (hni1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, by simp [i1]⟩)).elim
    have hC (c : ℂ) : evalComplexConj z (C c) = c := by rw [← algebraMap_eq, AlgHom.commutes]; rfl
    have hv := congrArg (evalComplexConj z) h0
    simp only [map_sum, map_mul, map_pow, hC, evalComplexConj_X_inl, evalComplexConj_X_inr,
      evalComplexConj_tailNormSqPoly, map_zero, hztail] at hv
    rw [hz0, star_one] at hv; simpa using hv
  let Q : Polynomial ℂ := ∑ k ∈ Finset.range m, Polynomial.C (d k) * Polynomial.X ^ k
  have hQ_eval : ∀ k : ℕ, Q.eval (k : ℂ) = 0 := fun k ↦ by
    have hk : ((Real.sqrt (k : ℝ) : ℝ) : ℂ) ^ 2 = (k : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg k), Complex.ofReal_natCast]
    simpa [Q, Polynomial.eval_finsetSum, hk] using heval (Real.sqrt k)
  let roots : Finset ℂ :=
    (Finset.range (Q.natDegree + 1)).map ⟨fun k : ℕ ↦ (k : ℂ), Nat.cast_injective⟩
  have hQ_zero : Q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q roots
    (fun z hz ↦ by rcases Finset.mem_map.mp hz with ⟨k, _, rfl⟩; exact hQ_eval k)
    (by simp [roots])
  have hcoeff := congrArg (fun R : Polynomial ℂ ↦ R.coeff j) hQ_zero
  simpa [Q, Polynomial.finsetSum_coeff, hj] using hcoeff

/-- Any `(p, q)`-biharmonic polynomial invariant under `unitaryStabilizer n e₁` is a scalar
multiple of `legendreMvPoly n p q hn`. -/
theorem eq_smul_legendreMvPoly_of_unitaryStabilizer_invariant {n p q : ℕ} (hn : 2 ≤ n)
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : P ∈ biharmonicSubmodule n p q)
    (hinv : ∀ A ∈ unitaryStabilizer n (firstUnitSphereVec n hn),
      ∀ z : EuclideanSpace ℂ (Fin n),
        evalComplexConj (unitaryEuclideanEquiv A z) P = evalComplexConj z P) :
    P = evalComplexConj (firstUnitSphereVec n hn).1 P • legendreMvPoly n p q hn := by
  obtain ⟨hPbi, hPΔ⟩ := mem_biharmonicSubmodule_iff.mp hP
  obtain ⟨c, hcP⟩ := eq_sum_tailNormSqPoly_of_stabilizer_invariant hn hPbi hinv
  let i0 : Fin n := ⟨0, by omega⟩; let m := min p q
  have hc0 : evalComplexConj (firstUnitSphereVec n hn).1 P = c 0 := by
    have hC (a : ℂ) : evalComplexConj (firstUnitSphereVec n hn).1 (C a) = a := by
      rw [← algebraMap_eq, AlgHom.commutes]; rfl
    have he1_0 : (firstUnitSphereVec n hn).1 i0 = 1 := by simp [firstUnitSphereVec_def, i0]
    have he1_tail : (∑ r : Fin n with r.1 ≠ 0, ‖(firstUnitSphereVec n hn).1 r‖ ^ 2 : ℂ) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr0 : r ≠ i0 := fun h ↦ (Finset.mem_filter.mp hr).2 (h ▸ rfl)
        have hzr : (firstUnitSphereVec n hn).1 r = 0 := by
          rw [firstUnitSphereVec_def]; exact Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℂ) hr0 1
        simp [hzr]
    rw [hcP, map_sum, Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, pow_zero, mul_one, map_mul, map_pow, hC, evalComplexConj_X_inl,
        evalComplexConj_X_inr]
      change c 0 * (firstUnitSphereVec n hn).1 i0 ^ p *
        star ((firstUnitSphereVec n hn).1 i0) ^ q = c 0; simp [he1_0]
    · intro j _ hj0; simp [hC, he1_tail, zero_pow hj0]
    · simp
  have hrec_c : ∀ j < m, c (j + 1) =
      (-(((p - j : ℕ) : ℝ) * ((q - j : ℕ) : ℝ)) /
        (((j + 1 : ℕ) : ℝ) * ((j + n - 1 : ℕ) : ℝ)) : ℂ) * c j := fun j hjm ↦ by
    have hlap : ∑ k ∈ Finset.range m,
        C (c k * (((p - k) * (q - k) : ℕ) : ℂ) +
            c (k + 1) * (((k + 1) * (k + 1 + n - 2) : ℕ) : ℂ)) *
          X (Sum.inl i0) ^ (p - 1 - k) * X (Sum.inr i0) ^ (q - 1 - k) * tailNormSqPoly n ^ k = 0 :=
      by have h1 := hPΔ; rwa [hcP, complexLaplacian_sum_legendreTerm hn c] at h1
    have hrel := coeff_legendreTerm_eq_zero_of_sum_eq_zero hn hlap hjm
    rw [show j + 1 + n - 2 = j + n - 1 by omega] at hrel
    have hj1_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hjn_ne : ((j + n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_right_cancel₀
      (show (((j + 1) * (j + n - 1) : ℕ) : ℂ) ≠ 0 from
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero j) (by omega)))
    rw [eq_neg_of_add_eq_zero_right hrel]; push_cast at hj1_ne hjn_ne ⊢; field_simp [hj1_ne, hjn_ne]
  have hc_eq : ∀ j ≤ m, c j = c 0 * (legendreCoeff n p q j : ℂ) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj1; have hjm := Nat.lt_of_succ_le hj1
      rw [hrec_c j hjm, ih hjm.le, legendreCoeff_succ hn hjm]; push_cast; ring
  rw [hc0, hcP, legendreMvPoly_def, Algebra.smul_def, algebraMap_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hc_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), map_mul]; ring

/-- Existence and uniqueness of the `(p, q)`-Legendre polynomial: `legendreMvPoly n p q hn` is the
unique polynomial in `biharmonicSubmodule n p q` that is invariant under `unitaryStabilizer n e₁`
and evaluates to `1` at `e₁`. -/
theorem existsUnique_legendreMvPoly {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    ∃! P : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      P ∈ biharmonicSubmodule n p q ∧
      (∀ A ∈ unitaryStabilizer n (firstUnitSphereVec n hn),
        ∀ z : EuclideanSpace ℂ (Fin n),
          evalComplexConj (unitaryEuclideanEquiv A z) P = evalComplexConj z P) ∧
      evalComplexConj (firstUnitSphereVec n hn).1 P = 1 := by
  refine ⟨legendreMvPoly n p q hn,
    ⟨legendreMvPoly_mem_biharmonicSubmodule hn p q,
      fun A hA z ↦ legendrePolyFun_unitaryStabilizer_invariant hn p q hA z,
      evalComplexConj_firstUnitSphereVec_legendreMvPoly hn p q⟩, ?_⟩
  rintro P ⟨hP, hinv, he1⟩
  rw [eq_smul_legendreMvPoly_of_unitaryStabilizer_invariant hn hP hinv, he1, one_smul]

/-! ### Section 4: Zonal Characterization on the Complex Unit Sphere -/

private lemma biharmonicSphere_stabilizer_invariant_firstUnitSphereVec {n p q : ℕ} (hn : 2 ≤ n)
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ biharmonicSphereSubmodule n p q)
    (hinv : ∀ A ∈ unitaryStabilizer n (firstUnitSphereVec n hn),
      ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        f (unitarySphereHomeomorph A η) = f η) :
    ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      f η = f (firstUnitSphereVec n hn) *
        legendreDiamond n p q
          (inner ℂ (firstUnitSphereVec n hn : EuclideanSpace ℂ (Fin n)) η.1) := by
  rcases mem_biharmonicSphereSubmodule_iff.mp hf with ⟨P, hP, rfl⟩
  have hPbi := (mem_biharmonicSubmodule_iff.mp hP).1
  have hP_inv : ∀ A ∈ unitaryStabilizer n (firstUnitSphereVec n hn),
      ∀ z : EuclideanSpace ℂ (Fin n),
        evalComplexConj (unitaryEuclideanEquiv A z) P = evalComplexConj z P := fun A hA z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [map_zero]
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
        ⟨(‖z‖⁻¹ : ℝ) • z, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']⟩
      have hz_eq : z = ((‖z‖ : ℂ)) • u.1 := by
        ext r; simp [u, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
      have hAu : unitaryEuclideanEquiv A z = ((‖z‖ : ℂ)) • (unitarySphereHomeomorph A u).1 := by
        conv_lhs => rw [hz_eq]
        rw [map_smul, coe_unitarySphereHomeomorph_apply]
      have hz_scale : evalComplexConj z P =
          (‖z‖ : ℂ) ^ p * star (‖z‖ : ℂ) ^ q * evalComplexConj u.1 P := by
        conv_lhs => rw [hz_eq]; exact evalComplexConj_scale hPbi (‖z‖ : ℂ) u.1
      rw [hAu, evalComplexConj_scale hPbi, hz_scale]; congr 1
      simpa only [complexSphereEval_apply] using hinv A hA u
  have hsmul := eq_smul_legendreMvPoly_of_unitaryStabilizer_invariant hn hP hP_inv
  intro η
  rw [complexSphereEval_apply, complexSphereEval_apply,
    legendreDiamond_apply_eq_legendrePolyFun hn p q η, legendrePolyFun_def]
  conv_lhs => rw [hsmul]
  rw [map_smul, smul_eq_mul]

/-- Equivalence between invariance of `f ∈ biharmonicSphereSubmodule n p q` under the unitary
stabilizer `unitaryStabilizer n ξ` of `ξ ∈ S^{2n-1}` (`n ≥ 2`) and the zonal representation
`f η = f ξ * legendreDiamond n p q (⟪ξ, η⟫_ℂ)`. -/
theorem biharmonicSphere_stabilizer_invariant_iff {n p q : ℕ} (hn : 2 ≤ n)
    {f : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hf : f ∈ biharmonicSphereSubmodule n p q) (ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (∀ A ∈ unitaryStabilizer n ξ,
      ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f (unitarySphereHomeomorph A η) = f η) ↔
    (∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      f η = f ξ * legendreDiamond n p q (inner ℂ ξ.1 η.1)) := by
  constructor
  · intro hinv
    let e₁ := firstUnitSphereVec n hn
    obtain ⟨B, hB⟩ := (isPretransitive_unitaryGroup_sphere n).exists_smul_eq e₁ ξ
    have hBe1 : unitarySphereHomeomorph B e₁ = ξ := by simpa using hB
    have hBe1_val : unitaryEuclideanEquiv B e₁.1 = ξ.1 := by simpa using congrArg Subtype.val hBe1
    let g := f.comp (ContinuousMap.ofClass (unitarySphereHomeomorph B))
    have hg_inv : ∀ A ∈ unitaryStabilizer n e₁,
        ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          g (unitarySphereHomeomorph A η) = g η := fun A hA η ↦ by
      have hconj : B * A * B⁻¹ ∈ unitaryStabilizer n ξ := by
        rw [mem_unitaryStabilizer_iff]
        have hBinv_ξ : unitaryEuclideanEquiv B⁻¹ ξ.1 = e₁.1 := by
          rw [← unitaryEuclideanEquiv_symm]
          exact (unitaryEuclideanEquiv B).symm_apply_eq.mpr hBe1_val.symm
        change unitaryEuclideanEquiv (B * A * B⁻¹) ξ.1 = ξ.1
        rw [unitaryEuclideanEquiv_mul, unitaryEuclideanEquiv_mul]
        change unitaryEuclideanEquiv B
          (unitaryEuclideanEquiv A (unitaryEuclideanEquiv B⁻¹ ξ.1)) = ξ.1
        rw [hBinv_ξ, mem_unitaryStabilizer_iff.mp hA, hBe1_val]
      have h1 := hinv (B * A * B⁻¹) hconj (unitarySphereHomeomorph B η)
      have hcomp : unitarySphereHomeomorph (B * A * B⁻¹) (unitarySphereHomeomorph B η) =
          unitarySphereHomeomorph B (unitarySphereHomeomorph A η) := Subtype.ext <| by
        simp only [coe_unitarySphereHomeomorph_apply, unitaryEuclideanEquiv_mul]
        change unitaryEuclideanEquiv B (unitaryEuclideanEquiv A
          (unitaryEuclideanEquiv B⁻¹ (unitaryEuclideanEquiv B η.1))) = _
        rw [← unitaryEuclideanEquiv_symm, LinearIsometryEquiv.symm_apply_apply]
      rwa [hcomp] at h1
    have hg_eq := biharmonicSphere_stabilizer_invariant_firstUnitSphereVec hn
      (biharmonicSphereSubmodule_unitary_invariant hf B) hg_inv
    intro η
    have hη := hg_eq (unitarySphereHomeomorph B⁻¹ η)
    have hBB : unitarySphereHomeomorph B (unitarySphereHomeomorph B⁻¹ η) = η := by
      rw [← unitarySphereHomeomorph_symm, Homeomorph.apply_symm_apply]
    have hg_val : g (unitarySphereHomeomorph B⁻¹ η) = f η := by
      dsimp only [g]; rw [ContinuousMap.comp_apply]
      change f (unitarySphereHomeomorph B _) = _; rw [hBB]
    have hg_e1 : g e₁ = f ξ := by
      dsimp only [g]; rw [ContinuousMap.comp_apply]
      change f (unitarySphereHomeomorph B e₁) = _; rw [hBe1]
    have hinner : inner ℂ e₁.1 (unitarySphereHomeomorph B⁻¹ η).1 = inner ℂ ξ.1 η.1 := by
      rw [coe_unitarySphereHomeomorph_apply, ← unitaryEuclideanEquiv_symm, ← hBe1_val]
      exact ((unitaryEuclideanEquiv B).inner_map_eq_flip e₁.1 η.1).symm
    rwa [hg_val, hg_e1, hinner] at hη
  · intro hrep A hA η
    rw [hrep (unitarySphereHomeomorph A η), hrep η]; congr 2
    rw [coe_unitarySphereHomeomorph_apply]
    calc inner ℂ ξ.1 (unitaryEuclideanEquiv A η.1)
      _ = inner ℂ (unitaryEuclideanEquiv A ξ.1) (unitaryEuclideanEquiv A η.1) := by
          rw [mem_unitaryStabilizer_iff.mp hA]
      _ = inner ℂ ξ.1 η.1 := (unitaryEuclideanEquiv A).inner_map_map ξ.1 η.1

/-! ### Section 5: Koornwinder's Jacobi Identity for `legendreDiamond` -/

private lemma legendreCoeff_eq_jacobi_binom {n p q j : ℕ} (hn : 2 ≤ n) (hj : j ≤ min p q) :
    let m := min p q; let a := n - 2; let b := Int.natAbs ((p : ℤ) - q)
    legendreCoeff n p q j =
      ((m.factorial * a.factorial : ℝ) / ((m + a).factorial : ℝ)) *
        ((-1 : ℝ) ^ j * (((a + m).choose (m - j) : ℕ) : ℝ) * (((b + m).choose j : ℕ) : ℝ)) := by
  intro m a b
  have hbm_max : b + m = max p q := by
    dsimp only [b, m]
    rcases le_total p q with hpq | hqp <;>
      [rw [min_eq_left hpq, max_eq_right hpq]; rw [min_eq_right hqp, max_eq_left hqp]] <;> omega
  have hfac_prod : p.factorial * q.factorial = m.factorial * (b + m).factorial := by
    rw [hbm_max]; dsimp only [m]
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq, max_eq_right hpq]
    · rw [min_eq_right hqp, max_eq_left hqp, mul_comm]
  have hfac_sub : (p - j).factorial * (q - j).factorial =
      (m - j).factorial * (b + m - j).factorial := by
    rw [hbm_max]; dsimp only [m]
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq, max_eq_right hpq]
    · rw [min_eq_right hqp, max_eq_left hqp, mul_comm]
  have hch1 : (a + m).choose (m - j) * (m - j).factorial * (a + j).factorial =
      (a + m).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m - j ≤ a + m by omega)
    rwa [show a + m - (m - j) = a + j by omega] at h1
  have hch2 : (b + m).choose j * j.factorial * (b + m - j).factorial = (b + m).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [legendreCoeff_def, show (n - 2) = a from rfl, show j + n - 2 = a + j by dsimp [a]; omega,
    add_comm m a]
  have hd1 : ((j.factorial * (p - j).factorial * (q - j).factorial * (a + j).factorial : ℕ) : ℝ) ≠
      0 := by positivity
  have hd2 : (((a + m).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hprodR : (p.factorial : ℝ) * q.factorial = (m.factorial : ℝ) * (b + m).factorial := by
    exact_mod_cast hfac_prod
  have hsubR : ((p - j).factorial : ℝ) * (q - j).factorial =
      ((m - j).factorial : ℝ) * (b + m - j).factorial := by exact_mod_cast hfac_sub
  have hch1R : (((a + m).choose (m - j) : ℕ) : ℝ) * (m - j).factorial * (a + j).factorial =
      (a + m).factorial := by exact_mod_cast hch1
  have hch2R : (((b + m).choose j : ℕ) : ℝ) * j.factorial * (b + m - j).factorial =
      (b + m).factorial := by exact_mod_cast hch2
  push_cast at hd1 hd2; rw [div_eq_iff hd1]; symm
  calc (m.factorial * a.factorial : ℝ) / ((a + m).factorial : ℝ) *
        ((-1 : ℝ) ^ j * (((a + m).choose (m - j) : ℕ) : ℝ) * (((b + m).choose j : ℕ) : ℝ)) *
        (j.factorial * (p - j).factorial * (q - j).factorial * (a + j).factorial)
    _ = ((m.factorial * a.factorial : ℝ) / ((a + m).factorial : ℝ)) *
          ((-1 : ℝ) ^ j *
            ((((a + m).choose (m - j) : ℕ) : ℝ) * (m - j).factorial * (a + j).factorial) *
            ((((b + m).choose j : ℕ) : ℝ) * j.factorial * (b + m - j).factorial)) := by
        rw [show (j.factorial : ℝ) * (p - j).factorial * (q - j).factorial * (a + j).factorial =
          j.factorial * (((p - j).factorial : ℝ) * (q - j).factorial) * (a + j).factorial by ring,
          hsubR]; ring
    _ = ((m.factorial * a.factorial : ℝ) / ((a + m).factorial : ℝ)) *
          ((-1 : ℝ) ^ j * (a + m).factorial * (b + m).factorial) := by rw [hch1R, hch2R]
    _ = (-1 : ℝ) ^ j * ((m.factorial : ℝ) * (b + m).factorial * a.factorial) := by field_simp [hd2]
    _ = (-1 : ℝ) ^ j * (p.factorial * q.factorial * a.factorial) := by rw [← hprodR]

/-- Jacobi polynomial representation of the radial disk profile `legendreDiamond`: for `2 ≤ n`,
`p, q : ℕ`, `0 ≤ r`, and `θ : ℝ`, `L_{n, p, q}^⋄(r e^{i θ})` equals
`r^{|p - q|} e^{i (p - q) θ}` times `((min p q)! (n - 2)! / (min p q + (n - 2))!)` times
`P_{min p q}^{(n - 2, |p - q|)}(2 r² - 1)`. -/
theorem legendreDiamond_eq_jacobiPoly {n p q : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    legendreDiamond n p q ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((r : ℝ) ^ (Int.natAbs ((p : ℤ) - q)) : ℂ) *
        Complex.exp ((((p : ℤ) - q : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        (((min p q).factorial * (n - 2).factorial : ℝ) /
          ((min p q + (n - 2)).factorial : ℝ) : ℂ) *
        (((Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ) ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ)
          (min p q)).eval (2 * r ^ 2 - 1) : ℝ) : ℂ) := by
  let m := min p q; let a := n - 2; let b := Int.natAbs ((p : ℤ) - q)
  have hjac_eval : (Polynomial.jacobiPoly ℝ (a : ℝ) (b : ℝ) m).eval (2 * r ^ 2 - 1) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (((a + m).choose (m - j) : ℕ) : ℝ) * (((b + m).choose j : ℕ) : ℝ) *
          (r ^ 2) ^ (m - j) * (1 - r ^ 2) ^ j := by
    rw [Polynomial.jacobiPoly_def, Polynomial.eval_finsetSum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
    rw [show Ring.choose ((a : ℝ) + (m : ℝ)) (m - j) = (((a + m).choose (m - j) : ℕ) : ℝ) by
        rw [← Nat.cast_add, Ring.choose_natCast],
      show Ring.choose ((b : ℝ) + (m : ℝ)) j = (((b + m).choose j : ℕ) : ℝ) by
        rw [← Nat.cast_add, Ring.choose_natCast],
      show (2 : ℝ)⁻¹ * (2 * r ^ 2 - 1 - 1) = -(1 - r ^ 2) by ring,
      show (2 : ℝ)⁻¹ * (2 * r ^ 2 - 1 + 1) = r ^ 2 by ring, neg_pow]; ring
  rw [show Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ)
        ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ) (min p q) =
      Polynomial.jacobiPoly ℝ (a : ℝ) (b : ℝ) m from rfl, hjac_eval, legendreDiamond_def]
  push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hnorm_w : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hr]
  have hstar_w : star ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, mul_comm]
  have hpow_sum : (p - j) + (q - j) = b + 2 * (m - j) := by
    dsimp only [b, m]
    rcases le_total p q with hpq | hqp <;> [rw [min_eq_left hpq]; rw [min_eq_right hqp]] <;> omega
  have hexp_diff : (((p - j : ℕ) : ℂ) - ((q - j : ℕ) : ℂ)) = (((p : ℤ) - q : ℤ) : ℂ) := by
    have := hjm.trans (min_le_left p q); have := hjm.trans (min_le_right p q)
    rw [← Int.cast_natCast (p - j), ← Int.cast_natCast (q - j), ← Int.cast_sub]; congr 1; omega
  have hw_prod : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (p - j) *
      star ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (q - j) =
      (r : ℂ) ^ b * ((r : ℂ) ^ 2) ^ (m - j) *
        Complex.exp ((((p : ℤ) - q : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [hstar_w, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hr_pow : (r : ℂ) ^ (p - j) * (r : ℂ) ^ (q - j) =
        (r : ℂ) ^ b * ((r : ℂ) ^ 2) ^ (m - j) := by rw [← pow_add, hpow_sum, pow_add, pow_mul]
    have he_pow : Complex.exp (((p - j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp (((q - j : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) =
        Complex.exp ((((p : ℤ) - q : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, ← hexp_diff]; congr 1; ring
    calc _ = ((r : ℂ) ^ (p - j) * (r : ℂ) ^ (q - j)) *
          (Complex.exp (((p - j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (((q - j : ℕ) : ℂ) * -((θ : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hr_pow, he_pow]
  have hcoeff := congrArg (fun x : ℝ ↦ (x : ℂ)) (legendreCoeff_eq_jacobi_binom hn hjm)
  rw [hnorm_w, mul_assoc (legendreCoeff n p q j : ℂ), hw_prod, hcoeff]
  push_cast; dsimp only [m, a, b]; ring

/-- Concrete non-vacuity witness for `(n, p, q) = (2, 2, 1)`: on `ℂ²`, `legendreDiamond 2 2 1`
takes the explicit closed form `w ↦ w ^ 2 * star w - 2 * w * (1 - ‖w‖ ^ 2)`, evaluates to `0` at
`w = (√(2 / 3) : ℂ)`, and `legendreMvPoly 2 2 1` defines a nonzero element of
`biharmonicSphereSubmodule 2 2 1`. -/
theorem legendreDiamond_two_two_one_witness :
    (∀ w : ℂ, legendreDiamond 2 2 1 w =
      w ^ 2 * star w - 2 * w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) ∧
    legendreDiamond 2 2 1 ((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ) = 0 ∧
    complexSphereEval 2 (legendreMvPoly 2 2 1 le_rfl) ∈ biharmonicSphereSubmodule 2 2 1 ∧
    complexSphereEval 2 (legendreMvPoly 2 2 1 le_rfl) ≠ 0 := by
  have h0 : legendreCoeff 2 2 1 0 = 1 := legendreCoeff_zero 2 2 1
  have h1 : legendreCoeff 2 2 1 1 = -2 := by
    rw [legendreCoeff_def]; norm_num [Nat.factorial]
  have hform : ∀ w : ℂ,
      legendreDiamond 2 2 1 w = w ^ 2 * star w - 2 * w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [legendreDiamond_def, show min 2 1 = 1 by decide, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1]
    push_cast; ring
  refine ⟨hform, ?_,
    ⟨legendreMvPoly 2 2 1 le_rfl, legendreMvPoly_mem_biharmonicSubmodule le_rfl 2 1, rfl⟩, ?_⟩
  · rw [hform]
    have hsq : ‖((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ)‖ ^ 2 = 2 / 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    rw [hsq, Complex.star_def, Complex.conj_ofReal]
    have hpow : (((Real.sqrt (2 / 3 : ℝ) : ℝ) : ℂ)) ^ 2 = (2 / 3 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    rw [hpow]; push_cast; ring
  · intro hzero
    have hv := congrArg (fun f ↦ f (firstUnitSphereVec 2 le_rfl)) hzero
    simp [complexSphereEval_apply] at hv

/-- Concrete witness on the open unit disk (`w = i / 2`, `‖w‖ < 1`) showing that
`L_{2, 1, 0}^⋄(i / 2) = i / 2` has nonzero imaginary part `1 / 2 ≠ 0`, confirming that the
codomain of `L_{n, p, q}^⋄` is `ℂ` rather than `ℝ` when `p ≠ q`. -/
theorem legendreDiamond_im_ne_zero :
    ‖(Complex.I / 2 : ℂ)‖ < 1 ∧
      legendreDiamond 2 1 0 (Complex.I / 2) = Complex.I / 2 ∧
      (legendreDiamond 2 1 0 (Complex.I / 2)).im ≠ 0 := by
  have hval : legendreDiamond 2 1 0 (Complex.I / 2) = Complex.I / 2 := by
    rw [legendreDiamond_def, show min 1 0 = 0 by decide, Finset.sum_range_one, legendreCoeff_zero]
    simp
  refine ⟨by norm_num, hval, ?_⟩
  rw [hval]
  norm_num

end Papers.arxiv_2411_12579

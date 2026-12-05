module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gedeana Pantoja da Silva, Alexandre
   Casassola Gonçalves, Ferreira da Silva Rafael, "On the Calculus of the Spectrum of the
   Laplacian for functions in Lens Spaces", arXiv:2411.03525, https://arxiv.org/abs/2411.03525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.Basic
public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.SphericalBasis
public import Papers.arxiv_2411_03525.CongruenceLattice
public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Laplacian Eigenspace Dimensions on Lens Spaces

This module formalizes Equation (1) (`\label{dim-auto-esp}`, lines 63–66) of Gedeana Pantoja da
Silva, Alexandre Casassola Gonçalves, and Ferreira da Silva Rafael, *"On the Calculus of the
spectrum of the Laplacian for functions in Lens Spaces"* (`arXiv:2411.03525`, 2025-03-12 revision),
under standard Lean axioms.

Given a modulus `p : ℕ` (`[NeZero p]`), ambient complex dimension `m : ℕ` (`2 ≤ m`, so the lens
space $L(p; q_1, \dots, q_m) = S^{2m-1} / \Gamma$ has real dimension $n = 2m - 1$), and coprime
weights `q : Fin m → ℕ` (`∀ r, Nat.Coprime (q r) p`), the cyclic lens group
$\Gamma \cong \mathbb{Z}/p$ acts on $\mathbb{C}^m$ via `TauCeti.lensRotation` and by algebra
automorphisms `lensPolyAlgEquiv` on `MvPolynomial (Fin m ⊕ Fin m) ℂ`. The $\Gamma$-invariant
bigraded spherical harmonics `invariantBiharmonicSphereSubmodule` descend to
$L(p; q_1, \dots, q_m)$ via `TauCeti.LensSpace.lift` and span the eigenspace of the
Laplace–Beltrami operator $\Delta_L^0$ for the eigenvalue $\lambda_i = i(i + 2m - 2)$ with dimension
`dimLensSpaceEigenspace p q hq i`.

Using the monomial basis of $\Gamma$-invariant $(j, k)$-bihomogeneous polynomials indexed by
`invariantBidegreeMonomials` and the $\Gamma$-invariant Fischer decomposition
$B_{j+1,k+1}^\Gamma = H_{j+1,k+1}^\Gamma \oplus \|z\|^2 B_{j,k}^\Gamma$, we prove Equation (1):
$$\dim E_{\lambda_i}(\Delta_L^0) = \sum_{s=0}^{\lfloor i/2 \rfloor}
  \binom{s + m - 2}{m - 2} N_{\mathcal{L}}(i - 2s).$$

## Main declarations

- `Papers.arxiv_2411_03525.lensUnitWeights`, `Papers.arxiv_2411_03525.lensSpaceOfWeights`,
  `Papers.arxiv_2411_03525.descendToLensSpace`: unit weights `(ZMod p)ˣ` from coprime integers,
  the canonical quotient `TauCeti.LensSpace p`, and descent of $\Gamma$-invariant continuous sphere
  functions via `TauCeti.LensSpace.lift`.
- `Papers.arxiv_2411_03525.lensPolyAlgEquiv`: the $\Gamma$-action by `ℂ`-algebra automorphisms
  on `MvPolynomial (Fin m ⊕ Fin m) ℂ` intertwining `MvPolynomial.evalComplexConj` with
  `TauCeti.lensRotation`, preserving `MvPolynomial.normSqPoly`, and commuting with
  `MvPolynomial.complexLaplacian`.
- `Papers.arxiv_2411_03525.invariantBihomogeneousSubmodule`,
  `Papers.arxiv_2411_03525.invariantBiharmonicSubmodule`,
  `Papers.arxiv_2411_03525.invariantBiharmonicSphereSubmodule`: $\Gamma$-invariant bihomogeneous
  polynomials, $\Gamma$-invariant biharmonic polynomials, and $\Gamma$-invariant spherical
  harmonics on $S^{2m-1}$.
- `Papers.arxiv_2411_03525.invariantBidegreeMonomials`,
  `Papers.arxiv_2411_03525.finrank_invariantBihomogeneousSubmodule`: monomial basis and dimension
  of $B_{j,k}^\Gamma$.
- `Papers.arxiv_2411_03525.dimLensSpaceEigenspace`,
  `Papers.arxiv_2411_03525.dim_lensSpaceEigenspace_eq`: the eigenspace dimension of $\Delta_L^0$
  for $\lambda_i = i(i + 2m - 2)$ and Equation (1).

## Source correspondence

- Source file: `article-Gede-v5_4-3-2025.tex` (Section 1, lines
  63–66, recalling Lauret–Miatello–Rossetti 2016, p. 1055).
- Lens space $L(p; q_1, \dots, q_m) = S^{2m-1} / \Gamma$: `lensUnitWeights`,
  `lensSpaceOfWeights`, `descendToLensSpace`.
- Eigenspace multiplicity formula (`\label{dim-auto-esp}`, Eq. (1)): `dimLensSpaceEigenspace`,
  `dim_lensSpaceEigenspace_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set
open scoped BigOperators

namespace Papers.arxiv_2411_03525

/-! ### Lens space weights and geometric quotient `TauCeti.LensSpace` -/

section LensSpaceSetup

/-- Unit weights `Fin m → (ZMod p)ˣ` associated to integers `q : Fin m → ℕ` coprime to `p`. -/
def lensUnitWeights (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) : Fin m → (ZMod p)ˣ :=
  fun r ↦ ZMod.unitOfCoprime (q r) (hq r)

/-- Definitional unfolding of `lensUnitWeights`. -/
theorem lensUnitWeights_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) :
    lensUnitWeights p q hq = fun r ↦ ZMod.unitOfCoprime (q r) (hq r) := rfl

@[simp, grind =]
theorem lensUnitWeights_apply (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (r : Fin m) :
    lensUnitWeights p q hq r = ZMod.unitOfCoprime (q r) (hq r) := rfl

@[simp, grind =]
theorem coe_lensUnitWeights_apply (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (r : Fin m) :
    ((lensUnitWeights p q hq r : (ZMod p)ˣ) : ZMod p) = (q r : ZMod p) :=
  ZMod.coe_unitOfCoprime (q r) (hq r)

/-- Index equivalence `Fin ((m - 1) + 1) ≃ Fin m` for `2 ≤ m`. -/
def lensIndexEquiv {m : ℕ} (hm : 2 ≤ m) : Fin ((m - 1) + 1) ≃ Fin m :=
  finCongr (Nat.sub_add_cancel (by omega))

/-- Reindexed unit weights `Fin ((m - 1) + 1) → (ZMod p)ˣ` matching `TauCeti.LensSpace p`. -/
def lensUnitWeightsSucc (p : ℕ) {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) : Fin ((m - 1) + 1) → (ZMod p)ˣ :=
  fun r ↦ lensUnitWeights p q hq (lensIndexEquiv hm r)

/-- The canonical lens space $L(p; q_1, \dots, q_m) = S^{2m-1} / \Gamma$ in `TauCeti`. -/
abbrev lensSpaceOfWeights (p : ℕ) [NeZero p] {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) : Type :=
  TauCeti.LensSpace p (lensUnitWeightsSucc p hm q hq)

/-- Homeomorphism between the unit sphere in `ℂ^{(m-1)+1}` and the unit sphere in `ℂ^m`. -/
noncomputable def lensSphereHomeomorph {m : ℕ} (hm : 2 ≤ m) :
    sphere (0 : EuclideanSpace ℂ (Fin ((m - 1) + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℂ (Fin m)) 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (lensIndexEquiv hm)).unitSphereIsometryEquiv.toHomeomorph

@[simp]
theorem coe_lensSphereHomeomorph_apply {m : ℕ} (hm : 2 ≤ m)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin ((m - 1) + 1))) 1) (r : Fin ((m - 1) + 1)) :
    (lensSphereHomeomorph hm ζ : EuclideanSpace ℂ (Fin m)) (lensIndexEquiv hm r) =
      (ζ : EuclideanSpace ℂ (Fin ((m - 1) + 1))) r := by
  simp [lensSphereHomeomorph, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- `lensSphereHomeomorph` intertwines the lens rotations on `ℂ^{(m-1)+1}` and `ℂ^m`. -/
theorem lensSphereHomeomorph_lensRotation_smul (p : ℕ) [NeZero p] {m : ℕ} (hm : 2 ≤ m)
    (q : Fin m → ℕ) (hq : ∀ r : Fin m, Nat.Coprime (q r) p)
    (a : Multiplicative (ZMod p)) (ζ : sphere (0 : EuclideanSpace ℂ (Fin ((m - 1) + 1))) 1) :
    lensSphereHomeomorph hm (TauCeti.lensRotation p (lensUnitWeightsSucc p hm q hq) a • ζ) =
      TauCeti.lensRotation p (lensUnitWeights p q hq) a • lensSphereHomeomorph hm ζ := by
  ext i
  obtain ⟨r, rfl⟩ := (lensIndexEquiv hm).surjective i
  simp [TauCeti.lensRotation_apply, lensUnitWeightsSucc]

/-- Any continuous function on `S^{2m-1}` invariant under `TauCeti.lensRotation` descends to
`lensSpaceOfWeights p hm q hq` via `TauCeti.LensSpace.lift`. -/
noncomputable def descendToLensSpace (p : ℕ) [NeZero p] {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p)
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ))
    (hf : ∀ (a : Multiplicative (ZMod p)) (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1),
      f (TauCeti.lensRotation p (lensUnitWeights p q hq) a • ζ) = f ζ) :
    lensSpaceOfWeights p hm q hq → ℂ :=
  TauCeti.LensSpace.lift p (lensUnitWeightsSucc p hm q hq)
    (fun ζ ↦ f (lensSphereHomeomorph hm ζ))
    (fun a ζ ↦ by
      rw [lensSphereHomeomorph_lensRotation_smul p hm q hq a ζ, hf])

@[simp]
theorem descendToLensSpace_mk (p : ℕ) [NeZero p] {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p)
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ))
    (hf : ∀ (a : Multiplicative (ZMod p)) (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1),
      f (TauCeti.lensRotation p (lensUnitWeights p q hq) a • ζ) = f ζ)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin ((m - 1) + 1))) 1) :
    descendToLensSpace p hm q hq f hf
      (TauCeti.LensSpace.mk p (lensUnitWeightsSucc p hm q hq) ζ) =
        f (lensSphereHomeomorph hm ζ) :=
  TauCeti.LensSpace.lift_mk p (lensUnitWeightsSucc p hm q hq) _ _ ζ

theorem continuous_descendToLensSpace (p : ℕ) [NeZero p] {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p)
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ))
    (hf : ∀ (a : Multiplicative (ZMod p)) (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1),
      f (TauCeti.lensRotation p (lensUnitWeights p q hq) a • ζ) = f ζ) :
    Continuous (descendToLensSpace p hm q hq f hf) := by
  refine (TauCeti.LensSpace.isOpenQuotientMap_mk p (lensUnitWeightsSucc p hm q hq)).isQuotientMap
    |>.continuous_iff.mpr ?_
  have hcomp :
      descendToLensSpace p hm q hq f hf ∘
        TauCeti.LensSpace.mk p (lensUnitWeightsSucc p hm q hq) =
      fun ζ ↦ f (lensSphereHomeomorph hm ζ) :=
    funext fun ζ ↦ descendToLensSpace_mk p hm q hq f hf ζ
  rw [hcomp]
  exact f.continuous.comp (lensSphereHomeomorph hm).continuous

end LensSpaceSetup

/-! ### Lens group action on `MvPolynomial (Fin m ⊕ Fin m) ℂ` -/

section PolynomialAction

open MvPolynomial

private lemma circle_coe_mul_star (u : Circle) : (u : ℂ) * star (u : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj]
  exact_mod_cast Circle.normSq_coe u

private lemma circle_star_mul_coe (u : Circle) : star (u : ℂ) * (u : ℂ) = 1 := by
  rw [mul_comm, circle_coe_mul_star]

private lemma C_circle_mul {σ : Type*} (u v : Circle) :
    (C ((u * v : Circle) : ℂ) : MvPolynomial σ ℂ) = C (u : ℂ) * C (v : ℂ) := by
  rw [Circle.coe_mul, map_mul]

private lemma C_mul_C_eq_one {σ : Type*} {u v : ℂ} (h : u * v = 1) :
    (C u : MvPolynomial σ ℂ) * C v = 1 := by
  rw [← map_mul, h, map_one]

private lemma circle_coe_neg_eq_star {p : ℕ} [NeZero p] (w : ZMod p) :
    (ZMod.toCircle (-w) : ℂ) = star (ZMod.toCircle w : ℂ) := by
  apply mul_right_cancel₀ (Circle.coe_ne_zero (ZMod.toCircle w))
  rw [circle_star_mul_coe, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, Circle.coe_one]

private lemma C_circle_mul_C_circle {σ : Type*} (z₁ z₂ : Circle) :
    (C (z₁ : ℂ) : MvPolynomial σ ℂ) * C (z₂ : ℂ) = C ((z₁ * z₂ : Circle) : ℂ) := by
  rw [← map_mul C, Circle.coe_mul]

private lemma C_star_circle_mul_C_star_circle {σ : Type*} (z₁ z₂ : Circle) :
    (C (star (z₁ : ℂ)) : MvPolynomial σ ℂ) * C (star (z₂ : ℂ)) =
      C (star ((z₁ * z₂ : Circle) : ℂ)) := by
  rw [← map_mul C, Circle.coe_mul, star_mul', mul_comm]

/-- The lens group action of `a : Multiplicative (ZMod p)` on `MvPolynomial (Fin m ⊕ Fin m) ℂ`
by `ℂ`-algebra automorphisms, scaling `X (Sum.inl r)` by `e^{2πi ℓ_r a / p}` and
`X (Sum.inr r)` by `e^{-2πi ℓ_r a / p}`. -/
noncomputable def lensPolyAlgEquiv (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p)) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  let φ : Multiplicative (ZMod p) →
      MvPolynomial (Fin m ⊕ Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
    fun b ↦ aeval (Sum.elim
      (fun r ↦ C (ZMod.toCircle ((ℓ r : ZMod p) * b.toAdd) : ℂ) * X (Sum.inl r))
      (fun r ↦ C (star (ZMod.toCircle ((ℓ r : ZMod p) * b.toAdd) : ℂ)) * X (Sum.inr r)))
  have hcomp : ∀ b : Multiplicative (ZMod p), (φ b⁻¹).comp (φ b) = AlgHom.id ℂ _ := by
    intro b
    refine MvPolynomial.algHom_ext fun s ↦ ?_
    have h0 : ∀ r : Fin m,
        ZMod.toCircle ((ℓ r : ZMod p) * b.toAdd) *
          ZMod.toCircle (-((ℓ r : ZMod p) * b.toAdd)) = 1 := fun r ↦ by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    cases s with
    | inl r =>
      simp only [AlgHom.coe_comp, Function.comp_apply, φ, aeval_X, Sum.elim_inl, map_mul,
        aeval_C, MvPolynomial.algebraMap_eq, toAdd_inv, mul_neg]
      rw [← mul_assoc, C_circle_mul_C_circle, h0 r, Circle.coe_one, map_one, one_mul]
      rfl
    | inr r =>
      simp only [AlgHom.coe_comp, Function.comp_apply, φ, aeval_X, Sum.elim_inr, map_mul,
        aeval_C, MvPolynomial.algebraMap_eq, toAdd_inv, mul_neg]
      rw [← mul_assoc, C_star_circle_mul_C_star_circle, h0 r, Circle.coe_one, star_one, map_one,
        one_mul]
      rfl
  { toFun := φ a
    invFun := φ a⁻¹
    left_inv := fun P ↦ AlgHom.congr_fun (hcomp a) P
    right_inv := fun P ↦ by
      have h := AlgHom.congr_fun (hcomp a⁻¹) P
      simpa only [inv_inv, AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply] using h
    map_mul' := map_mul (φ a)
    map_add' := map_add (φ a)
    commutes' := (φ a).commutes }

@[simp, grind =]
theorem lensPolyAlgEquiv_X_inl (p : ℕ) [NeZero p] {m : ℕ} (ℓ : Fin m → (ZMod p)ˣ)
    (a : Multiplicative (ZMod p)) (r : Fin m) :
    lensPolyAlgEquiv p ℓ a (X (Sum.inl r)) =
      C (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ) * X (Sum.inl r) := by
  simp [lensPolyAlgEquiv]

@[simp, grind =]
theorem lensPolyAlgEquiv_X_inr (p : ℕ) [NeZero p] {m : ℕ} (ℓ : Fin m → (ZMod p)ˣ)
    (a : Multiplicative (ZMod p)) (r : Fin m) :
    lensPolyAlgEquiv p ℓ a (X (Sum.inr r)) =
      C (star (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ)) * X (Sum.inr r) := by
  simp [lensPolyAlgEquiv]

@[simp]
theorem lensPolyAlgEquiv_one (p : ℕ) [NeZero p] {m : ℕ} (ℓ : Fin m → (ZMod p)ˣ) :
    lensPolyAlgEquiv p ℓ 1 = AlgEquiv.refl := by
  refine AlgEquiv.ext fun P ↦ ?_
  change (lensPolyAlgEquiv p ℓ 1).toAlgHom P = AlgHom.id ℂ _ P
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun s ↦ ?_) P
  cases s with
  | inl r => simp
  | inr r => simp

private lemma circle_coe_toCircle_mul_toAdd (p : ℕ) [NeZero p] (x : ZMod p)
    (a b : Multiplicative (ZMod p)) :
    (ZMod.toCircle (x * (a * b).toAdd) : ℂ) =
      (ZMod.toCircle (x * a.toAdd) : ℂ) * (ZMod.toCircle (x * b.toAdd) : ℂ) := by
  rw [toAdd_mul, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem lensPolyAlgEquiv_mul (p : ℕ) [NeZero p] {m : ℕ} (ℓ : Fin m → (ZMod p)ˣ)
    (a b : Multiplicative (ZMod p)) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    lensPolyAlgEquiv p ℓ (a * b) P = lensPolyAlgEquiv p ℓ a (lensPolyAlgEquiv p ℓ b P) := by
  have hC : ∀ u : ℂ, lensPolyAlgEquiv p ℓ a (C u) = C u :=
    fun u ↦ (lensPolyAlgEquiv p ℓ a).commutes u
  refine @MvPolynomial.induction_on ℂ (Fin m ⊕ Fin m) _
    (fun Q ↦ lensPolyAlgEquiv p ℓ (a * b) Q = lensPolyAlgEquiv p ℓ a (lensPolyAlgEquiv p ℓ b Q))
    P (fun c ↦ by
      change (lensPolyAlgEquiv p ℓ (a * b)) (algebraMap ℂ _ c) =
        (lensPolyAlgEquiv p ℓ a) ((lensPolyAlgEquiv p ℓ b) (algebraMap ℂ _ c))
      rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes])
    (fun A B hA hB ↦ by simp [hA, hB]) (fun A s hA ↦ ?_)
  rw [map_mul, map_mul, map_mul, hA]
  congr 1
  cases s with
  | inl r =>
    simp only [lensPolyAlgEquiv_X_inl, map_mul, hC]
    rw [circle_coe_toCircle_mul_toAdd, map_mul C]
    ring
  | inr r =>
    simp only [lensPolyAlgEquiv_X_inr, map_mul, hC]
    rw [circle_coe_toCircle_mul_toAdd, star_mul', map_mul C]
    ring

/-- Evaluation of `lensPolyAlgEquiv p ℓ a P` at `(ζ, conj ζ)` equals evaluation of `P` at the
rotated vector `TauCeti.lensRotation p ℓ a ζ`. -/
theorem evalComplexConj_lensPolyAlgEquiv (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p))
    (ζ : EuclideanSpace ℂ (Fin m)) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    evalComplexConj ζ (lensPolyAlgEquiv p ℓ a P) =
      evalComplexConj (TauCeti.lensRotation p ℓ a ζ) P := by
  refine @MvPolynomial.induction_on ℂ (Fin m ⊕ Fin m) _
    (fun Q ↦ evalComplexConj ζ (lensPolyAlgEquiv p ℓ a Q) =
      evalComplexConj (TauCeti.lensRotation p ℓ a ζ) Q)
    P (fun c ↦ ?_) (fun A B hA hB ↦ by simp [hA, hB]) (fun A s hA ↦ ?_)
  · have hC : lensPolyAlgEquiv p ℓ a (C c) = C c := AlgEquiv.commutes _ c
    rw [hC]
    simp
  · simp only [map_mul, hA]
    congr 1
    cases s with
    | inl r =>
      simp [TauCeti.lensRotation_apply]
    | inr r =>
      simp [TauCeti.lensRotation_apply, star_mul']

/-- Spherical restriction intertwines `lensPolyAlgEquiv` with precomposition by
`TauCeti.lensRotation`. -/
theorem complexSphereEval_lensPolyAlgEquiv (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p))
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    complexSphereEval m (lensPolyAlgEquiv p ℓ a P) ζ =
      complexSphereEval m P (TauCeti.lensRotation p ℓ a • ζ) := by
  simp [complexSphereEval_apply, evalComplexConj_lensPolyAlgEquiv]

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, Circle.coe_mul, ih]

private lemma toCircle_sum_eq_prod {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod p) :
    ZMod.toCircle (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.toCircle (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma toCircle_monomial_weight (p : ℕ) [NeZero p] {m : ℕ} (ℓ : Fin m → (ZMod p)ˣ)
    (a : Multiplicative (ZMod p)) (s : (Fin m ⊕ Fin m) →₀ ℕ) :
    (∏ r : Fin m, (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ) ^ s (Sum.inl r) *
        (star (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ)) ^ s (Sum.inr r)) =
      (ZMod.toCircle
        ((∑ r : Fin m, (((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ) : ZMod p) * (ℓ r : ZMod p))) *
          a.toAdd) : ℂ) := by
  have hterm : ∀ r : Fin m,
      (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ) ^ s (Sum.inl r) *
          (star (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ)) ^ s (Sum.inr r) =
        (ZMod.toCircle ((((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ) : ZMod p) * (ℓ r : ZMod p)) *
          a.toAdd) : ℂ) := by
    intro r
    set w : ZMod p := (ℓ r : ZMod p) * a.toAdd
    rw [← circle_coe_neg_eq_star w, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul,
      ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 2
    simp only [nsmul_eq_mul, w]
    push_cast
    ring
  simp_rw [hterm, ← circle_coe_prod, ← toCircle_sum_eq_prod]
  congr 2
  rw [Finset.sum_mul]

/-- Action of `lensPolyAlgEquiv p ℓ a` on a general monomial `monomial s c`. -/
theorem lensPolyAlgEquiv_monomial_general (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p))
    (s : (Fin m ⊕ Fin m) →₀ ℕ) (c : ℂ) :
    lensPolyAlgEquiv p ℓ a (monomial s c) =
      C (ZMod.toCircle
        ((∑ r : Fin m, (((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ) : ZMod p) * (ℓ r : ZMod p))) *
          a.toAdd) : ℂ) * monomial s c := by
  have hCc : lensPolyAlgEquiv p ℓ a (C c) = C c := AlgEquiv.commutes _ c
  rw [monomial_eq, map_mul, hCc, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_sum_type, map_mul, map_prod (lensPolyAlgEquiv p ℓ a),
    map_prod (lensPolyAlgEquiv p ℓ a)]
  simp_rw [map_pow, lensPolyAlgEquiv_X_inl, lensPolyAlgEquiv_X_inr, mul_pow, ← map_pow,
    Finset.prod_mul_distrib]
  rw [← map_prod C, ← map_prod C, ← mul_assoc _ _ (∏ r, X (Sum.inr r) ^ s (Sum.inr r)),
    mul_right_comm _ (∏ r, X (Sum.inl r) ^ s (Sum.inl r)), ← map_mul C,
    ← Finset.prod_mul_distrib, toCircle_monomial_weight, mul_assoc, mul_left_comm (C c)]

/-- Action of `lensPolyAlgEquiv p (lensUnitWeights p q hq) a` on `monomial s c`. -/
theorem lensPolyAlgEquiv_monomial (p : ℕ) [NeZero p] {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (a : Multiplicative (ZMod p))
    (s : (Fin m ⊕ Fin m) →₀ ℕ) (c : ℂ) :
    lensPolyAlgEquiv p (lensUnitWeights p q hq) a (monomial s c) =
      C (ZMod.toCircle
        (((∑ r : Fin m, ((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) * (q r : ℤ)) : ZMod p) *
          a.toAdd) : ℂ) * monomial s c := by
  have hsum :
      (∑ r : Fin m,
        (((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ) : ZMod p) *
          ((lensUnitWeights p q hq r : (ZMod p)ˣ) : ZMod p))) =
      ((∑ r : Fin m, ((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) * (q r : ℤ)) : ZMod p) := by
    push_cast
    simp
  rw [lensPolyAlgEquiv_monomial_general, hsum]

/-- The Hermitian norm-squared polynomial `normSqPoly m = ∑ r, z_r w_r` is invariant under
`lensPolyAlgEquiv`. -/
@[simp]
theorem lensPolyAlgEquiv_normSqPoly (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p)) :
    lensPolyAlgEquiv p ℓ a (normSqPoly m) = normSqPoly m := by
  rw [normSqPoly_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, lensPolyAlgEquiv_X_inl, lensPolyAlgEquiv_X_inr]
  calc
    (C (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ) * X (Sum.inl r)) *
        (C (star (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ)) * X (Sum.inr r))
      = C ((ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ) *
          star (ZMod.toCircle ((ℓ r : ZMod p) * a.toAdd) : ℂ)) *
          (X (Sum.inl r) * X (Sum.inr r)) := by
        rw [map_mul C]
        ring
    _ = X (Sum.inl r) * X (Sum.inr r) := by
        rw [circle_coe_mul_star, map_one, one_mul]

/-- The complex Laplacian `Δ_ℂ` commutes with `lensPolyAlgEquiv`. -/
theorem complexLaplacian_lensPolyAlgEquiv (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p))
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) :
    complexLaplacian m (lensPolyAlgEquiv p ℓ a P) =
      lensPolyAlgEquiv p ℓ a (complexLaplacian m P) := by
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [lensPolyAlgEquiv_monomial_general, C_mul', map_smul, complexLaplacian_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [pderiv_monomial, pderiv_monomial, lensPolyAlgEquiv_monomial_general]
  set s' : (Fin m ⊕ Fin m) →₀ ℕ :=
    s - Finsupp.single (Sum.inr r) (1 : ℕ) - Finsupp.single (Sum.inl r) (1 : ℕ)
  by_cases h0 : s (Sum.inr r) = 0 ∨ s (Sum.inl r) = 0
  · rcases h0 with hr | hl
    · simp [hr]
    · have hl' : (s - Finsupp.single (Sum.inr r) (1 : ℕ) : (Fin m ⊕ Fin m) →₀ ℕ) (Sum.inl r) = 0 :=
        by simp [Finsupp.tsub_apply, hl]
      simp [hl']
  · push Not at h0
    obtain ⟨hr_ne, hl_ne⟩ := h0
    have hdiff : ∀ t : Fin m,
        (((s' (Sum.inl t) : ℤ) - (s' (Sum.inr t) : ℤ)) : ZMod p) =
          (((s (Sum.inl t) : ℤ) - (s (Sum.inr t) : ℤ)) : ZMod p) := by
      intro t
      by_cases htr : t = r
      · subst htr
        have hs1 : s' (Sum.inl t) + 1 = s (Sum.inl t) := by
          simp [s', Finsupp.tsub_apply]
          omega
        have hs2 : s' (Sum.inr t) + 1 = s (Sum.inr t) := by
          simp [s', Finsupp.tsub_apply]
          omega
        have hdiff_int : (s' (Sum.inl t) : ℤ) - (s' (Sum.inr t) : ℤ) =
            (s (Sum.inl t) : ℤ) - (s (Sum.inr t) : ℤ) := by
          zify at hs1 hs2
          linarith
        simpa only [Int.cast_sub] using congrArg (Int.cast : ℤ → ZMod p) hdiff_int
      · simp [s', Finsupp.tsub_apply, htr]
    have hα' : (ZMod.toCircle
        ((∑ t : Fin m, (((s' (Sum.inl t) : ℤ) - (s' (Sum.inr t) : ℤ) : ZMod p) * (ℓ t : ZMod p))) *
          a.toAdd) : ℂ) =
        (ZMod.toCircle
          ((∑ t : Fin m, (((s (Sum.inl t) : ℤ) - (s (Sum.inr t) : ℤ) : ZMod p) * (ℓ t : ZMod p))) *
            a.toAdd) : ℂ) := by
      simp only [hdiff]
    rw [hα', C_mul']

/-- `lensPolyAlgEquiv` preserves `(j, k)`-bihomogeneity. -/
theorem isBihomogeneous_lensPolyAlgEquiv (p : ℕ) [NeZero p] {m j k : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p))
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : IsBihomogeneous j k P) :
    IsBihomogeneous j k (lensPolyAlgEquiv p ℓ a P) := by
  intro s hs
  rw [P.as_sum, map_sum] at hs
  obtain ⟨t, ht, hs_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  rw [lensPolyAlgEquiv_monomial_general, C_mul', smul_monomial] at hs_supp
  have hst : s = t := Finset.mem_singleton.mp (Finset.mem_of_subset support_monomial_subset hs_supp)
  subst hst
  exact hP s ht

end PolynomialAction

/-! ### $\Gamma$-invariant bihomogeneous and biharmonic submodules -/

section InvariantSubmodules

open MvPolynomial

/-- The submodule of $\Gamma$-invariant `(j, k)`-bihomogeneous polynomials. -/
def invariantBihomogeneousSubmodule (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (j k : ℕ) :
    Submodule ℂ (bihomogeneousSubmodule m j k) where
  carrier := {P | ∀ a : Multiplicative (ZMod p),
    lensPolyAlgEquiv p ℓ a (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) = P}
  zero_mem' a := by simp
  add_mem' hP hQ a := by simp [hP a, hQ a]
  smul_mem' c P hP a := by simp [hP a]

@[simp, grind =]
theorem mem_invariantBihomogeneousSubmodule_iff (p : ℕ) [NeZero p] {m j k : ℕ}
    {ℓ : Fin m → (ZMod p)ˣ} {P : bihomogeneousSubmodule m j k} :
    P ∈ invariantBihomogeneousSubmodule p ℓ j k ↔
      ∀ a : Multiplicative (ZMod p),
        lensPolyAlgEquiv p ℓ a (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) = P :=
  Iff.rfl

/-- The submodule of $\Gamma$-invariant `(j, k)`-biharmonic polynomials. -/
def invariantBiharmonicSubmodule (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (j k : ℕ) :
    Submodule ℂ (biharmonicSubmodule m j k) where
  carrier := {P | ∀ a : Multiplicative (ZMod p),
    lensPolyAlgEquiv p ℓ a (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) = P}
  zero_mem' a := by simp
  add_mem' hP hQ a := by simp [hP a, hQ a]
  smul_mem' c P hP a := by simp [hP a]

@[simp, grind =]
theorem mem_invariantBiharmonicSubmodule_iff (p : ℕ) [NeZero p] {m j k : ℕ}
    {ℓ : Fin m → (ZMod p)ˣ} {P : biharmonicSubmodule m j k} :
    P ∈ invariantBiharmonicSubmodule p ℓ j k ↔
      ∀ a : Multiplicative (ZMod p),
        lensPolyAlgEquiv p ℓ a (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) = P :=
  Iff.rfl

/-- The submodule of $\Gamma$-invariant `(j, k)`-spherical harmonics on `S^{2m-1}`. -/
def invariantBiharmonicSphereSubmodule (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (j k : ℕ) :
    Submodule ℂ (biharmonicSphereSubmodule m j k) where
  carrier := {f | ∀ (a : Multiplicative (ZMod p))
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1),
      (f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ)) (TauCeti.lensRotation p ℓ a • ζ) =
        (f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ)) ζ}
  zero_mem' _ _ := rfl
  add_mem' hf hg a ζ := by simp [hf a ζ, hg a ζ]
  smul_mem' c f hf a ζ := by simp [hf a ζ]

@[simp, grind =]
theorem mem_invariantBiharmonicSphereSubmodule_iff (p : ℕ) [NeZero p] {m j k : ℕ}
    {ℓ : Fin m → (ZMod p)ˣ} {f : biharmonicSphereSubmodule m j k} :
    f ∈ invariantBiharmonicSphereSubmodule p ℓ j k ↔
      ∀ (a : Multiplicative (ZMod p)) (ζ : sphere (0 : EuclideanSpace ℂ (Fin m)) 1),
        (f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ)) (TauCeti.lensRotation p ℓ a • ζ) =
          (f : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ)) ζ :=
  Iff.rfl

private lemma lensPolyAlgEquiv_mem_biharmonicSubmodule (p : ℕ) [NeZero p] {m j k : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (a : Multiplicative (ZMod p))
    {P : MvPolynomial (Fin m ⊕ Fin m) ℂ} (hP : P ∈ biharmonicSubmodule m j k) :
    lensPolyAlgEquiv p ℓ a P ∈ biharmonicSubmodule m j k := by
  rw [mem_biharmonicSubmodule_iff] at hP ⊢
  exact ⟨isBihomogeneous_lensPolyAlgEquiv p ℓ a hP.1,
    by rw [complexLaplacian_lensPolyAlgEquiv, hP.2, map_zero]⟩

/-- Canonical `ℂ`-linear isomorphism between $\Gamma$-invariant `(j, k)`-biharmonic polynomials
and $\Gamma$-invariant `(j, k)`-spherical harmonics on `S^{2m-1}` (`m ≥ 1`). -/
noncomputable def invariantBiharmonicEquivSphere (p : ℕ) [NeZero p] {m : ℕ} [NeZero m]
    (ℓ : Fin m → (ZMod p)ˣ) (j k : ℕ) :
    invariantBiharmonicSubmodule p ℓ j k ≃ₗ[ℂ] invariantBiharmonicSphereSubmodule p ℓ j k :=
  let toLin :
      invariantBiharmonicSubmodule p ℓ j k →ₗ[ℂ] invariantBiharmonicSphereSubmodule p ℓ j k :=
    { toFun := fun P ↦
        ⟨⟨complexSphereEval m (P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ),
            Submodule.mem_map_of_mem P.1.2⟩,
          fun a ζ ↦ by
            rw [← complexSphereEval_lensPolyAlgEquiv, P.2 a]⟩
      map_add' := fun P Q ↦ by
        apply Subtype.ext
        apply Subtype.ext
        simp
      map_smul' := fun c P ↦ by
        apply Subtype.ext
        apply Subtype.ext
        simp }
  LinearEquiv.ofBijective toLin
    ⟨fun P Q hPQ ↦ by
      have h0 : complexSphereEval m ((P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ) - Q.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg (fun f : invariantBiharmonicSphereSubmodule p ℓ j k ↦
          (f.1 : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ))) hPQ
      have hhom : ((P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ) - Q.1).IsHomogeneous (j + k) :=
        (mem_biharmonicSubmodule_iff.mp (P.1 - Q.1).2).1.isHomogeneous
      exact Subtype.ext (Subtype.ext (sub_eq_zero.mp
        (hhom.eq_zero_of_complexSphereEval_eq_zero h0))),
    fun f ↦ by
      obtain ⟨P, hP, hPf⟩ := Submodule.mem_map.mp f.1.2
      change complexSphereEval m P = (f.1 : C(sphere (0 : EuclideanSpace ℂ (Fin m)) 1, ℂ)) at hPf
      have hPinv : ∀ a : Multiplicative (ZMod p), lensPolyAlgEquiv p ℓ a P = P := by
        intro a
        have hdiff_mem : lensPolyAlgEquiv p ℓ a P - P ∈ biharmonicSubmodule m j k :=
          (biharmonicSubmodule m j k).sub_mem (lensPolyAlgEquiv_mem_biharmonicSubmodule p ℓ a hP) hP
        have hdiff_zero : complexSphereEval m (lensPolyAlgEquiv p ℓ a P - P) = 0 := by
          rw [map_sub, sub_eq_zero]
          ext ζ
          rw [complexSphereEval_lensPolyAlgEquiv, hPf]
          exact f.2 a ζ
        exact sub_eq_zero.mp ((mem_biharmonicSubmodule_iff.mp hdiff_mem).1.isHomogeneous
          |>.eq_zero_of_complexSphereEval_eq_zero hdiff_zero)
      refine ⟨⟨⟨P, hP⟩, hPinv⟩, Subtype.ext (Subtype.ext hPf)⟩⟩

/-- Dimension equality between $\Gamma$-invariant spherical harmonics and $\Gamma$-invariant
biharmonic polynomials (`m ≥ 1`). -/
theorem finrank_invariantBiharmonicSphereSubmodule (p : ℕ) [NeZero p] {m : ℕ} [NeZero m]
    (ℓ : Fin m → (ZMod p)ˣ) (j k : ℕ) :
    Module.finrank ℂ (invariantBiharmonicSphereSubmodule p ℓ j k) =
      Module.finrank ℂ (invariantBiharmonicSubmodule p ℓ j k) :=
  (invariantBiharmonicEquivSphere p ℓ j k).finrank_eq.symm

/-- `ℂ`-linear isomorphism identifying `invariantBiharmonicSubmodule p ℓ 0 k` with
`invariantBihomogeneousSubmodule p ℓ 0 k`. -/
noncomputable def invariantBiharmonicEquivBihomogeneousZeroLeft (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (k : ℕ) :
    invariantBiharmonicSubmodule p ℓ 0 k ≃ₗ[ℂ] invariantBihomogeneousSubmodule p ℓ 0 k where
  toFun P := ⟨⟨P.1.1, by rw [← biharmonicSubmodule_zero_left]; exact P.1.2⟩, P.2⟩
  invFun P := ⟨⟨P.1.1, by rw [biharmonicSubmodule_zero_left]; exact P.1.2⟩, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ℂ`-linear isomorphism identifying `invariantBiharmonicSubmodule p ℓ j 0` with
`invariantBihomogeneousSubmodule p ℓ j 0`. -/
noncomputable def invariantBiharmonicEquivBihomogeneousZeroRight (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (j : ℕ) :
    invariantBiharmonicSubmodule p ℓ j 0 ≃ₗ[ℂ] invariantBihomogeneousSubmodule p ℓ j 0 where
  toFun P := ⟨⟨P.1.1, by rw [← biharmonicSubmodule_zero_right]; exact P.1.2⟩, P.2⟩
  invFun P := ⟨⟨P.1.1, by rw [biharmonicSubmodule_zero_right]; exact P.1.2⟩, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_invariantBiharmonicSubmodule_zero_left (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (k : ℕ) :
    Module.finrank ℂ (invariantBiharmonicSubmodule p ℓ 0 k) =
      Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ 0 k) :=
  (invariantBiharmonicEquivBihomogeneousZeroLeft p ℓ k).finrank_eq

theorem finrank_invariantBiharmonicSubmodule_zero_right (p : ℕ) [NeZero p] {m : ℕ}
    (ℓ : Fin m → (ZMod p)ˣ) (j : ℕ) :
    Module.finrank ℂ (invariantBiharmonicSubmodule p ℓ j 0) =
      Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ j 0) :=
  (invariantBiharmonicEquivBihomogeneousZeroRight p ℓ j).finrank_eq

/-- $\Gamma$-invariant Fischer dimension recursion (`m ≥ 1`):
$\dim H_{j+1,k+1}^\Gamma + \dim B_{j,k}^\Gamma = \dim B_{j+1,k+1}^\Gamma$. -/
theorem finrank_invariantBiharmonicSubmodule_succ_add (p : ℕ) [NeZero p] {m : ℕ} [NeZero m]
    (ℓ : Fin m → (ZMod p)ˣ) (j k : ℕ) :
    Module.finrank ℂ (invariantBiharmonicSubmodule p ℓ (j + 1) (k + 1)) +
        Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ j k) =
      Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ (j + 1) (k + 1)) := by
  let B₁ := bihomogeneousSubmodule m (j + 1) (k + 1)
  let B₁_inv : Submodule ℂ B₁ := invariantBihomogeneousSubmodule p ℓ (j + 1) (k + 1)
  let H₁_inv : Submodule ℂ B₁ :=
    { carrier := {P | (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) ∈ biharmonicSubmodule m (j + 1) (k + 1) ∧
        ∀ a : Multiplicative (ZMod p),
          lensPolyAlgEquiv p ℓ a (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) = P}
      zero_mem' := ⟨(biharmonicSubmodule m (j + 1) (k + 1)).zero_mem, fun _ ↦ by simp⟩
      add_mem' := fun hP hQ ↦ ⟨(biharmonicSubmodule m (j + 1) (k + 1)).add_mem hP.1 hQ.1,
        fun a ↦ by simp [hP.2 a, hQ.2 a]⟩
      smul_mem' := fun c P hP ↦ ⟨(biharmonicSubmodule m (j + 1) (k + 1)).smul_mem c hP.1,
        fun a ↦ by simp [hP.2 a]⟩ }
  let mulNorm : bihomogeneousSubmodule m j k →ₗ[ℂ] B₁ :=
    { toFun := fun Q ↦ ⟨normSqPoly m * Q, by
        rw [mem_bihomogeneousSubmodule_iff]
        simpa [add_comm] using
          (isBihomogeneous_normSqPoly m).mul (mem_bihomogeneousSubmodule_iff.mp Q.2)⟩
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c Q ↦ Subtype.ext (Algebra.mul_smul_comm c _ _) }
  let M₁_inv : Submodule ℂ B₁ := (invariantBihomogeneousSubmodule p ℓ j k).map mulNorm
  have hH_equiv : invariantBiharmonicSubmodule p ℓ (j + 1) (k + 1) ≃ₗ[ℂ] H₁_inv :=
    { toFun := fun P ↦ ⟨⟨P.1.1, by
        rw [mem_bihomogeneousSubmodule_iff]
        exact (mem_biharmonicSubmodule_iff.mp P.1.2).1⟩, P.1.2, P.2⟩
      invFun := fun P ↦ ⟨⟨P.1.1, P.2.1⟩, P.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmul_inj : Function.Injective mulNorm := by
    intro Q₁ Q₂ hQ
    have hmul : normSqPoly m * (Q₁ : MvPolynomial (Fin m ⊕ Fin m) ℂ) = normSqPoly m * Q₂ :=
      congrArg Subtype.val hQ
    exact Subtype.ext (mul_left_cancel₀ (normSqPoly_ne_zero (m := m)) hmul)
  let mulNormInv : invariantBihomogeneousSubmodule p ℓ j k →ₗ[ℂ] M₁_inv :=
    { toFun := fun Q ↦ ⟨mulNorm Q.1, Submodule.mem_map_of_mem Q.2⟩
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add mulNorm Q₁.1 Q₂.1)
      map_smul' := fun c Q ↦ Subtype.ext (by simp [map_smul]) }
  have hM_equiv : invariantBihomogeneousSubmodule p ℓ j k ≃ₗ[ℂ] M₁_inv :=
    LinearEquiv.ofBijective mulNormInv
      ⟨fun Q₁ Q₂ hQ ↦ Subtype.ext (hmul_inj (congrArg Subtype.val hQ)),
       fun ⟨_, Q, hQ, rfl⟩ ↦ ⟨⟨Q, hQ⟩, rfl⟩⟩
  have hdisj : Disjoint H₁_inv M₁_inv := by
    rw [Submodule.disjoint_def]
    rintro x hxH ⟨Q, _, rfl⟩
    have hmem : normSqPoly m * (Q : MvPolynomial (Fin m ⊕ Fin m) ℂ) ∈
        biharmonicSubmodule m (j + 1) (k + 1) ⊓
          (bihomogeneousSubmodule m j k).map (LinearMap.mulLeft ℂ (normSqPoly m)) :=
      ⟨hxH.1, Submodule.mem_map_of_mem Q.2⟩
    rw [(disjoint_biharmonicSubmodule_map_mulLeft_normSqPoly (m := m)).eq_bot,
      Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hsup : H₁_inv ⊔ M₁_inv = B₁_inv := by
    apply le_antisymm
    · refine sup_le (fun x hx ↦ hx.2) ?_
      rintro _ ⟨Q, hQ, rfl⟩ a
      change lensPolyAlgEquiv p ℓ a (normSqPoly m * Q) = normSqPoly m * Q
      rw [map_mul, lensPolyAlgEquiv_normSqPoly, hQ a]
    · intro x hx
      have hx_sup : (x : MvPolynomial (Fin m ⊕ Fin m) ℂ) ∈
          biharmonicSubmodule m (j + 1) (k + 1) ⊔
            (bihomogeneousSubmodule m j k).map (LinearMap.mulLeft ℂ (normSqPoly m)) := by
        rw [biharmonicSubmodule_sup_map_mulLeft_normSqPoly]
        exact x.2
      rw [Submodule.mem_sup] at hx_sup
      obtain ⟨H, hH, _, ⟨Q, hQ, rfl⟩, hHQ⟩ := hx_sup
      rw [LinearMap.mulLeft_apply] at hHQ
      rw [SetLike.mem_coe] at hQ
      have hH_inv : ∀ a : Multiplicative (ZMod p), lensPolyAlgEquiv p ℓ a H = H := by
        intro a
        have heq : lensPolyAlgEquiv p ℓ a H + normSqPoly m * lensPolyAlgEquiv p ℓ a Q =
            H + normSqPoly m * Q := by
          calc
            lensPolyAlgEquiv p ℓ a H + normSqPoly m * lensPolyAlgEquiv p ℓ a Q
              = lensPolyAlgEquiv p ℓ a (H + normSqPoly m * Q) := by
                rw [map_add, map_mul, lensPolyAlgEquiv_normSqPoly]
            _ = lensPolyAlgEquiv p ℓ a (x : MvPolynomial (Fin m ⊕ Fin m) ℂ) := by rw [hHQ]
            _ = x := hx a
            _ = H + normSqPoly m * Q := hHQ.symm
        have hdiff : lensPolyAlgEquiv p ℓ a H - H =
            normSqPoly m * (Q - lensPolyAlgEquiv p ℓ a Q) := by
          rw [mul_sub]
          exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using heq)
        have hdiff_mem : lensPolyAlgEquiv p ℓ a H - H ∈
            biharmonicSubmodule m (j + 1) (k + 1) ⊓
              (bihomogeneousSubmodule m j k).map (LinearMap.mulLeft ℂ (normSqPoly m)) := by
          refine ⟨(biharmonicSubmodule m (j + 1) (k + 1)).sub_mem
              (lensPolyAlgEquiv_mem_biharmonicSubmodule p ℓ a hH) hH, ?_⟩
          rw [hdiff]
          refine Submodule.mem_map_of_mem ?_
          rw [mem_bihomogeneousSubmodule_iff] at hQ
          exact sub_mem (mem_bihomogeneousSubmodule_iff.mpr hQ)
            (mem_bihomogeneousSubmodule_iff.mpr (isBihomogeneous_lensPolyAlgEquiv p ℓ a hQ))
        rw [(disjoint_biharmonicSubmodule_map_mulLeft_normSqPoly (m := m)).eq_bot,
          Submodule.mem_bot] at hdiff_mem
        exact sub_eq_zero.mp hdiff_mem
      have hQ_inv : ∀ a : Multiplicative (ZMod p), lensPolyAlgEquiv p ℓ a Q = Q := by
        intro a
        apply mul_left_cancel₀ (normSqPoly_ne_zero (m := m))
        have hfix : lensPolyAlgEquiv p ℓ a (H + normSqPoly m * Q) = H + normSqPoly m * Q := by
          rw [hHQ]
          exact hx a
        calc
          normSqPoly m * lensPolyAlgEquiv p ℓ a Q
            = lensPolyAlgEquiv p ℓ a (H + normSqPoly m * Q) - lensPolyAlgEquiv p ℓ a H := by
              rw [map_add, map_mul, lensPolyAlgEquiv_normSqPoly, add_sub_cancel_left]
          _ = H + normSqPoly m * Q - H := by rw [hfix, hH_inv a]
          _ = normSqPoly m * Q := add_sub_cancel_left _ _
      let H_sub : B₁ := ⟨H, by
        rw [mem_bihomogeneousSubmodule_iff]
        exact (mem_biharmonicSubmodule_iff.mp hH).1⟩
      have hx_eq : x = H_sub + mulNorm ⟨Q, hQ⟩ := Subtype.ext hHQ.symm
      rw [hx_eq]
      exact Submodule.add_mem_sup ⟨hH, hH_inv⟩ ⟨⟨Q, hQ⟩, hQ_inv, rfl⟩
  have hfin := (Submodule.finrank_sup_add_finrank_inf_eq H₁_inv M₁_inv).symm
  rw [hdisj.eq_bot, finrank_bot, add_zero, hsup] at hfin
  rw [hH_equiv.finrank_eq, hM_equiv.finrank_eq]
  exact hfin

end InvariantSubmodules

/-! ### Monomial basis of `invariantBihomogeneousSubmodule` and congruence lattice slices -/

section MonomialBasis

open MvPolynomial

/-- Exponent tuples `s : (Fin m ⊕ Fin m) →₀ ℕ` of bidegree `(j, k)` whose difference tuple
`r ↦ s (Sum.inl r) - s (Sum.inr r)` belongs to `fullCongruenceLattice p q`. -/
noncomputable def invariantBidegreeMonomials (p m j k : ℕ) (q : Fin m → ℕ) :
    Finset ((Fin m ⊕ Fin m) →₀ ℕ) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin m ⊕ Fin m ↦ Finset.range (j + k + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun s ↦
      holoDeg s = j ∧ antiHoloDeg s = k ∧
        (fun r : Fin m ↦ (s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) ∈ fullCongruenceLattice p q

@[simp, grind =]
theorem mem_invariantBidegreeMonomials_iff {p m j k : ℕ} {q : Fin m → ℕ}
    {s : (Fin m ⊕ Fin m) →₀ ℕ} :
    s ∈ invariantBidegreeMonomials p m j k q ↔
      holoDeg s = j ∧ antiHoloDeg s = k ∧
        (fun r : Fin m ↦ (s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) ∈
          fullCongruenceLattice p q := by
  classical
  simp only [invariantBidegreeMonomials, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hj, hk, _⟩
  refine ⟨fun i ↦ s i, fun i ↦ ?_, Finsupp.equivFunOnFinite.symm_apply_apply s⟩
  change s i < j + k + 1
  cases i with
  | inl r =>
    have hle : s (Sum.inl r) ≤ ∑ t : Fin m, s (Sum.inl t) :=
      Finset.single_le_sum (f := fun t : Fin m ↦ s (Sum.inl t))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    rw [← holoDeg_def] at hle
    omega
  | inr r =>
    have hle : s (Sum.inr r) ≤ ∑ t : Fin m, s (Sum.inr t) :=
      Finset.single_le_sum (f := fun t : Fin m ↦ s (Sum.inr t))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    rw [← antiHoloDeg_def] at hle
    omega

private lemma toCircle_lattice_sum_mul_eq_one (p : ℕ) [NeZero p] {m : ℕ} (q : Fin m → ℕ)
    (s : (Fin m ⊕ Fin m) →₀ ℕ) (a : Multiplicative (ZMod p))
    (hS : ∑ r : Fin m,
      (Int.cast ((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) : ZMod p) * (q r : ZMod p) = 0) :
    (ZMod.toCircle
      (((∑ r : Fin m, ((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) * (q r : ℤ)) : ZMod p) *
        a.toAdd) : ℂ) = 1 := by
  have hsum :
      ((∑ r : Fin m, ((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) * (q r : ℤ)) : ZMod p) = 0 := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hS
  rw [hsum, zero_mul, AddChar.map_zero_eq_one, Circle.coe_one]

/-- A nonzero monomial `monomial s c` is $\Gamma$-invariant iff its difference tuple
`r ↦ s (Sum.inl r) - s (Sum.inr r)` lies in `fullCongruenceLattice p q`. -/
theorem monomial_invariant_iff_mem_fullCongruenceLattice (p : ℕ) [NeZero p] {m : ℕ}
    (q : Fin m → ℕ) (hq : ∀ r : Fin m, Nat.Coprime (q r) p)
    (s : (Fin m ⊕ Fin m) →₀ ℕ) {c : ℂ} (hc : c ≠ 0) :
    (∀ a : Multiplicative (ZMod p),
      lensPolyAlgEquiv p (lensUnitWeights p q hq) a (monomial s c) = monomial s c) ↔
      (fun r : Fin m ↦ (s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) ∈ fullCongruenceLattice p q := by
  rw [mem_fullCongruenceLattice_iff_zmod]
  constructor
  · intro hinv
    have h1 := congrArg (fun P ↦ P.coeff s) (hinv (Multiplicative.ofAdd 1))
    rw [lensPolyAlgEquiv_monomial, C_mul', coeff_smul, coeff_monomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, toAdd_ofAdd, mul_one] at h1
    have hcirc : (ZMod.toCircle
        ((∑ r : Fin m,
          ((s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) * (q r : ℤ)) : ZMod p) : ℂ) = 1 :=
      mul_right_cancel₀ hc (by simpa using h1)
    have hzero :=
      ZMod.injective_toCircle ((Circle.ext hcirc).trans (AddChar.map_zero_eq_one _).symm)
    simpa [Int.cast_sub, Int.cast_natCast] using hzero
  · intro hS a
    rw [lensPolyAlgEquiv_monomial, toCircle_lattice_sum_mul_eq_one p q s a hS, map_one, one_mul]

/-- The monomial basis of `invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) j k`
indexed by `invariantBidegreeMonomials p m j k q`. -/
noncomputable def invariantBidegreeBasis (p : ℕ) [NeZero p] {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (j k : ℕ) :
    Module.Basis (invariantBidegreeMonomials p m j k q) ℂ
      (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) j k) := by
  let b : invariantBidegreeMonomials p m j k q →
      invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) j k :=
    fun s ↦
      ⟨⟨monomial s.1 (1 : ℂ), by
          rw [mem_bihomogeneousSubmodule_iff]
          obtain ⟨hj, hk, _⟩ := mem_invariantBidegreeMonomials_iff.mp s.2
          have hbihom : IsBihomogeneous (holoDeg s.1) (antiHoloDeg s.1) (monomial s.1 (1 : ℂ)) :=
            isBihomogeneous_monomial s.1 1
          rwa [hj, hk] at hbihom⟩,
        (monomial_invariant_iff_mem_fullCongruenceLattice p q hq s.1 one_ne_zero).mpr
          (mem_invariantBidegreeMonomials_iff.mp s.2).2.2⟩
  refine Module.Basis.mk (v := b) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc s₀
    have hcoeff := congrArg (fun P ↦ (P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ).coeff s₀.1) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, coeff_sum, coeff_smul,
      AddMonoidAlgebra.coeff_zero, b, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
      at hcoeff
    have hsum_single :
        (∑ x : invariantBidegreeMonomials p m j k q,
          if (x : (Fin m ⊕ Fin m) →₀ ℕ) = s₀.1 then c x else 0) = c s₀ := by
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro x _ hne
        simp [Subtype.ext_iff.not.mp hne]
      · intro hmem
        exact absurd (Finset.mem_univ s₀) hmem
    rwa [hsum_single] at hcoeff
  · intro P _
    have hsupp : (P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ).support ⊆
        invariantBidegreeMonomials p m j k q := by
      intro s hs
      have hbihom := (mem_bihomogeneousSubmodule_iff.mp P.1.2) s hs
      have hcoeff_ne : (P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ).coeff s ≠ 0 := mem_support_iff.mp hs
      rw [mem_invariantBidegreeMonomials_iff]
      refine ⟨hbihom.1, hbihom.2, ?_⟩
      refine (monomial_invariant_iff_mem_fullCongruenceLattice p q hq s hcoeff_ne).mp fun a ↦ ?_
      have ha := congrArg (fun Q ↦ Q.coeff s) (P.2 a)
      nth_rw 1 [(P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ).as_sum] at ha
      rw [map_sum, coeff_sum] at ha
      simp only [lensPolyAlgEquiv_monomial, C_mul', coeff_smul, coeff_monomial, smul_eq_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', hs, ↓reduceIte] at ha
      simp only [lensPolyAlgEquiv_monomial, C_mul', smul_monomial, smul_eq_mul, ha]
    have hP_eq : P =
        ∑ s : invariantBidegreeMonomials p m j k q,
          (P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ).coeff s.1 • b s := by
      apply Subtype.ext
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul, b, smul_monomial, smul_eq_mul, mul_one]
      let f : ((Fin m ⊕ Fin m) →₀ ℕ) → MvPolynomial (Fin m ⊕ Fin m) ℂ :=
        fun s ↦ monomial s ((P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ).coeff s)
      change (P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ) =
        ∑ x : invariantBidegreeMonomials p m j k q, f x.1
      rw [Finset.sum_coe_sort (invariantBidegreeMonomials p m j k q) f]
      rw [← Finset.sum_subset hsupp (fun s _ hns ↦ by
        simp [f, notMem_support_iff.mp hns])]
      exact (P.1 : MvPolynomial (Fin m ⊕ Fin m) ℂ).as_sum
    rw [hP_eq]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- Dimension of `invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) j k`. -/
theorem finrank_invariantBihomogeneousSubmodule (p : ℕ) [NeZero p] {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (j k : ℕ) :
    Module.finrank ℂ (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) j k) =
      (invariantBidegreeMonomials p m j k q).card := by
  rw [Module.finrank_eq_card_basis (invariantBidegreeBasis p q hq j k), Fintype.card_coe]

/-- Total degree `h` monomials in the congruence lattice. -/
private noncomputable def totalInvMonomials (p m h : ℕ) (q : Fin m → ℕ) :
    Finset ((Fin m ⊕ Fin m) →₀ ℕ) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin m ⊕ Fin m ↦ Finset.range (h + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun s ↦
      s.degree = h ∧
        (fun r : Fin m ↦ (s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) ∈ fullCongruenceLattice p q

private lemma mem_totalInvMonomials_iff {p m h : ℕ} {q : Fin m → ℕ}
    {s : (Fin m ⊕ Fin m) →₀ ℕ} :
    s ∈ totalInvMonomials p m h q ↔
      s.degree = h ∧
        (fun r : Fin m ↦ (s (Sum.inl r) : ℤ) - (s (Sum.inr r) : ℤ)) ∈
          fullCongruenceLattice p q := by
  classical
  simp only [totalInvMonomials, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hdeg, _⟩
  refine ⟨fun i ↦ s i, fun i ↦ ?_, Finsupp.equivFunOnFinite.symm_apply_apply s⟩
  change s i < h + 1
  have hle : s i ≤ s.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma card_totalInvMonomials_eq_sum_antidiagonal (p m h : ℕ) (q : Fin m → ℕ) :
    (totalInvMonomials p m h q).card =
      ∑ ab ∈ Finset.antidiagonal h, (invariantBidegreeMonomials p m ab.1 ab.2 q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun s ↦ (holoDeg s, antiHoloDeg s))
    (t := Finset.antidiagonal h)]
  · refine Finset.sum_congr rfl fun ab hab_mem ↦ ?_
    congr 1
    ext s
    simp only [Finset.mem_filter, mem_totalInvMonomials_iff, ← holoDeg_add_antiHoloDeg,
      mem_invariantBidegreeMonomials_iff]
    constructor
    · rintro ⟨⟨_, hlat⟩, hab⟩
      have h1 : holoDeg s = ab.1 := congrArg Prod.fst hab
      have h2 : antiHoloDeg s = ab.2 := congrArg Prod.snd hab
      exact ⟨h1, h2, hlat⟩
    · rintro ⟨h1, h2, hlat⟩
      have hab_eq : ab.1 + ab.2 = h := Finset.mem_antidiagonal.mp hab_mem
      exact ⟨⟨by omega, hlat⟩, Prod.ext h1 h2⟩
  · intro s hs
    obtain ⟨hdeg, _⟩ := mem_totalInvMonomials_iff.mp hs
    simp only [Finset.mem_coe, Finset.mem_antidiagonal]
    rw [holoDeg_add_antiHoloDeg, hdeg]

/-- Nonnegative integer tuples `c : Fin m → ℕ` summing to `s`. -/
private def simplexFinset (m s : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (s + 1)).filter fun c ↦ ∑ r : Fin m, c r = s

private lemma mem_simplexFinset_iff {m s : ℕ} {c : Fin m → ℕ} :
    c ∈ simplexFinset m s ↔ ∑ r : Fin m, c r = s := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum r
  have hle : c r ≤ ∑ t : Fin m, c t :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

private lemma card_simplexFinset {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    (simplexFinset m s).card = (s + m - 1).choose (m - 1) := by
  classical
  let e : ↥(simplexFinset m s) ≃ ↥((Finset.univ : Finset (Fin m)).finsuppAntidiag s) :=
    { toFun := fun c ↦
        ⟨Finsupp.equivFunOnFinite.symm c.1, Finset.mem_finsuppAntidiag.mpr
          ⟨by simpa using mem_simplexFinset_iff.mp c.2, Finset.subset_univ _⟩⟩
      invFun := fun f ↦
        ⟨f.1, mem_simplexFinset_iff.mpr (by simpa using (Finset.mem_finsuppAntidiag.mp f.2).1)⟩
      left_inv := fun c ↦ Subtype.ext (by ext r; simp)
      right_inv := fun f ↦ Subtype.ext (by ext r; simp) }
  have hsymm : (m + s - 1).choose (m + s - 1 - (m - 1)) = (m + s - 1).choose (m - 1) :=
    Nat.choose_symm (by omega : m - 1 ≤ m + s - 1)
  have h1 : s + m - 1 = m + s - 1 := by omega
  have h2 : m + s - 1 - (m - 1) = s := by omega
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
    Nat.multichoose_eq, h1, ← hsymm, h2]

private lemma nat_add_eq_natAbs_sub_add_two_min (a b : ℕ) :
    a + b = ((a : ℤ) - (b : ℤ)).natAbs + 2 * min a b := by
  omega

private lemma nat_left_eq_toNat_sub_add_min (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).toNat + min a b = a := by
  omega

private lemma nat_right_eq_toNat_neg_sub_add_min (a b : ℕ) :
    (-((a : ℤ) - (b : ℤ))).toNat + min a b = b := by
  omega

private lemma int_sub_toNat_add (z : ℤ) (n : ℕ) :
    ((z.toNat + n : ℕ) : ℤ) - (((-z).toNat + n : ℕ) : ℤ) = z := by
  omega

private lemma nat_min_toNat_add (z : ℤ) (n : ℕ) :
    min (z.toNat + n) ((-z).toNat + n) = n := by
  omega

private lemma nat_add_toNat_add (z : ℤ) (n : ℕ) :
    (z.toNat + n) + ((-z).toNat + n) = z.natAbs + 2 * n := by
  omega

/-- Key combinatorial bijection decomposing `totalInvMonomials p m h q` into
`s ∈ Finset.range (h / 2 + 1)`, `c ∈ simplexFinset m s`, and
`x ∈ fullOmegaFinset p q (h - 2 * s)`. -/
theorem sum_card_invariantBidegreeMonomials_eq (p : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (q : Fin m → ℕ) (h : ℕ) :
    ∑ ab ∈ Finset.antidiagonal h, (invariantBidegreeMonomials p m ab.1 ab.2 q).card =
      ∑ s ∈ Finset.range (h / 2 + 1),
        (s + m - 1).choose (m - 1) * totalCongruenceCount p q (h - 2 * s) := by
  rw [← card_totalInvMonomials_eq_sum_antidiagonal]
  let rhsFinset :=
    (Finset.range (h / 2 + 1)).sigma fun s ↦
      simplexFinset m s ×ˢ fullOmegaFinset p q (h - 2 * s)
  have hrhs_card : rhsFinset.card =
      ∑ s ∈ Finset.range (h / 2 + 1),
        (s + m - 1).choose (m - 1) * totalCongruenceCount p q (h - 2 * s) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.card_product, card_simplexFinset hm s, totalCongruenceCount_eq_card_fullOmegaFinset]
  rw [← hrhs_card, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun s ↦
        let c : Fin m → ℕ := fun r ↦ min (s.1 (Sum.inl r)) (s.1 (Sum.inr r))
        let x : Fin m → ℤ := fun r ↦ (s.1 (Sum.inl r) : ℤ) - (s.1 (Sum.inr r) : ℤ)
        let s₀ : ℕ := ∑ r : Fin m, c r
        have hdeg_split : s.1.degree = l1Norm x + 2 * s₀ := by
          rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, l1Norm_def,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact nat_add_eq_natAbs_sub_add_two_min (s.1 (Sum.inl r)) (s.1 (Sum.inr r))
        ⟨⟨s₀, (c, x)⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (by
              have hdeg := (mem_totalInvMonomials_iff.mp s.2).1
              dsimp only [s₀] at hdeg_split ⊢
              omega),
           Finset.mem_product.mpr
             ⟨mem_simplexFinset_iff.mpr rfl,
              mem_fullOmegaFinset_iff.mpr
                ⟨(mem_totalInvMonomials_iff.mp s.2).2, by
                  have hdeg := (mem_totalInvMonomials_iff.mp s.2).1
                  dsimp only [s₀] at hdeg_split ⊢
                  omega⟩⟩⟩⟩
      invFun := fun u ↦
        let s₀ := u.1.1
        let c := u.1.2.1
        let x := u.1.2.2
        let s : (Fin m ⊕ Fin m) →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun r ↦ (x r).toNat + c r) (fun r ↦ (-x r).toNat + c r))
        ⟨s, mem_totalInvMonomials_iff.mpr
          ⟨by
            have hu := Finset.mem_sigma.mp u.2
            have hs₀ : s₀ ≤ h / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu.1)
            have hcx := Finset.mem_product.mp hu.2
            have hc : ∑ r : Fin m, c r = s₀ := mem_simplexFinset_iff.mp hcx.1
            have hx_norm := (mem_fullOmegaFinset_iff.mp hcx.2).2
            rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
            simp only [s, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
            simp_rw [nat_add_toNat_add]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← l1Norm_def, hx_norm, hc]
            omega,
           by
            have hx_lat := (mem_fullOmegaFinset_iff.mp (Finset.mem_product.mp
              (Finset.mem_sigma.mp u.2).2).2).1
            convert hx_lat using 1
            ext r
            simp only [s, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
            exact int_sub_toNat_add (x r) (c r)⟩⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        ext i
        cases i with
        | inl r =>
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl]
          exact nat_left_eq_toNat_sub_add_min _ _
        | inr r =>
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr]
          exact nat_right_eq_toNat_neg_sub_add_min _ _
      right_inv := fun u ↦ by
        obtain ⟨⟨s₀, c, x⟩, hu⟩ := u
        have hc : ∑ r : Fin m, c r = s₀ :=
          mem_simplexFinset_iff.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hu).2).1
        have hc_eq : (fun r : Fin m ↦
            min (((Finsupp.equivFunOnFinite.symm
              (Sum.elim (fun r ↦ (x r).toNat + c r) (fun r ↦ (-x r).toNat + c r))) (Sum.inl r)))
              (((Finsupp.equivFunOnFinite.symm
                (Sum.elim (fun r ↦ (x r).toNat + c r) (fun r ↦ (-x r).toNat + c r)))
                (Sum.inr r)))) = c := by
          ext r
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
          exact nat_min_toNat_add (x r) (c r)
        have hx_eq : (fun r : Fin m ↦
            ((((Finsupp.equivFunOnFinite.symm
              (Sum.elim (fun r ↦ (x r).toNat + c r) (fun r ↦ (-x r).toNat + c r)))
              (Sum.inl r)) : ℤ) -
              (((Finsupp.equivFunOnFinite.symm
                (Sum.elim (fun r ↦ (x r).toNat + c r) (fun r ↦ (-x r).toNat + c r)))
                (Sum.inr r)) : ℤ))) = x := by
          ext r
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
          exact int_sub_toNat_add (x r) (c r)
        have hfst : (∑ r : Fin m,
            min (((Finsupp.equivFunOnFinite.symm
              (Sum.elim (fun r ↦ (x r).toNat + c r) (fun r ↦ (-x r).toNat + c r))) (Sum.inl r)))
              (((Finsupp.equivFunOnFinite.symm
                (Sum.elim (fun r ↦ (x r).toNat + c r) (fun r ↦ (-x r).toNat + c r)))
                (Sum.inr r)))) = s₀ := by
          rw [hc_eq, hc]
        exact Subtype.ext (Sigma.ext hfst (heq_of_eq (Prod.ext hc_eq hx_eq))) }

/-- Sum of dimensions of $\Gamma$-invariant bihomogeneous spaces of total degree `h`. -/
theorem sum_finrank_invariantBihomogeneousSubmodule_eq (p : ℕ) [NeZero p] {m : ℕ} (hm : 1 ≤ m)
    (q : Fin m → ℕ) (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (h : ℕ) :
    ∑ ab ∈ Finset.antidiagonal h,
      Module.finrank ℂ (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) ab.1 ab.2) =
      ∑ s ∈ Finset.range (h / 2 + 1),
        (s + m - 1).choose (m - 1) * totalCongruenceCount p q (h - 2 * s) := by
  simp_rw [finrank_invariantBihomogeneousSubmodule]
  exact sum_card_invariantBidegreeMonomials_eq p hm q h

end MonomialBasis

/-! ### Dimension of the $\Delta_L^0$-eigenspaces (Equation (1)) -/

section EigenspaceDimension

/-- Dimension of the degree-`i` spherical harmonic eigenspace of the Laplace–Beltrami operator
$\Delta_L^0$ on $L(p; q_1, \dots, q_m)$ (corresponding to eigenvalue $\lambda_i = i(i + 2m - 2)$),
defined as $\sum_{j + k = i} \dim \mathcal{H}_{j,k}^\Gamma$. -/
noncomputable def dimLensSpaceEigenspace (p : ℕ) [NeZero p] {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (i : ℕ) : ℕ :=
  ∑ ab ∈ Finset.antidiagonal i,
    Module.finrank ℂ (invariantBiharmonicSphereSubmodule p (lensUnitWeights p q hq) ab.1 ab.2)

/-- Definitional unfolding of `dimLensSpaceEigenspace`. -/
theorem dimLensSpaceEigenspace_def (p : ℕ) [NeZero p] {m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (i : ℕ) :
    dimLensSpaceEigenspace p q hq i =
      ∑ ab ∈ Finset.antidiagonal i,
        Module.finrank ℂ
          (invariantBiharmonicSphereSubmodule p (lensUnitWeights p q hq) ab.1 ab.2) :=
  rfl

/-- Polynomial expression for `dimLensSpaceEigenspace` (`m ≥ 1`). -/
theorem dimLensSpaceEigenspace_eq_sum_finrank_biharmonicSubmodule (p : ℕ) [NeZero p]
    {m : ℕ} [NeZero m] (q : Fin m → ℕ) (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (i : ℕ) :
    dimLensSpaceEigenspace p q hq i =
      ∑ ab ∈ Finset.antidiagonal i,
        Module.finrank ℂ (invariantBiharmonicSubmodule p (lensUnitWeights p q hq) ab.1 ab.2) := by
  simp_rw [dimLensSpaceEigenspace_def, finrank_invariantBiharmonicSphereSubmodule]

/-- Telescoping identity linking degree `n + 2` invariant biharmonics to invariant bihomogeneous
spaces of degrees `n` and `n + 2`. -/
private theorem sum_finrank_biharmonic_add_two (p : ℕ) [NeZero p] {m : ℕ} [NeZero m]
    (ℓ : Fin m → (ZMod p)ˣ) (n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal (n + 2),
        Module.finrank ℂ (invariantBiharmonicSubmodule p ℓ ab.1 ab.2)) +
      (∑ ab ∈ Finset.antidiagonal n,
        Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ ab.1 ab.2)) =
      ∑ ab ∈ Finset.antidiagonal (n + 2),
        Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ ab.1 ab.2) := by
  have hanti : Finset.antidiagonal (n + 2) =
      insert (0, n + 2) (insert (n + 2, 0)
        ((Finset.antidiagonal n).image fun ab ↦ (ab.1 + 1, ab.2 + 1))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hab
      rcases a with _ | a
      · exact Or.inl ⟨rfl, by omega⟩
      · rcases b with _ | b
        · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
        · exact Or.inr (Or.inr ⟨(a, b), by omega, rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨a', b'⟩, hab', rfl, rfl⟩) <;> omega
  have h01 : (0, n + 2) ∉ insert (n + 2, 0)
      ((Finset.antidiagonal n).image fun ab ↦ (ab.1 + 1, ab.2 + 1)) := by
    simp
  have h02 : (n + 2, 0) ∉ (Finset.antidiagonal n).image fun ab ↦ (ab.1 + 1, ab.2 + 1) := by
    simp
  have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ (ab.1 + 1, ab.2 + 1)) (Finset.antidiagonal n) := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  rw [hanti, Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_image hinj,
    Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_image hinj]
  simp only [finrank_invariantBiharmonicSubmodule_zero_left,
    finrank_invariantBiharmonicSubmodule_zero_right]
  have hreassoc :
      (Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ 0 (n + 2)) +
        (Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ (n + 2) 0) +
          ∑ x ∈ Finset.antidiagonal n,
            Module.finrank ℂ (invariantBiharmonicSubmodule p ℓ (x.1 + 1) (x.2 + 1)))) +
        ∑ ab ∈ Finset.antidiagonal n,
          Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ ab.1 ab.2) =
      Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ 0 (n + 2)) +
        (Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ (n + 2) 0) +
          ∑ x ∈ Finset.antidiagonal n,
            (Module.finrank ℂ (invariantBiharmonicSubmodule p ℓ (x.1 + 1) (x.2 + 1)) +
              Module.finrank ℂ (invariantBihomogeneousSubmodule p ℓ x.1 x.2))) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hreassoc]
  simp_rw [finrank_invariantBiharmonicSubmodule_succ_add]

/-- **Equation (1) (`\label{dim-auto-esp}`, lines 63–66)**:
For a lens space $L(p; q_1, \dots, q_m)$ with $m \ge 2$, $p \ge 1$, and $\gcd(q_r, p) = 1$, the
dimension of the eigenspace of the Laplace–Beltrami operator $\Delta_L^0$ associated to the
eigenvalue $\lambda_i = i(i + 2m - 2)$ is
$$\sum_{s = 0}^{\lfloor i/2 \rfloor} \binom{s + m - 2}{m - 2} N_{\mathcal{L}}(i - 2s).$$ -/
theorem dim_lensSpaceEigenspace_eq {p m : ℕ} [NeZero p] (hm : 2 ≤ m) (q : Fin m → ℕ)
    (hq : ∀ r : Fin m, Nat.Coprime (q r) p) (i : ℕ) :
    dimLensSpaceEigenspace p q hq i =
      ∑ s ∈ Finset.range (i / 2 + 1),
        (s + m - 2).choose (m - 2) * totalCongruenceCount p q (i - 2 * s) := by
  have : NeZero m := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  rw [dimLensSpaceEigenspace_eq_sum_finrank_biharmonicSubmodule]
  rcases i with _ | _ | n
  · have hanti0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    rw [hanti0, Finset.sum_singleton, finrank_invariantBiharmonicSubmodule_zero_left]
    have hsum0 : Module.finrank ℂ
        (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) 0 0) =
      ∑ ab ∈ Finset.antidiagonal 0,
        Module.finrank ℂ
          (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) ab.1 ab.2) := by
      rw [hanti0, Finset.sum_singleton]
    rw [hsum0, sum_finrank_invariantBihomogeneousSubmodule_eq p hm1 q hq 0]
    simp [Nat.choose_self]
  · have hanti1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hanti1, Finset.sum_pair (by decide), finrank_invariantBiharmonicSubmodule_zero_left,
      finrank_invariantBiharmonicSubmodule_zero_right]
    have hsum1 : Module.finrank ℂ
        (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) 0 1) +
      Module.finrank ℂ
        (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) 1 0) =
      ∑ ab ∈ Finset.antidiagonal 1,
        Module.finrank ℂ
          (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) ab.1 ab.2) := by
      rw [hanti1, Finset.sum_pair (by decide)]
    rw [hsum1, sum_finrank_invariantBihomogeneousSubmodule_eq p hm1 q hq 1]
    simp [Nat.choose_self]
  · rw [show n + 1 + 1 = n + 2 from rfl]
    suffices hstep :
        (∑ ab ∈ Finset.antidiagonal (n + 2),
          Module.finrank ℂ (invariantBiharmonicSubmodule p (lensUnitWeights p q hq) ab.1 ab.2)) +
        (∑ ab ∈ Finset.antidiagonal n,
          Module.finrank ℂ
            (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) ab.1 ab.2)) =
        (∑ s ∈ Finset.range ((n + 2) / 2 + 1),
          (s + m - 2).choose (m - 2) * totalCongruenceCount p q (n + 2 - 2 * s)) +
        (∑ ab ∈ Finset.antidiagonal n,
          Module.finrank ℂ
            (invariantBihomogeneousSubmodule p (lensUnitWeights p q hq) ab.1 ab.2)) from
      Nat.add_right_cancel hstep
    rw [sum_finrank_biharmonic_add_two,
      sum_finrank_invariantBihomogeneousSubmodule_eq p hm1 q hq (n + 2),
      sum_finrank_invariantBihomogeneousSubmodule_eq p hm1 q hq n]
    have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
    conv_lhs => rw [hdiv, Finset.sum_range_succ']
    have hzero : (0 + m - 1).choose (m - 1) * totalCongruenceCount p q (n + 2 - 2 * 0) =
        (0 + m - 2).choose (m - 2) * totalCongruenceCount p q (n + 2 - 2 * 0) := by
      simp [Nat.choose_self]
    rw [hzero, add_comm]
    calc
      (0 + m - 2).choose (m - 2) * totalCongruenceCount p q (n + 2 - 2 * 0) +
          ∑ s ∈ Finset.range (n / 2 + 1),
            (s + 1 + m - 1).choose (m - 1) * totalCongruenceCount p q (n + 2 - 2 * (s + 1))
        = (0 + m - 2).choose (m - 2) * totalCongruenceCount p q (n + 2 - 2 * 0) +
          ((∑ s ∈ Finset.range (n / 2 + 1),
              (s + 1 + m - 2).choose (m - 2) * totalCongruenceCount p q (n + 2 - 2 * (s + 1))) +
            ∑ s ∈ Finset.range (n / 2 + 1),
              (s + m - 1).choose (m - 1) * totalCongruenceCount p q (n - 2 * s)) := by
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsub : n + 2 - 2 * (s + 1) = n - 2 * s := by omega
          rw [hsub, ← add_mul]
          congr 1
          have hchoose : (s + 1 + m - 1).choose (m - 1) =
              (s + 1 + m - 2).choose (m - 2) + (s + m - 1).choose (m - 1) := by
            have h1 : s + 1 + m - 1 = (s + m - 1) + 1 := by omega
            have h2 : m - 1 = (m - 2) + 1 := by omega
            have h3 : s + 1 + m - 2 = s + m - 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ]
          rw [hchoose]
      _ = _ := by
          conv_rhs => rw [hdiv, Finset.sum_range_succ']
          ring

end EigenspaceDimension

end Papers.arxiv_2411_03525

end

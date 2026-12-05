module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v1),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.IntegrableCurves

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Coordinate Equivalence Classes of Planar Algebraic Curves

Under standard Lean axioms, this module formalizes Section 3 and Example 1 of
Błaszak–Marciniak (`arXiv:2401.04673v1`), establishing diagonal Darboux coordinate pushforwards
for product Poisson tensors, constructing the one-parameter family of monomial Darboux
transformations and transition maps for $c(\lambda, \mu) = \lambda^\alpha \mu^\beta$, and
deriving canonical equivalence classes of hyperelliptic separation curves.

## Main declarations

- **Diagonal Darboux coordinate pushforwards**: `diagCoordTransform`,
  `diagCoordTransform_def`, `diagCoordTransform_apply`,
  `diagCoordTransform_pushes_forward_poisson`, `noncanonicalBracket_comp_diagCoordTransform`.
- **Monomial Darboux transformations & transitions**: `monomialDarbouxMap`,
  `monomialDarbouxMap_def`, `monomialDarbouxMap_apply`, `monomialDarbouxInv`,
  `monomialDarbouxInv_def`, `monomialDarbouxInv_apply`, `monomialDarbouxInv_left_inv`,
  `monomialDarbouxInv_right_inv`, `monomialDarbouxMap_jacobian_det`, `monomialDarboux_transition`.
- **Hyperelliptic curve equivalence classes (Example 1)**: `hyperellipticCurve`,
  `hyperellipticCurve_def`, `hyperellipticCurve_apply`, `monomialPowerDarbouxMap`,
  `monomialPowerDarbouxMap_apply`, `monomialPowerDarbouxInv`, `monomialPowerDarbouxInv_apply`,
  `hyperellipticCurve_shear_transform`, `hyperellipticCurve_shear_hamiltonian`,
  `monomialPowerDarboux_a_zero`, `hyperellipticCurve_dual_transform`.

## Source correspondence

From `main.tex` (Section 3 and Example 1, lines 738–860):
- Diagonal Darboux pushforwards: `diagCoordTransform`,
  `diagCoordTransform_pushes_forward_poisson`, `noncanonicalBracket_comp_diagCoordTransform`.
- Monomial Darboux family & transition:
  `monomialDarbouxMap`, `monomialDarbouxInv`, `monomialDarbouxInv_left_inv`,
  `monomialDarbouxInv_right_inv`, `monomialDarbouxMap_jacobian_det`, `monomialDarboux_transition`.
- Hyperelliptic curve equivalence classes (`\label{4.1}`–`\label{4.6}`): `hyperellipticCurve`,
  `monomialPowerDarbouxMap`, `monomialPowerDarbouxInv`, `hyperellipticCurve_shear_transform`,
  `hyperellipticCurve_shear_hamiltonian`, `monomialPowerDarboux_a_zero`,
  `hyperellipticCurve_dual_transform`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

/-! ### Canonical coordinate equivalence classes and hyperelliptic examples -/

section CurveEquivalence

variable {n : ℕ}

private lemma partialDeriv_inl_lamCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inl j)) (lamCoord i) x = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji; rw [lamCoord_def]; simp only [↓reduceIte]
    exact partialDeriv_coord_self (finSumFinEquiv (Sum.inl j)) x
  · rw [lamCoord_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
    exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp [hji])) x

private lemma partialDeriv_inr_lamCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inr j)) (lamCoord i) x = 0 := by
  rw [lamCoord_def]; exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp)) x

private lemma partialDeriv_inl_muCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inl j)) (muCoord i) x = 0 := by
  rw [muCoord_def]; exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp)) x

private lemma partialDeriv_inr_muCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inr j)) (muCoord i) x = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji; rw [muCoord_def]; simp only [↓reduceIte]
    exact partialDeriv_coord_self (finSumFinEquiv (Sum.inr j)) x
  · rw [muCoord_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
    exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp [hji])) x

private lemma productPoissonMatrix_mulVec_inl (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) (v : Fin (n + n) → ℝ) (k : Fin n) :
    ((productPoissonMatrix c x).mulVec v) (finSumFinEquiv (Sum.inl k)) =
      c k x * v (finSumFinEquiv (Sum.inr k)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [productPoissonMatrix_apply, Equiv.symm_apply_apply, ↓reduceIte, zero_mul,
    Finset.sum_const_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, zero_add]

private lemma productPoissonMatrix_mulVec_inr (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) (v : Fin (n + n) → ℝ) (k : Fin n) :
    ((productPoissonMatrix c x).mulVec v) (finSumFinEquiv (Sum.inr k)) =
      -c k x * v (finSumFinEquiv (Sum.inl k)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [productPoissonMatrix_apply, Equiv.symm_apply_apply, ↓reduceIte, zero_mul,
    Finset.sum_const_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, add_zero]

/-- Diagonal coordinate transformation $\Phi(\bm{\lambda}, \bm{\mu}) =
(a(\lambda_i, \mu_i), b(\lambda_i, \mu_i))_{i=1}^n$ on `Fin (n + n) → ℝ`. -/
def diagCoordTransform (a b : ℝ → ℝ → ℝ) (x : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  pairCoord (fun i ↦ a (lamCoord i x) (muCoord i x))
    (fun i ↦ b (lamCoord i x) (muCoord i x))

theorem diagCoordTransform_def (a b : ℝ → ℝ → ℝ) :
    diagCoordTransform a b = fun x : Fin (n + n) → ℝ ↦
      pairCoord (fun i ↦ a (lamCoord i x) (muCoord i x))
        (fun i ↦ b (lamCoord i x) (muCoord i x)) := by unfold diagCoordTransform; rfl

@[simp, grind =] theorem diagCoordTransform_apply (a b : ℝ → ℝ → ℝ)
    (x : Fin (n + n) → ℝ) (idx : Fin (n + n)) :
    diagCoordTransform a b x idx =
      pairCoord (fun i ↦ a (lamCoord i x) (muCoord i x))
        (fun i ↦ b (lamCoord i x) (muCoord i x)) idx := by unfold diagCoordTransform; rfl

private lemma partialDeriv_diagPair_aux {g : ℝ → ℝ → ℝ} {x : Fin (n + n) → ℝ} {i : Fin n}
    (hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (lamCoord i x, muCoord i x))
    (idx : Fin (n + n)) (v₁ v₂ : ℝ)
    (hv : fderiv ℝ (fun y : Fin (n + n) → ℝ ↦ (lamCoord i y, muCoord i y)) x
      (Pi.single idx 1) = (v₁, v₂)) :
    partialDeriv idx (fun y ↦ g (lamCoord i y) (muCoord i y)) x =
      deriv (fun t ↦ g t (muCoord i x)) (lamCoord i x) * v₁ +
        deriv (fun t ↦ g (lamCoord i x) t) (muCoord i x) * v₂ := by
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ g p.1 p.2
  let ψ : (Fin (n + n) → ℝ) → ℝ × ℝ := fun y ↦ (lamCoord i y, muCoord i y)
  have hψ : DifferentiableAt ℝ ψ x := by
    dsimp only [ψ]; rw [lamCoord_def, muCoord_def]
    exact (differentiableAt_apply (finSumFinEquiv (Sum.inl i)) x).prodMk
      (differentiableAt_apply (finSumFinEquiv (Sum.inr i)) x)
  have hcomp := congrArg (fun L ↦ L (Pi.single idx (1 : ℝ))) (fderiv_comp x hg hψ)
  change partialDeriv idx (g₂ ∘ ψ) x = _
  rw [partialDeriv_apply, hcomp, ContinuousLinearMap.comp_apply, hv]
  have hsplit : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hc₁ : HasDerivAt (fun t ↦ g₂ (t, muCoord i x)) (fderiv ℝ g₂ (ψ x) (1, 0))
      (lamCoord i x) := by
    simpa [ψ, g₂, Function.comp_def] using
      (hg.hasFDerivAt.comp (lamCoord i x)
        ((hasDerivAt_id (lamCoord i x)).hasFDerivAt.prodMk
          (hasDerivAt_const (lamCoord i x) (muCoord i x)).hasFDerivAt)).hasDerivAt
  have hc₂ : HasDerivAt (fun t ↦ g₂ (lamCoord i x, t)) (fderiv ℝ g₂ (ψ x) (0, 1))
      (muCoord i x) := by
    simpa [ψ, g₂, Function.comp_def] using
      (hg.hasFDerivAt.comp (muCoord i x)
        ((hasDerivAt_const (muCoord i x) (lamCoord i x)).hasFDerivAt.prodMk
          (hasDerivAt_id (muCoord i x)).hasFDerivAt)).hasDerivAt
  rw [← hc₁.deriv, ← hc₂.deriv]
  dsimp only [g₂]
  ring

private lemma partialDeriv_diagPair {g : ℝ → ℝ → ℝ} {x : Fin (n + n) → ℝ} {i : Fin n}
    (hg : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (lamCoord i x, muCoord i x))
    (s : Fin n ⊕ Fin n) :
    partialDeriv (finSumFinEquiv s) (fun y ↦ g (lamCoord i y) (muCoord i y)) x =
      match s with
      | Sum.inl j => if j = i then deriv (fun t ↦ g t (muCoord i x)) (lamCoord i x) else 0
      | Sum.inr j => if j = i then deriv (fun t ↦ g (lamCoord i x) t) (muCoord i x) else 0 := by
  let ψ : (Fin (n + n) → ℝ) → ℝ × ℝ := fun y ↦ (lamCoord i y, muCoord i y)
  have h1 : DifferentiableAt ℝ (lamCoord i) x := by
    rw [lamCoord_def]; exact differentiableAt_apply (finSumFinEquiv (Sum.inl i)) x
  have h2 : DifferentiableAt ℝ (muCoord i) x := by
    rw [muCoord_def]; exact differentiableAt_apply (finSumFinEquiv (Sum.inr i)) x
  have hv : fderiv ℝ ψ x (Pi.single (finSumFinEquiv s) 1) =
      (partialDeriv (finSumFinEquiv s) (lamCoord i) x,
        partialDeriv (finSumFinEquiv s) (muCoord i) x) := by
    rw [show ψ = fun y ↦ (lamCoord i y, muCoord i y) from rfl,
      (h1.hasFDerivAt.prodMk h2.hasFDerivAt).fderiv, ContinuousLinearMap.prod_apply,
      ← partialDeriv_apply, ← partialDeriv_apply]
  rw [partialDeriv_diagPair_aux hg _ _ _ hv]
  cases s with
  | inl j =>
    rw [partialDeriv_inl_lamCoord, partialDeriv_inl_muCoord]
    by_cases hji : j = i <;> simp [hji]
  | inr j =>
    rw [partialDeriv_inr_lamCoord, partialDeriv_inr_muCoord]
    by_cases hji : j = i <;> simp [hji]

/-- A diagonal coordinate transformation $\Phi(\lambda_i, \mu_i) = (a(\lambda_i, \mu_i),
b(\lambda_i, \mu_i))$ satisfying the planar Darboux Jacobian condition pushes forward the
product Poisson tensor `productPoissonMatrix c` to `canonicalPoissonMatrix`. -/
theorem diagCoordTransform_pushes_forward_poisson {a b c : ℝ → ℝ → ℝ}
    {x : Fin (n + n) → ℝ}
    (ha : ∀ i : Fin n, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ a p.1 p.2)
      (lamCoord i x, muCoord i x))
    (hb : ∀ i : Fin n, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ b p.1 p.2)
      (lamCoord i x, muCoord i x))
    (hdarb : ∀ i : Fin n,
      (deriv (fun t ↦ a t (muCoord i x)) (lamCoord i x) *
          deriv (fun t ↦ b (lamCoord i x) t) (muCoord i x) -
        deriv (fun t ↦ a (lamCoord i x) t) (muCoord i x) *
          deriv (fun t ↦ b t (muCoord i x)) (lamCoord i x)) *
        c (lamCoord i x) (muCoord i x) = 1) :
    coordJacobianMatrix (diagCoordTransform a b) x *
        productPoissonMatrix (fun i y ↦ c (lamCoord i y) (muCoord i y)) x *
        (coordJacobianMatrix (diagCoordTransform a b) x).transpose =
      canonicalPoissonMatrix (diagCoordTransform a b x) := by
  ext idx₁ idx₂
  obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective idx₁
  obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective idx₂
  rw [coordJacobianMatrix_def, Matrix.mul_assoc, Matrix.mul_apply,
    ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have hcol : ∀ (s : Fin n ⊕ Fin n) (idx : Fin (n + n)),
      (productPoissonMatrix (fun i y ↦ c (lamCoord i y) (muCoord i y)) x *
        (Matrix.of fun k l : Fin (n + n) ↦
          partialDeriv l (fun y ↦ diagCoordTransform a b y k) x).transpose) idx
        (finSumFinEquiv s) =
        ((productPoissonMatrix (fun i y ↦ c (lamCoord i y) (muCoord i y)) x).mulVec
          fun r ↦ partialDeriv r (fun y ↦ diagCoordTransform a b y (finSumFinEquiv s)) x)
          idx := fun _ _ ↦ rfl
  simp_rw [hcol, productPoissonMatrix_mulVec_inl, productPoissonMatrix_mulVec_inr]
  change (∑ x_1 : Fin n,
        partialDeriv (finSumFinEquiv (Sum.inl x_1))
          (fun y ↦ diagCoordTransform a b y (finSumFinEquiv s₁)) x *
          (c (lamCoord x_1 x) (muCoord x_1 x) *
            partialDeriv (finSumFinEquiv (Sum.inr x_1))
              (fun y ↦ diagCoordTransform a b y (finSumFinEquiv s₂)) x)) +
      (∑ x_1 : Fin n,
        partialDeriv (finSumFinEquiv (Sum.inr x_1))
          (fun y ↦ diagCoordTransform a b y (finSumFinEquiv s₁)) x *
          (-c (lamCoord x_1 x) (muCoord x_1 x) *
            partialDeriv (finSumFinEquiv (Sum.inl x_1))
              (fun y ↦ diagCoordTransform a b y (finSumFinEquiv s₂)) x)) = _
  have hrow_inl : ∀ i : Fin n,
      (fun y ↦ diagCoordTransform a b y (finSumFinEquiv (Sum.inl i))) =
        fun y ↦ a (lamCoord i y) (muCoord i y) := fun i ↦ funext fun y ↦ by
    simp only [diagCoordTransform_apply, pairCoord_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  have hrow_inr : ∀ i : Fin n,
      (fun y ↦ diagCoordTransform a b y (finSumFinEquiv (Sum.inr i))) =
        fun y ↦ b (lamCoord i y) (muCoord i y) := fun i ↦ funext fun y ↦ by
    simp only [diagCoordTransform_apply, pairCoord_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  simp only [canonicalPoissonMatrix_apply, productPoissonMatrix_apply, Equiv.symm_apply_apply]
  cases s₁ with
  | inl i => cases s₂ with
    | inl j =>
      simp only [hrow_inl, partialDeriv_diagPair (ha i), partialDeriv_diagPair (ha j)]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [Ne.symm hij]
    | inr j =>
      simp only [hrow_inl, hrow_inr, partialDeriv_diagPair (ha i), partialDeriv_diagPair (hb j)]
      by_cases hij : i = j
      · subst hij
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linear_combination hdarb i
      · simp [hij, Ne.symm hij]
  | inr i => cases s₂ with
    | inl j =>
      simp only [hrow_inl, hrow_inr, partialDeriv_diagPair (hb i), partialDeriv_diagPair (ha j)]
      by_cases hij : i = j
      · subst hij
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linear_combination -hdarb i
      · simp [hij, Ne.symm hij]
    | inr j =>
      simp only [hrow_inr, partialDeriv_diagPair (hb i), partialDeriv_diagPair (hb j)]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [Ne.symm hij]

/-- Pulling back observables along a Darboux coordinate transformation `diagCoordTransform a b`
intertwines the non-canonical bracket of `productPoissonMatrix c` with the canonical bracket. -/
theorem noncanonicalBracket_comp_diagCoordTransform {a b c : ℝ → ℝ → ℝ}
    {F G : (Fin (n + n) → ℝ) → ℝ} {x : Fin (n + n) → ℝ}
    (ha : ∀ i : Fin n, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ a p.1 p.2)
      (lamCoord i x, muCoord i x))
    (hb : ∀ i : Fin n, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ b p.1 p.2)
      (lamCoord i x, muCoord i x))
    (hdarb : ∀ i : Fin n,
      (deriv (fun t ↦ a t (muCoord i x)) (lamCoord i x) *
          deriv (fun t ↦ b (lamCoord i x) t) (muCoord i x) -
        deriv (fun t ↦ a (lamCoord i x) t) (muCoord i x) *
          deriv (fun t ↦ b t (muCoord i x)) (lamCoord i x)) *
        c (lamCoord i x) (muCoord i x) = 1)
    (hF : DifferentiableAt ℝ F (diagCoordTransform a b x))
    (hG : DifferentiableAt ℝ G (diagCoordTransform a b x)) :
    noncanonicalBracket (productPoissonMatrix (fun i y ↦ c (lamCoord i y) (muCoord i y)))
      (F ∘ diagCoordTransform a b) (G ∘ diagCoordTransform a b) x =
      noncanonicalBracket canonicalPoissonMatrix F G (diagCoordTransform a b x) := by
  let Φ : (Fin (n + n) → ℝ) → Fin (n + n) → ℝ := diagCoordTransform a b
  have hΦ : DifferentiableAt ℝ Φ x := by
    rw [differentiableAt_pi]; intro idx
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
    cases s with
    | inl i =>
      let pairFn : (Fin (n + n) → ℝ) → ℝ × ℝ :=
        fun y ↦ (y (finSumFinEquiv (Sum.inl i)), y (finSumFinEquiv (Sum.inr i)))
      have hcoord : (fun y ↦ Φ y (finSumFinEquiv (Sum.inl i))) =
          (fun p : ℝ × ℝ ↦ a p.1 p.2) ∘ pairFn := funext fun y ↦ by
        simp only [Φ, pairFn, Function.comp_def, diagCoordTransform_apply, pairCoord_apply,
          Equiv.symm_apply_apply, Sum.elim_inl, lamCoord_apply, muCoord_apply]
      have hai : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ a p.1 p.2) (pairFn x) := by
        simpa only [pairFn, lamCoord_apply, muCoord_apply] using ha i
      have hpair : DifferentiableAt ℝ pairFn x :=
        (differentiableAt_apply (finSumFinEquiv (Sum.inl i)) x).prodMk
          (differentiableAt_apply (finSumFinEquiv (Sum.inr i)) x)
      rw [hcoord]
      exact hai.comp (x := x) hpair
    | inr i =>
      let pairFn : (Fin (n + n) → ℝ) → ℝ × ℝ :=
        fun y ↦ (y (finSumFinEquiv (Sum.inl i)), y (finSumFinEquiv (Sum.inr i)))
      have hcoord : (fun y ↦ Φ y (finSumFinEquiv (Sum.inr i))) =
          (fun p : ℝ × ℝ ↦ b p.1 p.2) ∘ pairFn := funext fun y ↦ by
        simp only [Φ, pairFn, Function.comp_def, diagCoordTransform_apply, pairCoord_apply,
          Equiv.symm_apply_apply, Sum.elim_inr, lamCoord_apply, muCoord_apply]
      have hbi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ b p.1 p.2) (pairFn x) := by
        simpa only [pairFn, lamCoord_apply, muCoord_apply] using hb i
      have hpair : DifferentiableAt ℝ pairFn x :=
        (differentiableAt_apply (finSumFinEquiv (Sum.inl i)) x).prodMk
          (differentiableAt_apply (finSumFinEquiv (Sum.inr i)) x)
      rw [hcoord]
      exact hbi.comp (x := x) hpair
  have hgrad_pull : ∀ H : (Fin (n + n) → ℝ) → ℝ, DifferentiableAt ℝ H (Φ x) →
      grad (H ∘ Φ) x = (coordJacobianMatrix Φ x).transpose.mulVec (grad H (Φ x)) := by
    intro H hH; ext idx
    rw [grad_comp_vec hH hΦ, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [coordJacobianMatrix_apply, grad_apply, mul_comm]
  rw [noncanonicalBracket_apply, noncanonicalBracket_apply, hgrad_pull F hF, hgrad_pull G hG,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congrArg (fun M ↦ dotProduct (grad F (Φ x)) (M.mulVec (grad G (Φ x))))
    (diagCoordTransform_pushes_forward_poisson ha hb hdarb)

/-- One-parameter family of monomial Darboux transformations $(\lambda, \mu) \mapsto
(\bar{\lambda}, \bar{\mu})$ for $c(\lambda, \mu) = \lambda^\alpha \mu^\beta$ ($\alpha \ne 1$),
parametrized by $\bar{\alpha}_1$. -/
noncomputable def monomialDarbouxMap (α β a₁ lam mu : ℝ) : ℝ × ℝ :=
  (lam ^ a₁ * mu ^ ((a₁ * (1 - β) - 1) / (1 - α)),
    lam ^ (1 - α - a₁) * mu ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α)))
theorem monomialDarbouxMap_def (α β a₁ lam mu : ℝ) :
    monomialDarbouxMap α β a₁ lam mu =
      (lam ^ a₁ * mu ^ ((a₁ * (1 - β) - 1) / (1 - α)),
        lam ^ (1 - α - a₁) * mu ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α))) := by
  unfold monomialDarbouxMap; rfl
@[simp, grind =] theorem monomialDarbouxMap_apply (α β a₁ lam mu : ℝ) :
    monomialDarbouxMap α β a₁ lam mu =
      (lam ^ a₁ * mu ^ ((a₁ * (1 - β) - 1) / (1 - α)),
        lam ^ (1 - α - a₁) * mu ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α))) := by
  unfold monomialDarbouxMap; rfl

/-- Inverse monomial Darboux transformation $(\bar{\lambda}, \bar{\mu}) \mapsto (\lambda, \mu)$
for $c(\lambda, \mu) = \lambda^\alpha \mu^\beta$ ($\alpha \ne 1$). -/
noncomputable def monomialDarbouxInv (α β a₁ lbar mbar : ℝ) : ℝ × ℝ :=
  (lbar ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) *
      mbar ^ (-((a₁ * (1 - β) - 1) / (1 - α))),
    lbar ^ (-(1 - α - a₁)) * mbar ^ a₁)
theorem monomialDarbouxInv_def (α β a₁ lbar mbar : ℝ) :
    monomialDarbouxInv α β a₁ lbar mbar =
      (lbar ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) *
          mbar ^ (-((a₁ * (1 - β) - 1) / (1 - α))),
        lbar ^ (-(1 - α - a₁)) * mbar ^ a₁) := by
  unfold monomialDarbouxInv; rfl
@[simp, grind =] theorem monomialDarbouxInv_apply (α β a₁ lbar mbar : ℝ) :
    monomialDarbouxInv α β a₁ lbar mbar =
      (lbar ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) *
          mbar ^ (-((a₁ * (1 - β) - 1) / (1 - α))),
        lbar ^ (-(1 - α - a₁)) * mbar ^ a₁) := by
  unfold monomialDarbouxInv; rfl

private lemma rpow_monomial_compose {u v p₁ q₁ p₂ q₂ r s e₁ e₂ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he1 : p₁ * r + p₂ * s = e₁) (he2 : q₁ * r + q₂ * s = e₂) :
    (u ^ p₁ * v ^ q₁) ^ r * (u ^ p₂ * v ^ q₂) ^ s = u ^ e₁ * v ^ e₂ := by
  rw [← he1, ← he2, Real.mul_rpow (Real.rpow_pos_of_pos hu _).le (Real.rpow_pos_of_pos hv _).le,
    Real.mul_rpow (Real.rpow_pos_of_pos hu _).le (Real.rpow_pos_of_pos hv _).le,
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le, ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le,
    mul_mul_mul_comm, ← Real.rpow_add hu, ← Real.rpow_add hv]

/-- Left inverse property of `monomialDarbouxInv` on $(0, \infty)^2$ when $\alpha \ne 1$. -/
theorem monomialDarbouxInv_left_inv {α β a₁ lam mu : ℝ} (hα : α ≠ 1)
    (hlam : 0 < lam) (hmu : 0 < mu) :
    monomialDarbouxInv α β a₁
      (monomialDarbouxMap α β a₁ lam mu).1 (monomialDarbouxMap α β a₁ lam mu).2 = (lam, mu) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  simp only [monomialDarbouxMap_apply, monomialDarbouxInv_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [rpow_monomial_compose (e₁ := 1) (e₂ := 0) hlam hmu
        (by field_simp [h1α]; ring) (by field_simp [h1α]; ring),
      Real.rpow_one, Real.rpow_zero, mul_one]
  · rw [rpow_monomial_compose (e₁ := 0) (e₂ := 1) hlam hmu
        (by field_simp [h1α]; ring) (by field_simp [h1α]; ring),
      Real.rpow_zero, Real.rpow_one, one_mul]

/-- Right inverse property of `monomialDarbouxInv` on $(0, \infty)^2$ when $\alpha \ne 1$. -/
theorem monomialDarbouxInv_right_inv {α β a₁ lbar mbar : ℝ} (hα : α ≠ 1)
    (hlbar : 0 < lbar) (hmbar : 0 < mbar) :
    monomialDarbouxMap α β a₁
      (monomialDarbouxInv α β a₁ lbar mbar).1 (monomialDarbouxInv α β a₁ lbar mbar).2 =
      (lbar, mbar) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  simp only [monomialDarbouxMap_apply, monomialDarbouxInv_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [rpow_monomial_compose (e₁ := 1) (e₂ := 0) hlbar hmbar
        (by field_simp [h1α]; ring) (by field_simp [h1α]; ring),
      Real.rpow_one, Real.rpow_zero, mul_one]
  · rw [rpow_monomial_compose (e₁ := 0) (e₂ := 1) hlbar hmbar
        (by field_simp [h1α]; ring) (by field_simp [h1α]; ring),
      Real.rpow_zero, Real.rpow_one, one_mul]

/-- The monomial Darboux map satisfies the planar Darboux Jacobian condition
$(\partial_\lambda a \, \partial_\mu b - \partial_\mu a \, \partial_\lambda b)
\lambda^\alpha \mu^\beta = 1$ on $(0, \infty)^2$. -/
theorem monomialDarbouxMap_jacobian_det {α β a₁ lam mu : ℝ} (hα : α ≠ 1)
    (hlam : 0 < lam) (hmu : 0 < mu) :
    let a := fun l m ↦ (monomialDarbouxMap α β a₁ l m).1
    let b := fun l m ↦ (monomialDarbouxMap α β a₁ l m).2
    (deriv (fun t ↦ a t mu) lam * deriv (fun t ↦ b lam t) mu -
      deriv (fun t ↦ a lam t) mu * deriv (fun t ↦ b t mu) lam) *
      (lam ^ α * mu ^ β) = 1 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  let p₁ := a₁
  let q₁ := (a₁ * (1 - β) - 1) / (1 - α)
  let p₂ := 1 - α - a₁
  let q₂ := ((1 - β) * (1 - α - a₁) + 1) / (1 - α)
  have hdl : ∀ p q : ℝ,
      deriv (fun t : ℝ ↦ t ^ p * mu ^ q) lam = p * lam ^ (p - 1) * mu ^ q := fun p q ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hlam.ne')).mul_const (mu ^ q)).deriv
  have hdm : ∀ p q : ℝ,
      deriv (fun t : ℝ ↦ lam ^ p * t ^ q) mu = lam ^ p * (q * mu ^ (q - 1)) := fun p q ↦
    ((Real.hasDerivAt_rpow_const (Or.inl hmu.ne')).const_mul (lam ^ p)).deriv
  dsimp only [monomialDarbouxMap_apply]
  change (deriv (fun t ↦ t ^ p₁ * mu ^ q₁) lam * deriv (fun t ↦ lam ^ p₂ * t ^ q₂) mu -
    deriv (fun t ↦ lam ^ p₁ * t ^ q₁) mu * deriv (fun t ↦ t ^ p₂ * mu ^ q₂) lam) *
    (lam ^ α * mu ^ β) = 1
  rw [hdl p₁ q₁, hdm p₂ q₂, hdm p₁ q₁, hdl p₂ q₂]
  have hlam_eq : lam ^ p₁ * lam ^ (p₂ - 1) = lam ^ (p₁ - 1) * lam ^ p₂ := by
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; ring
  have hmu_eq : mu ^ (q₁ - 1) * mu ^ q₂ = mu ^ q₁ * mu ^ (q₂ - 1) := by
    rw [← Real.rpow_add hmu, ← Real.rpow_add hmu]; congr 1; ring
  have hmerge :
      (p₁ * lam ^ (p₁ - 1) * mu ^ q₁ * (lam ^ p₂ * (q₂ * mu ^ (q₂ - 1))) -
        lam ^ p₁ * (q₁ * mu ^ (q₁ - 1)) * (p₂ * lam ^ (p₂ - 1) * mu ^ q₂)) *
        (lam ^ α * mu ^ β) =
      (p₁ * q₂ - q₁ * p₂) * ((lam ^ (p₁ - 1) * lam ^ p₂) * lam ^ α) *
        ((mu ^ q₁ * mu ^ (q₂ - 1)) * mu ^ β) := by
    calc _ = (p₁ * q₂ * (lam ^ (p₁ - 1) * lam ^ p₂) * (mu ^ q₁ * mu ^ (q₂ - 1)) -
            q₁ * p₂ * (lam ^ p₁ * lam ^ (p₂ - 1)) * (mu ^ (q₁ - 1) * mu ^ q₂)) *
            (lam ^ α * mu ^ β) := by ring
      _ = _ := by rw [hlam_eq, hmu_eq]; ring
  rw [hmerge, ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hmu, ← Real.rpow_add hmu]
  have hdet : p₁ * q₂ - q₁ * p₂ = 1 := by dsimp [p₁, q₁, p₂, q₂]; field_simp [h1α]; ring
  have hexp_lam : p₁ - 1 + p₂ + α = 0 := by dsimp [p₁, p₂]; ring
  have hexp_mu : q₁ + (q₂ - 1) + β = 0 := by dsimp [q₁, q₂]; field_simp [h1α]; ring
  rw [hdet, hexp_lam, hexp_mu, Real.rpow_zero, Real.rpow_zero]; ring

/-- Canonical transition map between two Darboux parameterizations $\bar{\alpha}_1$ and
$\tilde{\alpha}_1$ for $c(\lambda, \mu) = \lambda^\alpha \mu^\beta$ ($\alpha \ne 1$). -/
theorem monomialDarboux_transition {α β a₁_bar a₁_tilde ltilde mtilde : ℝ}
    (hα : α ≠ 1) (hltilde : 0 < ltilde) (hmtilde : 0 < mtilde) :
    let α₁ := 1 + (a₁_bar - a₁_tilde) / (1 - α)
    let pt := monomialDarbouxInv α β a₁_tilde ltilde mtilde
    monomialDarbouxMap α β a₁_bar pt.1 pt.2 =
      (ltilde ^ α₁ * mtilde ^ (α₁ - 1), ltilde ^ (1 - α₁) * mtilde ^ (2 - α₁)) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  dsimp only [monomialDarbouxInv_apply, monomialDarbouxMap_apply]
  rw [Prod.mk.injEq]
  exact ⟨rpow_monomial_compose hltilde hmtilde (by field_simp [h1α]; ring)
      (by field_simp [h1α]; ring),
    rpow_monomial_compose hltilde hmtilde (by field_simp [h1α]; ring)
      (by field_simp [h1α]; ring)⟩

/-- Hyperelliptic planar separation curve
$\varphi(\lambda, \mu, h) = \sigma(\lambda) + \sum_{k=0}^{n-1} h_k \lambda^{\gamma_k} -
\frac{1}{2} f(\lambda)\mu^2$. -/
noncomputable def hyperellipticCurve (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    (lam mu : ℝ) (h : Fin n → ℝ) : ℝ :=
  σ lam + ∑ k : Fin n, h k * lam ^ γ k - (1 / 2) * f lam * mu ^ 2
theorem hyperellipticCurve_def (f σ : ℝ → ℝ) (γ : Fin n → ℕ) (lam mu : ℝ) (h : Fin n → ℝ) :
    hyperellipticCurve f σ γ lam mu h =
      σ lam + ∑ k : Fin n, h k * lam ^ γ k - (1 / 2) * f lam * mu ^ 2 := by
  unfold hyperellipticCurve; rfl
@[simp, grind =] theorem hyperellipticCurve_apply (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    (lam mu : ℝ) (h : Fin n → ℝ) :
    hyperellipticCurve f σ γ lam mu h =
      σ lam + ∑ k : Fin n, h k * lam ^ γ k - (1 / 2) * f lam * mu ^ 2 := by
  unfold hyperellipticCurve; rfl

/-- Darboux map for $c(\lambda, \mu) = \lambda^m$ ($m \in \mathbb{Z}$, $m \ne 1$), parametrized by
$a \in \mathbb{R}$. -/
noncomputable def monomialPowerDarbouxMap (m : ℤ) (a lam mu : ℝ) : ℝ × ℝ :=
  monomialDarbouxMap (m : ℝ) 0 a lam mu

@[simp, grind =] theorem monomialPowerDarbouxMap_apply (m : ℤ) (a lam mu : ℝ) :
    monomialPowerDarbouxMap m a lam mu =
      (lam ^ a * mu ^ ((a - 1) / (1 - (m : ℝ))),
        lam ^ (1 - (m : ℝ) - a) * mu ^ ((2 - (m : ℝ) - a) / (1 - (m : ℝ)))) := by
  simp only [monomialPowerDarbouxMap, monomialDarbouxMap_apply, sub_zero, mul_one]
  congr 3; ring

/-- Inverse Darboux map for $c(\lambda, \mu) = \lambda^m$ ($m \in \mathbb{Z}$, $m \ne 1$). -/
noncomputable def monomialPowerDarbouxInv (m : ℤ) (a lbar mbar : ℝ) : ℝ × ℝ :=
  monomialDarbouxInv (m : ℝ) 0 a lbar mbar

@[simp, grind =] theorem monomialPowerDarbouxInv_apply (m : ℤ) (a lbar mbar : ℝ) :
    monomialPowerDarbouxInv m a lbar mbar =
      (lbar ^ ((2 - (m : ℝ) - a) / (1 - (m : ℝ))) * mbar ^ ((1 - a) / (1 - (m : ℝ))),
        lbar ^ (a + (m : ℝ) - 1) * mbar ^ a) := by
  simp only [monomialPowerDarbouxInv, monomialDarbouxInv_apply, sub_zero, one_mul, mul_one,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · congr 2
    · congr 1; ring
    · rw [← neg_div]; exact congrArg (· / (1 - (m : ℝ))) (by ring : -(a - 1) = 1 - a)
  · exact congrArg (· * mbar ^ a)
      (congrArg (lbar ^ ·) (by ring : -(1 - (m : ℝ) - a) = a + (m : ℝ) - 1))

/-- At $a = 1$ ($m \ne 1$), the Darboux transformation reduces to the shear
$(\bar{\lambda}, \bar{\mu}) = (\lambda, \lambda^{-m}\mu)$ with inverse
$(\lambda, \mu) = (\bar{\lambda}, \bar{\lambda}^m \bar{\mu})$, transforming the hyperelliptic
curve to one with $\bar{f}(\bar{\lambda}) = f(\bar{\lambda})\bar{\lambda}^{2m}$. -/
theorem hyperellipticCurve_shear_transform (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    {m : ℤ} (hm : m ≠ 1) (lbar mbar : ℝ) (h : Fin n → ℝ) :
    monomialPowerDarbouxInv m 1 lbar mbar = (lbar, lbar ^ (m : ℝ) * mbar) ∧
    hyperellipticCurve f σ γ
      (monomialPowerDarbouxInv m 1 lbar mbar).1
      (monomialPowerDarbouxInv m 1 lbar mbar).2 h =
      hyperellipticCurve (fun l ↦ f l * l ^ (2 * m)) σ γ lbar mbar h := by
  have hm1 : 1 - (m : ℝ) ≠ 0 := fun h0 ↦ hm (by exact_mod_cast (sub_eq_zero.mp h0).symm)
  have hinv : monomialPowerDarbouxInv m 1 lbar mbar = (lbar, lbar ^ (m : ℝ) * mbar) := by
    simp only [monomialPowerDarbouxInv_apply, sub_self, zero_div, Real.rpow_zero, mul_one,
      Real.rpow_one, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · have hexp : (2 - (m : ℝ) - 1) / (1 - (m : ℝ)) = 1 := by field_simp [hm1]; ring
      rw [hexp, Real.rpow_one]
    · have hexp2 : (1 : ℝ) + (m : ℝ) - 1 = (m : ℝ) := by ring
      rw [hexp2]
  refine ⟨hinv, ?_⟩
  rw [hinv, hyperellipticCurve_apply, hyperellipticCurve_apply]
  have hpow : (lbar ^ (m : ℝ) * mbar) ^ 2 = lbar ^ (2 * m) * mbar ^ 2 := by
    have hm2 : m * (2 : ℤ) = 2 * m := mul_comm m 2
    rw [mul_pow, Real.rpow_intCast, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, hm2]
  rw [hpow]; ring

/-- Under the shear $a = 1$ with distinct $\bar{\lambda}_1, \dots, \bar{\lambda}_n$, the quadratic
Benenti–Stäckel Hamiltonians `benentiHamiltonian (fun l ↦ f l * l ^ (2 * m)) σ` solve the
transformed hyperelliptic curve. -/
theorem hyperellipticCurve_shear_hamiltonian (f σ : ℝ → ℝ) (m : ℤ)
    {x : Fin (n + n) → ℝ} (hinj : Function.Injective (fun i ↦ lamCoord i x)) (s : Fin n) :
    hyperellipticCurve (fun l ↦ f l * l ^ (2 * m)) σ (fun k : Fin n ↦ n - 1 - k.1)
      (lamCoord s x) (muCoord s x)
      (fun k ↦ benentiHamiltonian (fun l ↦ f l * l ^ (2 * m)) σ k x) = 0 := by
  rw [hyperellipticCurve_apply]
  exact benentiHamiltonian_solves_curve (fun l ↦ f l * l ^ (2 * m)) σ hinj s

/-- At $a = 0$ ($m \neq 1$), the monomial Darboux map and its inverse take the explicit form
$(\bar{\lambda}, \bar{\mu}) = (\mu^{1/(m-1)}, \lambda^{1-m}\mu^{(2-m)/(1-m)})$ and
$(\lambda, \mu) = (\bar{\lambda}^{(2-m)/(1-m)}\bar{\mu}^{1/(1-m)}, \bar{\lambda}^{m-1})$. -/
theorem monomialPowerDarboux_a_zero (m : ℤ) (lam mu lbar mbar : ℝ) :
    monomialPowerDarbouxMap m 0 lam mu =
      (mu ^ (1 / ((m : ℝ) - 1)),
        lam ^ (1 - (m : ℝ)) * mu ^ ((2 - (m : ℝ)) / (1 - (m : ℝ)))) ∧
    monomialPowerDarbouxInv m 0 lbar mbar =
      (lbar ^ ((2 - (m : ℝ)) / (1 - (m : ℝ))) * mbar ^ (1 / (1 - (m : ℝ))),
        lbar ^ ((m : ℝ) - 1)) := by
  simp only [monomialPowerDarbouxMap_apply, monomialPowerDarbouxInv_apply, zero_sub, sub_zero,
    Real.rpow_zero, one_mul, mul_one, Prod.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_⟩
  · congr 1; rw [neg_div, ← div_neg]; congr 1; ring
  · congr 1; ring

/-- At $a = 0, m = 2$, the Darboux transformation reduces to the inversion
$(\bar{\lambda}, \bar{\mu}) = (\mu, \lambda^{-1})$ with inverse
$(\lambda, \mu) = (\bar{\mu}^{-1}, \bar{\lambda})$, transforming the hyperelliptic curve into
the dual hyperelliptic curve with
$\bar{\sigma}(\bar{\mu}) = \sigma(\bar{\mu}^{-1})\bar{\mu}^{\gamma_0}$,
$\bar{f}(\bar{\mu}) = f(\bar{\mu}^{-1})\bar{\mu}^{\gamma_0}$, and
$\bar{\gamma}_k = \gamma_0 - \gamma_k$. -/
theorem hyperellipticCurve_dual_transform [NeZero n] (f σ : ℝ → ℝ) (γ : Fin n → ℕ)
    (hγ : ∀ k : Fin n, γ k ≤ γ 0) {lbar mbar : ℝ} (hmbar : 0 < mbar) (h : Fin n → ℝ) :
    monomialPowerDarbouxInv 2 0 lbar mbar = (mbar⁻¹, lbar) ∧
    mbar ^ (γ 0) * hyperellipticCurve f σ γ
      (monomialPowerDarbouxInv 2 0 lbar mbar).1
      (monomialPowerDarbouxInv 2 0 lbar mbar).2 h =
      hyperellipticCurve
        (fun u ↦ f u⁻¹ * u ^ (γ 0))
        (fun u ↦ σ u⁻¹ * u ^ (γ 0))
        (fun k ↦ γ 0 - γ k) mbar lbar h := by
  have hinv : monomialPowerDarbouxInv 2 0 lbar mbar = (mbar⁻¹, lbar) := by
    simp only [monomialPowerDarbouxInv_apply, Int.cast_ofNat, sub_zero, zero_add,
      Real.rpow_zero, mul_one, Prod.mk.injEq]
    norm_num [Real.rpow_neg_one]
  refine ⟨hinv, ?_⟩
  rw [hinv, hyperellipticCurve_apply, hyperellipticCurve_apply]
  have hsum : mbar ^ (γ 0) * ∑ k : Fin n, h k * (mbar⁻¹) ^ γ k =
      ∑ k : Fin n, h k * mbar ^ (γ 0 - γ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : mbar ^ (γ 0) * (mbar⁻¹) ^ γ k = mbar ^ (γ 0 - γ k) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hγ k)]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hmbar.ne', one_pow, mul_one]
    calc mbar ^ (γ 0) * (h k * (mbar⁻¹) ^ γ k) = h k * (mbar ^ (γ 0) * (mbar⁻¹) ^ γ k) := by ring
      _ = h k * mbar ^ (γ 0 - γ k) := by rw [hpow]
  calc mbar ^ (γ 0) *
        (σ mbar⁻¹ + ∑ k : Fin n, h k * (mbar⁻¹) ^ γ k - (1 / 2) * f mbar⁻¹ * lbar ^ 2)
      = σ mbar⁻¹ * mbar ^ (γ 0) + (mbar ^ (γ 0) * ∑ k : Fin n, h k * (mbar⁻¹) ^ γ k) -
          (1 / 2) * (f mbar⁻¹ * mbar ^ (γ 0)) * lbar ^ 2 := by ring
    _ = _ := by rw [hsum]

end CurveEquivalence

end Papers.arxiv_2401_04673

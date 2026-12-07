module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2405_16271.DiffQuotient

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Concrete Noncommutative and Multi-Graded Infinite-Dimensional Witnesses

This module constructs matrix-entrywise derivation lifts (`mapMatrixDeriv`), proves the central
nilpotency bridge to `HasDistributedMaxPower`, and provides concrete noncommutative and
`MultiIndex`-graded infinite-dimensional witnesses establishing joint satisfiability, non-vacuity
of `multiGradedDiffAlgebra_of_conditions`, and separation between ordinary nilpotency and
distributed maximal powers for Levin and Zuevsky, *The hierarchies of identities and closed
products for multiple complexes* (`arXiv:2405.16271`, Section 6).

## Main declarations

* `Papers.arxiv_2405_16271.mapMatrixDeriv`, `mapMatrixDeriv_apply`:
  entrywise lift of a derivation in `TauCeti.derivationLieAlgebra R S` to `Matrix n n S`.
* `Papers.arxiv_2405_16271.hasDistributedMaxPower_of_central_pow_eq_zero`:
  central nilpotent elements satisfy `HasDistributedMaxPower` in arbitrary associative algebras.
* `Papers.arxiv_2405_16271.MatrixPoly2`, `matrixPolyDiff`,
  `matrixPoly2_maxDiffOrder_and_distributedPower_separation`:
  noncommutative infinite-dimensional separation witness `M₂(ℚ[X₀, X₁])`.
* `Papers.arxiv_2405_16271.TruncPoly2`, `MatrixTruncPoly2`, `matrixTruncPolyDiff`,
  `matrixTruncPoly2_witness`:
  noncommutative infinite-dimensional witness `M₂(ℚ[X₀, X₁] / (X₀²))` with genuine nonzero
  distributed nilpotent elements and maximal differential orders.
* `Papers.arxiv_2405_16271.Poly3`, `poly3Grading`, `poly3GradedAlgebra`, `poly3Diff`,
  `poly3_lemma1_nontrivial_witness`:
  concrete non-degenerate `MultiIndex`-graded infinite-dimensional inhabitation of
  `multiGradedDiffAlgebra_of_conditions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators DirectSum
open TauCeti (derivationLieAlgebra derivationEquivDerivationLieAlgebra)

/-! ### Matrix derivation lifts and central nilpotency bridge -/

section Constructors

/-- Lift a derivation `D : TauCeti.derivationLieAlgebra R S` entrywise to square matrices
`Matrix n n S`. -/
def mapMatrixDeriv {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (n : Type*) [Fintype n] [DecidableEq n] (D : derivationLieAlgebra R S) :
    derivationLieAlgebra R (Matrix n n S) :=
  ⟨{ toFun := fun M ↦ M.map (D : Module.End R S)
     map_add' := fun M N ↦ by ext i j; simp
     map_smul' := fun r M ↦ by ext i j; simp },
    TauCeti.mem_derivationLieAlgebra.mpr fun M N ↦ by
      ext i j
      simp [Matrix.mul_apply, map_sum, TauCeti.derivationLieAlgebra.leibniz,
        Finset.sum_add_distrib]⟩

@[simp]
theorem mapMatrixDeriv_apply {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (n : Type*) [Fintype n] [DecidableEq n] (D : derivationLieAlgebra R S) (M : Matrix n n S)
    (i j : n) :
    (mapMatrixDeriv n D : Module.End R (Matrix n n S)) M i j = (D : Module.End R S) (M i j) :=
  (rfl)

private lemma list_prod_eq_pow_mul_of_central {A : Type*} [Ring A] {x : A}
    (hx : ∀ y : A, x * y = y * x) (L : List A) :
    ∀ (s : Finset (Fin L.length)), (∀ i ∈ s, L[i] = x) → ∃ r : A, L.prod = x ^ s.card * r := by
  induction L with
  | nil =>
    intro s _
    rw [(Finset.eq_empty_iff_forall_notMem (s := s)).mpr fun i ↦ Fin.elim0 i]; exact ⟨1, by simp⟩
  | cons a tl ih =>
    intro s hs
    let s' : Finset (Fin tl.length) := Finset.univ.filter fun i ↦ i.succ ∈ s
    obtain ⟨r, hr⟩ := ih s' fun i hi ↦ by simpa using hs i.succ (Finset.mem_filter.mp hi).2
    have hcard_map : (s'.map ⟨Fin.succ, Fin.succ_injective _⟩).card = s'.card := Finset.card_map _
    by_cases h0 : (0 : Fin (tl.length + 1)) ∈ s
    · have ha : a = x := by simpa using hs 0 h0
      have hdecomp : s = insert 0 (s'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext i; exact Fin.cases (by simp [h0]) (fun j ↦ by simp [s']) i
      have hcard : s.card = s'.card + 1 := by
        rw [hdecomp, Finset.card_insert_of_notMem (by simp), hcard_map]
      exact ⟨r, by rw [List.prod_cons, ha, hr, hcard, pow_succ', mul_assoc]⟩
    · have hdecomp : s = s'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i; exact Fin.cases (by simp [h0]) (fun j ↦ by simp [s']) i
      have hcomm : a * x ^ s'.card = x ^ s'.card * a := Commute.pow_right (hx a).symm s'.card
      exact ⟨a * r, by rw [List.prod_cons, hr, ← mul_assoc, hcomm, mul_assoc, hdecomp, hcard_map]⟩

/-- In any associative (not necessarily commutative) `R`-algebra, a central element `x` satisfying
`x ^ q = 0` has distributed maximal power `q`. -/
theorem hasDistributedMaxPower_of_central_pow_eq_zero {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {x : A} (hx : ∀ y : A, x * y = y * x) {q : ℕ} (hq : x ^ q = 0) :
    HasDistributedMaxPower R x q := by
  rw [hasDistributedMaxPower_iff]; intro l f s hs hfs; rw [multiProd_apply]
  let e : Fin l ≃ Fin (List.ofFn f).length := finCongr (List.length_ofFn (f := f)).symm
  let s' : Finset (Fin (List.ofFn f).length) := s.map e.toEmbedding
  obtain ⟨r, hr⟩ := list_prod_eq_pow_mul_of_central hx (List.ofFn f) s' fun i hi ↦ by
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩; simpa [e] using hfs j hj
  rw [hr, show s'.card = q by rw [Finset.card_map, hs], hq, zero_mul]

end Constructors

/-! ### Concrete noncommutative and multi-graded infinite-dimensional witnesses -/

section Witnesses

private lemma linearIndependent_mvPolynomial_X0_pow {σ : Type*} (i₀ : σ) :
    LinearIndependent ℚ (fun n : ℕ ↦ (MvPolynomial.X i₀ : MvPolynomial σ ℚ) ^ n) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum n hn
  have hcoeff := congrArg (fun p : MvPolynomial σ ℚ ↦ p.coeff (Finsupp.single i₀ n)) hsum
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single n] at hcoeff
  · simpa [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial] using hcoeff
  · intro m _ hmn
    have hne : Finsupp.single i₀ m ≠ Finsupp.single i₀ n := (Finsupp.single_injective i₀).ne hmn
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne]
  · intro hnot; exact absurd hn hnot

private lemma mvPolynomial_not_finite {σ : Type*} (i₀ : σ) :
    ¬ Module.Finite ℚ (MvPolynomial σ ℚ) := by
  intro _
  have := (linearIndependent_mvPolynomial_X0_pow i₀).finite
  exact not_finite ℕ

/-! #### Witness 1: Noncommutative infinite-dimensional differential algebras -/

/-- Noncommutative infinite-dimensional `ℚ`-algebra `M₂(ℚ[X₀, X₁])`. -/
abbrev MatrixPoly2 : Type := Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)

/-- Entrywise partial-derivative directional derivations `∂/∂X₀` and `∂/∂X₁` on `MatrixPoly2`. -/
noncomputable def matrixPolyDiff : DiffDir → derivationLieAlgebra ℚ MatrixPoly2
  | .horiz => mapMatrixDeriv (Fin 2) (derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv 0))
  | .vert => mapMatrixDeriv (Fin 2) (derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv 1))

/-- `MatrixPoly2` is genuinely noncommutative. -/
theorem matrixPoly2_noncommutative : ∃ x y : MatrixPoly2, x * y ≠ y * x := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun hEq ↦ ?_⟩
  have h00 := congrArg (fun M : MatrixPoly2 ↦ M 0 0) hEq
  simp [Matrix.mul_apply, Matrix.single] at h00

/-- `MatrixPoly2` is infinite-dimensional over `ℚ`. -/
theorem matrixPoly2_not_finite : ¬ Module.Finite ℚ MatrixPoly2 := by
  intro _
  let proj00 : MatrixPoly2 →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective proj00 := fun p ↦ ⟨Matrix.single 0 0 p, by
    change (Matrix.single (0 : Fin 2) 0 p) 0 0 = p; simp⟩
  exact mvPolynomial_not_finite (0 : Fin 2) (Module.Finite.of_surjective proj00 hsurj)

/-- The entrywise partial derivations on `MatrixPoly2` satisfy the unit commutation rule. -/
theorem matrixPolyDiff_satisfiesCommRel : SatisfiesCommRel matrixPolyDiff (fun _ _ ↦ 1) := by
  rw [satisfiesCommRel_iff]; intro a b M; ext i j
  cases a <;> cases b <;>
    simp [matrixPolyDiff, TauCeti.derivationEquivDerivationLieAlgebra_apply,
      MvPolynomial.pderiv_comm]

/-- Both directional derivations on `MatrixPoly2` are nonzero. -/
theorem matrixPolyDiff_ne_zero : matrixPolyDiff .horiz ≠ 0 ∧ matrixPolyDiff .vert ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h := congrArg (fun D : derivationLieAlgebra ℚ MatrixPoly2 ↦
      (D : Module.End ℚ MatrixPoly2) (Matrix.single 0 0 (MvPolynomial.X 0)) 0 0) h0
    simp [matrixPolyDiff, TauCeti.derivationEquivDerivationLieAlgebra_apply] at h
  · have h := congrArg (fun D : derivationLieAlgebra ℚ MatrixPoly2 ↦
      (D : Module.End ℚ MatrixPoly2) (Matrix.single 0 0 (MvPolynomial.X 1)) 0 0) h0
    simp [matrixPolyDiff, TauCeti.derivationEquivDerivationLieAlgebra_apply] at h

/-- Separation witness in `MatrixPoly2`: `φ = E₀₁ X₀` is nonzero, has nontrivial first horizontal
derivative and maximal horizontal differential order `2`, satisfies `φ ^ 2 = 0`, yet does NOT
satisfy `HasDistributedMaxPower ℚ φ 2`. -/
theorem matrixPoly2_maxDiffOrder_and_distributedPower_separation :
    let φ : MatrixPoly2 := Matrix.single 0 1 (MvPolynomial.X 0)
    φ ≠ 0 ∧ (matrixPolyDiff .horiz : Module.End ℚ MatrixPoly2) φ ≠ 0 ∧
      HasMaxDiffOrder (matrixPolyDiff .horiz) φ 2 ∧ φ ^ 2 = 0 ∧
      ¬ HasDistributedMaxPower ℚ φ 2 := by
  intro φ; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have h := congrArg (fun M : MatrixPoly2 ↦ M 0 1) h0
    simp [φ, MvPolynomial.X_ne_zero] at h
  · intro h0; have h := congrArg (fun M : MatrixPoly2 ↦ M 0 1) h0
    simp [φ, matrixPolyDiff, TauCeti.derivationEquivDerivationLieAlgebra_apply] at h
  · rw [hasMaxDiffOrder_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [φ, matrixPolyDiff, TauCeti.derivationEquivDerivationLieAlgebra_apply, pow_two,
        mul_apply_eq_comp]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [φ, pow_two, Matrix.mul_apply, Matrix.single]
  · intro hdist
    let e10 : MatrixPoly2 := Matrix.single 1 0 1
    let f : Fin 3 → MatrixPoly2 := ![φ, e10, φ]
    have hzero : multiProd ℚ 3 f = 0 := hdist.apply 3 f {0, 2} (by decide) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> rfl
    have h01 := congrArg (fun M : MatrixPoly2 ↦ M 0 1) hzero
    have hval : multiProd ℚ 3 f 0 1 = MvPolynomial.X 0 ^ 2 := by
      simp [multiProd_apply, List.ofFn_succ, f, φ, e10, Matrix.mul_apply, Matrix.single, pow_two]
    rw [hval] at h01; exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) h01

/-- Truncated polynomial ring `ℚ[X₀, X₁] / (X₀²)`. -/
abbrev TruncPoly2 : Type :=
  MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2}

/-- Noncommutative infinite-dimensional `ℚ`-algebra `M₂(ℚ[X₀, X₁] / (X₀²))`. -/
abbrev MatrixTruncPoly2 : Type := Matrix (Fin 2) (Fin 2) TruncPoly2

private noncomputable def eulerX0Deriv : derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ) :=
  derivationEquivDerivationLieAlgebra
    ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv 0)

private lemma eulerX0Deriv_apply (p : MvPolynomial (Fin 2) ℚ) :
    (eulerX0Deriv : Module.End ℚ (MvPolynomial (Fin 2) ℚ)) p =
      MvPolynomial.X 0 * MvPolynomial.pderiv 0 p := by
  rw [eulerX0Deriv, TauCeti.derivationEquivDerivationLieAlgebra_apply]
  simp [smul_eq_mul]

private lemma eulerX0Deriv_stable :
    ∀ p ∈ Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2},
      (eulerX0Deriv : Module.End ℚ (MvPolynomial (Fin 2) ℚ)) p ∈
        Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2} := by
  intro p hp; rw [Ideal.mem_span_singleton] at hp ⊢; rcases hp with ⟨q, rfl⟩
  refine ⟨(eulerX0Deriv : Module.End ℚ (MvPolynomial (Fin 2) ℚ)) q + 2 * q, ?_⟩
  rw [TauCeti.derivationLieAlgebra.leibniz]
  have hx2 : (eulerX0Deriv : Module.End ℚ (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X 0 ^ 2) =
      2 * MvPolynomial.X 0 ^ 2 := by
    rw [eulerX0Deriv_apply]
    simp only [MvPolynomial.pderiv_pow, Nat.cast_ofNat, MvPolynomial.pderiv_X_self, mul_one]; ring
  rw [hx2]; ring

private lemma pderiv1_stable :
    ∀ p ∈ Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2},
      (derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv (R := ℚ) (1 : Fin 2)) :
        Module.End ℚ (MvPolynomial (Fin 2) ℚ)) p ∈
        Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2} := by
  intro p hp; rw [Ideal.mem_span_singleton] at hp ⊢; rcases hp with ⟨q, rfl⟩
  refine ⟨MvPolynomial.pderiv 1 q, ?_⟩
  rw [TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationEquivDerivationLieAlgebra_apply,
    TauCeti.derivationEquivDerivationLieAlgebra_apply]
  rw [show MvPolynomial.pderiv (R := ℚ) (1 : Fin 2) (MvPolynomial.X 0 ^ 2) = 0 by simp]
  rw [zero_mul, zero_add]

/-- Commuting entrywise derivations `X₀ ∂/∂X₀` and `∂/∂X₁` descended to `MatrixTruncPoly2`. -/
noncomputable def matrixTruncPolyDiff : DiffDir → derivationLieAlgebra ℚ MatrixTruncPoly2
  | .horiz => mapMatrixDeriv (Fin 2) (derivQuotient _ eulerX0Deriv eulerX0Deriv_stable)
  | .vert => mapMatrixDeriv (Fin 2)
      (derivQuotient _ (derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv 1)) pderiv1_stable)

/-- Noncommutative infinite-dimensional witness with genuine nonzero distributed nilpotent element
and maximal differential order: `MatrixTruncPoly2` is noncommutative and infinite-dimensional over
`ℚ`, `matrixTruncPolyDiff` satisfies the unit commutation rule with both differentials nonzero,
`ψ = X₀ · I₂` is nonzero with `HasDistributedMaxPower ℚ ψ 2`, and `η = X₁ · I₂` satisfies
`matrixTruncPolyDiff .vert η ≠ 0` and `HasMaxDiffOrder _ η 2`. -/
theorem matrixTruncPoly2_witness :
    (∃ x y : MatrixTruncPoly2, x * y ≠ y * x) ∧
      ¬ Module.Finite ℚ MatrixTruncPoly2 ∧
      SatisfiesCommRel matrixTruncPolyDiff (fun _ _ ↦ 1) ∧
      matrixTruncPolyDiff .horiz ≠ 0 ∧ matrixTruncPolyDiff .vert ≠ 0 ∧
      (∃ ψ : MatrixTruncPoly2, ψ ≠ 0 ∧ HasDistributedMaxPower ℚ ψ 2) ∧
      (∃ η : MatrixTruncPoly2,
        (matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2) η ≠ 0 ∧
          HasMaxDiffOrder (matrixTruncPolyDiff .vert) η 2) := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2}
  have h1ne0 : (1 : TruncPoly2) ≠ 0 := by
    intro h0; change Ideal.Quotient.mk I 1 = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0; rcases h0 with ⟨q, hq⟩
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff 0) hq
    have hrhs : (MvPolynomial.X (0 : Fin 2) ^ 2 * q).coeff 0 = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']; simp
    rw [MvPolynomial.coeff_one, hrhs] at hc; simp at hc
  have hX0ne0 : Ideal.Quotient.mk I (MvPolynomial.X 0) ≠ 0 := by
    intro h0; rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    rcases h0 with ⟨q, hq⟩
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦
      p.coeff (Finsupp.single (0 : Fin 2) 1)) hq
    have hlhs : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 0 1) = 1 := by simp [MvPolynomial.coeff_X]
    have hrhs : (MvPolynomial.X (0 : Fin 2) ^ 2 * q).coeff (Finsupp.single 0 1) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']; simp
    rw [hlhs, hrhs] at hc; exact one_ne_zero hc
  have hcomm_base : ∀ p : MvPolynomial (Fin 2) ℚ,
      (eulerX0Deriv : Module.End ℚ _) (MvPolynomial.pderiv 1 p) =
        MvPolynomial.pderiv 1 ((eulerX0Deriv : Module.End ℚ _) p) := fun p ↦ by
    rw [eulerX0Deriv_apply, eulerX0Deriv_apply, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul, zero_add,
      MvPolynomial.pderiv_comm]
  have hhoriz_mk : ∀ (M : MatrixTruncPoly2) (i j : Fin 2) (p : MvPolynomial (Fin 2) ℚ),
      M i j = Ideal.Quotient.mk I p →
      (matrixTruncPolyDiff .horiz : Module.End ℚ MatrixTruncPoly2) M i j =
        Ideal.Quotient.mk I ((eulerX0Deriv : Module.End ℚ _) p) := fun M i j p hp ↦ by
    rw [matrixTruncPolyDiff, mapMatrixDeriv_apply, hp]
    exact derivQuotient_mk I eulerX0Deriv eulerX0Deriv_stable p
  have hvert_mk : ∀ (M : MatrixTruncPoly2) (i j : Fin 2) (p : MvPolynomial (Fin 2) ℚ),
      M i j = Ideal.Quotient.mk I p →
      (matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2) M i j =
        Ideal.Quotient.mk I (MvPolynomial.pderiv 1 p) := fun M i j p hp ↦ by
    rw [matrixTruncPolyDiff, mapMatrixDeriv_apply, hp]
    exact (derivQuotient_mk I _ pderiv1_stable p).trans
      (congrArg (Ideal.Quotient.mk I) (TauCeti.derivationEquivDerivationLieAlgebra_apply _ p))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun hEq ↦ ?_⟩
    have h00 := congrArg (fun M : MatrixTruncPoly2 ↦ M 0 0) hEq
    exact h1ne0 (by simpa [Matrix.mul_apply, Matrix.single] using h00)
  · intro _
    let ev1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
      MvPolynomial.aeval ![0, MvPolynomial.X 0]
    have hev1I : ∀ p ∈ I, ev1 p = 0 := by
      intro p hp; rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩; simp [ev1]
    let liftEv1 : TruncPoly2 →ₐ[ℚ] MvPolynomial (Fin 1) ℚ := Ideal.Quotient.liftₐ I ev1 hev1I
    let proj00 : MatrixTruncPoly2 →ₗ[ℚ] TruncPoly2 :=
      { toFun := fun M ↦ M 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r M ↦ by simp [Matrix.smul_apply] }
    let proj : MatrixTruncPoly2 →ₗ[ℚ] MvPolynomial (Fin 1) ℚ := liftEv1.toLinearMap.comp proj00
    have hsurj : Function.Surjective proj := by
      intro p
      let liftP : MvPolynomial (Fin 2) ℚ :=
        MvPolynomial.rename (fun _ : Fin 1 ↦ (1 : Fin 2)) p
      refine ⟨Matrix.single 0 0 (Ideal.Quotient.mk I liftP), ?_⟩
      change liftEv1 (Matrix.single (0 : Fin 2) 0 (Ideal.Quotient.mk I liftP) 0 0) = p
      simp only [Matrix.single_apply]
      change ev1 liftP = p
      have hcomp :
          ev1.comp (MvPolynomial.rename (R := ℚ) (fun _ : Fin 1 ↦ (1 : Fin 2))) =
            AlgHom.id ℚ (MvPolynomial (Fin 1) ℚ) := by
        ext i
        simp [Fin.eq_zero i, ev1]
      exact AlgHom.congr_fun hcomp p
    exact mvPolynomial_not_finite (0 : Fin 1) (Module.Finite.of_surjective proj hsurj)
  · rw [satisfiesCommRel_iff]
    intro a b M; ext i j
    cases a <;> cases b
    · simp
    · rw [one_smul]; obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (M i j)
      rw [hhoriz_mk _ i j _ (hvert_mk M i j p hp.symm),
        hvert_mk _ i j _ (hhoriz_mk M i j p hp.symm), hcomm_base]
    · rw [one_smul]; obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (M i j)
      rw [hvert_mk _ i j _ (hhoriz_mk M i j p hp.symm),
        hhoriz_mk _ i j _ (hvert_mk M i j p hp.symm), hcomm_base]
    · simp
  · intro h0
    let ψ : MatrixTruncPoly2 := (Ideal.Quotient.mk I (MvPolynomial.X 0)) • (1 : MatrixTruncPoly2)
    have h := congrArg (fun D : derivationLieAlgebra ℚ MatrixTruncPoly2 ↦
      (D : Module.End ℚ MatrixTruncPoly2) ψ 0 0) h0
    rw [hhoriz_mk ψ 0 0 (MvPolynomial.X 0) (by simp [ψ]), eulerX0Deriv_apply,
      MvPolynomial.pderiv_X_self, mul_one] at h
    exact hX0ne0 (by simpa using h)
  · intro h0
    let η : MatrixTruncPoly2 := (Ideal.Quotient.mk I (MvPolynomial.X 1)) • (1 : MatrixTruncPoly2)
    have h := congrArg (fun D : derivationLieAlgebra ℚ MatrixTruncPoly2 ↦
      (D : Module.End ℚ MatrixTruncPoly2) η 0 0) h0
    rw [hvert_mk η 0 0 (MvPolynomial.X 1) (by simp [η]), MvPolynomial.pderiv_X_self, map_one] at h
    exact h1ne0 (by simpa using h)
  · let ψ : MatrixTruncPoly2 := (Ideal.Quotient.mk I (MvPolynomial.X 0)) • (1 : MatrixTruncPoly2)
    refine ⟨ψ, ?_, ?_⟩
    · intro h0
      exact hX0ne0 (by simpa [ψ] using congrArg (fun M : MatrixTruncPoly2 ↦ M 0 0) h0)
    · refine hasDistributedMaxPower_of_central_pow_eq_zero (fun M ↦ ?_) ?_
      · simp only [ψ, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
      · have hx20 : (Ideal.Quotient.mk I (MvPolynomial.X 0)) ^ 2 = 0 := by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_singleton _)
        rw [show ψ ^ 2 = ((Ideal.Quotient.mk I (MvPolynomial.X 0)) ^ 2) • (1 : MatrixTruncPoly2) by
          simp only [ψ, pow_two, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]]
        rw [hx20, zero_smul]
  · let η : MatrixTruncPoly2 := (Ideal.Quotient.mk I (MvPolynomial.X 1)) • (1 : MatrixTruncPoly2)
    refine ⟨η, ?_, ?_⟩
    · intro h0; have h := congrArg (fun M : MatrixTruncPoly2 ↦ M 0 0) h0
      rw [hvert_mk η 0 0 (MvPolynomial.X 1) (by simp [η]), MvPolynomial.pderiv_X_self, map_one] at h
      exact h1ne0 h
    · rw [hasMaxDiffOrder_iff]
      have hsq : ((matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2) ^ 2) η =
          (matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2)
            ((matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2) η) :=
        LinearMap.congr_fun (pow_two (matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2)) η
      rw [hsq]
      ext i j
      by_cases hij : i = j
      · subst hij
        have h1 : (matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2) η i i =
            Ideal.Quotient.mk I 1 := by
          rw [hvert_mk η i i (MvPolynomial.X 1) (by simp [η]), MvPolynomial.pderiv_X_self]
        rw [hvert_mk _ i i 1 h1, MvPolynomial.pderiv_one, map_zero, Matrix.zero_apply]
      · have h0 : (matrixTruncPolyDiff .vert : Module.End ℚ MatrixTruncPoly2) η i j =
            Ideal.Quotient.mk I 0 := by
          rw [hvert_mk η i j 0 (by simp [η, Matrix.one_apply_ne hij]), map_zero]
        rw [hvert_mk _ i j 0 h0, map_zero, map_zero, Matrix.zero_apply]

/-! #### Witness 2: Infinite-dimensional `MultiIndex`-graded differential algebra via Lemma 1 -/

/-- Three-variable polynomial algebra `ℚ[X₀, X₁, X₂]` carrying a `MultiIndex`-grading. -/
abbrev Poly3 : Type := MvPolynomial (Fin 3) ℚ

/-- `MultiIndex` weights assigning `-shiftIndex 0`, `-shiftIndex 1`, and
`-(shiftIndex 0 + shiftIndex 1)` to `X₀, X₁, X₂`. -/
noncomputable def poly3Weight : Fin 3 → MultiIndex :=
  ![-shiftIndex 0, -shiftIndex 1, -(shiftIndex 0 + shiftIndex 1)]

/-- Internal `MultiIndex`-grading on `Poly3` via weighted homogeneous polynomials. -/
noncomputable def poly3Grading : MultiIndex → Submodule ℚ Poly3 :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ poly3Weight

/-- Graded algebra instance on `Poly3` for `poly3Grading`. -/
@[instance_reducible]
noncomputable def poly3GradedAlgebra : GradedAlgebra poly3Grading :=
  MvPolynomial.weightedGradedAlgebra ℚ poly3Weight

/-- Directional derivations `∂/∂X₀ + X₁ ∂/∂X₂` and `∂/∂X₁ + X₀ ∂/∂X₂` on `Poly3`. -/
noncomputable def poly3Diff : DiffDir → derivationLieAlgebra ℚ Poly3
  | .horiz =>
    derivationEquivDerivationLieAlgebra
      (MvPolynomial.mkDerivation ℚ ![1, 0, (MvPolynomial.X 1 : Poly3)])
  | .vert =>
    derivationEquivDerivationLieAlgebra
      (MvPolynomial.mkDerivation ℚ ![0, 1, (MvPolynomial.X 0 : Poly3)])

/-- Directional `MultiIndex` shifts `shiftIndex 0` and `shiftIndex 1`. -/
noncomputable def poly3Shift : DiffDir → MultiIndex
  | .horiz => shiftIndex 0
  | .vert => shiftIndex 1

/-- Coherent differential condition `d_horiz (X₂²) = (2 X₀) · X₁ · X₁` on `Poly3`. -/
noncomputable def poly3DiffCond : DiffCondition ℚ Poly3 where
  lhsWord := [(.horiz, 1)]
  lhsElem := MvPolynomial.X 2 ^ 2
  arity := 3
  rhsFactors := ![([], (2 : ℚ) • MvPolynomial.X 0), ([], MvPolynomial.X 1), ([], MvPolynomial.X 1)]

/-- Homogeneous orthogonality condition `0 = d_horiz (X₂) · (X₂ - X₀ X₁)` on `Poly3`
(with `lhs = d_horiz (X₁) = 0` and nonzero `rhs` in `Poly3` vanishing in `Poly3 ⧸ I`). -/
noncomputable def poly3OrthCond : DiffCondition ℚ Poly3 where
  lhsWord := [(.horiz, 1)]
  lhsElem := MvPolynomial.X 1
  arity := 2
  rhsFactors :=
    ![([(.horiz, 1)], MvPolynomial.X 2),
      ([], MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1)]

private lemma poly3Diff_isHomogeneous :
    ∀ a, IsHomogeneousDiff poly3Grading (poly3Shift a) (poly3Diff a) := by
  have hmk : ∀ (v : Fin 3 → Poly3) (sh : MultiIndex),
      (∀ k : Fin 3, v k ∈ poly3Grading (poly3Weight k + sh)) →
      IsHomogeneousDiff poly3Grading sh
        (derivationEquivDerivationLieAlgebra (MvPolynomial.mkDerivation ℚ v)) := by
    intro v sh hv
    rw [isHomogeneousDiff_iff]
    intro g p hp
    rw [TauCeti.derivationEquivDerivationLieAlgebra_apply]
    change (MvPolynomial.mkDerivation ℚ v p).IsWeightedHomogeneous poly3Weight (g + sh)
    have hp' : p.IsWeightedHomogeneous poly3Weight g :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ poly3Weight g p).mp hp
    clear hp
    induction hp' using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact MvPolynomial.isWeightedHomogeneous_zero ℚ poly3Weight _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
    | monomial d r hd =>
      rw [MvPolynomial.mkDerivation_monomial]
      refine (poly3Grading (g + sh)).smul_mem r ?_
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k hk ↦ ?_
      have hdk : 1 ≤ d k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
      have hsingle_le : Finsupp.single k 1 ≤ d := fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simpa using hdk
        · simp [Finsupp.single_eq_of_ne hjk]
      have hwt_sub : Finsupp.weight poly3Weight (d - Finsupp.single k 1) + poly3Weight k = g := by
        have h := congrArg (Finsupp.weight poly3Weight) (tsub_add_cancel_of_le hsingle_le)
        rw [map_add] at h
        have hsingle : Finsupp.weight poly3Weight (Finsupp.single k 1) = poly3Weight k := by
          rw [Finsupp.weight_apply,
            Finsupp.sum_single_index (h := fun i (c : ℕ) ↦ c • poly3Weight i)
              (zero_smul ℕ (poly3Weight k)), one_smul]
        rw [hsingle] at h; exact h.trans hd
      have hmon := MvPolynomial.isWeightedHomogeneous_monomial poly3Weight (d - Finsupp.single k 1)
        (d k : ℚ) rfl
      have hdeg :
          Finsupp.weight poly3Weight (d - Finsupp.single k 1) + (poly3Weight k + sh) = g + sh := by
        rw [← add_assoc, hwt_sub]
      simpa [smul_eq_mul, hdeg] using hmon.mul (hv k)
  intro a
  cases a
  · refine hmk _ _ fun k ↦ ?_
    fin_cases k
    · change (1 : Poly3).IsWeightedHomogeneous poly3Weight (-shiftIndex 0 + shiftIndex 0)
      rw [neg_add_cancel]; exact MvPolynomial.isWeightedHomogeneous_one ℚ poly3Weight
    · exact MvPolynomial.isWeightedHomogeneous_zero ℚ poly3Weight _
    · change (MvPolynomial.X 1 : Poly3).IsWeightedHomogeneous poly3Weight
        (-(shiftIndex 0 + shiftIndex 1) + shiftIndex 0)
      rw [show -(shiftIndex 0 + shiftIndex 1) + shiftIndex 0 = poly3Weight 1 by simp [poly3Weight]]
      exact MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 1
  · refine hmk _ _ fun k ↦ ?_
    fin_cases k
    · exact MvPolynomial.isWeightedHomogeneous_zero ℚ poly3Weight _
    · change (1 : Poly3).IsWeightedHomogeneous poly3Weight (-shiftIndex 1 + shiftIndex 1)
      rw [neg_add_cancel]; exact MvPolynomial.isWeightedHomogeneous_one ℚ poly3Weight
    · change (MvPolynomial.X 0 : Poly3).IsWeightedHomogeneous poly3Weight
        (-(shiftIndex 0 + shiftIndex 1) + shiftIndex 1)
      rw [show -(shiftIndex 0 + shiftIndex 1) + shiftIndex 1 = poly3Weight 0 by simp [poly3Weight]]
      exact MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 0

private lemma poly3Diff_intertwines_ev :
    let ev : Poly3 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
        MvPolynomial.X 0 * MvPolynomial.X 1]
    let dB : DiffDir → derivationLieAlgebra ℚ (MvPolynomial (Fin 2) ℚ) := fun a ↦
      match a with
      | .horiz => derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv 0)
      | .vert => derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv 1)
    ∀ a p, (dB a : Module.End ℚ _) (ev p) = ev ((poly3Diff a : Module.End ℚ _) p) := by
  intro ev dB a p
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show (dB a : Module.End ℚ _) (ev (MvPolynomial.C r)) = 0 by
          simpa [ev] using TauCeti.derivationLieAlgebra.map_algebraMap (dB a) r,
        show (poly3Diff a : Module.End ℚ Poly3) (MvPolynomial.C r) = 0 by
          rw [MvPolynomial.C_eq_algebraMap]
          exact TauCeti.derivationLieAlgebra.map_algebraMap (poly3Diff a) r, map_zero]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p k ih =>
    rw [map_mul, TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz,
      map_add, map_mul, map_mul, ih]
    congr 2
    cases a <;> fin_cases k <;>
      simp [ev, dB, poly3Diff, TauCeti.derivationEquivDerivationLieAlgebra_apply]

/-- Concrete non-degenerate `MultiIndex`-graded infinite-dimensional inhabitation of
`multiGradedDiffAlgebra_of_conditions`: imposing a coherent differential condition
and an arity-2 orthogonality condition (both failing in `Poly3`), maximal differential orders,
maximal distributed powers, and the unit commutation rule yields a nontrivial, infinite-dimensional
`MultiIndex`-graded differential quotient with nonzero differentials in both directions and
infinitely many nonzero graded elements. -/
theorem poly3_lemma1_nontrivial_witness :
    let _ : GradedAlgebra poly3Grading := poly3GradedAlgebra
    let conds : Set (DiffCondition ℚ Poly3) := {poly3DiffCond}
    let orths : Set (DiffCondition ℚ Poly3) := {poly3OrthCond}
    let maxOrds : Set (DiffDir × Poly3 × ℕ) :=
      {(.horiz, MvPolynomial.X 0, 2), (.vert, MvPolynomial.X 1, 2),
        (.horiz, MvPolynomial.X 2, 2)}
    let maxPows : Set (Poly3 × ℕ) :=
      {(MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1, 2)}
    let S := diffAlgebraRelSet ℚ poly3Grading poly3Diff (fun _ _ ↦ 1) conds orths maxOrds maxPows
    let I := (diffTwoSidedIdeal poly3Diff S).asIdeal
    let dQ := quotientDiff poly3Diff S
    ¬ poly3DiffCond.Holds poly3Diff ∧
      ¬ poly3OrthCond.IsOrthogonality poly3Diff ∧
      (DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece poly3Grading I) ∧
        (∀ a, IsHomogeneousDiff (TauCeti.GradedAlgebra.quotientPiece poly3Grading I)
          (poly3Shift a) (dQ a)) ∧
        SatisfiesCommRel dQ (fun _ _ ↦ 1) ∧
        (poly3DiffCond.map (Ideal.Quotient.mkₐ ℚ I)).Holds dQ ∧
        (poly3OrthCond.map (Ideal.Quotient.mkₐ ℚ I)).IsOrthogonality dQ ∧
        HasMaxDiffOrder (dQ .horiz) (Ideal.Quotient.mk I (MvPolynomial.X 0)) 2 ∧
        HasDistributedMaxPower ℚ
          (Ideal.Quotient.mk I (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1)) 2) ∧
      (1 : Poly3 ⧸ I) ≠ 0 ∧
      ¬ Module.Finite ℚ (Poly3 ⧸ I) ∧
      dQ .horiz ≠ 0 ∧
      dQ .vert ≠ 0 ∧
      (∀ n : ℕ, Ideal.Quotient.mk I (MvPolynomial.X 0 ^ n) ≠ 0) := by
  intro _ conds orths maxOrds maxPows S I dQ
  have hconds :
      ∀ c ∈ conds, ∃ degLhs degRhs, c.IsCoherent poly3Grading poly3Shift degLhs degRhs := by
    intro c hc
    rw [Set.mem_singleton_iff] at hc; subst hc
    refine ⟨poly3Weight 2 + poly3Weight 2, ![poly3Weight 0, poly3Weight 1, poly3Weight 1], ?_⟩
    refine (DiffCondition.isCoherent_iff poly3DiffCond poly3Grading poly3Shift _ _).mpr ⟨?_, ?_, ?_⟩
    · change (MvPolynomial.X 2 ^ 2 : Poly3).IsWeightedHomogeneous poly3Weight
        (poly3Weight 2 + poly3Weight 2)
      rw [pow_two]
      exact (MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 2).mul
        (MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 2)
    · intro i; fin_cases i
      · exact (poly3Grading (poly3Weight 0)).smul_mem 2
          (MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 0)
      · exact MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 1
      · exact MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 1
    · change poly3Weight 2 + poly3Weight 2 + (1 • poly3Shift .horiz + 0) =
        ∑ i : Fin 3, (![poly3Weight 0, poly3Weight 1, poly3Weight 1] i + 0)
      rw [Fin.sum_univ_three]
      simp [poly3Weight, poly3Shift]
      abel
  have hsubHom :
      SetLike.IsHomogeneousElem poly3Grading
        (MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 : Poly3) := by
    refine ⟨poly3Weight 2, Submodule.sub_mem _
      (MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 2) ?_⟩
    have hdeg : poly3Weight 0 + poly3Weight 1 = poly3Weight 2 := by simp [poly3Weight]; abel
    rw [← hdeg]
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 0).mul
      (MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 1)
  have horths :
      ∀ c ∈ orths,
        SetLike.IsHomogeneousElem poly3Grading c.lhsElem ∧
          ∀ i, SetLike.IsHomogeneousElem poly3Grading (c.rhsFactors i).2 := by
    intro c hc; rw [Set.mem_singleton_iff] at hc; subst hc
    refine ⟨⟨poly3Weight 1, MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 1⟩, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨poly3Weight 2, MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 2⟩
    · exact hsubHom
  have hmaxOrds : ∀ axp ∈ maxOrds, SetLike.IsHomogeneousElem poly3Grading axp.2.1 := by
    intro axp hmem
    simp only [maxOrds, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨poly3Weight 0, MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 0⟩
    · exact ⟨poly3Weight 1, MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 1⟩
    · exact ⟨poly3Weight 2, MvPolynomial.isWeightedHomogeneous_X ℚ poly3Weight 2⟩
  have hmaxPows : ∀ xq ∈ maxPows, SetLike.IsHomogeneousElem poly3Grading xq.1 := by
    intro xq hmem; rw [Set.mem_singleton_iff] at hmem; subst hmem
    exact hsubHom
  have hL1 := multiGradedDiffAlgebra_of_conditions poly3Grading poly3Diff_isHomogeneous
    (fun _ _ ↦ 1) hconds horths hmaxOrds hmaxPows
  let ev : Poly3 →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
  have hevS : ∀ x ∈ S, ev x = 0 := by
    intro x hx; rw [mem_diffAlgebraRelSet] at hx
    rcases hx with hcomm | hcond | horth | hord | hpow
    · rcases mem_commRelSet.mp hcomm with ⟨a, b, _, p, _, rfl⟩
      rw [map_sub, map_smul, one_smul, ← poly3Diff_intertwines_ev, ← poly3Diff_intertwines_ev,
        ← poly3Diff_intertwines_ev, ← poly3Diff_intertwines_ev]
      cases a <;> cases b <;>
        simp [TauCeti.derivationEquivDerivationLieAlgebra_apply, MvPolynomial.pderiv_comm]
    · rcases mem_condRelSet.mp hcond with ⟨c, hc, rfl⟩
      rw [Set.mem_singleton_iff] at hc; subst hc
      rw [DiffCondition.rel_def, map_sub, DiffCondition.lhs_def, DiffCondition.rhs_def,
        ← evalDiffWord_algHom ev poly3Diff_intertwines_ev, multiProd_algHom, multiProd_apply]
      simp [poly3DiffCond, ev, List.ofFn_succ, TauCeti.derivationEquivDerivationLieAlgebra_apply,
        Algebra.smul_def, map_ofNat]
      ring
    · rcases mem_orthRelSet.mp horth with ⟨c, hc, rfl | rfl⟩
      · rw [Set.mem_singleton_iff] at hc; subst hc
        rw [DiffCondition.lhs_def, ← evalDiffWord_algHom ev poly3Diff_intertwines_ev]
        simp [poly3OrthCond, ev, TauCeti.derivationEquivDerivationLieAlgebra_apply]
      · rw [Set.mem_singleton_iff] at hc; subst hc
        rw [DiffCondition.rhs_def, multiProd_algHom, multiProd_apply]
        simp [poly3OrthCond, ev, List.ofFn_succ]
    · rcases mem_maxOrdRelSet.mp hord with ⟨a, p, n, hmem, rfl⟩
      rw [← pow_algHom_of_comm_diff ev (poly3Diff_intertwines_ev a)]
      simp only [maxOrds, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp [ev, TauCeti.derivationEquivDerivationLieAlgebra_apply, pow_two, mul_apply_eq_comp]
    · rcases mem_maxPowRelSet.mp hpow with ⟨u, q, hmem, l, f, s, hs, hfs, _, rfl⟩
      rw [Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
      rw [multiProd_algHom]
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact multiProd_eq_zero_of_exists_zero ℚ ⟨i, by rw [hfs i hi]; simp [ev]⟩
  let liftEv : Poly3 ⧸ I →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    liftDiffQuotient S ev poly3Diff_intertwines_ev hevS
  have hnotHolds : ¬ poly3DiffCond.Holds poly3Diff := by
    intro hholds; rw [DiffCondition.holds_iff] at hholds
    let ev0 : Poly3 →ₐ[ℚ] ℚ := MvPolynomial.aeval ![0, 1, 1]
    have h := congrArg ev0 hholds
    have hlhs : ev0 (poly3DiffCond.lhs poly3Diff) = 2 := by
      rw [DiffCondition.lhs_def]
      simp [poly3DiffCond, poly3Diff, ev0, pow_two,
        TauCeti.derivationEquivDerivationLieAlgebra_apply, TauCeti.derivationLieAlgebra.leibniz]
      norm_num
    have hrhs : ev0 (poly3DiffCond.rhs poly3Diff) = 0 := by
      rw [DiffCondition.rhs_def, multiProd_apply]; simp [poly3DiffCond, ev0, List.ofFn_succ]
    rw [hlhs, hrhs] at h; norm_num at h
  have hnotOrth : ¬ poly3OrthCond.IsOrthogonality poly3Diff := by
    intro horth
    let ev0 : Poly3 →ₐ[ℚ] ℚ := MvPolynomial.aeval ![0, 1, 1]
    have h := congrArg ev0 ((DiffCondition.isOrthogonality_iff _ _).mp horth).2
    have hrhs : ev0 (poly3OrthCond.rhs poly3Diff) = 1 := by
      rw [DiffCondition.rhs_def, multiProd_apply]
      simp [poly3OrthCond, poly3Diff, ev0, List.ofFn_succ,
        TauCeti.derivationEquivDerivationLieAlgebra_apply]
    rw [hrhs, map_zero] at h; norm_num at h
  refine ⟨hnotHolds, hnotOrth,
    ⟨hL1.1, hL1.2.1, hL1.2.2.2.1, hL1.2.2.2.2.1 poly3DiffCond (Set.mem_singleton _),
      hL1.2.2.2.2.2.1 poly3OrthCond (Set.mem_singleton _),
      hL1.2.2.2.2.2.2.1 .horiz (MvPolynomial.X 0) 2 (by simp [maxOrds]),
      hL1.2.2.2.2.2.2.2 _ 2 (Set.mem_singleton _)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h10; have h := congrArg liftEv h10; simp at h
  · intro _
    have hsurj : Function.Surjective liftEv.toLinearMap := fun p ↦ by
      let liftP : Poly3 := MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) p
      refine ⟨Ideal.Quotient.mk I liftP, ?_⟩
      change liftEv (Ideal.Quotient.mk I liftP) = p; rw [liftDiffQuotient_mk]
      have hcomp : ev.comp (MvPolynomial.rename (R := ℚ) (Fin.castSucc : Fin 2 → Fin 3)) =
          AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by ext k; fin_cases k <;> simp [ev]
      exact AlgHom.congr_fun hcomp p
    exact mvPolynomial_not_finite (0 : Fin 2) (Module.Finite.of_surjective liftEv.toLinearMap hsurj)
  · intro h0
    have h := congrArg (fun D : derivationLieAlgebra ℚ (Poly3 ⧸ I) ↦
      liftEv ((D : Module.End ℚ (Poly3 ⧸ I)) (Ideal.Quotient.mk I (MvPolynomial.X 0)))) h0
    have hval : liftEv ((dQ .horiz : Module.End ℚ _) (Ideal.Quotient.mk I (MvPolynomial.X 0))) =
        1 := by
      simp only [dQ, I, quotientDiff_mk, liftEv, liftDiffQuotient_mk]
      simp [ev, poly3Diff, TauCeti.derivationEquivDerivationLieAlgebra_apply]
    rw [hval] at h; simp at h
  · intro h0
    have h := congrArg (fun D : derivationLieAlgebra ℚ (Poly3 ⧸ I) ↦
      liftEv ((D : Module.End ℚ (Poly3 ⧸ I)) (Ideal.Quotient.mk I (MvPolynomial.X 1)))) h0
    have hval : liftEv ((dQ .vert : Module.End ℚ _) (Ideal.Quotient.mk I (MvPolynomial.X 1))) =
        1 := by
      simp only [dQ, I, quotientDiff_mk, liftEv, liftDiffQuotient_mk]
      simp [ev, poly3Diff, TauCeti.derivationEquivDerivationLieAlgebra_apply]
    rw [hval] at h; simp at h
  · intro n h0
    have h := congrArg liftEv h0
    have hval : liftEv (Ideal.Quotient.mk I (MvPolynomial.X 0 ^ n)) =
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ n := by
      rw [liftDiffQuotient_mk]; simp [ev]
    rw [hval, map_zero] at h
    exact pow_ne_zero n (MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2)) h

end Witnesses

end Papers.arxiv_2405_16271

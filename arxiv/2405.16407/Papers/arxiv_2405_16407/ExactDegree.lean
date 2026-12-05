module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16407.GenericAlgebra
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Exact Extension Degrees for `K(A, x) / K(A, p₁(Ax), ..., pₙ(Ax))`

This file proves `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!` for all `n ≤ m` over a field `K` of
characteristic zero, following Section 2.2 of Hao Liang, Jingyu Lu, Manolis C. Tsakiris, and Lihong
Zhi, *Unlabeled Sensing Using Rank-One Moment Matrix Completion* (arXiv:2405.16407v1), under
standard Lean axioms.

## Main declarations
* `Papers.«arxiv-2405.16407».finrank_fieldKAp_square_eq_factorial`: degree `n!` for `m = n`.
* `Papers.«arxiv-2405.16407».finrank_fieldKAp_n_eq_factorial`: degree `n!` for all `n ≤ m`.

## Source correspondence
* Section 2.2 (`\label{2.2}`) of `arxiv.tex` (`arXiv:2405.16407v1`).
-/

namespace Papers.arxiv_2405_16407

open MvPolynomial

public section ExactDegree

/-! ### Step 1: Exact degree `n!` for `m = n` via `n!` field automorphisms -/

private noncomputable def detSquarePoly (n : ℕ) (K : Type*) [CommRing K] : PolyRing n n K :=
  (Matrix.of fun i j : Fin n ↦ (X (.inl (i, j)) : PolyRing n n K)).det

private lemma detSquarePoly_ne_zero (n : ℕ) (K : Type*) [Field K] :
    detSquarePoly n K ≠ 0 := by
  intro h0
  let pt : Var n n → K := fun | .inl (i, j) => (if i = j then 1 else 0) | .inr _ => 0
  have h1 := congrArg (eval pt) h0
  rw [detSquarePoly, RingHom.map_det, map_zero] at h1
  have hmat : (eval pt).mapMatrix (Matrix.of fun i j : Fin n ↦
      (X (.inl (i, j)) : PolyRing n n K)) = 1 := by
    ext i j; simp [pt, Matrix.one_apply]
  rw [hmat, Matrix.det_one] at h1
  exact one_ne_zero h1

private noncomputable def genericSquareMatrix (n : ℕ) (K : Type*) [Field K] :
    Matrix (Fin n) (Fin n) (FuncField n n K) :=
  Matrix.of fun i j ↦ algebraMap (PolyRing n n K) (FuncField n n K) (X (.inl (i, j)))

private lemma det_genericSquareMatrix_ne_zero (n : ℕ) (K : Type*) [Field K] :
    (genericSquareMatrix n K).det ≠ 0 := by
  have heq : (genericSquareMatrix n K).det =
      algebraMap (PolyRing n n K) (FuncField n n K) (detSquarePoly n K) := by
    rw [detSquarePoly, RingHom.map_det]
    rfl
  rw [heq]
  exact fun h ↦ detSquarePoly_ne_zero n K
    ((IsFractionRing.injective (PolyRing n n K) (FuncField n n K)) (by rwa [map_zero]))

private noncomputable def permVector (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin n)) :
    Fin n → FuncField n n K :=
  Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
    algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (σ i))

private lemma mulVec_genericSquareMatrix_permVector (n : ℕ) (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin n)) :
    Matrix.mulVec (genericSquareMatrix n K) (permVector n K σ) = fun i ↦
      algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (σ i)) := by
  rw [permVector, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_genericSquareMatrix_ne_zero n K)),
    Matrix.one_mulVec]

private noncomputable def permPolyHom (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin n)) :
    PolyRing n n K →ₐ[K] FuncField n n K :=
  MvPolynomial.aeval fun v : Var n n ↦ match v with
    | .inl p => algebraMap (PolyRing n n K) (FuncField n n K) (X (.inl p))
    | .inr j => permVector n K σ j

private lemma permPolyHom_axEntry (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    permPolyHom n K σ (axEntry n n K i) =
      algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (σ i)) := by
  have h := congrFun (mulVec_genericSquareMatrix_permVector n K σ) i
  rw [axEntry_def, axEntry_def]
  rw [axEntry_def] at h
  simpa [permPolyHom, Matrix.mulVec, dotProduct, genericSquareMatrix] using h

private lemma permPolyHom_axPowerSum (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin n))
    (k : ℕ) :
    permPolyHom n K σ (axPowerSum n n K k) =
      algebraMap (PolyRing n n K) (FuncField n n K) (axPowerSum n n K k) := by
  rw [axPowerSum_def]
  simp only [map_sum, map_pow, permPolyHom_axEntry]
  exact Equiv.sum_comp σ fun i ↦
    algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K i) ^ k

private noncomputable def linInvPolyHom (n : ℕ) (K : Type*) [Field K] :
    PolyRing n n K →ₐ[K] FuncField n n K :=
  MvPolynomial.aeval fun v : Var n n ↦ match v with
    | .inl p => algebraMap (PolyRing n n K) (FuncField n n K) (X (.inl p))
    | .inr j =>
      (Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
        algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) j

private noncomputable def linFwdPolyHom (n : ℕ) (K : Type*) [CommRing K] :
    PolyRing n n K →ₐ[K] PolyRing n n K :=
  MvPolynomial.aeval fun v : Var n n ↦ match v with
    | .inl p => X (.inl p)
    | .inr i => axEntry n n K i

private lemma linInvPolyHom_comp_linFwd (n : ℕ) (K : Type*) [Field K] :
    (linInvPolyHom n K).comp (linFwdPolyHom n K) =
      IsScalarTower.toAlgHom K (PolyRing n n K) (FuncField n n K) := by
  have hmul : Matrix.mulVec (genericSquareMatrix n K)
      (Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
        algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) =
      fun i ↦ algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i)) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_genericSquareMatrix_ne_zero n K)),
      Matrix.one_mulVec]
  ext v
  rcases v with p | i
  · simp [linInvPolyHom, linFwdPolyHom]
  · have hi := congrFun hmul i
    simp only [AlgHom.comp_apply, linFwdPolyHom, aeval_X]
    rw [axEntry_def]
    simpa [linInvPolyHom, Matrix.mulVec, dotProduct, genericSquareMatrix] using hi

private lemma linFwdPolyHom_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (linFwdPolyHom n K) := by
  intro f g hfg
  have heq := congrArg (linInvPolyHom n K) hfg
  change ((linInvPolyHom n K).comp (linFwdPolyHom n K)) f =
    ((linInvPolyHom n K).comp (linFwdPolyHom n K)) g at heq
  rw [linInvPolyHom_comp_linFwd] at heq
  exact (IsFractionRing.injective (PolyRing n n K) (FuncField n n K)) heq

private lemma mapMatrix_inv_genericSquareMatrix {n : ℕ} {K : Type*} [Field K]
    (φ : FuncField n n K →+* FuncField n n K)
    (hA : φ.mapMatrix (genericSquareMatrix n K) = genericSquareMatrix n K) :
    φ.mapMatrix (genericSquareMatrix n K)⁻¹ = (genericSquareMatrix n K)⁻¹ := by
  have h1 := congrArg φ.mapMatrix
    (Matrix.mul_nonsing_inv (genericSquareMatrix n K)
      (isUnit_iff_ne_zero.mpr (det_genericSquareMatrix_ne_zero n K)))
  rw [map_mul, hA, map_one] at h1
  have h2 := congrArg (fun M ↦ (genericSquareMatrix n K)⁻¹ * M) h1
  rwa [← mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (det_genericSquareMatrix_ne_zero n K)),
    one_mul, mul_one] at h2

private lemma map_mulVec_inv_genericSquareMatrix {n : ℕ} {K : Type*} [Field K]
    (φ : FuncField n n K →ₐ[K] FuncField n n K)
    (hA : φ.toRingHom.mapMatrix (genericSquareMatrix n K) = genericSquareMatrix n K)
    (σ : Equiv.Perm (Fin n))
    (hX : ∀ i : Fin n,
      φ (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) =
        algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (σ i)))
    (j : Fin n) :
    φ ((Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
        algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) j) =
      ∑ i : Fin n, (genericSquareMatrix n K)⁻¹ j i *
        algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (σ i)) := by
  have hinv := mapMatrix_inv_genericSquareMatrix φ.toRingHom hA
  have hvec : (Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
      algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) j =
      ∑ i : Fin n, (genericSquareMatrix n K)⁻¹ j i *
        algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i)) := rfl
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : φ ((genericSquareMatrix n K)⁻¹ j i) = (genericSquareMatrix n K)⁻¹ j i :=
    congrFun (congrFun hinv j) i
  rw [map_mul, hij, hX i]

private lemma linInvPolyHom_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (linInvPolyHom n K) := by
  have hinv_mul : Matrix.mulVec (genericSquareMatrix n K)⁻¹
      (Matrix.mulVec (genericSquareMatrix n K) fun j ↦
        algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j))) =
      fun j ↦ algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j)) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_genericSquareMatrix_ne_zero n K)),
      Matrix.one_mulVec]
  let fwdFrac : FuncField n n K →ₐ[K] FuncField n n K :=
    IsFractionRing.liftAlgHom (K := FuncField n n K)
      (g := (IsScalarTower.toAlgHom K (PolyRing n n K) (FuncField n n K)).comp
        (linFwdPolyHom n K))
      ((IsFractionRing.injective (PolyRing n n K) (FuncField n n K)).comp
        (linFwdPolyHom_injective n K))
  have hcomp : fwdFrac.comp (linInvPolyHom n K) =
      IsScalarTower.toAlgHom K (PolyRing n n K) (FuncField n n K) := by
    ext v
    rcases v with p | j
    · simp [fwdFrac, linInvPolyHom, linFwdPolyHom]
    · simp only [AlgHom.comp_apply, linInvPolyHom, aeval_X, IsScalarTower.coe_toAlgHom']
      have hA_fix : fwdFrac.toRingHom.mapMatrix (genericSquareMatrix n K) =
          genericSquareMatrix n K := by
        ext k l
        simp [fwdFrac, genericSquareMatrix, linFwdPolyHom]
      have hX : ∀ i : Fin n,
          fwdFrac (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) =
            algebraMap (PolyRing n n K) (FuncField n n K)
              (axEntry n n K ((1 : Equiv.Perm (Fin n)) i)) := fun i ↦ by
        simp [fwdFrac, linFwdPolyHom]
      rw [map_mulVec_inv_genericSquareMatrix fwdFrac hA_fix 1 hX j]
      have hj := congrFun hinv_mul j
      have heq : ∑ i : Fin n, (genericSquareMatrix n K)⁻¹ j i *
          algebraMap (PolyRing n n K) (FuncField n n K)
            (axEntry n n K ((1 : Equiv.Perm (Fin n)) i)) =
          Matrix.mulVec (genericSquareMatrix n K)⁻¹
            (Matrix.mulVec (genericSquareMatrix n K) fun j ↦
              algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j))) j := by
        simp only [Equiv.Perm.one_apply, Matrix.mulVec, dotProduct, genericSquareMatrix]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [axEntry_def, map_sum]
        simp only [map_mul, Matrix.of_apply]
      rw [heq]
      exact hj
  intro f g hfg
  have heq := congrArg fwdFrac hfg
  change (fwdFrac.comp (linInvPolyHom n K)) f = (fwdFrac.comp (linInvPolyHom n K)) g at heq
  rw [hcomp] at heq
  exact (IsFractionRing.injective (PolyRing n n K) (FuncField n n K)) heq

private lemma permPolyHom_injective (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permPolyHom n K σ) := by
  let ren : PolyRing n n K ≃ₐ[K] PolyRing n n K :=
    MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) σ)
  let fwdRenFrac : FuncField n n K →ₐ[K] FuncField n n K :=
    IsFractionRing.liftAlgHom (K := FuncField n n K)
      (g := (IsScalarTower.toAlgHom K (PolyRing n n K) (FuncField n n K)).comp
        ((linFwdPolyHom n K).comp ren.toAlgHom))
      ((IsFractionRing.injective (PolyRing n n K) (FuncField n n K)).comp
        ((linFwdPolyHom_injective n K).comp ren.injective))
  have hrel : permPolyHom n K σ = fwdRenFrac.comp (linInvPolyHom n K) := by
    ext v
    rcases v with p | j
    · simp [permPolyHom, fwdRenFrac, linInvPolyHom, linFwdPolyHom, ren]
    · simp only [permPolyHom, AlgHom.comp_apply, linInvPolyHom, aeval_X]
      have hA_fix : fwdRenFrac.toRingHom.mapMatrix (genericSquareMatrix n K) =
          genericSquareMatrix n K := by
        ext k l
        simp [fwdRenFrac, genericSquareMatrix, linFwdPolyHom, ren]
      have hX : ∀ i : Fin n,
          fwdRenFrac (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) =
            algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (σ i)) := fun i ↦ by
        simp [fwdRenFrac, linFwdPolyHom, ren]
      rw [map_mulVec_inv_genericSquareMatrix fwdRenFrac hA_fix σ hX j]
      rfl
  rw [hrel]
  exact fwdRenFrac.injective.comp (linInvPolyHom_injective n K)

private noncomputable def permFieldEnd (n : ℕ) (K : Type*) [Field K] (σ : Equiv.Perm (Fin n)) :
    FuncField n n K →ₐ[fieldKAp n n K n] FuncField n n K :=
  let base : FuncField n n K →ₐ[K] FuncField n n K :=
    IsFractionRing.liftAlgHom (K := FuncField n n K) (g := permPolyHom n K σ)
      (permPolyHom_injective n K σ)
  { base with
    commutes' := fun z ↦ by
      let eqF : IntermediateField K (FuncField n n K) :=
        { base.equalizer (AlgHom.id K (FuncField n n K)) with
          inv_mem' := fun {x} hx ↦ by
            change base x⁻¹ = x⁻¹
            rw [map_inv₀]
            exact congrArg Inv.inv hx }
      have hle : fieldKAp n n K n ≤ eqF := by
        rw [fieldKAp_def, IntermediateField.adjoin_le_iff]
        rintro y (⟨p, rfl⟩ | ⟨k, _, _, rfl⟩)
        · change base _ = _
          simp [base, permPolyHom]
        · change base _ = _
          simp [base, permPolyHom_axPowerSum]
      exact hle z.2 }

private lemma permFieldEnd_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (permFieldEnd n K) := by
  intro σ₁ σ₂ h
  ext i
  have hax : ∀ τ : Equiv.Perm (Fin n),
      permFieldEnd n K τ (algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K i)) =
        algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (τ i)) := by
    intro τ
    change IsFractionRing.lift (permPolyHom_injective n K τ)
      (algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K i)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact permPolyHom_axEntry n K τ i
  have heq := congrArg (fun f ↦
    f (algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K i))) h
  rw [hax σ₁, hax σ₂] at heq
  have hpoly : axEntry n n K (σ₁ i) = axEntry n n K (σ₂ i) :=
    (IsFractionRing.injective (PolyRing n n K) (FuncField n n K)) heq
  by_contra hne
  have hne_fin : σ₂ i ≠ σ₁ i := fun he ↦ hne (congrArg Fin.val he.symm)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 i
  let pt : Var n n → K := fun v ↦ match v with
    | .inl (r, j) => if r = σ₁ i ∧ j.1 = 0 then 1 else 0
    | .inr j => if j.1 = 0 then 1 else 0
  have hev := congrArg (eval pt) hpoly
  have hev1 : eval pt (axEntry n n K (σ₁ i)) = 1 := by
    rw [axEntry_def]
    simp only [map_sum, map_mul, eval_X, pt, true_and]
    rw [Finset.sum_eq_single ⟨0, hn0⟩]
    · simp
    · intro j _ hj; simp [show j.1 ≠ 0 from fun h0 ↦ hj (Fin.ext h0)]
    · simp
  have hev2 : eval pt (axEntry n n K (σ₂ i)) = 0 := by
    rw [axEntry_def]
    simp [pt, hne_fin]
  rw [hev1, hev2] at hev
  exact one_ne_zero hev

/-- Exact extension degree at `m = n`: `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!`. -/
theorem finrank_fieldKAp_square_eq_factorial (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Module.finrank (fieldKAp n n K n) (FuncField n n K) = n.factorial := by
  let F := fieldKAp n n K n
  let L := FuncField n n K
  have _ : FiniteDimensional F L := finiteDimensional_fieldKAp_n le_rfl K
  refine le_antisymm (finrank_fieldKAp_n_le_factorial le_rfl K) ?_
  calc n.factorial
    _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ ≤ Fintype.card (L →ₐ[F] L) :=
      Fintype.card_le_of_injective (permFieldEnd n K) (permFieldEnd_injective n K)
    _ ≤ Module.finrank F L := AlgHom.card_le

/-! ### Step 2: Partial zeroing of extra matrix entries and single-entry specialization -/

/-- Matrix entries `(i, j)` in rows `i ≥ n`, zeroed out in the specialization induction. -/
@[expose] def extraEntries (m n : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ n ≤ p.1.1

lemma mem_extraEntries {m n : ℕ} {p : Fin m × Fin n} :
    p ∈ extraEntries m n ↔ n ≤ p.1.1 := by
  simp [extraEntries]

/-- Specialized `i`-th entry `(A_S x)_i` with matrix variables in `S` set to `0`. -/
@[expose] noncomputable def axEntryS {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) (i : Fin m) : PolyRing m n K :=
  ∑ j : Fin n, (if (i, j) ∈ S then (0 : PolyRing m n K) else X (.inl (i, j))) * X (.inr j)

lemma axEntryS_def {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) (i : Fin m) :
    axEntryS K S i =
      ∑ j : Fin n, (if (i, j) ∈ S then (0 : PolyRing m n K) else X (.inl (i, j))) * X (.inr j) :=
  rfl

/-- Specialized `k`-th power sum `p_k(A_S x)` with matrix entries in `S` set to `0`. -/
@[expose] noncomputable def axPowerSumS {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) (k : ℕ) : PolyRing m n K :=
  ∑ i : Fin m, axEntryS K S i ^ k

lemma axPowerSumS_def {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) (k : ℕ) :
    axPowerSumS K S k = ∑ i : Fin m, axEntryS K S i ^ k := rfl

/-- Specialized generator family `(A_{ij}, p₁(A_S x), ..., pₙ(A_S x))`. -/
@[expose] noncomputable def pFamS {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) : Var m n → PolyRing m n K
  | .inl p => X (.inl p)
  | .inr k => axPowerSumS K S (k.1 + 1)

lemma pFamS_inl {m n : ℕ} (K : Type*) [CommRing K] (S : Finset (Fin m × Fin n))
    (p : Fin m × Fin n) : pFamS K S (.inl p) = X (.inl p) := rfl

lemma pFamS_inr {m n : ℕ} (K : Type*) [CommRing K] (S : Finset (Fin m × Fin n)) (k : Fin n) :
    pFamS K S (.inr k) = axPowerSumS K S (k.1 + 1) := rfl

lemma pFamS_empty {m n : ℕ} (K : Type*) [CommRing K] :
    pFamS K (∅ : Finset (Fin m × Fin n)) = pFam m n K := by
  ext v
  rcases v with p | k
  · rw [pFam_inl]; rfl
  · rw [pFam_inr, axPowerSum_def]
    simp [pFamS, axPowerSumS, axEntryS, axEntry_def]

private noncomputable def stdPointS (m n : ℕ) (K : Type*) [CommRing K] : Var m n → K
  | .inl (i, j) => if i.1 = j.1 then 1 else 0
  | .inr j => (j.1 : K) + 1

lemma algebraicIndependent_pFamS {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [CharZero K] {S : Finset (Fin m × Fin n)} (hS : S ⊆ extraEntries m n) :
    AlgebraicIndependent K (pFamS K S) := by
  classical
  refine TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt
    (v := stdPointS m n K) ?_
  set J := TauCeti.jacobiMatrixAt (pFamS K S) (stdPointS m n K)
  have hev_entry : ∀ i : Fin m,
      eval (stdPointS m n K) (axEntryS K S i) =
        if i.1 < n then (i.1 : K) + 1 else 0 := by
    intro i
    simp only [axEntryS, map_sum, map_mul, eval_X, stdPointS]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · have hnotS : (i, (⟨i.1, hi⟩ : Fin n)) ∉ S := by
          intro hm
          have hex := Finset.mem_filter.mp (hS hm)
          exact absurd hex.2 (not_le.mpr hi)
        simp [hnotS, stdPointS]
      · intro j _ hj
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        by_cases hjS : (i, j) ∈ S
        · simp [hjS]
        · simp [hjS, stdPointS, hne]
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 ≠ j.1 := by omega
      by_cases hjS : (i, j) ∈ S
      · simp [hjS]
      · simp [hjS, stdPointS, hne]
  have hJ_inl : ∀ (p : Fin m × Fin n) (col : Var m n),
      J (.inl p) col = if col = .inl p then 1 else 0 := by
    intro p col
    simp [J, TauCeti.jacobiMatrixAt_apply, pFamS, pderiv_X, Pi.single_apply, eq_comm]
  have hJ_inr : ∀ k j : Fin n,
      J (.inr k) (.inr j) = ((k.1 : K) + 1) * ((j.1 : K) + 1) ^ k.1 := by
    intro k j
    simp only [J, TauCeti.jacobiMatrixAt_apply, pFamS, axPowerSumS]
    rw [map_sum]
    have hpderiv : ∀ i : Fin m,
        pderiv (.inr j) (axEntryS K S i ^ (k.1 + 1)) =
          (k.1 + 1 : ℕ) • (axEntryS K S i ^ k.1 * pderiv (.inr j) (axEntryS K S i)) := by
      intro i
      rw [Derivation.leibniz_pow]
      simp
    simp only [hpderiv, map_sum, map_nsmul, map_mul, map_pow]
    have hder : ∀ i : Fin m,
        pderiv (.inr j) (axEntryS K S i) =
          if (i, j) ∈ S then 0 else X (.inl (i, j)) := by
      intro i
      simp only [axEntryS, map_sum, Derivation.leibniz, pderiv_X]
      rw [Finset.sum_eq_single j]
      · split_ifs <;> simp
      · intro j' _ hj'
        have h2 : (Sum.inr j' : Var m n) ≠ .inr j := fun h ↦ hj' (Sum.inr.inj h)
        split_ifs <;> simp [Ne.symm h2]
      · simp
    simp only [hder, hev_entry]
    rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hnm⟩]
    · have hnotS : ((⟨j.1, lt_of_lt_of_le j.2 hnm⟩ : Fin m), j) ∉ S := by
        intro hm
        have hex := Finset.mem_filter.mp (hS hm)
        exact absurd hex.2 (not_le.mpr j.2)
      simp [hnotS, stdPointS, Nat.cast_add, Nat.cast_one]
    · intro i _ hi
      have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
      by_cases hiS : (i, j) ∈ S
      · simp [hiS]
      · simp [hiS, stdPointS, hne]
    · simp
  have hJ_det : J.det ≠ 0 := by
    let A : Matrix (Fin m × Fin n) (Fin m × Fin n) K := Matrix.of fun p q ↦ J (.inl p) (.inl q)
    let B : Matrix (Fin m × Fin n) (Fin n) K := Matrix.of fun p j ↦ J (.inl p) (.inr j)
    let C : Matrix (Fin n) (Fin m × Fin n) K := Matrix.of fun k q ↦ J (.inr k) (.inl q)
    let D : Matrix (Fin n) (Fin n) K := Matrix.of fun k j ↦ J (.inr k) (.inr j)
    have hJ_eq : J = Matrix.fromBlocks A B C D := by
      ext r c; rcases r with r | r <;> rcases c with c | c <;> rfl
    have hA : A = 1 := by
      ext p q; simp [A, hJ_inl, Matrix.one_apply, eq_comm]
    have hB : B = 0 := by
      ext p j; simp [B, hJ_inl]
    have hD : D = Matrix.diagonal (fun k : Fin n ↦ (k.1 : K) + 1) *
        Matrix.transpose (Matrix.vandermonde (fun j : Fin n ↦ (j.1 : K) + 1)) := by
      ext k j
      simp [D, hJ_inr, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [hJ_eq, hB, Matrix.det_fromBlocks_zero₁₂, hA, Matrix.det_one, one_mul, hD,
      Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, Matrix.det_vandermonde]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hij ↦ ?_)
    · exact_mod_cast Nat.succ_ne_zero k.1
    · have hij' : i < j := Finset.mem_Ioi.mp hij
      intro h0
      have hcast : ((j.1 + 1 : ℕ) : K) = ((i.1 + 1 : ℕ) : K) := by
        push_cast; exact sub_eq_zero.mp h0
      exact hij'.ne (Fin.ext (Nat.succ.inj (Nat.cast_injective hcast)).symm)
  intro y
  refine ⟨Matrix.mulVec J⁻¹ y, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ_det),
    Matrix.one_mulVec]

/-- Intermediate field `K(A, p₁(A_S x), ..., pₙ(A_S x))` inside `FuncField m n K`. -/
@[expose] noncomputable def fieldKApS {m n : ℕ} (K : Type*) [Field K]
    (S : Finset (Fin m × Fin n)) : IntermediateField K (FuncField m n K) :=
  IntermediateField.adjoin K
    (Set.range fun v : Var m n ↦
      algebraMap (PolyRing m n K) (FuncField m n K) (pFamS K S v))

lemma fieldKApS_def {m n : ℕ} (K : Type*) [Field K]
    (S : Finset (Fin m × Fin n)) :
    fieldKApS K S = IntermediateField.adjoin K
      (Set.range fun v : Var m n ↦
        algebraMap (PolyRing m n K) (FuncField m n K) (pFamS K S v)) := rfl

lemma fieldKApS_empty {m n : ℕ} (K : Type*) [Field K] :
    fieldKApS K (∅ : Finset (Fin m × Fin n)) = fieldKAp m n K n := by
  rw [fieldKApS, pFamS_empty, fieldKAp_def]
  congr 1
  ext y
  constructor
  · rintro ⟨p | k, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨k.1 + 1, Nat.succ_pos k.1, k.2, rfl⟩
  · rintro (⟨p, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
    · exact ⟨.inl p, congrArg (algebraMap (PolyRing m n K) (FuncField m n K)) (pFam_inl m n K p)⟩
    · refine ⟨.inr ⟨k - 1, by omega⟩, ?_⟩
      dsimp only
      rw [pFam_inr, show k - 1 + 1 = k by omega]

private lemma aeval_funcField_eq {m n : ℕ} (K : Type*) [Field K] (S : Finset (Fin m × Fin n))
    (q : PolyRing m n K) :
    aeval (fun v : Var m n ↦
        algebraMap (PolyRing m n K) (FuncField m n K) (pFamS K S v)) q =
      algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFamS K S) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact IsScalarTower.algebraMap_apply K (PolyRing m n K) (FuncField m n K) c
  | add u v hu hv => rw [map_add, hu, hv, map_add, map_add]
  | mul_X u v hu => rw [map_mul, hu, aeval_X, map_mul, aeval_X, map_mul]

private noncomputable def pFamSEquivField {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [CharZero K] {S : Finset (Fin m × Fin n)} (hS : S ⊆ extraEntries m n) :
    FuncField m n K ≃ₐ[K] ↥(fieldKApS K S) := by
  have hind : AlgebraicIndependent K
      (fun v : Var m n ↦ algebraMap (PolyRing m n K) (FuncField m n K) (pFamS K S v)) := by
    rw [algebraicIndependent_iff]
    intro q hq
    rw [aeval_funcField_eq] at hq
    exact (algebraicIndependent_pFamS hnm K hS).eq_zero_of_aeval_eq_zero q
      ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)) (by rwa [map_zero]))
  exact hind.aevalEquivField

private lemma pFamSEquivField_algebraMap_coe {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [CharZero K] {S : Finset (Fin m × Fin n)} (hS : S ⊆ extraEntries m n)
    (q : PolyRing m n K) :
    ((pFamSEquivField hnm K hS (algebraMap (PolyRing m n K) (FuncField m n K) q)) :
      FuncField m n K) =
      algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFamS K S) q) := by
  have hind : AlgebraicIndependent K
      (fun v : Var m n ↦ algebraMap (PolyRing m n K) (FuncField m n K) (pFamS K S v)) := by
    rw [algebraicIndependent_iff]
    intro r hr
    rw [aeval_funcField_eq] at hr
    exact (algebraicIndependent_pFamS hnm K hS).eq_zero_of_aeval_eq_zero r
      ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)) (by rwa [map_zero]))
  have hcoe : ((hind.aevalEquivField
      (algebraMap (PolyRing m n K) (FuncField m n K) q)) : FuncField m n K) =
      aeval (fun v : Var m n ↦
        algebraMap (PolyRing m n K) (FuncField m n K) (pFamS K S v)) q :=
    hind.aevalEquivField_algebraMap_apply_coe q
  change ((hind.aevalEquivField
    (algebraMap (PolyRing m n K) (FuncField m n K) q)) : FuncField m n K) = _
  rw [hcoe, aeval_funcField_eq]

/-- Specialization homomorphism `MvPolynomial σ K →ₐ[K] MvPolynomial σ K` sending `X v ↦ 0`. -/
@[expose] noncomputable def killVar {σ : Type*} [DecidableEq σ] {K : Type*} [CommRing K]
    (v : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun u : σ ↦ if u = v then 0 else X u

lemma killVar_X {σ : Type*} [DecidableEq σ] {K : Type*} [CommRing K] (v u : σ) :
    killVar (K := K) v (X u) = if u = v then 0 else X u := by
  simp [killVar]

private lemma dvd_X_of_killVar_eq_zero {σ : Type*} [DecidableEq σ] {K : Type*} [CommRing K]
    {v : σ} {f : MvPolynomial σ K} (hf : killVar v f = 0) :
    (X v : MvPolynomial σ K) ∣ f := by
  refine ⟨∑ m ∈ f.support, monomial (m - Finsupp.single v 1) (f.coeff m), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmv_pos : 1 ≤ m v := by
    by_contra hmv0
    have hmv_eq : m v = 0 := by omega
    have hkill_eq : (killVar v f).coeff m = f.coeff m := by
      conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single m]
      · have hmon : killVar v (monomial m (f.coeff m)) = monomial m (f.coeff m) := by
          rw [killVar, aeval_monomial]
          have hprod : (m.prod fun u k ↦ (if u = v then (0 : MvPolynomial σ K) else X u) ^ k) =
              m.prod fun u k ↦ (X u : MvPolynomial σ K) ^ k := by
            refine Finsupp.prod_congr fun u hu ↦ ?_
            have huv : u ≠ v := fun heq ↦ (Finsupp.mem_support_iff.mp hu) (heq ▸ hmv_eq)
            simp [huv]
          rw [hprod]
          exact MvPolynomial.monomial_eq.symm
        rw [hmon, coeff_monomial]
        simp
      · intro m' _ hm'
        by_cases hm'v : m' v = 0
        · have hmon : killVar v (monomial m' (f.coeff m')) = monomial m' (f.coeff m') := by
            rw [killVar, aeval_monomial]
            have hprod : (m'.prod fun u k ↦ (if u = v then (0 : MvPolynomial σ K) else X u) ^ k) =
                m'.prod fun u k ↦ (X u : MvPolynomial σ K) ^ k := by
              refine Finsupp.prod_congr fun u hu ↦ ?_
              have huv : u ≠ v := fun heq ↦ (Finsupp.mem_support_iff.mp hu) (heq ▸ hm'v)
              simp [huv]
            rw [hprod]
            exact MvPolynomial.monomial_eq.symm
          rw [hmon, coeff_monomial, ite_eq_right (fun h ↦ absurd h hm')]
        · have hmon0 : killVar v (monomial m' (f.coeff m')) = 0 := by
            rw [killVar, aeval_monomial]
            have hprod0 :
                (m'.prod fun u k ↦ (if u = v then (0 : MvPolynomial σ K) else X u) ^ k) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hm'v) ?_
              simp [zero_pow hm'v]
            rw [hprod0, mul_zero]
          rw [hmon0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      · intro hm_not; exact absurd hm hm_not
    rw [hf, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hkill_eq
    exact (mem_support_iff.mp hm) hkill_eq.symm
  have hadd : Finsupp.single v 1 + (m - Finsupp.single v 1) = m := by
    ext u
    by_cases huv : u = v
    · subst huv; simp; omega
    · simp [Ne.symm huv]
  rw [X, monomial_mul_monomial, one_mul, hadd]

private lemma not_isUnit_X {σ : Type*} {K : Type*} [Field K] (v : σ) :
    ¬ IsUnit (X v : MvPolynomial σ K) := by
  intro hu
  rw [MvPolynomial.isUnit_iff] at hu
  have h0 : (X v : MvPolynomial σ K).coeff 0 = 0 := MvPolynomial.coeff_zero_X v
  rw [h0] at hu
  exact not_isUnit_zero hu.1

private lemma map_killVar_ne_zero_of_isPrimitive {σ : Type*} [DecidableEq σ] {K : Type*}
    [Field K] {P : Polynomial (MvPolynomial σ K)} (hP : P.IsPrimitive) (v : σ) :
    P.map (killVar (K := K) v).toRingHom ≠ 0 := by
  intro h0
  have hC_dvd : Polynomial.C (X v : MvPolynomial σ K) ∣ P := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    apply dvd_X_of_killVar_eq_zero
    have hc : (P.map (killVar (K := K) v).toRingHom).coeff i = 0 := by
      rw [h0, Polynomial.coeff_zero]
    simpa [Polynomial.coeff_map] using hc
  exact not_isUnit_X v (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP (X v) hC_dvd)

private lemma killVar_comp_aeval_pFamS {m n : ℕ} (K : Type*) [CommRing K]
    (S : Finset (Fin m × Fin n)) (p₀ : Fin m × Fin n) :
    (killVar (K := K) (.inl p₀ : Var m n)).comp (aeval (pFamS K S)) =
      (aeval (pFamS K (insert p₀ S))).comp (killVar (K := K) (.inl p₀ : Var m n)) := by
  classical
  have hax : ∀ i : Fin m,
      killVar (K := K) (.inl p₀ : Var m n) (axEntryS K S i) = axEntryS K (insert p₀ S) i := by
    intro i
    simp only [axEntryS, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp : (i, j) = p₀
    · subst hp
      by_cases hmem : (i, j) ∈ S
      · simp [hmem, killVar]
      · simp [hmem, killVar]
    · have hne : (Sum.inl (i, j) : Var m n) ≠ .inl p₀ := fun h ↦ hp (Sum.inl.inj h)
      by_cases hmem : (i, j) ∈ S
      · have hmem' : (i, j) ∈ insert p₀ S := Finset.mem_insert_of_mem hmem
        simp [hmem, hmem', killVar]
      · have hmem' : (i, j) ∉ insert p₀ S := by
          rw [Finset.mem_insert]; exact not_or.mpr ⟨hp, hmem⟩
        simp [hmem, hmem', killVar, hne]
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with p | k
  · by_cases hp : p = p₀
    · subst hp; simp [killVar, pFamS]
    · have hne : (Sum.inl p : Var m n) ≠ .inl p₀ := fun h ↦ hp (Sum.inl.inj h)
      simp [killVar, pFamS, hne]
  · simp only [AlgHom.comp_apply, aeval_X, pFamS, axPowerSumS, map_sum, map_pow]
    simp_rw [hax]
    simp [killVar, pFamS, axPowerSumS]

/-- **Master single-entry specialization inequality**: if `γ = num / den` is algebraic over
`fieldKApS K S` (`S ⊆ extraEntries m n`), `p₀ ∈ extraEntries m n`, and `killVar (.inl p₀) den ≠ 0`,
then the specialized fraction `γ' = (killVar num) / (killVar den)` is algebraic over
`fieldKApS K (insert p₀ S)` of extension degree at most that of `γ` over `fieldKApS K S`. -/
lemma isIntegral_and_finrank_le_of_insert_extraEntry {m n : ℕ} (hnm : n ≤ m)
    (K : Type*) [Field K] [CharZero K] {S : Finset (Fin m × Fin n)}
    (hS : S ⊆ extraEntries m n) {p₀ : Fin m × Fin n} (hp₀ : p₀ ∈ extraEntries m n)
    {num den : PolyRing m n K} (hden : den ≠ 0)
    (hden' : killVar (K := K) (.inl p₀ : Var m n) den ≠ 0)
    (hint : IsIntegral (fieldKApS K S)
      (algebraMap (PolyRing m n K) (FuncField m n K) num /
        algebraMap (PolyRing m n K) (FuncField m n K) den)) :
    let num' := killVar (K := K) (.inl p₀ : Var m n) num
    let den' := killVar (K := K) (.inl p₀ : Var m n) den
    let γ := algebraMap (PolyRing m n K) (FuncField m n K) num /
      algebraMap (PolyRing m n K) (FuncField m n K) den
    let γ' := algebraMap (PolyRing m n K) (FuncField m n K) num' /
      algebraMap (PolyRing m n K) (FuncField m n K) den'
    IsIntegral (fieldKApS K (insert p₀ S)) γ' ∧
      Module.finrank (fieldKApS K (insert p₀ S))
        (IntermediateField.adjoin (fieldKApS K (insert p₀ S)) {γ'}) ≤
      Module.finrank (fieldKApS K S) (IntermediateField.adjoin (fieldKApS K S) {γ}) := by
  classical
  let _ : NormalizedGCDMonoid (PolyRing m n K) := Classical.arbitrary _
  intro num' den' γ γ'
  have hS' : insert p₀ S ⊆ extraEntries m n := Finset.insert_subset hp₀ hS
  let e := pFamSEquivField hnm K hS
  let e' := pFamSEquivField hnm K hS'
  let M_F : Polynomial (fieldKApS K S) := minpoly (fieldKApS K S) γ
  let M_K : Polynomial (FuncField m n K) := M_F.map e.symm.toRingHom
  have hMK_ne : M_K ≠ 0 :=
    (Polynomial.map_ne_zero_iff e.symm.injective).mpr (minpoly.ne_zero hint)
  let N : Polynomial (PolyRing m n K) :=
    IsLocalization.integerNormalization (nonZeroDivisors (PolyRing m n K)) M_K
  have hN_ne : N ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := PolyRing m n K)).not.mpr hMK_ne
  let P : Polynomial (PolyRing m n K) := N.primPart
  have hP_prim : P.IsPrimitive := N.isPrimitive_primPart
  obtain ⟨b, hb_mem, hb_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (PolyRing m n K)) M_K
  have hb_ne : algebraMap (PolyRing m n K) (FuncField m n K) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb_mem
  have hc_ne : N.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hN_ne
  have hhc_ne : algebraMap (PolyRing m n K) (FuncField m n K) N.content ≠ 0 :=
    fun h0 ↦ hc_ne ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K))
      (by rwa [map_zero]))
  have hP_deg : P.natDegree =
      Module.finrank (fieldKApS K S) (IntermediateField.adjoin (fieldKApS K S) {γ}) := by
    calc P.natDegree
      _ = N.natDegree := N.natDegree_primPart
      _ = (N.map (algebraMap (PolyRing m n K) (FuncField m n K))).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (IsFractionRing.injective (PolyRing m n K) (FuncField m n K)) N).symm
      _ = (Polynomial.C (algebraMap (PolyRing m n K) (FuncField m n K) b) * M_K).natDegree := by
        rw [hb_eq]
        congr 1
        ext k
        simp [Algebra.smul_def, Polynomial.coeff_C_mul]
      _ = M_K.natDegree := Polynomial.natDegree_C_mul hb_ne
      _ = M_F.natDegree := Polynomial.natDegree_map_eq_of_injective e.symm.injective M_F
      _ = Module.finrank (fieldKApS K S) (IntermediateField.adjoin (fieldKApS K S) {γ}) :=
        (IntermediateField.adjoin.finrank hint).symm
  let ψ : PolyRing m n K →+* fieldKApS K S :=
    e.toRingHom.comp (algebraMap (PolyRing m n K) (FuncField m n K))
  have hψ_coe : ∀ q : PolyRing m n K,
      algebraMap (fieldKApS K S) (FuncField m n K) (ψ q) =
        algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFamS K S) q) :=
    fun q ↦ pFamSEquivField_algebraMap_coe hnm K hS q
  have hψ_ring : (algebraMap (fieldKApS K S) (FuncField m n K)).comp ψ =
      (algebraMap (PolyRing m n K) (FuncField m n K)).comp (aeval (pFamS K S)).toRingHom :=
    RingHom.ext hψ_coe
  have hP_eval : Polynomial.eval₂
      ((algebraMap (PolyRing m n K) (FuncField m n K)).comp (aeval (pFamS K S)).toRingHom)
      γ P = 0 := by
    rw [← hψ_ring, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]
    have hmap_P : P.map ψ =
        Polynomial.C (e (algebraMap (PolyRing m n K) (FuncField m n K) b /
          algebraMap (PolyRing m n K) (FuncField m n K) N.content)) * M_F := by
      apply Polynomial.map_injective e.symm.toRingHom e.symm.injective
      rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C]
      have hcomp_id : e.symm.toRingHom.comp ψ = algebraMap (PolyRing m n K) (FuncField m n K) := by
        ext q
        · simp [ψ]
        · simp [ψ]
      have he_symm : (e.symm.toRingHom) (e (algebraMap (PolyRing m n K) (FuncField m n K) b /
          algebraMap (PolyRing m n K) (FuncField m n K) N.content)) =
          algebraMap (PolyRing m n K) (FuncField m n K) b /
          algebraMap (PolyRing m n K) (FuncField m n K) N.content :=
        e.symm_apply_apply _
      rw [hcomp_id, he_symm]
      have h1 := congrArg (Polynomial.map (algebraMap (PolyRing m n K) (FuncField m n K)))
        N.eq_C_content_mul_primPart
      rw [Polynomial.map_mul, Polynomial.map_C] at h1
      have h2 : Polynomial.C (algebraMap (PolyRing m n K) (FuncField m n K) N.content) *
          P.map (algebraMap (PolyRing m n K) (FuncField m n K)) =
          Polynomial.C (algebraMap (PolyRing m n K) (FuncField m n K) b) * M_K := by
        rw [← h1, hb_eq]
        ext k
        simp [Algebra.smul_def, Polynomial.coeff_C_mul]
      have hmul := congrArg
        (fun R ↦ Polynomial.C (algebraMap (PolyRing m n K) (FuncField m n K) N.content)⁻¹ * R) h2
      change Polynomial.C (algebraMap (PolyRing m n K) (FuncField m n K) N.content)⁻¹ * _ =
        Polynomial.C (algebraMap (PolyRing m n K) (FuncField m n K) N.content)⁻¹ * _ at hmul
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hhc_ne, Polynomial.C_1, one_mul] at hmul
      rw [hmul, div_eq_mul_inv, Polynomial.C_mul]
      ring
    rw [hmap_P, map_mul, minpoly.aeval, mul_zero]
  set d := P.natDegree
  have hmap_den_ne : algebraMap (PolyRing m n K) (FuncField m n K) den ≠ 0 :=
    fun h0 ↦ hden
      ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)) (by rwa [map_zero]))
  have hsum_poly :
      ∑ i ∈ Finset.range (d + 1),
        aeval (pFamS K S) (P.coeff i) * num ^ i * den ^ (d - i) = 0 := by
    apply IsFractionRing.injective (PolyRing m n K) (FuncField m n K)
    rw [map_zero, map_sum]
    have hmul0 : Polynomial.eval₂
        ((algebraMap (PolyRing m n K) (FuncField m n K)).comp (aeval (pFamS K S)).toRingHom)
        γ P * (algebraMap (PolyRing m n K) (FuncField m n K) den) ^ d = 0 := by
      rw [hP_eval, zero_mul]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul] at hmul0
    refine Eq.trans ?_ hmul0
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit : (algebraMap (PolyRing m n K) (FuncField m n K) den) ^ d =
        (algebraMap (PolyRing m n K) (FuncField m n K) den) ^ i *
          (algebraMap (PolyRing m n K) (FuncField m n K) den) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hid]
    simp only [map_mul, map_pow, RingHom.comp_apply]
    rw [hsplit]
    have hγ_pow : γ ^ i * (algebraMap (PolyRing m n K) (FuncField m n K) den) ^ i =
        (algebraMap (PolyRing m n K) (FuncField m n K) num) ^ i := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero i hmap_den_ne)]
    calc algebraMap _ _ (aeval (pFamS K S) (P.coeff i)) *
          algebraMap _ _ num ^ i * algebraMap _ _ den ^ (d - i)
      _ = algebraMap _ _ (aeval (pFamS K S) (P.coeff i)) *
          (γ ^ i * algebraMap _ _ den ^ i) * algebraMap _ _ den ^ (d - i) := by rw [hγ_pow]
      _ = algebraMap _ _ (aeval (pFamS K S) (P.coeff i)) * γ ^ i *
          (algebraMap _ _ den ^ i * algebraMap _ _ den ^ (d - i)) := by ring
  let Q : Polynomial (PolyRing m n K) :=
    P.map (killVar (K := K) (.inl p₀ : Var m n)).toRingHom
  have hQ_ne : Q ≠ 0 := map_killVar_ne_zero_of_isPrimitive hP_prim (.inl p₀)
  have hQ_deg_le : Q.natDegree ≤ d := Polynomial.natDegree_map_le
  have hsum_poly' :
      ∑ i ∈ Finset.range (d + 1),
        aeval (pFamS K (insert p₀ S)) (Q.coeff i) * num' ^ i * den' ^ (d - i) = 0 := by
    have hk := congrArg (killVar (K := K) (.inl p₀ : Var m n)) hsum_poly
    rw [map_zero, map_sum] at hk
    refine Eq.trans ?_ hk
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, Q, Polynomial.coeff_map]
    congr 2
    have hcomm := DFunLike.congr_fun (killVar_comp_aeval_pFamS K S p₀) (P.coeff i)
    exact hcomm.symm
  have hmap_den'_ne : algebraMap (PolyRing m n K) (FuncField m n K) den' ≠ 0 :=
    fun h0 ↦ hden'
      ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)) (by rwa [map_zero]))
  have hQ_eval : Polynomial.eval₂
      ((algebraMap (PolyRing m n K) (FuncField m n K)).comp
        (aeval (pFamS K (insert p₀ S))).toRingHom)
      γ' Q = 0 := by
    have hmul_eq : Polynomial.eval₂
        ((algebraMap (PolyRing m n K) (FuncField m n K)).comp
          (aeval (pFamS K (insert p₀ S))).toRingHom)
        γ' Q * (algebraMap (PolyRing m n K) (FuncField m n K) den') ^ d = 0 := by
      rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hQ_deg_le), Finset.sum_mul]
      have hm := congrArg (algebraMap (PolyRing m n K) (FuncField m n K)) hsum_poly'
      rw [map_zero, map_sum] at hm
      refine Eq.trans ?_ hm
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsplit : (algebraMap (PolyRing m n K) (FuncField m n K) den') ^ d =
          (algebraMap (PolyRing m n K) (FuncField m n K) den') ^ i *
            (algebraMap (PolyRing m n K) (FuncField m n K) den') ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      have hγ'_pow : γ' ^ i * (algebraMap (PolyRing m n K) (FuncField m n K) den') ^ i =
          (algebraMap (PolyRing m n K) (FuncField m n K) num') ^ i := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero i hmap_den'_ne)]
      simp only [RingHom.comp_apply, map_mul, map_pow]
      rw [hsplit]
      calc algebraMap _ _ (aeval (pFamS K (insert p₀ S)) (Q.coeff i)) * γ' ^ i *
            (algebraMap _ _ den' ^ i * algebraMap _ _ den' ^ (d - i))
        _ = algebraMap _ _ (aeval (pFamS K (insert p₀ S)) (Q.coeff i)) *
            (γ' ^ i * algebraMap _ _ den' ^ i) * algebraMap _ _ den' ^ (d - i) := by ring
        _ = algebraMap _ _ (aeval (pFamS K (insert p₀ S)) (Q.coeff i)) *
            algebraMap _ _ num' ^ i * algebraMap _ _ den' ^ (d - i) := by rw [hγ'_pow]
    exact (mul_eq_zero.mp hmul_eq).resolve_right (pow_ne_zero d hmap_den'_ne)
  -- Translate `hQ_eval` to `Q_F : Polynomial (fieldKApS K (insert p₀ S))`.
  let ψ' : PolyRing m n K →+* fieldKApS K (insert p₀ S) :=
    e'.toRingHom.comp (algebraMap (PolyRing m n K) (FuncField m n K))
  have hψ'_inj : Function.Injective ψ' :=
    e'.injective.comp (IsFractionRing.injective (PolyRing m n K) (FuncField m n K))
  have hψ'_coe : ∀ q : PolyRing m n K,
      algebraMap (fieldKApS K (insert p₀ S)) (FuncField m n K) (ψ' q) =
        algebraMap (PolyRing m n K) (FuncField m n K) (aeval (pFamS K (insert p₀ S)) q) :=
    fun q ↦ pFamSEquivField_algebraMap_coe hnm K hS' q
  have hψ'_ring : (algebraMap (fieldKApS K (insert p₀ S)) (FuncField m n K)).comp ψ' =
      (algebraMap (PolyRing m n K) (FuncField m n K)).comp
        (aeval (pFamS K (insert p₀ S))).toRingHom :=
    RingHom.ext hψ'_coe
  let Q_F : Polynomial (fieldKApS K (insert p₀ S)) := Q.map ψ'
  have hQF_ne : Q_F ≠ 0 := (Polynomial.map_ne_zero_iff hψ'_inj).mpr hQ_ne
  have hQF_deg : Q_F.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective hψ'_inj Q
  have hQF_aeval : Polynomial.aeval γ' Q_F = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_map, hψ'_ring]
  have hint' : IsIntegral (fieldKApS K (insert p₀ S)) γ' :=
    (IsAlgebraic.isIntegral (x := γ') ⟨Q_F, hQF_ne, hQF_aeval⟩)
  refine ⟨hint', ?_⟩
  rw [IntermediateField.adjoin.finrank hint', ← hP_deg]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hQF_aeval) hQF_ne).trans
    (hQF_deg.le.trans hQ_deg_le)

/-! ### Step 3: Exact degree `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!` for all `n ≤ m` -/

private def embVarSquare {m n : ℕ} (hnm : n ≤ m) : Var n n → Var m n
  | .inl (i, j) => .inl (Fin.castLE hnm i, j)
  | .inr j => .inr j

private lemma embVarSquare_injective {m n : ℕ} (hnm : n ≤ m) :
    Function.Injective (embVarSquare hnm) := by
  rintro (⟨i₁, j₁⟩ | j₁) (⟨i₂, j₂⟩ | j₂) h
  · simp only [embVarSquare, Sum.inl.injEq, Prod.mk.injEq] at h
    exact congrArg Sum.inl (Prod.ext (Fin.castLE_injective hnm h.1) h.2)
  · simp [embVarSquare] at h
  · simp [embVarSquare] at h
  · simp only [embVarSquare, Sum.inr.injEq] at h
    exact congrArg Sum.inr h

private lemma killVar_extraEntry_rename_embVarSquare {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [CommRing K] {p₀ : Fin m × Fin n} (hp₀ : p₀ ∈ extraEntries m n)
    (q : PolyRing n n K) :
    killVar (K := K) (.inl p₀ : Var m n) (MvPolynomial.rename (embVarSquare hnm) q) =
      MvPolynomial.rename (embVarSquare hnm) q := by
  change ((killVar (K := K) (.inl p₀ : Var m n)).comp (MvPolynomial.rename (embVarSquare hnm))) q =
    (MvPolynomial.rename (embVarSquare hnm)) q
  congr 1
  ext v
  rcases v with ⟨i, j⟩ | j
  · have hne : (Sum.inl (Fin.castLE hnm i, j) : Var m n) ≠ .inl p₀ := by
      intro h
      have hp := Prod.mk.inj (Sum.inl.inj h)
      have hex := (Finset.mem_filter.mp hp₀).2
      have hi : (Fin.castLE hnm i).1 < n := i.2
      rw [hp.1] at hi
      omega
    simp [killVar, embVarSquare, hne]
  · simp [killVar, embVarSquare]

private noncomputable def embFracSquare {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] :
    FuncField n n K →ₐ[K] FuncField m n K :=
  IsFractionRing.liftAlgHom (K := FuncField n n K)
    (g := (IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)).comp
      (MvPolynomial.rename (embVarSquare hnm)))
    ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)).comp
      (MvPolynomial.rename_injective _ (embVarSquare_injective hnm)))

private lemma embFracSquare_algebraMap {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (q : PolyRing n n K) :
    embFracSquare hnm K (algebraMap (PolyRing n n K) (FuncField n n K) q) =
      algebraMap (PolyRing m n K) (FuncField m n K) (MvPolynomial.rename (embVarSquare hnm) q) :=
  IsFractionRing.lift_algebraMap
    (g := ((IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)).comp
      (MvPolynomial.rename (embVarSquare hnm))).toRingHom)
    ((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)).comp
      (MvPolynomial.rename_injective _ (embVarSquare_injective hnm))) q

private noncomputable def permPolyHomExt {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin n)) : PolyRing m n K →ₐ[K] FuncField m n K :=
  MvPolynomial.aeval fun v : Var m n ↦ match v with
    | .inl p => algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p))
    | .inr j => embFracSquare hnm K (permVector n K σ j)

private lemma permPolyHomExt_comp_rename {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin n)) :
    (permPolyHomExt hnm K σ).comp (MvPolynomial.rename (embVarSquare hnm)) =
      (embFracSquare hnm K).comp (permPolyHom n K σ) := by
  ext v
  rcases v with ⟨i, j⟩ | j
  · simp [permPolyHomExt, permPolyHom, embFracSquare_algebraMap, embVarSquare]
  · simp [permPolyHomExt, permPolyHom, embVarSquare]

private noncomputable def linFwdExt {m n : ℕ} (hnm : n ≤ m) (K : Type*) [CommRing K] :
    PolyRing m n K →ₐ[K] PolyRing m n K :=
  MvPolynomial.aeval fun v : Var m n ↦ match v with
    | .inl p => X (.inl p)
    | .inr i => MvPolynomial.rename (embVarSquare hnm) (axEntry n n K i)

private noncomputable def linInvExt {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] :
    PolyRing m n K →ₐ[K] FuncField m n K :=
  MvPolynomial.aeval fun v : Var m n ↦ match v with
    | .inl p => algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p))
    | .inr j =>
      embFracSquare hnm K ((Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
        algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) j)

private lemma linInvExt_comp_linFwdExt {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] :
    (linInvExt hnm K).comp (linFwdExt hnm K) =
      IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K) := by
  ext v
  rcases v with p | i
  · simp [linInvExt, linFwdExt]
  · have hsub : (linInvExt hnm K).comp (MvPolynomial.rename (embVarSquare hnm)) =
        (embFracSquare hnm K).comp (linInvPolyHom n K) := by
      ext u
      rcases u with ⟨r, c⟩ | j
      · simp [linInvExt, linInvPolyHom, embFracSquare_algebraMap, embVarSquare]
      · simp [linInvExt, linInvPolyHom, embVarSquare]
    have hl : ((linInvExt hnm K).comp (linFwdExt hnm K)) (X (.inr i)) =
        ((linInvExt hnm K).comp (MvPolynomial.rename (embVarSquare hnm))) (axEntry n n K i) := by
      simp [linFwdExt]
    rw [hl, hsub]
    have hi2 := DFunLike.congr_fun (linInvPolyHom_comp_linFwd n K) (X (.inr i))
    simp only [AlgHom.comp_apply, linFwdPolyHom, aeval_X, IsScalarTower.coe_toAlgHom'] at hi2
    change embFracSquare hnm K ((linInvPolyHom n K) (axEntry n n K i)) = _
    rw [hi2, embFracSquare_algebraMap]
    simp [embVarSquare]

private lemma linFwdExt_injective {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] :
    Function.Injective (linFwdExt hnm K) := by
  intro f g hfg
  have heq := congrArg (linInvExt hnm K) hfg
  change ((linInvExt hnm K).comp (linFwdExt hnm K)) f =
    ((linInvExt hnm K).comp (linFwdExt hnm K)) g at heq
  rw [linInvExt_comp_linFwdExt] at heq
  exact (IsFractionRing.injective (PolyRing m n K) (FuncField m n K)) heq

private noncomputable def fwdRenExt {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) : FuncField m n K →ₐ[K] FuncField m n K :=
  IsFractionRing.liftAlgHom (K := FuncField m n K)
    (g := ((IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)).comp
      (linFwdExt hnm K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).toAlgHom)
    (((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)).comp
      (linFwdExt_injective hnm K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).injective)

private noncomputable def fwdRenSmall (n : ℕ) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) : FuncField n n K →ₐ[K] FuncField n n K :=
  IsFractionRing.liftAlgHom (K := FuncField n n K)
    (g := ((IsScalarTower.toAlgHom K (PolyRing n n K) (FuncField n n K)).comp
      (linFwdPolyHom n K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).toAlgHom)
    (((IsFractionRing.injective (PolyRing n n K) (FuncField n n K)).comp
      (linFwdPolyHom_injective n K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).injective)

private lemma fwdRenExt_algebraMap {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) (q : PolyRing m n K) :
    fwdRenExt hnm K τ (algebraMap (PolyRing m n K) (FuncField m n K) q) =
      algebraMap (PolyRing m n K) (FuncField m n K)
        (linFwdExt hnm K (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) τ) q)) :=
  IsFractionRing.lift_algebraMap
    (g := (((IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K)).comp
      (linFwdExt hnm K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).toAlgHom).toRingHom)
    (((IsFractionRing.injective (PolyRing m n K) (FuncField m n K)).comp
      (linFwdExt_injective hnm K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).injective) q

private lemma fwdRenSmall_algebraMap (n : ℕ) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) (q : PolyRing n n K) :
    fwdRenSmall n K τ (algebraMap (PolyRing n n K) (FuncField n n K) q) =
      algebraMap (PolyRing n n K) (FuncField n n K)
        (linFwdPolyHom n K (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl _) τ) q)) :=
  IsFractionRing.lift_algebraMap
    (g := (((IsScalarTower.toAlgHom K (PolyRing n n K) (FuncField n n K)).comp
      (linFwdPolyHom n K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).toAlgHom).toRingHom)
    (((IsFractionRing.injective (PolyRing n n K) (FuncField n n K)).comp
      (linFwdPolyHom_injective n K)).comp
      (MvPolynomial.renameEquiv K (Equiv.sumCongr (Equiv.refl _) τ)).injective) q

private lemma fwdRenExt_comp_embFrac {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) :
    (fwdRenExt hnm K τ).comp (embFracSquare hnm K) =
      (embFracSquare hnm K).comp (fwdRenSmall n K τ) := by
  apply IsLocalization.algHom_ext (nonZeroDivisors (PolyRing n n K))
  ext u
  rcases u with ⟨r, c⟩ | j
  · simp only [AlgHom.comp_apply]
    change (fwdRenExt hnm K τ)
      (embFracSquare hnm K (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inl (r, c))))) =
      embFracSquare hnm K
        ((fwdRenSmall n K τ) (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inl (r, c)))))
    rw [embFracSquare_algebraMap, fwdRenExt_algebraMap, fwdRenSmall_algebraMap,
      embFracSquare_algebraMap]
    simp [linFwdExt, linFwdPolyHom, embVarSquare]
  · simp only [AlgHom.comp_apply]
    change (fwdRenExt hnm K τ)
      (embFracSquare hnm K (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j)))) =
      embFracSquare hnm K
        ((fwdRenSmall n K τ) (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j))))
    rw [embFracSquare_algebraMap, fwdRenExt_algebraMap, fwdRenSmall_algebraMap,
      embFracSquare_algebraMap]
    simp [linFwdExt, linFwdPolyHom, embVarSquare]

private lemma fwdRenSmall_val (n : ℕ) (K : Type*) [Field K] (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    fwdRenSmall n K τ
      ((Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
        algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) j) =
    permVector n K τ j := by
  have hA_fix : (fwdRenSmall n K τ).toRingHom.mapMatrix (genericSquareMatrix n K) =
      genericSquareMatrix n K := by
    ext k l
    simp [genericSquareMatrix, fwdRenSmall_algebraMap, linFwdPolyHom]
  have hX : ∀ i : Fin n,
      fwdRenSmall n K τ (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) =
        algebraMap (PolyRing n n K) (FuncField n n K) (axEntry n n K (τ i)) := fun i ↦ by
    simp [fwdRenSmall_algebraMap, linFwdPolyHom]
  rw [map_mulVec_inv_genericSquareMatrix (fwdRenSmall n K τ) hA_fix τ hX j]
  rfl

private lemma linInvExt_injective {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] :
    Function.Injective (linInvExt hnm K) := by
  have hcomp : (fwdRenExt hnm K 1).comp (linInvExt hnm K) =
      IsScalarTower.toAlgHom K (PolyRing m n K) (FuncField m n K) := by
    ext v
    rcases v with p | j
    · simp [fwdRenExt_algebraMap, linInvExt, linFwdExt]
    · simp only [AlgHom.comp_apply, linInvExt, aeval_X, IsScalarTower.coe_toAlgHom']
      have hj := DFunLike.congr_fun (fwdRenExt_comp_embFrac hnm K 1)
        ((Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
          algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) j)
      simp only [AlgHom.comp_apply] at hj
      rw [hj, fwdRenSmall_val n K 1 j]
      have hvec1 : permVector n K 1 j =
          algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j)) := by
        have hmul : Matrix.mulVec (genericSquareMatrix n K) (permVector n K 1) =
            Matrix.mulVec (genericSquareMatrix n K) fun k ↦
              algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr k)) := by
          rw [mulVec_genericSquareMatrix_permVector]
          ext k
          rw [axEntry_def]
          simp [Matrix.mulVec, dotProduct, genericSquareMatrix]
        have hinv := congrArg (Matrix.mulVec (genericSquareMatrix n K)⁻¹) hmul
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_genericSquareMatrix_ne_zero n K)),
          Matrix.one_mulVec, Matrix.one_mulVec] at hinv
        exact congrFun hinv j
      rw [hvec1, embFracSquare_algebraMap]
      simp [embVarSquare]
  intro f g hfg
  have heq := congrArg (fwdRenExt hnm K 1) hfg
  change ((fwdRenExt hnm K 1).comp (linInvExt hnm K)) f =
    ((fwdRenExt hnm K 1).comp (linInvExt hnm K)) g at heq
  rw [hcomp] at heq
  exact (IsFractionRing.injective (PolyRing m n K) (FuncField m n K)) heq

private lemma permPolyHomExt_injective {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permPolyHomExt hnm K σ) := by
  have hrel : permPolyHomExt hnm K σ = (fwdRenExt hnm K σ).comp (linInvExt hnm K) := by
    ext v
    rcases v with p | j
    · simp [permPolyHomExt, fwdRenExt_algebraMap, linInvExt, linFwdExt]
    · simp only [permPolyHomExt, AlgHom.comp_apply, linInvExt, aeval_X]
      have hj := DFunLike.congr_fun (fwdRenExt_comp_embFrac hnm K σ)
        ((Matrix.mulVec (genericSquareMatrix n K)⁻¹ fun i ↦
          algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr i))) j)
      simp only [AlgHom.comp_apply] at hj
      change embFracSquare hnm K (permVector n K σ j) =
        fwdRenExt hnm K σ (embFracSquare hnm K _)
      rw [hj, fwdRenSmall_val n K σ j]
  rw [hrel]
  exact (fwdRenExt hnm K σ).injective.comp (linInvExt_injective hnm K)

private noncomputable def permFieldEndExt {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin n)) :
    FuncField m n K →ₐ[fieldKApS K (extraEntries m n)] FuncField m n K :=
  let base : FuncField m n K →ₐ[K] FuncField m n K :=
    IsFractionRing.liftAlgHom (K := FuncField m n K) (g := permPolyHomExt hnm K σ)
      (permPolyHomExt_injective hnm K σ)
  { base with
    commutes' := fun z ↦ by
      let eqF : IntermediateField K (FuncField m n K) :=
        { base.equalizer (AlgHom.id K (FuncField m n K)) with
          inv_mem' := fun {x} hx ↦ by
            change base x⁻¹ = x⁻¹
            rw [map_inv₀]
            exact congrArg Inv.inv hx }
      have hle : fieldKApS K (extraEntries m n) ≤ eqF := by
        rw [fieldKApS, IntermediateField.adjoin_le_iff]
        rintro _ ⟨p | k, rfl⟩
        · change base _ = _
          simp [base, pFamS, permPolyHomExt]
        · change base _ = _
          have hsum : pFamS K (extraEntries m n) (.inr k) =
              MvPolynomial.rename (embVarSquare hnm) (axPowerSum n n K (k.1 + 1)) := by
            rw [axPowerSum_def]
            simp only [pFamS, axPowerSumS, map_sum, map_pow]
            symm
            refine Finset.sum_of_injOn (Fin.castLE hnm)
              (fun _ _ _ _ h ↦ Fin.castLE_injective hnm h)
              (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
            · intro i _ hi
              have hge : n ≤ i.1 := by
                by_contra hlt
                exact hi ⟨⟨i.1, not_le.mp hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
              have hex0 : axEntryS K (extraEntries m n) i = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                have hm : (i, j) ∈ extraEntries m n :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
                simp [hm]
              rw [hex0, zero_pow (Nat.succ_ne_zero k.1)]
            · intro i _
              congr 1
              rw [axEntry_def]
              simp only [axEntryS, map_sum, map_mul, rename_X, embVarSquare]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hnot : (Fin.castLE hnm i, j) ∉ extraEntries m n := by
                intro hm
                have hex := (Finset.mem_filter.mp hm).2
                exact absurd hex (not_le.mpr i.2)
              simp [hnot]
          dsimp only [pFamS] at hsum ⊢
          rw [hsum]
          change base (algebraMap (PolyRing m n K) (FuncField m n K)
            (MvPolynomial.rename (embVarSquare hnm) (axPowerSum n n K (k.1 + 1)))) = _
          have hlift : base (algebraMap (PolyRing m n K) (FuncField m n K)
              (MvPolynomial.rename (embVarSquare hnm) (axPowerSum n n K (k.1 + 1)))) =
              (permPolyHomExt hnm K σ).comp (MvPolynomial.rename (embVarSquare hnm))
                (axPowerSum n n K (k.1 + 1)) := by
            change IsFractionRing.lift (permPolyHomExt_injective hnm K σ)
              (algebraMap (PolyRing m n K) (FuncField m n K) _) = _
            rw [IsFractionRing.lift_algebraMap]
            rfl
          rw [hlift, permPolyHomExt_comp_rename, AlgHom.comp_apply, permPolyHom_axPowerSum,
            embFracSquare_algebraMap]
          rfl
      exact hle z.2 }

private lemma permFieldEndExt_algebraMap {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) (q : PolyRing m n K) :
    permFieldEndExt hnm K τ (algebraMap (PolyRing m n K) (FuncField m n K) q) =
      permPolyHomExt hnm K τ q :=
  IsFractionRing.lift_algebraMap (permPolyHomExt_injective hnm K τ) q

private lemma permFieldEnd_algebraMap (n : ℕ) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) (q : PolyRing n n K) :
    permFieldEnd n K τ (algebraMap (PolyRing n n K) (FuncField n n K) q) =
      permPolyHom n K τ q :=
  IsFractionRing.lift_algebraMap (permPolyHom_injective n K τ) q

private lemma permFieldEndExt_comm_embFrac {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    (τ : Equiv.Perm (Fin n)) (x : FuncField n n K) :
    permFieldEndExt hnm K τ (embFracSquare hnm K x) =
      embFracSquare hnm K (permFieldEnd n K τ x) := by
  have halg : AlgHom.comp ((permFieldEndExt hnm K τ).restrictScalars K) (embFracSquare hnm K) =
      (embFracSquare hnm K).comp ((permFieldEnd n K τ).restrictScalars K) := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (PolyRing n n K))
    ext v
    rcases v with ⟨i, j⟩ | j
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      change permFieldEndExt hnm K τ
        (embFracSquare hnm K (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inl (i, j))))) =
        embFracSquare hnm K
          (permFieldEnd n K τ (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inl (i, j)))))
      rw [embFracSquare_algebraMap, permFieldEndExt_algebraMap, permFieldEnd_algebraMap]
      have h1 := DFunLike.congr_fun (permPolyHomExt_comp_rename hnm K τ) (X (.inl (i, j)))
      simp only [AlgHom.comp_apply, rename_X] at h1
      simpa [embVarSquare] using h1
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      change permFieldEndExt hnm K τ
        (embFracSquare hnm K (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j)))) =
        embFracSquare hnm K
          (permFieldEnd n K τ (algebraMap (PolyRing n n K) (FuncField n n K) (X (.inr j))))
      rw [embFracSquare_algebraMap, permFieldEndExt_algebraMap, permFieldEnd_algebraMap]
      have h1 := DFunLike.congr_fun (permPolyHomExt_comp_rename hnm K τ) (X (.inr j))
      simp only [AlgHom.comp_apply, rename_X] at h1
      simpa [embVarSquare] using h1
  exact DFunLike.congr_fun halg x

private lemma rename_embVarSquare_ne_zero {m n : ℕ} (hnm : n ≤ m) (K : Type*) [CommRing K]
    {q : PolyRing n n K} (hq : q ≠ 0) :
    MvPolynomial.rename (embVarSquare hnm) q ≠ 0 :=
  fun h0 ↦ hq ((MvPolynomial.rename_injective _ (embVarSquare_injective hnm))
    (by rwa [map_zero]))

private lemma step_extra_embFrac_insert {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    [CharZero K] (num₀ den₀ : PolyRing n n K) (hden₀ : den₀ ≠ 0)
    {S' : Finset (Fin m × Fin n)} (hS' : S' ⊆ extraEntries m n)
    {p₀ : Fin m × Fin n} (hp₀ : p₀ ∈ extraEntries m n)
    (hint' : IsIntegral (fieldKApS K S')
      (algebraMap (PolyRing m n K) (FuncField m n K)
          (MvPolynomial.rename (embVarSquare hnm) num₀) /
        algebraMap (PolyRing m n K) (FuncField m n K)
          (MvPolynomial.rename (embVarSquare hnm) den₀))) :
    IsIntegral (fieldKApS K (insert p₀ S'))
      (algebraMap (PolyRing m n K) (FuncField m n K)
          (MvPolynomial.rename (embVarSquare hnm) num₀) /
        algebraMap (PolyRing m n K) (FuncField m n K)
          (MvPolynomial.rename (embVarSquare hnm) den₀)) ∧
      Module.finrank (fieldKApS K (insert p₀ S'))
        (IntermediateField.adjoin (fieldKApS K (insert p₀ S'))
          {algebraMap (PolyRing m n K) (FuncField m n K)
              (MvPolynomial.rename (embVarSquare hnm) num₀) /
            algebraMap (PolyRing m n K) (FuncField m n K)
              (MvPolynomial.rename (embVarSquare hnm) den₀)}) ≤
      Module.finrank (fieldKApS K S')
        (IntermediateField.adjoin (fieldKApS K S')
          {algebraMap (PolyRing m n K) (FuncField m n K)
              (MvPolynomial.rename (embVarSquare hnm) num₀) /
            algebraMap (PolyRing m n K) (FuncField m n K)
              (MvPolynomial.rename (embVarSquare hnm) den₀)}) := by
  have hden_m_ne : MvPolynomial.rename (embVarSquare hnm) den₀ ≠ 0 :=
    rename_embVarSquare_ne_zero hnm K hden₀
  have hden_kill : killVar (K := K) (.inl p₀ : Var m n)
      (MvPolynomial.rename (embVarSquare hnm) den₀) =
      MvPolynomial.rename (embVarSquare hnm) den₀ :=
    killVar_extraEntry_rename_embVarSquare hnm K hp₀ den₀
  have hnum_kill : killVar (K := K) (.inl p₀ : Var m n)
      (MvPolynomial.rename (embVarSquare hnm) num₀) =
      MvPolynomial.rename (embVarSquare hnm) num₀ :=
    killVar_extraEntry_rename_embVarSquare hnm K hp₀ num₀
  have hden_kill_ne : killVar (K := K) (.inl p₀ : Var m n)
      (MvPolynomial.rename (embVarSquare hnm) den₀) ≠ 0 := by rwa [hden_kill]
  have hins := isIntegral_and_finrank_le_of_insert_extraEntry hnm K hS' hp₀
    hden_m_ne hden_kill_ne hint'
  dsimp only at hins
  rw [hnum_kill, hden_kill] at hins
  exact hins

private lemma isIntegral_embFrac_of_subset {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K]
    [CharZero K] (num₀ den₀ : PolyRing n n K) (hden₀ : den₀ ≠ 0) :
    ∀ S₀ : Finset (Fin m × Fin n), S₀ ⊆ extraEntries m n →
      IsIntegral (fieldKApS K S₀)
        (algebraMap (PolyRing m n K) (FuncField m n K)
            (MvPolynomial.rename (embVarSquare hnm) num₀) /
          algebraMap (PolyRing m n K) (FuncField m n K)
            (MvPolynomial.rename (embVarSquare hnm) den₀)) := by
  intro S₀
  induction S₀ using Finset.induction_on with
  | empty =>
    intro _
    rw [fieldKApS_empty]
    have _ : FiniteDimensional (fieldKAp m n K n) (FuncField m n K) :=
      finiteDimensional_fieldKAp_n hnm K
    exact Algebra.IsIntegral.isIntegral _
  | @insert p₀ S₀ _ ih =>
    intro hS₀_sub
    have hS₀_sub' : S₀ ⊆ extraEntries m n :=
      Finset.Subset.trans (Finset.subset_insert _ _) hS₀_sub
    exact (step_extra_embFrac_insert hnm K num₀ den₀ hden₀ hS₀_sub'
      (hS₀_sub (Finset.mem_insert_self _ _)) (ih hS₀_sub')).1

private lemma exists_elem_finrank_ge_factorial_over_fieldKApS_step {m n : ℕ} (hnm : n ≤ m)
    (K : Type*) [Field K] [CharZero K] (num₀ den₀ : PolyRing n n K) (hden₀ : den₀ ≠ 0) :
    ∀ T : Finset (Fin m × Fin n), ∀ S' : Finset (Fin m × Fin n),
      S' ⊆ extraEntries m n → S' ∪ T = extraEntries m n →
      IsIntegral (fieldKApS K S')
        (algebraMap (PolyRing m n K) (FuncField m n K)
            (MvPolynomial.rename (embVarSquare hnm) num₀) /
          algebraMap (PolyRing m n K) (FuncField m n K)
            (MvPolynomial.rename (embVarSquare hnm) den₀)) →
      IsIntegral (fieldKApS K (extraEntries m n))
        (algebraMap (PolyRing m n K) (FuncField m n K)
            (MvPolynomial.rename (embVarSquare hnm) num₀) /
          algebraMap (PolyRing m n K) (FuncField m n K)
            (MvPolynomial.rename (embVarSquare hnm) den₀)) ∧
        Module.finrank (fieldKApS K (extraEntries m n))
          (IntermediateField.adjoin (fieldKApS K (extraEntries m n))
            {algebraMap (PolyRing m n K) (FuncField m n K)
                (MvPolynomial.rename (embVarSquare hnm) num₀) /
              algebraMap (PolyRing m n K) (FuncField m n K)
                (MvPolynomial.rename (embVarSquare hnm) den₀)}) ≤
        Module.finrank (fieldKApS K S')
          (IntermediateField.adjoin (fieldKApS K S')
            {algebraMap (PolyRing m n K) (FuncField m n K)
                (MvPolynomial.rename (embVarSquare hnm) num₀) /
              algebraMap (PolyRing m n K) (FuncField m n K)
                (MvPolynomial.rename (embVarSquare hnm) den₀)}) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro S' _ hSU hint'
    rw [Finset.union_empty] at hSU
    subst hSU
    exact ⟨hint', le_rfl⟩
  | @insert p₀ T _ ih =>
    intro S' hS' hSU hint'
    have hp₀_extra : p₀ ∈ extraEntries m n := by
      rw [← hSU]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hins := step_extra_embFrac_insert hnm K num₀ den₀ hden₀ hS' hp₀_extra hint'
    have hS'_ins : insert p₀ S' ⊆ extraEntries m n := Finset.insert_subset hp₀_extra hS'
    have hSU_ins : insert p₀ S' ∪ T = extraEntries m n := by
      rw [Finset.insert_union, ← Finset.union_insert]
      exact hSU
    obtain ⟨hint_fin, hdeg_fin⟩ := ih (insert p₀ S') hS'_ins hSU_ins hins.1
    exact ⟨hint_fin, hdeg_fin.trans hins.2⟩

/-- For every subset `S ⊆ extraEntries m n`, there exists an element `α` of `FuncField m n K`
that is algebraic over `fieldKApS K S` with `[fieldKApS K S⟮α⟯ : fieldKApS K S] ≥ n!`. -/
lemma exists_elem_finrank_ge_factorial_over_fieldKApS {m n : ℕ} (hnm : n ≤ m)
    (K : Type*) [Field K] [CharZero K] {S : Finset (Fin m × Fin n)}
    (hS : S ⊆ extraEntries m n) :
    ∃ α : FuncField m n K, IsIntegral (fieldKApS K S) α ∧
      n.factorial ≤
        Module.finrank (fieldKApS K S) (IntermediateField.adjoin (fieldKApS K S) {α}) := by
  classical
  let F_n := fieldKAp n n K n
  let L_n := FuncField n n K
  have _ : FiniteDimensional F_n L_n := finiteDimensional_fieldKAp_n le_rfl K
  have _ : Algebra.IsSeparable F_n L_n := Algebra.IsSeparable.of_integral F_n L_n
  obtain ⟨α₀, hα₀_top⟩ := Field.exists_primitive_element F_n L_n
  obtain ⟨num₀, den₀, hden₀_mem, hα₀_eq⟩ := IsFractionRing.div_surjective (A := PolyRing n n K) α₀
  have hden₀_ne : den₀ ≠ 0 := nonZeroDivisors.ne_zero hden₀_mem
  let num_m : PolyRing m n K := MvPolynomial.rename (embVarSquare hnm) num₀
  let den_m : PolyRing m n K := MvPolynomial.rename (embVarSquare hnm) den₀
  let α_m : FuncField m n K :=
    algebraMap (PolyRing m n K) (FuncField m n K) num_m /
      algebraMap (PolyRing m n K) (FuncField m n K) den_m
  have hα_m_eq : α_m = embFracSquare hnm K α₀ := by
    have hdiv : α₀ = algebraMap (PolyRing n n K) L_n num₀ /
        algebraMap (PolyRing n n K) L_n den₀ := hα₀_eq.symm
    rw [hdiv, map_div₀, embFracSquare_algebraMap, embFracSquare_algebraMap]
  have hint_S : IsIntegral (fieldKApS K S) α_m :=
    isIntegral_embFrac_of_subset hnm K num₀ den₀ hden₀_ne S hS
  obtain ⟨hint_extra, hdeg_le⟩ :=
    exists_elem_finrank_ge_factorial_over_fieldKApS_step hnm K num₀ den₀ hden₀_ne
      (extraEntries m n \ S) S hS (Finset.union_sdiff_of_subset hS) hint_S
  let F_ex := fieldKApS K (extraEntries m n)
  let M_ex : Polynomial F_ex := minpoly F_ex α_m
  let M_L : Polynomial (FuncField m n K) := M_ex.map (algebraMap F_ex (FuncField m n K))
  have hML_ne : M_L ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap F_ex (FuncField m n K)).injective).mpr
      (minpoly.ne_zero hint_extra)
  have hroots_mem : ∀ σ : Equiv.Perm (Fin n),
      permFieldEndExt hnm K σ α_m ∈ M_L.roots := by
    intro σ
    rw [Polynomial.mem_roots hML_ne, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
    have hcomm : (permFieldEndExt hnm K σ).toRingHom.comp (algebraMap F_ex (FuncField m n K)) =
        algebraMap F_ex (FuncField m n K) := by
      ext c
      exact (permFieldEndExt hnm K σ).commutes c
    have hev : (permFieldEndExt hnm K σ) (Polynomial.eval₂ (algebraMap F_ex (FuncField m n K))
        α_m M_ex) =
        Polynomial.eval₂ (algebraMap F_ex (FuncField m n K))
          (permFieldEndExt hnm K σ α_m) M_ex := by
      change (permFieldEndExt hnm K σ).toRingHom _ = _
      rw [Polynomial.hom_eval₂, hcomm]
      rfl
    rw [← hev, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hroots_inj : Function.Injective fun σ : Equiv.Perm (Fin n) ↦
      permFieldEndExt hnm K σ α_m := by
    intro σ₁ σ₂ h
    dsimp only at h
    rw [hα_m_eq, permFieldEndExt_comm_embFrac, permFieldEndExt_comm_embFrac] at h
    have heq_α₀ : permFieldEnd n K σ₁ α₀ = permFieldEnd n K σ₂ α₀ :=
      (embFracSquare hnm K).injective h
    apply permFieldEnd_injective n K
    ext z
    have hz : z ∈ IntermediateField.adjoin F_n {α₀} := by rw [hα₀_top]; trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem y hy =>
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact heq_α₀
    | algebraMap c =>
      exact ((permFieldEnd n K σ₁).commutes c).trans ((permFieldEnd n K σ₂).commutes c).symm
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | mul u v _ _ hu hv => rw [map_mul, map_mul, hu, hv]
    | inv u _ hu => rw [map_inv₀, map_inv₀, hu]
  have hcard_le : n.factorial ≤ M_L.natDegree := by
    let S_roots : Finset (FuncField m n K) :=
      Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ permFieldEndExt hnm K σ α_m
    have hS_card : S_roots.card = n.factorial := by
      rw [Finset.card_image_of_injective _ hroots_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    have hS_sub : S_roots.val ⊆ M_L.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      rcases hy with ⟨σ, _, rfl⟩
      exact hroots_mem σ
    rw [← hS_card]
    exact (Polynomial.card_le_degree_of_subset_roots hS_sub).trans (by simp)
  have hdeg_ex : n.factorial ≤ Module.finrank F_ex (IntermediateField.adjoin F_ex {α_m}) := by
    rw [IntermediateField.adjoin.finrank hint_extra]
    have hML_deg : M_L.natDegree = M_ex.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap F_ex (FuncField m n K)).injective M_ex
    rwa [← hML_deg]
  exact ⟨α_m, hint_S, hdeg_ex.trans hdeg_le⟩

/-- Exact extension degree `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] = n!` for all `n ≤ m` in
characteristic zero. -/
theorem finrank_fieldKAp_n_eq_factorial {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [CharZero K] :
    Module.finrank (fieldKAp m n K n) (FuncField m n K) = n.factorial := by
  have _ : FiniteDimensional (fieldKAp m n K n) (FuncField m n K) :=
    finiteDimensional_fieldKAp_n hnm K
  refine le_antisymm (finrank_fieldKAp_n_le_factorial hnm K) ?_
  obtain ⟨α, _, hdeg⟩ :=
    exists_elem_finrank_ge_factorial_over_fieldKApS hnm K (Finset.empty_subset (extraEntries m n))
  rw [fieldKApS_empty] at hdeg
  exact hdeg.trans (Submodule.finrank_le
    (IntermediateField.adjoin (fieldKAp m n K n) {α}).toSubalgebra.toSubmodule)
end ExactDegree
end Papers.arxiv_2405_16407

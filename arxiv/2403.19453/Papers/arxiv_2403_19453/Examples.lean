module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gukyeong Bang, "The submodularity of the
   covolume function in global function fields", arXiv:2403.19453,
   https://arxiv.org/abs/2403.19453. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_19453.Submodularity
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Rational Function Field Example and Strict Submodularity

Standard example for the rational function field `K = k(T)` at the place at infinity `ν = ∞` and a
concrete `3`-dimensional strict-submodularity instantiation in `K_∞^3`, proved under standard Lean
axioms.

## Main declarations

- `affineRingInftyEquivPolynomial`, `isPrincipalIdealRing_affineRing_infty`: `k`-algebra
  isomorphism `R_∞ ≃ₐ[k] k[T]`, showing that `R_∞` is a principal ideal domain.
- `residueCard_infty`, `norm_embedding_X_infty`, `covolume_infty_eq`, `covolume_stdLattice_infty`,
  `toReal_haarCovolume_stdLattice_infty`: residue cardinality, norm of `T`, and genus-zero
  covolumes at `ν = ∞`.
- `exampleSubspaceL`, `exampleSubspaceM`, `strict_submodularity_example`,
  `strict_submodularity_zmod2`: joint non-vacuity and strict submodularity
  `d_Δ(L ⊓ M) d_Δ(L ⊔ M) = 1 < |k|^2 = d_Δ(L) d_Δ(M)` in `k(T)_∞^3`.

## Source correspondence

Formalizes the standard example `C = P^1`, `ν = [1 : 0]`, `K = 𝔽_q(T)`, `R_ν = 𝔽_q[T]` in
Section 1 of Gukyeong Bang, *The submodularity of the covolume function in global function fields*
(`arXiv:2403.19453`), and verifies joint intended-domain non-vacuity and strictness of
Theorem 1.4.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial
open Set TauCeti

namespace Papers.arxiv_2403_19453

/-! ### 1. The rational function field at infinity: `R_∞ ≃ₐ[k] k[T]` -/

section RatFuncInfty

variable {k : Type*} [Field k]

/-- A rational function lies in the holomorphy ring outside `∞` iff it is a polynomial. -/
theorem mem_holomorphyRing_compl_infty_iff {f : RatFunc k} :
    f ∈ TauCeti.holomorphyRing ({TauCeti.Place.infty k}ᶜ : Set (TauCeti.Place k (RatFunc k))) ↔
      ∃ p : k[X], algebraMap k[X] (RatFunc k) p = f := by
  rw [TauCeti.mem_holomorphyRing_iff, ← TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff]
  constructor
  · intro h q hq
    exact (TauCeti.Place.mem_integers_iff_ord_nonneg _).mp
      (h (TauCeti.Place.adicOfIrreducible hq) (TauCeti.Place.adicOfIrreducible_ne_infty hq))
  · intro h P hP
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl hP
    · exact (TauCeti.Place.mem_integers_iff_ord_nonneg _).mpr (h q hq)

variable (k)

/-- The holomorphy ring of `k(T)` outside `∞` equals the polynomial subalgebra `k[T]`. -/
theorem holomorphyRing_compl_infty_eq_range :
    TauCeti.holomorphyRing ({TauCeti.Place.infty k}ᶜ : Set (TauCeti.Place k (RatFunc k))) =
      (Algebra.ofId k[X] (RatFunc k)).range.restrictScalars k := by
  ext f
  rw [mem_holomorphyRing_compl_infty_iff, Subalgebra.mem_restrictScalars, AlgHom.mem_range]
  rfl

/-- The affine coordinate ring `R_∞ ⊆ k(T)_∞` is isomorphic as a `k`-algebra to `k[T]`. -/
def affineRingInftyEquivPolynomial :
    ↥(affineRing (TauCeti.Place.infty k)) ≃ₐ[k] k[X] :=
  (affineRingEquivHolomorphyRing (TauCeti.Place.infty k)).trans
    ((Subalgebra.equivOfEq _ _ (by
        ext f
        rw [mem_holomorphyRing_compl_infty_iff, AlgHom.mem_range]
        rfl)).trans
      (AlgEquiv.ofInjective (IsScalarTower.toAlgHom k k[X] (RatFunc k))
        (IsFractionRing.injective k[X] (RatFunc k))).symm)

@[simp] theorem coe_affineRingInftyEquivPolynomial_symm (p : k[X]) :
    ((affineRingInftyEquivPolynomial k).symm p : (TauCeti.Place.infty k).Completion) =
      (TauCeti.Place.infty k).completionEmbedding (algebraMap k[X] (RatFunc k) p) := by
  rw [← completionEmbedding_affineRingEquivHolomorphyRing (TauCeti.Place.infty k)
    ((affineRingInftyEquivPolynomial k).symm p)]
  congr 1
  simp only [affineRingInftyEquivPolynomial, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.apply_symm_apply]
  exact AlgEquiv.ofInjective_apply (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    (IsFractionRing.injective k[X] (RatFunc k)) p

theorem coe_affineRingInftyEquivPolynomial_symm_X :
    ((affineRingInftyEquivPolynomial k).symm Polynomial.X : (TauCeti.Place.infty k).Completion) =
      (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k) := by
  rw [coe_affineRingInftyEquivPolynomial_symm, RatFunc.algebraMap_X]

theorem completionEmbedding_algebraMap_mem_affineRing_infty (p : k[X]) :
    (TauCeti.Place.infty k).completionEmbedding (algebraMap k[X] (RatFunc k) p) ∈
      affineRing (TauCeti.Place.infty k) :=
  coe_affineRingInftyEquivPolynomial_symm k p ▸ ((affineRingInftyEquivPolynomial k).symm p).2

theorem completionEmbedding_X_mem_affineRing_infty :
    (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k) ∈
      affineRing (TauCeti.Place.infty k) :=
  coe_affineRingInftyEquivPolynomial_symm_X k ▸
    ((affineRingInftyEquivPolynomial k).symm Polynomial.X).2

@[simp] theorem affineRingInftyEquivPolynomial_mk_algebraMap (p : k[X])
    (hp : (TauCeti.Place.infty k).completionEmbedding (algebraMap k[X] (RatFunc k) p) ∈
      affineRing (TauCeti.Place.infty k)) :
    affineRingInftyEquivPolynomial k ⟨_, hp⟩ = p := by
  apply (affineRingInftyEquivPolynomial k).symm.injective
  apply Subtype.ext
  rw [AlgEquiv.symm_apply_apply, coe_affineRingInftyEquivPolynomial_symm]

@[simp] theorem affineRingInftyEquivPolynomial_mk_X
    (hX : (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k) ∈
      affineRing (TauCeti.Place.infty k)) :
    affineRingInftyEquivPolynomial k ⟨_, hX⟩ = Polynomial.X := by
  apply (affineRingInftyEquivPolynomial k).symm.injective
  apply Subtype.ext
  rw [AlgEquiv.symm_apply_apply, coe_affineRingInftyEquivPolynomial_symm_X]

/-- The affine ring `R_∞ ≃ₐ[k] k[T]` is a principal ideal domain. -/
scoped instance isPrincipalIdealRing_affineRing_infty :
    IsPrincipalIdealRing ↥(affineRing (TauCeti.Place.infty k)) :=
  IsPrincipalIdealRing.of_surjective
    (affineRingInftyEquivPolynomial k).symm.toRingEquiv.toRingHom
    (affineRingInftyEquivPolynomial k).symm.surjective

/-- The residue field at the place at infinity of `k(T)` has cardinality `|k|`. -/
@[simp] theorem residueCard_infty :
    residueCard (TauCeti.Place.infty k) = Nat.card k := by
  rw [residueCard_eq_pow_degree (TauCeti.IsFunctionField.ratFunc k) (TauCeti.Place.infty k),
    TauCeti.Place.degree_infty, pow_one]

/-- In `k(T)_∞` over a finite field `k`, the variable `T` has norm `|k|`. -/
theorem norm_embedding_X_infty [Finite k] :
    ‖(TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k)‖ = (Nat.card k : ℝ) := by
  rw [norm_completionEmbedding_of_ne_zero (TauCeti.IsFunctionField.ratFunc k)
      (TauCeti.Place.infty k) RatFunc.X_ne_zero,
    TauCeti.Place.ord_infty, RatFunc.intDegree_X, neg_neg, zpow_one, residueCard_infty]

/-- For the rational function field `k(T)` (genus `0`), the algebraic covolume factor is
`|k| ^ (-dim W)`. -/
theorem covolume_infty_eq {n : ℕ}
    (W : Submodule (TauCeti.Place.infty k).Completion
      (Fin n → (TauCeti.Place.infty k).Completion))
    (Λ : Submodule ↥(affineRing (TauCeti.Place.infty k))
      (Fin n → (TauCeti.Place.infty k).Completion)) :
    covolume (TauCeti.Place.infty k) W Λ =
      (Nat.card k : ℝ) ^ (-(Module.finrank (TauCeti.Place.infty k).Completion W : ℤ)) *
        relDet (TauCeti.Place.infty k) Λ W := by
  rw [covolume_eq, TauCeti.genus_ratFunc k]
  simp

/-- The relative determinant of the standard lattice `R_ν^n` in `K_ν^n` is `1`. -/
theorem relDet_stdLattice_top {K : Type*} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (ν : Place k K) (n : ℕ) : relDet ν (stdLattice ν n) ⊤ = 1 := by
  have hrb : IsRBasis ν (stdLattice ν n ⊓
      (⊤ : Submodule ν.Completion (Fin n → ν.Completion)).restrictScalars ↥(affineRing ν))
      (stdBasis ν n) := by
    rw [show (⊤ : Submodule ν.Completion (Fin n → ν.Completion)).restrictScalars ↥(affineRing ν) =
      ⊤ from rfl, inf_top_eq]
    exact isRBasis_stdBasis ν n
  rw [relDet_eq_norm_ιMulti hK ν hrb, norm_ιMulti_top]
  have hmat : Matrix.of (stdBasis ν n) = 1 := by
    ext i j
    simp [stdBasis_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hmat, Matrix.det_one, norm_one]

/-- The algebraic covolume of `R_∞^n` in `k(T)_∞^n` is `|k| ^ (-n)`. -/
theorem covolume_stdLattice_infty (n : ℕ) :
    covolume (TauCeti.Place.infty k) ⊤ (stdLattice (TauCeti.Place.infty k) n) =
      (Nat.card k : ℝ) ^ (-(n : ℤ)) := by
  rw [covolume_infty_eq, finrank_top, Module.finrank_fin_fun,
    relDet_stdLattice_top k (TauCeti.IsFunctionField.ratFunc k) (TauCeti.Place.infty k) n, mul_one]

/-- Over a finite field `k`, the Haar covolume of `R_∞^n` in `k(T)_∞^n` equals `|k| ^ (-n)`. -/
theorem toReal_haarCovolume_stdLattice_infty [Finite k] (n : ℕ)
    [MeasurableSpace (Fin n → (TauCeti.Place.infty k).Completion)]
    [BorelSpace (Fin n → (TauCeti.Place.infty k).Completion)] :
    (haarCovolume (TauCeti.IsFunctionField.ratFunc k) (TauCeti.Place.infty k) n
      (stdLattice (TauCeti.Place.infty k) n)).toReal = (Nat.card k : ℝ) ^ (-(n : ℤ)) := by
  rw [toReal_haarCovolume_stdLattice (TauCeti.IsFunctionField.ratFunc k)
      TauCeti.isIntegrallyClosedIn_ratFunc (TauCeti.Place.infty k) n,
    TauCeti.genus_ratFunc k]
  simp

end RatFuncInfty

/-! ### 2. Strict-submodularity example in `k(T)_∞^3` -/

section StrictExample

variable (k : Type*) [Field k]

/-- The two-dimensional rational subspace `L = span {(1, 0, 0), (0, T, 1)} ⊆ k(T)_∞^3`. -/
def exampleSubspaceL :
    Submodule (TauCeti.Place.infty k).Completion (Fin 3 → (TauCeti.Place.infty k).Completion) :=
  Submodule.span (TauCeti.Place.infty k).Completion
    ({![1, 0, 0],
      ![0, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k), 1]} :
      Set (Fin 3 → (TauCeti.Place.infty k).Completion))

theorem exampleSubspaceL_def :
    exampleSubspaceL k = Submodule.span (TauCeti.Place.infty k).Completion
      ({![1, 0, 0],
        ![0, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k), 1]} :
        Set (Fin 3 → (TauCeti.Place.infty k).Completion)) := by rfl

/-- The two-dimensional rational subspace `M = span {(1, 0, 0), (0, 1, T)} ⊆ k(T)_∞^3`. -/
def exampleSubspaceM :
    Submodule (TauCeti.Place.infty k).Completion (Fin 3 → (TauCeti.Place.infty k).Completion) :=
  Submodule.span (TauCeti.Place.infty k).Completion
    ({![1, 0, 0],
      ![0, 1, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k)]} :
      Set (Fin 3 → (TauCeti.Place.infty k).Completion))

theorem exampleSubspaceM_def :
    exampleSubspaceM k = Submodule.span (TauCeti.Place.infty k).Completion
      ({![1, 0, 0],
        ![0, 1, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k)]} :
        Set (Fin 3 → (TauCeti.Place.infty k).Completion)) := by rfl

private def basisVecL : Fin 2 → Fin 3 → (TauCeti.Place.infty k).Completion :=
  ![![1, 0, 0], ![0, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k), 1]]

private def basisVecM : Fin 2 → Fin 3 → (TauCeti.Place.infty k).Completion :=
  ![![1, 0, 0], ![0, 1, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k)]]

private def basisVecInf : Fin 1 → Fin 3 → (TauCeti.Place.infty k).Completion :=
  ![![1, 0, 0]]

private lemma range_basisVecL :
    Set.range (basisVecL k) =
      ({![1, 0, 0],
        ![0, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k), 1]} :
        Set (Fin 3 → (TauCeti.Place.infty k).Completion)) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, basisVecL, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff,
    eq_comm]

private lemma range_basisVecM :
    Set.range (basisVecM k) =
      ({![1, 0, 0],
        ![0, 1, (TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k)]} :
        Set (Fin 3 → (TauCeti.Place.infty k).Completion)) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, basisVecM, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff,
    eq_comm]

private lemma linearIndependent_basisVecL :
    LinearIndependent (TauCeti.Place.infty k).Completion (basisVecL k) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  fin_cases i
  · simpa [Fin.sum_univ_two, basisVecL] using congrFun ha 0
  · simpa [Fin.sum_univ_two, basisVecL] using congrFun ha 2

private lemma linearIndependent_basisVecM :
    LinearIndependent (TauCeti.Place.infty k).Completion (basisVecM k) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  fin_cases i
  · simpa [Fin.sum_univ_two, basisVecM] using congrFun ha 0
  · simpa [Fin.sum_univ_two, basisVecM] using congrFun ha 1

private lemma linearIndependent_basisVecInf :
    LinearIndependent (TauCeti.Place.infty k).Completion (basisVecInf k) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  fin_cases i
  simpa [basisVecInf] using congrFun ha 0

private lemma isRBasis_basisVecL :
    IsRBasis (TauCeti.Place.infty k)
      (stdLattice (TauCeti.Place.infty k) 3 ⊓
        (exampleSubspaceL k).restrictScalars ↥(affineRing (TauCeti.Place.infty k)))
      (basisVecL k) := by
  let ν := TauCeti.Place.infty k
  refine (isRBasis_iff ν _ _).mpr ⟨linearIndependent_basisVecL k, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(mem_stdLattice_iff ν 3 _).mpr fun j ↦ ?_,
      Submodule.subset_span (range_basisVecL k ▸ Set.mem_range_self i)⟩
    fin_cases i <;> fin_cases j <;>
      simp [basisVecL, ν, completionEmbedding_X_mem_affineRing_infty k]
  · intro x ⟨hxΔ, hxL⟩
    rw [exampleSubspaceL_def, ← range_basisVecL k] at hxL
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp hxL
    have hc0 : c 0 ∈ affineRing ν := by
      simpa [Fin.sum_univ_two, basisVecL] using (mem_stdLattice_iff ν 3 _).mp hxΔ 0
    have hc1 : c 1 ∈ affineRing ν := by
      simpa [Fin.sum_univ_two, basisVecL] using (mem_stdLattice_iff ν 3 _).mp hxΔ 2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![⟨c 0, hc0⟩, ⟨c 1, hc1⟩], ?_⟩
    simp [Fin.sum_univ_two, Subalgebra.smul_def]

private lemma isRBasis_basisVecM :
    IsRBasis (TauCeti.Place.infty k)
      (stdLattice (TauCeti.Place.infty k) 3 ⊓
        (exampleSubspaceM k).restrictScalars ↥(affineRing (TauCeti.Place.infty k)))
      (basisVecM k) := by
  let ν := TauCeti.Place.infty k
  refine (isRBasis_iff ν _ _).mpr ⟨linearIndependent_basisVecM k, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(mem_stdLattice_iff ν 3 _).mpr fun j ↦ ?_,
      Submodule.subset_span (range_basisVecM k ▸ Set.mem_range_self i)⟩
    fin_cases i <;> fin_cases j <;>
      simp [basisVecM, ν, completionEmbedding_X_mem_affineRing_infty k]
  · intro x ⟨hxΔ, hxM⟩
    rw [exampleSubspaceM_def, ← range_basisVecM k] at hxM
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp hxM
    have hc0 : c 0 ∈ affineRing ν := by
      simpa [Fin.sum_univ_two, basisVecM] using (mem_stdLattice_iff ν 3 _).mp hxΔ 0
    have hc1 : c 1 ∈ affineRing ν := by
      simpa [Fin.sum_univ_two, basisVecM] using (mem_stdLattice_iff ν 3 _).mp hxΔ 1
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![⟨c 0, hc0⟩, ⟨c 1, hc1⟩], ?_⟩
    simp [Fin.sum_univ_two, Subalgebra.smul_def]

/-- The example subspace `exampleSubspaceL k` has dimension `2` over `k(T)_∞`. -/
theorem finrank_exampleSubspaceL :
    Module.finrank (TauCeti.Place.infty k).Completion (exampleSubspaceL k) = 2 := by
  rw [exampleSubspaceL_def, ← range_basisVecL k,
    finrank_span_eq_card (linearIndependent_basisVecL k), Fintype.card_fin]

/-- The example subspace `exampleSubspaceM k` has dimension `2` over `k(T)_∞`. -/
theorem finrank_exampleSubspaceM :
    Module.finrank (TauCeti.Place.infty k).Completion (exampleSubspaceM k) = 2 := by
  rw [exampleSubspaceM_def, ← range_basisVecM k,
    finrank_span_eq_card (linearIndependent_basisVecM k), Fintype.card_fin]

/-- `exampleSubspaceL k` is rational with respect to the standard lattice `R_∞^3`. -/
theorem isRationalSubspace_exampleSubspaceL :
    IsRationalSubspace (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3)
      (exampleSubspaceL k) :=
  (isRationalSubspace_iff _ _ _).mpr <|
    isLatticeIn_of_isRBasis (TauCeti.IsFunctionField.ratFunc k) (isRBasis_basisVecL k)
      (fun _ hx ↦ hx.2) (finrank_exampleSubspaceL k).symm

/-- `exampleSubspaceM k` is rational with respect to the standard lattice `R_∞^3`. -/
theorem isRationalSubspace_exampleSubspaceM :
    IsRationalSubspace (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3)
      (exampleSubspaceM k) :=
  (isRationalSubspace_iff _ _ _).mpr <|
    isLatticeIn_of_isRBasis (TauCeti.IsFunctionField.ratFunc k) (isRBasis_basisVecM k)
      (fun _ hx ↦ hx.2) (finrank_exampleSubspaceM k).symm

private lemma sq_embedding_X_sub_one_ne_zero :
    ((TauCeti.Place.infty k).completionEmbedding (RatFunc.X : RatFunc k)) ^ 2 - 1 ≠ 0 := by
  let ν := TauCeti.Place.infty k
  intro h0
  have hnorm : ‖(ν.completionEmbedding (RatFunc.X : RatFunc k)) ^ 2‖ = 1 := by
    rw [sub_eq_zero.mp h0, norm_one]
  have hX : ν.completionEmbedding (RatFunc.X : RatFunc k) ≠ 0 := by simp [RatFunc.X_ne_zero]
  rw [norm_pow, norm_completion_of_ne_zero_base ν hX, ν.ord_completionEmbedding,
    TauCeti.Place.ord_infty, RatFunc.intDegree_X, neg_neg, zpow_one] at hnorm
  have hbase : (1 : ℝ) < (completionNormBase ν : ℝ) := by
    exact_mod_cast one_lt_completionNormBase ν
  nlinarith

/-- The intersection `exampleSubspaceL k ⊓ exampleSubspaceM k` is the coordinate line
`span {![1, 0, 0]}`. -/
theorem exampleSubspaceL_inf_exampleSubspaceM :
    exampleSubspaceL k ⊓ exampleSubspaceM k =
      Submodule.span (TauCeti.Place.infty k).Completion
        ({![1, 0, 0]} : Set (Fin 3 → (TauCeti.Place.infty k).Completion)) := by
  let ν := TauCeti.Place.infty k
  let T : ν.Completion := ν.completionEmbedding (RatFunc.X : RatFunc k)
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro x ⟨hxL, hxM⟩
    rw [exampleSubspaceL_def, ← range_basisVecL k] at hxL
    rw [exampleSubspaceM_def, ← range_basisVecM k] at hxM
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp hxL
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp hxM
    have h1 : a 1 * T = b 1 := by
      simpa [Fin.sum_univ_two, basisVecL, basisVecM, T, ν] using congrFun (ha.trans hb.symm) 1
    have h2 : a 1 = b 1 * T := by
      simpa [Fin.sum_univ_two, basisVecL, basisVecM, T, ν] using congrFun (ha.trans hb.symm) 2
    have ha1_eq : a 1 * (T ^ 2 - 1) = 0 := by
      calc a 1 * (T ^ 2 - 1) = (a 1 * T) * T - a 1 := by ring
        _ = b 1 * T - a 1 := by rw [h1]
        _ = 0 := by rw [h2, sub_self]
    have ha1 : a 1 = 0 :=
      (mul_eq_zero.mp ha1_eq).resolve_right (sq_embedding_X_sub_one_ne_zero k)
    have hx_eq : x = a 0 • (![1, 0, 0] : Fin 3 → ν.Completion) := by
      rw [← ha, Fin.sum_univ_two, ha1, zero_smul, add_zero]
      rfl
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [exampleSubspaceL_def]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · rw [exampleSubspaceM_def]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- The sum `exampleSubspaceL k ⊔ exampleSubspaceM k` is the whole space `k(T)_∞^3`. -/
theorem exampleSubspaceL_sup_exampleSubspaceM :
    exampleSubspaceL k ⊔ exampleSubspaceM k = ⊤ := by
  let ν := TauCeti.Place.infty k
  let T : ν.Completion := ν.completionEmbedding (RatFunc.X : RatFunc k)
  have hd : T ^ 2 - 1 ≠ 0 := sq_embedding_X_sub_one_ne_zero k
  rw [eq_top_iff]
  intro x _
  have he0 : (![1, 0, 0] : Fin 3 → ν.Completion) ∈ exampleSubspaceL k ⊔ exampleSubspaceM k :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
  have hu : (![0, T, 1] : Fin 3 → ν.Completion) ∈ exampleSubspaceL k ⊔ exampleSubspaceM k :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hv : (![0, 1, T] : Fin 3 → ν.Completion) ∈ exampleSubspaceL k ⊔ exampleSubspaceM k :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hx : x = x 0 • (![1, 0, 0] : Fin 3 → ν.Completion) +
      ((T * x 1 - x 2) / (T ^ 2 - 1)) • (![0, T, 1] : Fin 3 → ν.Completion) +
      ((T * x 2 - x 1) / (T ^ 2 - 1)) • (![0, 1, T] : Fin 3 → ν.Completion) := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_zero, zero_add, mul_one]
      field_simp [hd]
      ring
    · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, mul_one]
      field_simp [hd]
      ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0)
    (Submodule.smul_mem _ _ hu)) (Submodule.smul_mem _ _ hv)

private lemma isRBasis_basisVecInf :
    IsRBasis (TauCeti.Place.infty k)
      (stdLattice (TauCeti.Place.infty k) 3 ⊓
        (exampleSubspaceL k ⊓ exampleSubspaceM k).restrictScalars
          ↥(affineRing (TauCeti.Place.infty k)))
      (basisVecInf k) := by
  let ν := TauCeti.Place.infty k
  have hrg : Set.range (basisVecInf k) = ({![1, 0, 0]} : Set (Fin 3 → ν.Completion)) := by
    ext x
    simp [basisVecInf]
  refine (isRBasis_iff ν _ _).mpr ⟨linearIndependent_basisVecInf k, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    refine ⟨(mem_stdLattice_iff ν 3 _).mpr fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [basisVecInf]
    · rw [exampleSubspaceL_inf_exampleSubspaceM k]
      exact Submodule.subset_span (Set.mem_singleton _)
  · intro x ⟨hxΔ, hxInf⟩
    rw [exampleSubspaceL_inf_exampleSubspaceM k, ← hrg] at hxInf
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp hxInf
    have hc0 : c 0 ∈ affineRing ν := by
      simpa [Fin.sum_univ_one, basisVecInf] using (mem_stdLattice_iff ν 3 _).mp hxΔ 0
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![⟨c 0, hc0⟩], ?_⟩
    simp [Subalgebra.smul_def]

/-- The intersection `exampleSubspaceL k ⊓ exampleSubspaceM k` has dimension `1` over `k(T)_∞`. -/
theorem finrank_exampleSubspaceL_inf :
    Module.finrank (TauCeti.Place.infty k).Completion
      ↥(exampleSubspaceL k ⊓ exampleSubspaceM k) = 1 := by
  have hrg : Set.range (basisVecInf k) =
      ({![1, 0, 0]} : Set (Fin 3 → (TauCeti.Place.infty k).Completion)) := by
    ext x
    simp [basisVecInf]
  rw [exampleSubspaceL_inf_exampleSubspaceM k, ← hrg,
    finrank_span_eq_card (linearIndependent_basisVecInf k), Fintype.card_fin]

/-- `exampleSubspaceL k ⊓ exampleSubspaceM k` is rational with respect to `R_∞^3`. -/
theorem isRationalSubspace_exampleSubspaceL_inf :
    IsRationalSubspace (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3)
      (exampleSubspaceL k ⊓ exampleSubspaceM k) :=
  (isRationalSubspace_iff _ _ _).mpr <|
    isLatticeIn_of_isRBasis (TauCeti.IsFunctionField.ratFunc k) (isRBasis_basisVecInf k)
      (fun _ hx ↦ hx.2) (finrank_exampleSubspaceL_inf k).symm

/-- `exampleSubspaceL k ⊔ exampleSubspaceM k` is rational with respect to `R_∞^3`. -/
theorem isRationalSubspace_exampleSubspaceL_sup :
    IsRationalSubspace (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3)
      (exampleSubspaceL k ⊔ exampleSubspaceM k) := by
  rw [exampleSubspaceL_sup_exampleSubspaceM k, isRationalSubspace_top_iff]
  exact isFullLattice_std (TauCeti.IsFunctionField.ratFunc k) (TauCeti.Place.infty k) 3

private lemma norm_ιMulti_basisVecPair (a b : (TauCeti.Place.infty k).Completion) :
    ‖exteriorPower.ιMulti (TauCeti.Place.infty k).Completion 2
      (![![1, 0, 0], ![0, a, b]] : Fin 2 → Fin 3 → (TauCeti.Place.infty k).Completion)‖ =
      max ‖a‖ ‖b‖ := by
  let ν := TauCeti.Place.infty k
  let w : Fin 2 → Fin 3 → ν.Completion := ![![1, 0, 0], ![0, a, b]]
  rw [norm_ιMulti_eq_iSup_plucker]
  let f₀ : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by decide : 2 ≤ 3)
  let f₁ : Fin 2 ↪o Fin 3 :=
    OrderEmbedding.ofStrictMono ![0, 2] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
  let s₀ : Set.powersetCard (Fin 3) 2 := Set.powersetCard.ofFinEmbEquiv f₀
  let s₁ : Set.powersetCard (Fin 3) 2 := Set.powersetCard.ofFinEmbEquiv f₁
  have _ : Nonempty (Set.powersetCard (Fin 3) 2) := ⟨s₀⟩
  refine le_antisymm (ciSup_le fun s ↦ ?_) (max_le ?_ ?_)
  · rw [TauCeti.plucker_apply, Matrix.det_fin_two]
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    have hlt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
    change ‖w 0 (e 0) * w 1 (e 1) - w 0 (e 1) * w 1 (e 0)‖ ≤ max ‖a‖ ‖b‖
    generalize h0 : e 0 = p at hlt ⊢
    generalize h1 : e 1 = q at hlt ⊢
    fin_cases p <;> fin_cases q
    all_goals first
      | exact absurd hlt (by decide)
      | simp [w]
  · have hs₀ : ‖TauCeti.plucker w s₀‖ = ‖a‖ := by
      rw [TauCeti.plucker_apply, Matrix.det_fin_two]
      have he : Set.powersetCard.ofFinEmbEquiv.symm s₀ = f₀ := Equiv.symm_apply_apply _ _
      simp [he, f₀, w]
    rw [← hs₀]
    exact le_ciSup (Finite.bddAbove_range fun s : Set.powersetCard (Fin 3) 2 ↦
      ‖TauCeti.plucker w s‖) s₀
  · have hs₁ : ‖TauCeti.plucker w s₁‖ = ‖b‖ := by
      rw [TauCeti.plucker_apply, Matrix.det_fin_two]
      have he : Set.powersetCard.ofFinEmbEquiv.symm s₁ = f₁ := Equiv.symm_apply_apply _ _
      rw [he]
      change ‖w 0 0 * w 1 2 - w 0 2 * w 1 0‖ = ‖b‖
      simp [w]
    rw [← hs₁]
    exact le_ciSup (Finite.bddAbove_range fun s : Set.powersetCard (Fin 3) 2 ↦
      ‖TauCeti.plucker w s‖) s₁

/-- For finite `k`, the relative determinant of `exampleSubspaceL k` in `R_∞^3` equals `|k|`. -/
theorem relDet_exampleSubspaceL [Finite k] :
    relDet (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3) (exampleSubspaceL k) =
      (Nat.card k : ℝ) := by
  have h1le : (1 : ℝ) ≤ (Nat.card k : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card k).le
  rw [relDet_eq_norm_ιMulti (TauCeti.IsFunctionField.ratFunc k) _ (isRBasis_basisVecL k),
    basisVecL, norm_ιMulti_basisVecPair, norm_embedding_X_infty, norm_one, max_eq_left h1le]

/-- For finite `k`, the relative determinant of `exampleSubspaceM k` in `R_∞^3` equals `|k|`. -/
theorem relDet_exampleSubspaceM [Finite k] :
    relDet (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3) (exampleSubspaceM k) =
      (Nat.card k : ℝ) := by
  have h1le : (1 : ℝ) ≤ (Nat.card k : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card k).le
  rw [relDet_eq_norm_ιMulti (TauCeti.IsFunctionField.ratFunc k) _ (isRBasis_basisVecM k),
    basisVecM, norm_ιMulti_basisVecPair, norm_one, norm_embedding_X_infty, max_eq_right h1le]

/-- The relative determinant of `exampleSubspaceL k ⊓ exampleSubspaceM k` in `R_∞^3` equals `1`. -/
theorem relDet_exampleSubspaceL_inf :
    relDet (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3)
      (exampleSubspaceL k ⊓ exampleSubspaceM k) = 1 := by
  let ν := TauCeti.Place.infty k
  rw [relDet_eq_norm_ιMulti (TauCeti.IsFunctionField.ratFunc k) ν (isRBasis_basisVecInf k),
    norm_ιMulti_one]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [basisVecInf]
  · simpa [basisVecInf] using norm_le_pi_norm (basisVecInf k 0) 0

/-- The relative determinant of `exampleSubspaceL k ⊔ exampleSubspaceM k` in `R_∞^3` equals `1`. -/
theorem relDet_exampleSubspaceL_sup :
    relDet (TauCeti.Place.infty k) (stdLattice (TauCeti.Place.infty k) 3)
      (exampleSubspaceL k ⊔ exampleSubspaceM k) = 1 := by
  rw [exampleSubspaceL_sup_exampleSubspaceM k]
  exact relDet_stdLattice_top k (TauCeti.IsFunctionField.ratFunc k) (TauCeti.Place.infty k) 3

/-- Joint non-vacuity and strict submodularity in `k(T)_∞^3`: for every finite field `k`,
the standard lattice `R_∞^3` and the rational subspaces `L = span {e₀, (0, T, 1)}` and
`M = span {e₀, (0, 1, T)}` satisfy all hypotheses of the submodularity theorems with strict
inequality `d_Δ(L ⊓ M) d_Δ(L ⊔ M) = 1 < |k|^2 = d_Δ(L) d_Δ(M)` and matching strict covolume
inequality. -/
theorem strict_submodularity_example [Finite k] :
    let ν := TauCeti.Place.infty k
    let Δ := stdLattice ν 3
    let L := exampleSubspaceL k
    let M := exampleSubspaceM k
    IsFunctionField k (RatFunc k) ∧
      IsPrincipalIdealRing ↥(affineRing ν) ∧
      IsFullLattice ν 3 Δ ∧
      IsRationalSubspace ν Δ L ∧
      IsRationalSubspace ν Δ M ∧
      relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) < relDet ν Δ L * relDet ν Δ M ∧
      covolume ν (L ⊓ M) (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)) *
          covolume ν (L ⊔ M) (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)) <
        covolume ν L (Δ ⊓ L.restrictScalars ↥(affineRing ν)) *
          covolume ν M (Δ ⊓ M.restrictScalars ↥(affineRing ν)) := by
  let ν := TauCeti.Place.infty k
  let Δ := stdLattice ν 3
  let L := exampleSubspaceL k
  let M := exampleSubspaceM k
  have hq : (2 : ℝ) ≤ (Nat.card k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card k)
  have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := by linarith
  have hq_ne : (Nat.card k : ℝ) ≠ 0 := hq_pos.ne'
  have hrel : relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) < relDet ν Δ L * relDet ν Δ M := by
    rw [relDet_exampleSubspaceL_inf k, relDet_exampleSubspaceL_sup k,
      relDet_exampleSubspaceL k, relDet_exampleSubspaceM k, mul_one]
    nlinarith
  have hcov :
      covolume ν (L ⊓ M) (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)) *
          covolume ν (L ⊔ M) (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)) <
        covolume ν L (Δ ⊓ L.restrictScalars ↥(affineRing ν)) *
          covolume ν M (Δ ⊓ M.restrictScalars ↥(affineRing ν)) := by
    rw [covolume_infty_eq, covolume_infty_eq, covolume_infty_eq, covolume_infty_eq,
      relDet_inf_self, relDet_inf_self, relDet_inf_self, relDet_inf_self,
      finrank_exampleSubspaceL_inf k, exampleSubspaceL_sup_exampleSubspaceM k, finrank_top,
      Module.finrank_fin_fun, finrank_exampleSubspaceL k, finrank_exampleSubspaceM k,
      ← exampleSubspaceL_sup_exampleSubspaceM k, relDet_exampleSubspaceL_inf k,
      relDet_exampleSubspaceL_sup k, relDet_exampleSubspaceL k, relDet_exampleSubspaceM k]
    have hlhs : ((Nat.card k : ℝ) ^ (-(1 : ℤ)) * 1) * ((Nat.card k : ℝ) ^ (-(3 : ℤ)) * 1) =
        ((Nat.card k : ℝ) ^ (4 : ℕ))⁻¹ := by
      rw [mul_one, mul_one, ← zpow_add₀ hq_ne]
      norm_num
    have hrhs : ((Nat.card k : ℝ) ^ (-(2 : ℤ)) * (Nat.card k : ℝ)) *
        ((Nat.card k : ℝ) ^ (-(2 : ℤ)) * (Nat.card k : ℝ)) =
        ((Nat.card k : ℝ) ^ (2 : ℕ))⁻¹ := by
      field_simp [hq_ne]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [hlhs, hrhs]
    exact inv_strictAnti₀ (pow_pos hq_pos 2)
      (pow_lt_pow_right₀ (by linarith : (1 : ℝ) < (Nat.card k : ℝ)) (by decide : 2 < 4))
  exact ⟨TauCeti.IsFunctionField.ratFunc k, inferInstance,
    isFullLattice_std (TauCeti.IsFunctionField.ratFunc k) ν 3,
    isRationalSubspace_exampleSubspaceL k, isRationalSubspace_exampleSubspaceM k, hrel, hcov⟩

/-- Concrete `ZMod 2` instantiation confirming automatic synthesis of `Field (ZMod 2)`,
`Finite (ZMod 2)`, and `IsPrincipalIdealRing ↥(affineRing (Place.infty (ZMod 2)))`, together with
exact strict submodularity `1 < 4` in `𝔽₂(T)_∞^3`. -/
theorem strict_submodularity_zmod2 :
    let ν := TauCeti.Place.infty (ZMod 2)
    let Δ := stdLattice ν 3
    let L := exampleSubspaceL (ZMod 2)
    let M := exampleSubspaceM (ZMod 2)
    relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) = 1 ∧
      relDet ν Δ L * relDet ν Δ M = 4 ∧
      relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) < relDet ν Δ L * relDet ν Δ M ∧
      relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) ≤ relDet ν Δ L * relDet ν Δ M ∧
      covolume ν (L ⊓ M) (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)) *
          covolume ν (L ⊔ M) (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)) ≤
        covolume ν L (Δ ⊓ L.restrictScalars ↥(affineRing ν)) *
          covolume ν M (Δ ⊓ M.restrictScalars ↥(affineRing ν)) := by
  let ν := TauCeti.Place.infty (ZMod 2)
  let Δ := stdLattice ν 3
  let L := exampleSubspaceL (ZMod 2)
  let M := exampleSubspaceM (ZMod 2)
  have hcard : (Nat.card (ZMod 2) : ℝ) = 2 := by simp
  have h1 : relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) = 1 := by
    rw [relDet_exampleSubspaceL_inf (ZMod 2), relDet_exampleSubspaceL_sup (ZMod 2), mul_one]
  have h4 : relDet ν Δ L * relDet ν Δ M = 4 := by
    rw [relDet_exampleSubspaceL (ZMod 2), relDet_exampleSubspaceM (ZMod 2), hcard]
    norm_num
  have hle_rel : relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) ≤ relDet ν Δ L * relDet ν Δ M :=
    relDet_inf_mul_sup_le (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ν
      (isFullLattice_std (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ν 3)
      (isRationalSubspace_exampleSubspaceL (ZMod 2))
      (isRationalSubspace_exampleSubspaceM (ZMod 2))
  have hle_cov :
      covolume ν (L ⊓ M) (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)) *
          covolume ν (L ⊔ M) (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)) ≤
        covolume ν L (Δ ⊓ L.restrictScalars ↥(affineRing ν)) *
          covolume ν M (Δ ⊓ M.restrictScalars ↥(affineRing ν)) :=
    covolume_inf_mul_sup_le (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ν
      (isFullLattice_std (TauCeti.IsFunctionField.ratFunc (ZMod 2)) ν 3)
      (isRationalSubspace_exampleSubspaceL (ZMod 2))
      (isRationalSubspace_exampleSubspaceM (ZMod 2))
  exact ⟨h1, h4, by linarith, hle_rel, hle_cov⟩

end StrictExample

end Papers.arxiv_2403_19453

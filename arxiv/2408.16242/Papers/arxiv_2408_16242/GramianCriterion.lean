module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2408_16242.GramianDefs
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.StructureConstants
public import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.RepresentationTheory.CharacterTable.Determinant
import Mathlib.Analysis.Matrix.PosDef

/-!
# Gramian Criterion for Harada's Conjecture II and Direct Products

This module formalizes Section 2.2 of Toshiyuki Abe, *Harada's conjecture II and Gramian
determinants* (`arXiv:2408.16242v1`). We show that the primitive central idempotents of
$\mathbb{C}[G]$ form a self-adjoint orthonormal basis of $Z(\mathbb{C}[G])$ under `centerInner`,
deduce the positive-definiteness of Gramian matrices of linearly independent families in
$Z(\mathbb{C}[G])$, express the class-sum Gramian entries spectrally via central characters and
combinatorially via nonnegative integer structure constants, prove the Gramian divisibility
criterion for Harada's conjecture II, and establish the direct-product formulas for $\gamma$, $c$,
$\mu$, and Harada's number $h$.

## Main declarations

* `Papers.«arxiv-2408.16242».centerConj_primitiveCentralIdempotentCenter`,
  `centerInner_primitiveCentralIdempotentCenter`: self-adjointness and orthonormality of the
  primitive central idempotents of $\mathbb{C}[G]$ under `centerInner`.
* `Papers.«arxiv-2408.16242».classSumCenter_mul_primitiveCentralIdempotentCenter`,
  `centralCharacter_classSumCenter_eq`: eigenvalue action of class sums on primitive central
  idempotents (`\label{eqn2-45}`) and character-quotient formula.
* `Papers.«arxiv-2408.16242».centerInner_classSumCenter_eq_sum_centralCharacter`,
  `centerInner_classSumCenter_eq_structureConstants`: spectral and structure-constant expansions of
  `centerInner` on class sums.
* `Papers.«arxiv-2408.16242».complex_ofReal_gramDet_eq_det_gramMatrix`,
  `gramDet_pos_of_linearIndependent`: real-determinant identity and strict positivity of Gramian
  determinants of linearly independent families in $Z(\mathbb{C}[G])$.
* `Papers.«arxiv-2408.16242».exists_nat_eq_gammaVal`, `exists_int_eq_gammaVal`,
  `gammaVal_eq_haradaNumber_sq_mul_cVal`, `muVal_eq_haradaNumber_sq`, `gammaVal_pos`, `muVal_pos`,
  `haradaNumber_mem_int_iff_cVal_dvd_gammaVal`, `haradaNumber_mem_int_iff_muVal_mem_int`:
  integrality of $\gamma(G)$, $\gamma(G) = h(G)^2 c(G)$, $\mu(G) = h(G)^2$, strict positivity,
  and the divisibility and integrality criteria (`\label{thm3-1}`).
* `Papers.«arxiv-2408.16242».prodClass`, `prodClassEquiv`, `centerInner_prod_classSumCenter`,
  `gammaVal_prod`, `cVal_prod`, `muVal_prod`, `haradaNumber_prod`: direct-product conjugacy classes
  and factorization formulas (`\label{prop3-3}`).

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`), Section 2.2:
  * `\label{eqn2-45}`: `classSumCenter_mul_primitiveCentralIdempotentCenter`,
    `centralCharacter_classSumCenter_eq`.
  * `\label{thm3-1}`: `centerInner_classSumCenter_eq_sum_centralCharacter`,
    `centerInner_classSumCenter_eq_structureConstants`, `exists_nat_eq_gammaVal`,
    `exists_int_eq_gammaVal`, `gammaVal_eq_haradaNumber_sq_mul_cVal`, `muVal_eq_haradaNumber_sq`,
    `gammaVal_pos`, `muVal_pos`, `haradaNumber_mem_int_iff_cVal_dvd_gammaVal`,
    `haradaNumber_mem_int_iff_muVal_mem_int`.
  * `\label{prop3-3}`: `prodClass`, `centerInner_prod_classSumCenter`, `gammaVal_prod`,
    `cVal_prod`, `muVal_prod`, `haradaNumber_prod`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped Matrix BigOperators Kronecker ComplexOrder

universe u v

/-! ### Primitive central idempotents and Hermitian trace form on $Z(\mathbb{C}[G])$ -/

section PrimitiveIdempotents

variable {G : Type u} [Group G] [Fintype G] [Invertible (Nat.card G : ℂ)]

/-- Every primitive central idempotent $e_\rho \in Z(\mathbb{C}[G])$ of an irreducible complex
representation $\rho$ is self-adjoint with respect to `centerConj`. -/
@[simp]
theorem centerConj_primitiveCentralIdempotentCenter {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    centerConj G (TauCeti.Representation.primitiveCentralIdempotentCenter ρ) =
      TauCeti.Representation.primitiveCentralIdempotentCenter ρ := by
  apply Subtype.ext; ext g
  rw [centerConj_coe, TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
    groupAlgConj_coeff, TauCeti.Representation.primitiveCentralIdempotent_coeff,
    TauCeti.Representation.primitiveCentralIdempotent_coeff, inv_inv]
  have h1 : (starRingEnd ℂ) (ρ.character 1) = ρ.character 1 := by
    rw [Representation.conj_char, inv_one]
  change (starRingEnd ℂ) ((Nat.card G : ℂ)⁻¹ * ρ.character 1 * ρ.character g) =
    (Nat.card G : ℂ)⁻¹ * ρ.character 1 * ρ.character g⁻¹
  rw [map_mul, map_mul, map_inv₀, map_natCast, h1, Representation.conj_char ρ g]

private theorem mul_primitiveCentralIdempotentCenter_eq {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (i j : ι) :
    TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i) *
        TauCeti.Representation.primitiveCentralIdempotentCenter (ρ j) =
      if i = j then TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i) else 0 := by
  apply Subtype.ext
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, MulMemClass.coe_mul,
      TauCeti.Representation.primitiveCentralIdempotentCenter_coe]
    exact (TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent (ρ i)).eq
  · rw [ite_eq_right hij, MulMemClass.coe_mul, ZeroMemClass.coe_zero,
      TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
      TauCeti.Representation.primitiveCentralIdempotentCenter_coe]
    exact TauCeti.Representation.primitiveCentralIdempotent_mul_eq_zero ρ hind hij

private theorem trace_lmul_primitiveCentralIdempotentCenter {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (i : ι) :
    LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))
      (Algebra.lmul ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))
        (TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i))) = 1 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let b := TauCeti.Representation.basisPrimitiveCentralIdempotentCenter ρ hind hcard
  have hb : ∀ j, b j = TauCeti.Representation.primitiveCentralIdempotentCenter (ρ j) := fun j ↦
    congrFun (TauCeti.Representation.coe_basisPrimitiveCentralIdempotentCenter ρ hind hcard) j
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change b.repr (TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i) * b i) i = 1
    rw [hb i, mul_primitiveCentralIdempotentCenter_eq ρ hind i i, ite_eq_left rfl,
      TauCeti.Representation.basisPrimitiveCentralIdempotentCenter_repr_apply,
      TauCeti.Representation.centralCharacter_primitiveCentralIdempotentCenter_self]
  · intro j _ hji
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change b.repr (TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i) * b j) j = 0
    rw [hb j, mul_primitiveCentralIdempotentCenter_eq ρ hind i j, ite_eq_right hji.symm,
      map_zero, Finsupp.zero_apply]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- The primitive central idempotents of any complete pairwise inequivalent system of irreducible
complex representations form an orthonormal basis of $Z(\mathbb{C}[G])$ under `centerInner`. -/
theorem centerInner_primitiveCentralIdempotentCenter {ι : Type*} [Finite ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (i j : ι) :
    centerInner (TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i))
      (TauCeti.Representation.primitiveCentralIdempotentCenter (ρ j)) =
      if i = j then 1 else 0 := by
  rw [centerInner_def, traceForm_def, centerConj_primitiveCentralIdempotentCenter,
    mul_primitiveCentralIdempotentCenter_eq ρ hind i j]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]
    exact trace_lmul_primitiveCentralIdempotentCenter ρ hind hcard i
  · rw [ite_eq_right hij, ite_eq_right hij, map_zero, map_zero]

/-- **Eigenvalue action of class sums on primitive central idempotents (`\label{eqn2-45}`)**:
for any irreducible complex representation $\rho$ in a complete pairwise inequivalent family and
any conjugacy class $C$, $[C] e_{\rho_i} = \omega_{\rho_i}([C]) e_{\rho_i}$. -/
theorem classSumCenter_mul_primitiveCentralIdempotentCenter {ι : Type*} [Finite ι] [DecidableEq G]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (C : ConjClasses G) (i : ι) :
    TauCeti.classSumCenter (k := ℂ) C *
        TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i) =
      TauCeti.Representation.centralCharacter (ρ i) (TauCeti.classSumCenter (k := ℂ) C) •
        TauCeti.Representation.primitiveCentralIdempotentCenter (ρ i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  conv_lhs =>
    rw [← TauCeti.Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter
      ρ hind hcard (TauCeti.classSumCenter (k := ℂ) C)]
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [Algebra.smul_mul_assoc, mul_primitiveCentralIdempotentCenter_eq ρ hind i i, ite_eq_left rfl]
  · intro j _ hji
    rw [Algebra.smul_mul_assoc, mul_primitiveCentralIdempotentCenter_eq ρ hind j i,
      ite_eq_right hji, smul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Character-quotient formula for the central character on a class sum: for any irreducible
complex representation $\rho$ and representative $g \in C$,
$\omega_\rho([C]) = |C| \chi_\rho(g) / \chi_\rho(1)$. -/
theorem centralCharacter_classSumCenter_eq [DecidableEq G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    {C : ConjClasses G} {g : G} (hg : ConjClasses.mk g = C) :
    TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter (k := ℂ) C) =
      (Nat.card C.carrier : ℂ) * ρ.character g / ρ.character 1 := by
  have _ := ‹Invertible (Nat.card G : ℂ)›
  exact TauCeti.Representation.centralCharacter_classSumCenter ρ hg (by
    have : Nontrivial V := IsSimpleModule.nontrivial (R := MonoidAlgebra ℂ G) (M := ρ.asModule)
    change LinearMap.trace ℂ V (ρ 1) ≠ 0
    rw [map_one, LinearMap.trace_one]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne')

end PrimitiveIdempotents

section SpectralInner

/-- Spectral expansion of `centerInner` on $Z(\mathbb{C}[G])$ along a complete system of
irreducible complex representations:
$\langle u \mid v \rangle = \sum_i \overline{\omega_{\rho_i}(u)} \, \omega_{\rho_i}(v)$. -/
theorem centerInner_eq_sum_centralCharacter {G : Type u} [Group G] [Finite G]
    [Invertible (Nat.card G : ℂ)] {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (u v : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    centerInner u v =
      ∑ i : ι, star (TauCeti.Representation.centralCharacter (ρ i) u) *
        TauCeti.Representation.centralCharacter (ρ i) v := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  conv_lhs =>
    rw [← TauCeti.Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter
      ρ hind hcard u,
      ← TauCeti.Representation.sum_centralCharacter_smul_primitiveCentralIdempotentCenter
      ρ hind hcard v]
  rw [centerInner_def, traceForm_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [traceForm_sum_right, Finset.sum_eq_single i]
  · rw [traceForm_smul_left, traceForm_smul_right, ← centerInner_def,
      centerInner_primitiveCentralIdempotentCenter ρ hind hcard i i, ite_eq_left rfl, mul_one]
  · intro j _ hji
    rw [traceForm_smul_left, traceForm_smul_right, ← centerInner_def,
      centerInner_primitiveCentralIdempotentCenter ρ hind hcard i j, ite_eq_right hji.symm,
      mul_zero, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Spectral formula for the inner product of two class sums in $Z(\mathbb{C}[G])$:
$\langle [C_1] \mid [C_2] \rangle = \sum_i \overline{\omega_{\rho_i}([C_1])} \,
\omega_{\rho_i}([C_2])$. -/
theorem centerInner_classSumCenter_eq_sum_centralCharacter {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] [Invertible (Nat.card G : ℂ)] {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    [∀ i, (ρ i).IsIrreducible] (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G)) (C₁ C₂ : ConjClasses G) :
    centerInner (TauCeti.classSumCenter (k := ℂ) C₁) (TauCeti.classSumCenter (k := ℂ) C₂) =
      ∑ i : ι,
        star (TauCeti.Representation.centralCharacter (ρ i)
          (TauCeti.classSumCenter (k := ℂ) C₁)) *
        TauCeti.Representation.centralCharacter (ρ i) (TauCeti.classSumCenter (k := ℂ) C₂) :=
  centerInner_eq_sum_centralCharacter ρ hind hcard _ _

end SpectralInner

/-! ### Nonnegative integer structure-constant formula and positivity of Gramian determinants -/

section StructureConstantsAndPosDef

/-- Combinatorial formula for the inner product of two class sums in $Z(\mathbb{C}[G])$ in terms
of structure constants:
$\langle [C_1] \mid [C_2] \rangle = \sum_{C_3, C_4} \alpha_{C_1^{-1}, C_2}^{C_3}
\alpha_{C_3, C_4}^{C_4} \in \mathbb{Z}_{\ge 0}$. -/
theorem centerInner_classSumCenter_eq_structureConstants {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (C₁ C₂ : ConjClasses G) :
    centerInner (TauCeti.classSumCenter (k := ℂ) C₁) (TauCeti.classSumCenter (k := ℂ) C₂) =
      ((∑ C₃ : ConjClasses G, ∑ C₄ : ConjClasses G,
        TauCeti.structureConstant C₁⁻¹ C₂ C₃ * TauCeti.structureConstant C₃ C₄ C₄ : ℕ) : ℂ) := by
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  have htr : ∀ C₃ : ConjClasses G,
      LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))
        (Algebra.lmul ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G))
          (TauCeti.classSumCenter (k := ℂ) C₃)) =
        ∑ C₄ : ConjClasses G, (TauCeti.structureConstant C₃ C₄ C₄ : ℂ) := fun C₃ ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℂ (TauCeti.classSumBasis (k := ℂ) (G := G)), Matrix.trace]
    refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun C₄ _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C₄
    change (TauCeti.classSumBasis (k := ℂ) (G := G)).repr
      (TauCeti.classSumCenter (k := ℂ) C₃ *
        TauCeti.classSumBasis (k := ℂ) (G := G) (ConjClasses.mk g)) (ConjClasses.mk g) = _
    simpa only [TauCeti.classSumBasis_apply, TauCeti.classSumBasis_repr_apply,
      TauCeti.centerToConjClasses_mk, MulMemClass.coe_mul, TauCeti.classSumCenter_coe] using
      TauCeti.coeff_classSum_mul ℂ C₃ (ConjClasses.mk g) g
  have h1 : centerInner (TauCeti.classSumCenter (k := ℂ) C₁)
      (TauCeti.classSumCenter (k := ℂ) C₂) =
      traceForm (centerConj G) 1
        (centerConj G (TauCeti.classSumCenter (k := ℂ) C₁) *
          TauCeti.classSumCenter (k := ℂ) C₂) := by
    rw [centerInner_def, traceForm_def, traceForm_def, centerConj_one, one_mul]
  rw [h1, centerConj_classSumCenter, TauCeti.classSumCenter_mul, traceForm_sum_right,
    Nat.cast_sum]
  refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun C₃ _ ↦ ?_
  rw [traceForm_smul_right, traceForm_def, centerConj_one, one_mul, htr C₃, Nat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun C₄ _ ↦ ?_
  rw [Nat.cast_mul]

private noncomputable def centralCharMatrix {G : Type u} [Group G] [Fintype G]
    [Invertible (Nat.card G : ℂ)] {ι : Type*}
    (B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    Matrix (Fin (Nat.card (ConjClasses G))) ι ℂ :=
  Matrix.of fun k i ↦
    TauCeti.Representation.centralCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) k) (B i)

private theorem gramMatrix_eq_conjTranspose_mul_self {G : Type u} [Group G] [Fintype G]
    [Invertible (Nat.card G : ℂ)] {ι : Type*}
    (B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    gramMatrix (centerConj G) B = (centralCharMatrix B)ᴴ * centralCharMatrix B := by
  ext i j
  rw [gramMatrix_apply, ← centerInner_def,
    centerInner_eq_sum_centralCharacter (TauCeti.irreducibleRepresentation ℂ (G := G))
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation (k := ℂ) (G := G))
      (Nat.card_fin _),
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [centralCharMatrix, Matrix.conjTranspose_apply]

private theorem centralCharMatrix_mulVec_eq_zero_iff {G : Type u} [Group G] [Fintype G]
    [Invertible (Nat.card G : ℂ)] {ι : Type*} [Fintype ι]
    (B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (v : ι → ℂ) :
    centralCharMatrix B *ᵥ v = 0 ↔ ∑ i : ι, v i • B i = 0 := by
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G)
  have hind := TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation (k := ℂ) (G := G)
  have hcard : Nat.card (Fin (Nat.card (ConjClasses G))) = Nat.card (ConjClasses G) :=
    Nat.card_fin _
  let b := TauCeti.Representation.basisPrimitiveCentralIdempotentCenter ρ hind hcard
  have hcoord : ∀ k, (b.repr (∑ i : ι, v i • B i)) k = (centralCharMatrix B *ᵥ v) k := fun k ↦ by
    rw [map_sum, Finsupp.finsetSum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
      TauCeti.Representation.basisPrimitiveCentralIdempotentCenter_repr_apply,
      centralCharMatrix, Matrix.of_apply, mul_comm]
  constructor
  · intro hv
    apply b.repr.injective
    rw [map_zero]; ext k
    rw [hcoord k, hv, Pi.zero_apply, Finsupp.zero_apply]
  · intro hlin
    ext k
    rw [← hcoord k, hlin, map_zero, Finsupp.zero_apply, Pi.zero_apply]

private theorem posDef_gramMatrix_of_linearIndependent {G : Type u} [Group G] [Finite G]
    {ι : Type*} [Finite ι]
    {B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hB : LinearIndependent ℂ B) :
    (gramMatrix (centerConj G) B).PosDef := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [gramMatrix_eq_conjTranspose_mul_self]
  refine Matrix.PosDef.conjTranspose_mul_self (centralCharMatrix B) fun x y hxy ↦ ?_
  have hzero : centralCharMatrix B *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hlin := (centralCharMatrix_mulVec_eq_zero_iff B (x - y)).mp hzero
  exact sub_eq_zero.mp (funext fun i ↦ Fintype.linearIndependent_iff.mp hB (x - y) hlin i)

private theorem gramDet_pos_and_ofReal_eq_det {G : Type u} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hB : LinearIndependent ℂ B) :
    0 < gramDet (centerConj G) B ∧
      (gramDet (centerConj G) B : ℂ) = (gramMatrix (centerConj G) B).det := by
  have hpd := posDef_gramMatrix_of_linearIndependent hB
  have hdet : (gramMatrix (centerConj G) B).det =
      ((∏ i : ι, hpd.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hpd.1.det_eq_prod_eigenvalues]; push_cast; rfl
  have hpos : 0 < ∏ i : ι, hpd.1.eigenvalues i :=
    Finset.prod_pos fun i _ ↦ hpd.eigenvalues_pos i
  have heq : gramDet (centerConj G) B = ∏ i : ι, hpd.1.eigenvalues i := by
    rw [gramDet_def, hdet, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact ⟨heq ▸ hpos, by rw [heq, hdet]⟩

/-- For any linearly independent finite family $B : \iota \to Z(\mathbb{C}[G])$, the determinant
of its Gramian matrix equals the nonnegative real number `gramDet (centerConj G) B` cast to
$\mathbb{C}$. -/
theorem complex_ofReal_gramDet_eq_det_gramMatrix {G : Type u} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hB : LinearIndependent ℂ B) :
    (gramDet (centerConj G) B : ℂ) = (gramMatrix (centerConj G) B).det :=
  (gramDet_pos_and_ofReal_eq_det hB).2

/-- For any linearly independent finite family $B : \iota \to Z(\mathbb{C}[G])$, the Gramian
determinant `gramDet (centerConj G) B` is strictly positive. -/
theorem gramDet_pos_of_linearIndependent {G : Type u} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)} (hB : LinearIndependent ℂ B) :
    0 < gramDet (centerConj G) B :=
  (gramDet_pos_and_ofReal_eq_det hB).1

/-- For any finite family $B : \iota \to Z(\mathbb{C}[G])$, its Gramian determinant is nonzero if
and only if $B$ is $\mathbb{C}$-linearly independent (Section 2.1, line 383). -/
theorem gramDet_ne_zero_iff_linearIndependent {G : Type u} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    gramDet (centerConj G) B ≠ 0 ↔ LinearIndependent ℂ B := by
  refine ⟨fun hne ↦ ?_, fun hli ↦ (gramDet_pos_of_linearIndependent hli).ne'⟩
  by_contra hnot
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨v, hsum, i₀, hi₀⟩ := hnot
  have hv_ne : v ≠ 0 := fun h ↦ hi₀ (congrFun h i₀)
  have hMv : centralCharMatrix B *ᵥ v = 0 :=
    (centralCharMatrix_mulVec_eq_zero_iff B v).mpr hsum
  have hGv : gramMatrix (centerConj G) B *ᵥ v = 0 := by
    rw [gramMatrix_eq_conjTranspose_mul_self, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
  have hdet : (gramMatrix (centerConj G) B).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hGv⟩
  exact hne (by rw [gramDet_def, hdet, norm_zero])

end StructureConstantsAndPosDef

/-! ### Criterion for Harada's conjecture II (`\label{thm3-1}`) -/

section GramianCriterion

private theorem rat_mem_int_of_sq_eq_int {q : ℚ} {m : ℤ} (hq : q ^ 2 = (m : ℚ)) :
    ∃ n : ℤ, q = n := by
  have hnum : (q.num : ℚ) ^ 2 / (q.den : ℚ) ^ 2 = (m : ℚ) := by
    rw [← div_pow, q.num_div_den, hq]
  have hden_ne : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz)
  have heq : q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by exact_mod_cast (div_eq_iff hden_ne).mp hnum
  have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨m * (q.den : ℤ), by rw [heq]; ring⟩
  have hcop : IsCoprime (q.den : ℤ) (q.num ^ 2) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using q.reduced.symm)).pow_right
  have hdvd1 : (q.den : ℤ) ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hdvd)
  have hden1 : q.den = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with h | h <;> omega
  refine ⟨q.num, ?_⟩
  conv_lhs => rw [← q.num_div_den]
  rw [hden1, Nat.cast_one, div_one]

/-- For every finite group $G$, the class-sum Gramian determinant $\gamma(G)$ is a natural
number. -/
theorem exists_nat_eq_gammaVal (G : Type u) [Group G] [Finite G] :
    ∃ n : ℕ, (n : ℝ) = gammaVal G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  rw [gammaVal_eq_gramDet]
  have hli : LinearIndependent ℂ (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C) := by
    have hb : (⇑(TauCeti.classSumBasis (k := ℂ) (G := G))) =
        fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C :=
      funext fun C ↦ TauCeti.classSumBasis_apply C
    exact hb ▸ (TauCeti.classSumBasis (k := ℂ) (G := G)).linearIndependent
  let M_int : Matrix (ConjClasses G) (ConjClasses G) ℤ :=
    Matrix.of fun C₁ C₂ ↦
      ((∑ C₃ : ConjClasses G, ∑ C₄ : ConjClasses G,
        TauCeti.structureConstant C₁⁻¹ C₂ C₃ * TauCeti.structureConstant C₃ C₄ C₄ : ℕ) : ℤ)
  have hmap : gramMatrix (centerConj G)
      (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C) =
      (Int.castRingHom ℂ).mapMatrix M_int := by
    ext C₁ C₂
    rw [gramMatrix_apply, ← centerInner_def, centerInner_classSumCenter_eq_structureConstants]
    simp [M_int]
  have hdet_int : (gramMatrix (centerConj G)
      (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C)).det = (M_int.det : ℂ) := by
    rw [hmap, ← RingHom.map_det (Int.castRingHom ℂ) M_int]; simp
  have hreal_eq : gramDet (centerConj G)
      (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C) = (M_int.det : ℝ) :=
    Complex.ofReal_injective <| by
      rw [complex_ofReal_gramDet_eq_det_gramMatrix hli, hdet_int, Complex.ofReal_intCast]
  have hnn : 0 ≤ M_int.det := by
    have h0 := gramDet_nonneg (centerConj G)
      (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C)
    rw [hreal_eq] at h0; exact_mod_cast h0
  exact ⟨M_int.det.toNat, by rw [hreal_eq]; exact_mod_cast Int.toNat_of_nonneg hnn⟩

/-- For every finite group $G$, the class-sum Gramian determinant $\gamma(G)$ is an integer. -/
theorem exists_int_eq_gammaVal (G : Type u) [Group G] [Finite G] :
    ∃ n : ℤ, (n : ℝ) = gammaVal G := by
  obtain ⟨n, hn⟩ := exists_nat_eq_gammaVal G
  exact ⟨n, by exact_mod_cast hn⟩

/-- **Gramian formula for Harada's number (`\label{thm3-1}`)**: for every finite group $G$,
$\gamma(G) = h(G)^2 c(G)$. -/
theorem gammaVal_eq_haradaNumber_sq_mul_cVal (G : Type u) [Group G] [Finite G] :
    gammaVal G = (Group.haradaNumber G : ℝ) ^ 2 * (cVal G : ℝ) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  rw [gammaVal_eq_gramDet]
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G)
  have hind := TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation (k := ℂ) (G := G)
  have hcard : Nat.card (Fin (Nat.card (ConjClasses G))) = Nat.card (ConjClasses G) :=
    Nat.card_fin _
  let e : Fin (Nat.card (ConjClasses G)) ≃ ConjClasses G :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_eq_nat_card])
  let W : Matrix (Fin (Nat.card (ConjClasses G))) (Fin (Nat.card (ConjClasses G))) ℂ :=
    Matrix.of fun i j ↦
      TauCeti.Representation.centralCharacter (ρ i) (TauCeti.classSumCenter (k := ℂ) (e j))
  have hgram_e :
      gramMatrix (centerConj G)
        ((fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C) ∘ e) = Wᴴ * W := by
    ext i j
    rw [gramMatrix_apply, Function.comp_apply, Function.comp_apply, ← centerInner_def,
      centerInner_classSumCenter_eq_sum_centralCharacter ρ hind hcard, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [W, Matrix.conjTranspose_apply]
  rw [← gramDet_reindex (centerConj G) _ e, gramDet_def, hgram_e, Matrix.det_mul,
    Matrix.det_conjTranspose, norm_mul, norm_star, ← sq]
  let D_inv := Matrix.diagonal fun i ↦ (TauCeti.characterDegree ℂ (G := G) i : ℂ)⁻¹
  let X_e := (TauCeti.characterTable ℂ G).submatrix id e
  let K_e := Matrix.diagonal fun j ↦ (Nat.card (e j).carrier : ℂ)
  have hW_eq : W = D_inv * X_e * K_e := by
    ext i j
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep (e j)
    have hχ1 : (ρ i).character 1 = (TauCeti.characterDegree ℂ (G := G) i : ℂ) := by
      rw [TauCeti.character_irreducibleRepresentation ℂ i, TauCeti.irreducibleCharacter_one]
    have hχg : (ρ i).character g = X_e i j := by
      rw [TauCeti.character_irreducibleRepresentation ℂ i]
      simp [X_e, ← hg, TauCeti.characterTable_apply]
    simp only [W, D_inv, K_e, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [centralCharacter_classSumCenter_eq (ρ i) hg, hχ1, hχg]; ring
  have hdetW : W.det = ((Group.haradaNumber G : ℚ) : ℂ) * X_e.det := by
    rw [hW_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Group.haradaNumber_eq_div, Equiv.prod_comp e fun C ↦ (Nat.card C.carrier : ℂ),
      Finset.prod_inv_distrib]
    push_cast; ring
  have hX_norm_sq : ‖X_e.det‖ ^ 2 = (cVal G : ℝ) := by
    have hnorm := congrArg (‖·‖) (TauCeti.det_characterTable_submatrix_sq_eq_nat_div ℂ G e)
    rwa [norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← Nat.cast_prod, Complex.norm_natCast, ← cVal_eq_prod] at hnorm
  have hh_norm : ‖((Group.haradaNumber G : ℚ) : ℂ)‖ = (Group.haradaNumber G : ℝ) := by
    rw [show ((Group.haradaNumber G : ℚ) : ℂ) = ((Group.haradaNumber G : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast (Group.haradaNumber_pos G).le)]
  rw [hdetW, norm_mul, mul_pow, hh_norm, hX_norm_sq]

/-- For every finite group $G$, $\mu(G) = h(G)^2$. -/
theorem muVal_eq_haradaNumber_sq (G : Type u) [Group G] [Finite G] :
    muVal G = (Group.haradaNumber G : ℝ) ^ 2 := by
  rw [muVal_def, gammaVal_eq_haradaNumber_sq_mul_cVal,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (cVal_ne_zero G))]

/-- For every finite group $G$, the class-sum Gramian determinant $\gamma(G)$ is strictly
positive. -/
theorem gammaVal_pos (G : Type u) [Group G] [Finite G] : 0 < gammaVal G := by
  rw [gammaVal_eq_haradaNumber_sq_mul_cVal]
  exact mul_pos (sq_pos_of_pos (by exact_mod_cast Group.haradaNumber_pos G))
    (Nat.cast_pos.mpr (cVal_pos G))

/-- For every finite group $G$, $\mu(G)$ is strictly positive. -/
theorem muVal_pos (G : Type u) [Group G] [Finite G] : 0 < muVal G := by
  rw [muVal_eq_haradaNumber_sq]
  exact sq_pos_of_pos (by exact_mod_cast Group.haradaNumber_pos G)

/-- **Divisibility criterion for Harada's conjecture II (`\label{thm3-1}`)**: Harada's number
$h(G)$ is an integer if and only if $c(G)$ divides the integer $\gamma(G)$. -/
theorem haradaNumber_mem_int_iff_cVal_dvd_gammaVal (G : Type u) [Group G] [Finite G] :
    (∃ n : ℤ, Group.haradaNumber G = n) ↔
      ∃ m : ℤ, (m : ℝ) = gammaVal G ∧ (cVal G : ℤ) ∣ m := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n ^ 2 * (cVal G : ℤ), ?_, ⟨n ^ 2, by ring⟩⟩
    rw [gammaVal_eq_haradaNumber_sq_mul_cVal, hn]; push_cast; rfl
  · rintro ⟨m, hm, k, rfl⟩
    have hc_ne : (cVal G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cVal_ne_zero G)
    have hreal : (Group.haradaNumber G : ℝ) ^ 2 = (k : ℝ) := by
      have h1 := hm.trans (gammaVal_eq_haradaNumber_sq_mul_cVal G)
      push_cast at h1
      exact mul_right_cancel₀ hc_ne (by linarith)
    exact rat_mem_int_of_sq_eq_int (by exact_mod_cast hreal)

/-- **Integrality criterion via $\mu(G)$**: Harada's number $h(G)$ is an integer if and only if
$\mu(G)$ is an integer. -/
theorem haradaNumber_mem_int_iff_muVal_mem_int (G : Type u) [Group G] [Finite G] :
    (∃ n : ℤ, Group.haradaNumber G = n) ↔ ∃ m : ℤ, (m : ℝ) = muVal G := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n ^ 2, by rw [muVal_eq_haradaNumber_sq, hn]; push_cast; rfl⟩
  · rintro ⟨m, hm⟩
    have hreal : (Group.haradaNumber G : ℝ) ^ 2 = (m : ℝ) :=
      (muVal_eq_haradaNumber_sq G).symm.trans hm.symm
    exact rat_mem_int_of_sq_eq_int (by exact_mod_cast hreal)

end GramianCriterion

/-! ### Direct products (`\label{prop3-3}`) -/

section DirectProduct

/-- Product of two conjugacy classes $C \in \mathrm{Conj}(G)$ and $D \in \mathrm{Conj}(H)$ as a
conjugacy class of $G \times H$. -/
def prodClass {G : Type u} {H : Type v} [Group G] [Group H]
    (C : ConjClasses G) (D : ConjClasses H) : ConjClasses (G × H) :=
  Quotient.liftOn₂ C D (fun g h ↦ ConjClasses.mk (g, h)) fun _ _ _ _ hg hh ↦ by
    obtain ⟨u, hu⟩ := isConj_iff.mp hg
    obtain ⟨v, hv⟩ := isConj_iff.mp hh
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(u, v), Prod.ext hu hv⟩)

@[simp]
theorem prodClass_mk {G : Type u} {H : Type v} [Group G] [Group H] (g : G) (h : H) :
    prodClass (ConjClasses.mk g) (ConjClasses.mk h) = ConjClasses.mk (g, h) :=
  (rfl)

@[simp]
theorem prodClass_inv {G : Type u} {H : Type v} [Group G] [Group H]
    (C : ConjClasses G) (D : ConjClasses H) :
    (prodClass C D)⁻¹ = prodClass C⁻¹ D⁻¹ := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  obtain ⟨h, rfl⟩ := ConjClasses.exists_rep D
  simp [ConjClasses.inv_mk]

/-- Canonical bijection between $\mathrm{Conj}(G) \times \mathrm{Conj}(H)$ and
$\mathrm{Conj}(G \times H)$ sending $(C, D) \mapsto C \times D$. -/
def prodClassEquiv (G : Type u) (H : Type v) [Group G] [Group H] :
    ConjClasses G × ConjClasses H ≃ ConjClasses (G × H) where
  toFun p := prodClass p.1 p.2
  invFun K := (ConjClasses.map (MonoidHom.fst G H) K, ConjClasses.map (MonoidHom.snd G H) K)
  left_inv := by
    rintro ⟨C, D⟩
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    obtain ⟨h, rfl⟩ := ConjClasses.exists_rep D
    simp [ConjClasses.map_mk]
  right_inv K := by
    obtain ⟨⟨g, h⟩, rfl⟩ := ConjClasses.exists_rep K
    simp [ConjClasses.map_mk]

@[simp]
theorem prodClassEquiv_apply {G : Type u} {H : Type v} [Group G] [Group H]
    (p : ConjClasses G × ConjClasses H) :
    prodClassEquiv G H p = prodClass p.1 p.2 :=
  (rfl)

@[simp]
theorem prodClassEquiv_symm_apply {G : Type u} {H : Type v} [Group G] [Group H]
    (K : ConjClasses (G × H)) :
    (prodClassEquiv G H).symm K =
      (ConjClasses.map (MonoidHom.fst G H) K, ConjClasses.map (MonoidHom.snd G H) K) :=
  (rfl)

/-- Carrier cardinality of a product conjugacy class: $|C \times D| = |C| \cdot |D|$. -/
theorem natCard_carrier_prodClass {G : Type u} {H : Type v} [Group G] [Group H]
    (C : ConjClasses G) (D : ConjClasses H) :
    Nat.card (prodClass C D).carrier = Nat.card C.carrier * Nat.card D.carrier := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  obtain ⟨h, rfl⟩ := ConjClasses.exists_rep D
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x ↦
        have hx := ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp x.2)
        ⟨⟨x.1.1, by
            obtain ⟨⟨u, _⟩, huv⟩ := isConj_iff.mp hx
            exact ConjClasses.mem_carrier_iff_mk_eq.mpr
              (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, congrArg Prod.fst huv⟩))⟩,
          ⟨x.1.2, by
            obtain ⟨⟨_, v⟩, huv⟩ := isConj_iff.mp hx
            exact ConjClasses.mem_carrier_iff_mk_eq.mpr
              (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨v, congrArg Prod.snd huv⟩))⟩⟩
      invFun := fun y ↦
        ⟨(y.1.1, y.2.1), by
          obtain ⟨u, hu⟩ := isConj_iff.mp
            (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp y.1.2))
          obtain ⟨v, hv⟩ := isConj_iff.mp
            (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp y.2.2))
          exact ConjClasses.mem_carrier_iff_mk_eq.mpr
            (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(u, v), Prod.ext hu hv⟩))⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }

private theorem structureConstant_prodClass {G : Type u} {H : Type v} [Group G] [Group H]
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (C₁ C₂ C₃ : ConjClasses G) (D₁ D₂ D₃ : ConjClasses H) :
    TauCeti.structureConstant (prodClass C₁ D₁) (prodClass C₂ D₂) (prodClass C₃ D₃) =
      TauCeti.structureConstant C₁ C₂ C₃ * TauCeti.structureConstant D₁ D₂ D₃ := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C₃
  obtain ⟨h, rfl⟩ := ConjClasses.exists_rep D₃
  rw [prodClass_mk, TauCeti.structureConstant_mk_eq_card_filter,
    TauCeti.structureConstant_mk_eq_card_filter, TauCeti.structureConstant_mk_eq_card_filter,
    ← Finset.card_product]
  refine Finset.card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩ hp
    obtain ⟨_, hCD₁, hCD₂, hmul⟩ := Finset.mem_filter.mp hp
    have h₁_eq : (ConjClasses.mk g₁, ConjClasses.mk h₁) = (C₁, D₁) :=
      (prodClassEquiv G H).injective (by simpa using hCD₁)
    have h₂_eq : (ConjClasses.mk g₂, ConjClasses.mk h₂) = (C₂, D₂) :=
      (prodClassEquiv G H).injective (by simpa using hCD₂)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj h₁_eq).1, (Prod.mk.inj h₂_eq).1,
          (Prod.mk.inj hmul).1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj h₁_eq).2, (Prod.mk.inj h₂_eq).2,
          (Prod.mk.inj hmul).2⟩⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ heq
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := Prod.mk.inj heq |>.imp Prod.mk.inj Prod.mk.inj
    rfl
  · rintro ⟨⟨g₁, g₂⟩, ⟨h₁, h₂⟩⟩ hp
    obtain ⟨hpG, hpH⟩ := Finset.mem_product.mp hp
    obtain ⟨_, hC₁, hC₂, hg_mul⟩ := Finset.mem_filter.mp hpG
    obtain ⟨_, hD₁, hD₂, hh_mul⟩ := Finset.mem_filter.mp hpH
    exact ⟨((g₁, h₁), (g₂, h₂)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [← prodClass_mk, hC₁, hD₁], by rw [← prodClass_mk, hC₂, hD₂],
      Prod.ext hg_mul hh_mul⟩, rfl⟩

/-- Inner products of class sums in $Z(\mathbb{C}[G \times H])$ factor multiplicatively across
direct-product conjugacy classes:
$\langle [C_1 \times D_1] \mid [C_2 \times D_2] \rangle =
\langle [C_1] \mid [C_2] \rangle \cdot \langle [D_1] \mid [D_2] \rangle$. -/
theorem centerInner_prod_classSumCenter {G : Type u} {H : Type v} [Group G] [Group H]
    [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
    (C₁ C₂ : ConjClasses G) (D₁ D₂ : ConjClasses H) :
    centerInner (TauCeti.classSumCenter (k := ℂ) (prodClass C₁ D₁))
      (TauCeti.classSumCenter (k := ℂ) (prodClass C₂ D₂)) =
      centerInner (TauCeti.classSumCenter (k := ℂ) C₁) (TauCeti.classSumCenter (k := ℂ) C₂) *
        centerInner (TauCeti.classSumCenter (k := ℂ) D₁) (TauCeti.classSumCenter (k := ℂ) D₂) := by
  classical
  rw [centerInner_classSumCenter_eq_structureConstants,
    centerInner_classSumCenter_eq_structureConstants,
    centerInner_classSumCenter_eq_structureConstants, ← Nat.cast_mul]
  congr 1
  rw [← (Equiv.sum_comp (prodClassEquiv G H) _)]
  simp_rw [← (Equiv.sum_comp (prodClassEquiv G H) _)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, prodClassEquiv_apply, prodClass_inv, structureConstant_prodClass]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun C₃ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D₃ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun C₄ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun D₄ _ ↦ by ring

/-- **Direct-product formula for $\gamma$ (`\label{prop3-3}`)**: for finite groups $G$ and $H$,
$\gamma(G \times H) = \gamma(G)^{|\mathrm{Conj}(H)|} \gamma(H)^{|\mathrm{Conj}(G)|}$. -/
theorem gammaVal_prod (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H] :
    gammaVal (G × H) =
      gammaVal G ^ Nat.card (ConjClasses H) * gammaVal H ^ Nat.card (ConjClasses G) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : DecidableEq H := Classical.decEq H
  let _ : DecidableEq (ConjClasses G) := Classical.decEq (ConjClasses G)
  let _ : DecidableEq (ConjClasses H) := Classical.decEq (ConjClasses H)
  let _ : DecidableEq (ConjClasses (G × H)) := Classical.decEq (ConjClasses (G × H))
  rw [gammaVal_eq_gramDet, gammaVal_eq_gramDet, gammaVal_eq_gramDet,
    ← gramDet_reindex (centerConj (G × H)) _ (prodClassEquiv G H)]
  have hkron := gramDet_kronecker (centerConj (G × H))
    ((fun K : ConjClasses (G × H) ↦ TauCeti.classSumCenter (k := ℂ) K) ∘ prodClassEquiv G H)
    (gramMatrix (centerConj G) (fun C : ConjClasses G ↦ TauCeti.classSumCenter (k := ℂ) C))
    (gramMatrix (centerConj H) (fun D : ConjClasses H ↦ TauCeti.classSumCenter (k := ℂ) D))
    fun C₁ C₂ D₁ D₂ ↦ by
      simp only [Function.comp_apply, prodClassEquiv_apply, gramMatrix_apply, ← centerInner_def]
      exact centerInner_prod_classSumCenter C₁ C₂ D₁ D₂
  rw [hkron, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, ← gramDet_def, ← gramDet_def]

/-- **Direct-product formula for $c$ (`\label{prop3-3}`)**: for finite groups $G$ and $H$,
$c(G \times H) = c(G)^{|\mathrm{Conj}(H)|} c(H)^{|\mathrm{Conj}(G)|}$. -/
theorem cVal_prod (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H] :
    cVal (G × H) = cVal G ^ Nat.card (ConjClasses H) * cVal H ^ Nat.card (ConjClasses G) := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : Fintype (ConjClasses H) := Fintype.ofFinite (ConjClasses H)
  let _ : Fintype (ConjClasses (G × H)) := Fintype.ofFinite (ConjClasses (G × H))
  rw [cVal_eq_prod, cVal_eq_prod, cVal_eq_prod, ← Equiv.prod_comp (prodClassEquiv G H),
    Fintype.prod_prod_type]
  have hfactor : ∀ (C : ConjClasses G) (D : ConjClasses H),
      Nat.card (G × H) / Nat.card (prodClassEquiv G H (C, D)).carrier =
        (Nat.card G / Nat.card C.carrier) * (Nat.card H / Nat.card D.carrier) := fun C D ↦ by
    rw [prodClassEquiv_apply, Nat.card_prod, natCard_carrier_prodClass,
      Nat.mul_div_mul_comm (ConjClasses.card_carrier_dvd_card C)
        (ConjClasses.card_carrier_dvd_card D)]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_eq_nat_card, Finset.prod_pow]

/-- **Direct-product formula for $\mu$ (`\label{prop3-3}`)**: for finite groups $G$ and $H$,
$\mu(G \times H) = \mu(G)^{|\mathrm{Conj}(H)|} \mu(H)^{|\mathrm{Conj}(G)|}$. -/
theorem muVal_prod (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H] :
    muVal (G × H) = muVal G ^ Nat.card (ConjClasses H) * muVal H ^ Nat.card (ConjClasses G) := by
  rw [muVal_def, muVal_def, muVal_def, gammaVal_prod, cVal_prod]
  push_cast
  rw [div_pow, div_pow, div_mul_div_comm]

/-- **Direct-product formula for Harada's number**: for finite groups $G$ and $H$,
$h(G \times H) = h(G)^{|\mathrm{Conj}(H)|} h(H)^{|\mathrm{Conj}(G)|}$. -/
theorem haradaNumber_prod (G : Type u) (H : Type v) [Group G] [Group H] [Finite G] [Finite H] :
    Group.haradaNumber (G × H) =
      Group.haradaNumber G ^ Nat.card (ConjClasses H) *
        Group.haradaNumber H ^ Nat.card (ConjClasses G) := by
  have hsq :
      ((Group.haradaNumber (G × H) : ℝ)) ^ 2 =
        ((Group.haradaNumber G ^ Nat.card (ConjClasses H) *
          Group.haradaNumber H ^ Nat.card (ConjClasses G) : ℚ) : ℝ) ^ 2 := by
    rw [← muVal_eq_haradaNumber_sq, muVal_prod, muVal_eq_haradaNumber_sq,
      muVal_eq_haradaNumber_sq]
    push_cast; ring
  have hpos_lhs : (0 : ℝ) ≤ (Group.haradaNumber (G × H) : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos (G × H)).le
  have hpos_rhs : (0 : ℝ) ≤
      ((Group.haradaNumber G ^ Nat.card (ConjClasses H) *
        Group.haradaNumber H ^ Nat.card (ConjClasses G) : ℚ) : ℝ) := by
    exact_mod_cast (mul_pos (pow_pos (Group.haradaNumber_pos G) _)
      (pow_pos (Group.haradaNumber_pos H) _)).le
  have hreal : (Group.haradaNumber (G × H) : ℝ) =
      ((Group.haradaNumber G ^ Nat.card (ConjClasses H) *
        Group.haradaNumber H ^ Nat.card (ConjClasses G) : ℚ) : ℝ) := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
  exact_mod_cast hreal

end DirectProduct

section NonVacuityWitness

private def dihedralFourRep : Fin 5 → DihedralGroup 4
  | 0 => DihedralGroup.r 0
  | 1 => DihedralGroup.r 2
  | 2 => DihedralGroup.r 1
  | 3 => DihedralGroup.sr 0
  | 4 => DihedralGroup.sr 1

private theorem natCard_conjClass_dihedralFourRep (i : Fin 5) :
    Nat.card (ConjClasses.mk (dihedralFourRep i)).carrier =
      (Finset.univ.filter
        (fun g : DihedralGroup 4 ↦ ∃ c : DihedralGroup 4, c * dihedralFourRep i * c⁻¹ =
          g)).card := by
  classical
  let _ : Fintype (ConjClasses.mk (dihedralFourRep i)).carrier := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (ConjClasses.mem_carrier_iff_mk_eq.trans
    (ConjClasses.mk_eq_mk_iff_isConj.trans isConj_comm)).trans
    (@isConj_iff (DihedralGroup 4) _ (dihedralFourRep i) g)

/-- Concrete non-vacuity witness for `haradaNumber_mem_int_iff_cVal_dvd_gammaVal` on $D_8$
(`DihedralGroup 4`), where $h(D_8) = 4$, $c(D_8) = 4096$, and $\gamma(D_8) = 65536 =
  16 \cdot 4096$. -/
theorem haradaNumber_mem_int_dihedralGroup_four_witness :
    Group.haradaNumber (DihedralGroup 4) = (4 : ℤ) ∧
      cVal (DihedralGroup 4) = 4096 ∧
      gammaVal (DihedralGroup 4) = (65536 : ℤ) ∧
      (cVal (DihedralGroup 4) : ℤ) ∣ (65536 : ℤ) ∧
      ((∃ n : ℤ, Group.haradaNumber (DihedralGroup 4) = n) ↔
        ∃ m : ℤ, (m : ℝ) = gammaVal (DihedralGroup 4) ∧
          (cVal (DihedralGroup 4) : ℤ) ∣ m) := by
  let _ : Fintype (ConjClasses (DihedralGroup 4)) := Fintype.ofFinite _
  let cls : Fin 5 → ConjClasses (DihedralGroup 4) := fun i ↦ ConjClasses.mk (dihedralFourRep i)
  have hinj : Function.Injective cls := by
    intro i j hij
    dsimp only [cls] at hij
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hcard_conj : Fintype.card (ConjClasses (DihedralGroup 4)) = 5 := by
    rw [← Nat.card_eq_fintype_card]
    simpa using DihedralGroup.card_conjClasses_even (m := 2) (by decide)
  let e : Fin 5 ≃ ConjClasses (DihedralGroup 4) :=
    Equiv.ofBijective cls
      ((Fintype.bijective_iff_injective_and_card cls).mpr ⟨hinj, by simp [hcard_conj]⟩)
  have hcardG : Nat.card (DihedralGroup 4) = 8 :=
    Nat.card_eq_fintype_card.trans DihedralGroup.card
  have hc : cVal (DihedralGroup 4) = 4096 := by
    rw [cVal_eq_prod, ← Equiv.prod_comp e]
    simp_rw [e, Equiv.ofBijective_apply, cls, natCard_conjClass_dihedralFourRep, hcardG]
    rw [Fin.prod_univ_five]
    decide
  have hh : Group.haradaNumber (DihedralGroup 4) = (4 : ℤ) := by
    rw [Group.haradaNumber_dihedralGroup_four]; norm_num
  have hgamma : gammaVal (DihedralGroup 4) = (65536 : ℤ) := by
    rw [gammaVal_eq_haradaNumber_sq_mul_cVal, Group.haradaNumber_dihedralGroup_four, hc]
    norm_num
  have hdvd : (cVal (DihedralGroup 4) : ℤ) ∣ (65536 : ℤ) := by
    rw [hc]; exact ⟨16, by norm_num⟩
  exact ⟨hh, hc, hgamma, hdvd, haradaNumber_mem_int_iff_cVal_dvd_gammaVal (DihedralGroup 4)⟩

end NonVacuityWitness

end Papers.arxiv_2408_16242

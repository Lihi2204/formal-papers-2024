module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.Combinatorics.Graph.Tree
public import Papers.arxiv_2409_14528.Classification
public import Papers.arxiv_2409_14528.Components
public import Papers.arxiv_2409_14528.MatroidsTutte

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Section 6: Decategorification of Multipath Cohomology

This module formalizes Section 6 (*The decategorification of multipath cohomology*) of Luigi
Caputi, Carlo Collari, and Sabino Di Trani, *Multipath matroids, digraph colourings, and the Tutte
polynomial* (`arXiv:2409.14528v1`, *Discrete Mathematics*, 2026):
- Graded dimension `qdimGraded`, algebra graded dimension `qdimAlg`, iterated graded tensor powers
  `tensorPowPiece`, multipath cochain pieces `cochainPiece`, cochain graded dimensions
  `qdimCochain`, and graded Euler characteristic `chiMu`;
- Equation (6.2) (`eq_chiMu_sum`):
  `\chi_\mu(G, \alpha) = \sum_{m \in \mathrm{Mult}(G)} (-1)^{|E(m)|} \alpha^{p_0(m)}`;
- Remark (Hatcher Theorem 2.44, `rmk_cochain_eq_cohomology_euler`): equality of the graded Euler
  characteristic computed on cochains and on cohomology for any bounded graded cochain complex of
  finite rank over an integral domain `R`;
- Remark `rem:multChar` (`rem_multChar`): multiplicativity of `\chi_\mu` under disjoint union of
  digraphs;
- Theorem 6.3 / Theorem `thm:intro-chi` (`thm_decategorification`): for every MP-forest `G`,
  `\chi_\mu(G, \alpha) = (-1)^{r(G)} \alpha^{|E(G)| - r(G)} \alpha^{p_0(G)} T_{M_G}(1 - \alpha, 1)`.

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

universe u v

open Set Matroid Function DirectSum TensorProduct
open scoped Graph Matroid TensorProduct

/-! ### 1. Graded Dimension, Tensor Powers, and Equation (6.2) -/

section GradedDimension

/-- The graded (quantum) dimension of a `ℤ`-graded `R`-module family `ℳ`, computed over the
fraction ring `Q(R)` as a Laurent polynomial in `ℤ[q, q⁻¹]`. -/
noncomputable def qdimGraded (R : Type*) [CommRing R] (ℳ : ℤ → Type*)
    [∀ j, AddCommGroup (ℳ j)] [∀ j, Module R (ℳ j)] : LaurentPolynomial ℤ :=
  ∑ᶠ j : ℤ,
    (Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ j) : ℤ) • LaurentPolynomial.T j

/-- Unfolded definition of `qdimGraded`. -/
theorem qdimGraded_def (R : Type*) [CommRing R] (ℳ : ℤ → Type*)
    [∀ j, AddCommGroup (ℳ j)] [∀ j, Module R (ℳ j)] :
    qdimGraded R ℳ =
      ∑ᶠ j : ℤ,
        (Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ j) : ℤ) •
          LaurentPolynomial.T j := by
  dsimp only [qdimGraded]

/-- The graded (quantum) dimension `qdim(A)` of a `ℤ`-graded `R`-algebra `A`. -/
noncomputable def qdimAlg (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) : LaurentPolynomial ℤ :=
  qdimGraded R (fun j ↦ 𝒜 j)

/-- Unfolded definition of `qdimAlg`. -/
theorem qdimAlg_def (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) :
    qdimAlg R 𝒜 = qdimGraded R (fun j ↦ 𝒜 j) := by
  dsimp only [qdimAlg]

/-- Bundled `R`-module data for the degree-`j` piece of the `n`-fold tensor power `A^{\otimes n}`,
constructed recursively with fixed universe level `max u v`. -/
@[expose] noncomputable def tensorPowBundle (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) :
    ℕ → ℤ → Σ (M : Type (max u v)) (h : AddCommGroup M), @Module R M _ h.toAddCommMonoid
  | 0, j =>
      ⟨(if j = 0 then (⊤ : Submodule R (ULift.{v} R)) else ⊥ : Submodule R (ULift.{v} R)),
        inferInstance, inferInstance⟩
  | n + 1, j =>
      let _ : ∀ a, AddCommGroup (tensorPowBundle R 𝒜 n a).1 :=
        fun a ↦ (tensorPowBundle R 𝒜 n a).2.1
      let _ : ∀ a, Module R (tensorPowBundle R 𝒜 n a).1 :=
        fun a ↦ (tensorPowBundle R 𝒜 n a).2.2
      ⟨⨁ a : ℤ, (tensorPowBundle R 𝒜 n a).1 ⊗[R] 𝒜 (j - a), inferInstance, inferInstance⟩

/-- Degree-`j` graded piece of the `n`-fold tensor power `A^{\otimes n}` of a `ℤ`-graded
`R`-algebra `A`. -/
@[expose] noncomputable def tensorPowPiece (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) (n : ℕ) (j : ℤ) :
    Type (max u v) :=
  (tensorPowBundle R 𝒜 n j).1

noncomputable instance instAddCommGroupTensorPowPiece (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) (n : ℕ) (j : ℤ) :
    AddCommGroup (tensorPowPiece R 𝒜 n j) :=
  (tensorPowBundle R 𝒜 n j).2.1

noncomputable instance instModuleTensorPowPiece (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) (n : ℕ) (j : ℤ) :
    Module R (tensorPowPiece R 𝒜 n j) :=
  (tensorPowBundle R 𝒜 n j).2.2

/-- Unfolding `tensorPowPiece` at `n = 0`. -/
theorem tensorPowPiece_zero (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) (j : ℤ) :
    tensorPowPiece R 𝒜 0 j =
      (if j = 0 then (⊤ : Submodule R (ULift.{v} R)) else ⊥ : Submodule R (ULift.{v} R)) := rfl

/-- Unfolding `tensorPowPiece` at `n + 1`. -/
theorem tensorPowPiece_succ (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) (n : ℕ) (j : ℤ) :
    tensorPowPiece R 𝒜 (n + 1) j = ⨁ a : ℤ, tensorPowPiece R 𝒜 n a ⊗[R] 𝒜 (j - a) := rfl

private lemma qdimGraded_eq_sum {R : Type*} [CommRing R] (ℳ : ℤ → Type*)
    [∀ j, AddCommGroup (ℳ j)] [∀ j, Module R (ℳ j)] (s : Finset ℤ)
    (hs : ∀ j ∉ s, Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ j) = 0) :
    qdimGraded R ℳ =
      ∑ j ∈ s,
        (Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ j) : ℤ) •
          LaurentPolynomial.T j := by
  rw [qdimGraded_def, finsum_eq_sum_of_support_subset _ (s := s)]
  intro j hj
  by_contra hjs
  simp only [Function.mem_support, ne_eq] at hj
  exact hj (by rw [hs j hjs]; simp)

private noncomputable def baseChange_tensorProduct_equiv (R : Type*) [CommRing R]
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (FractionRing R ⊗[R] (M ⊗[R] N)) ≃ₗ[FractionRing R]
      ((FractionRing R ⊗[R] M) ⊗[FractionRing R] (FractionRing R ⊗[R] N)) :=
  (TensorProduct.AlgebraTensorModule.assoc R R (FractionRing R) (FractionRing R) M N).symm.trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (FractionRing R) (FractionRing R)
      (FractionRing R ⊗[R] M) N).symm

private lemma finrank_baseChange_tensorProduct (R : Type*) [CommRing R] [IsDomain R]
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] (M ⊗[R] N)) =
      Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) *
        Module.finrank (FractionRing R) (FractionRing R ⊗[R] N) := by
  rw [(baseChange_tensorProduct_equiv R M N).finrank_eq, Module.finrank_tensorProduct]

private lemma finite_baseChange_tensorProduct (R : Type*) [CommRing R]
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite (FractionRing R) (FractionRing R ⊗[R] M)]
    [Module.Finite (FractionRing R) (FractionRing R ⊗[R] N)] :
    Module.Finite (FractionRing R) (FractionRing R ⊗[R] (M ⊗[R] N)) :=
  Module.Finite.equiv (baseChange_tensorProduct_equiv R M N).symm

private noncomputable def baseChange_directSum_equiv (R : Type*) [CommRing R] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (FractionRing R ⊗[R] (⨁ i, M i)) ≃ₗ[FractionRing R] (⨁ i, FractionRing R ⊗[R] M i) := by
  classical
  exact TensorProduct.directSumRight R (FractionRing R) (FractionRing R) M

private noncomputable def directSum_equiv_finset (K : Type*) [Semiring K] {ι : Type*}
    (V : ι → Type*) [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
    (s : Finset ι) (hs : ∀ i ∉ s, Subsingleton (V i)) :
    (⨁ i : ι, V i) ≃ₗ[K] (⨁ i : s, V i.1) := by
  classical
  refine LinearEquiv.ofLinearMap
    (DirectSum.toModule K ι (⨁ i : s, V i.1) fun i ↦
      if hi : i ∈ s then DirectSum.lof K s (fun j : s ↦ V j.1) ⟨i, hi⟩ else 0)
    (DirectSum.toModule K s (⨁ i : ι, V i) fun j ↦ DirectSum.lof K ι V j.1) ?_ ?_
  · ext ⟨i, hi⟩ x; simp [hi]
  · ext i x
    by_cases hi : i ∈ s
    · simp [hi]
    · have := hs i hi
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx; simp

private lemma finite_baseChange_directSum (R : Type*) [CommRing R] [IsDomain R] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (s : Finset ι)
    (hfin : ∀ i ∈ s, Module.Finite (FractionRing R) (FractionRing R ⊗[R] M i))
    (hs : ∀ i ∉ s, Subsingleton (FractionRing R ⊗[R] M i)) :
    Module.Finite (FractionRing R) (FractionRing R ⊗[R] (⨁ i, M i)) := by
  classical
  have : ∀ i : s, Module.Finite (FractionRing R) (FractionRing R ⊗[R] M i.1) :=
    fun i ↦ hfin i.1 i.2
  have e : (FractionRing R ⊗[R] (⨁ i, M i)) ≃ₗ[FractionRing R]
      (∀ i : s, FractionRing R ⊗[R] M i.1) :=
    ((baseChange_directSum_equiv R M).trans
      (directSum_equiv_finset (FractionRing R) (fun i ↦ FractionRing R ⊗[R] M i) s hs)).trans
      (DirectSum.linearEquivFunOnFintype (FractionRing R) s (fun i : s ↦ FractionRing R ⊗[R] M i.1))
  exact Module.Finite.equiv e.symm

private lemma finrank_baseChange_directSum (R : Type*) [CommRing R] [IsDomain R] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (s : Finset ι)
    (hfin : ∀ i ∈ s, Module.Finite (FractionRing R) (FractionRing R ⊗[R] M i))
    (hs : ∀ i ∉ s, Subsingleton (FractionRing R ⊗[R] M i)) :
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] (⨁ i, M i)) =
      ∑ i ∈ s, Module.finrank (FractionRing R) (FractionRing R ⊗[R] M i) := by
  have : ∀ i : s, Module.Finite (FractionRing R) (FractionRing R ⊗[R] M i.1) :=
    fun i ↦ hfin i.1 i.2
  rw [((baseChange_directSum_equiv R M).trans
      (directSum_equiv_finset (FractionRing R) (fun i ↦ FractionRing R ⊗[R] M i) s hs)).finrank_eq,
    Module.finrank_directSum]
  exact Finset.sum_coe_sort s (fun i ↦ Module.finrank (FractionRing R) (FractionRing R ⊗[R] M i))

/-- For a `ℤ`-graded `R`-algebra `A` that is finitely generated as an `R`-module over an integral
domain `R`, each homogeneous component `𝒜 j` has finite `Q(R)`-rank after base change and only
finitely many degrees are nontrivial after base change. -/
theorem gradedAlgebra_finite_baseChange_support (R : Type*) {A : Type*}
    [CommRing R] [IsDomain R] [Ring A] [Algebra R A] [Module.Finite R A]
    (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    (∀ j : ℤ, Module.Finite (FractionRing R) (FractionRing R ⊗[R] 𝒜 j)) ∧
      ∃ s : Finset ℤ, ∀ j ∉ s, Subsingleton (FractionRing R ⊗[R] 𝒜 j) := by
  classical
  let K := FractionRing R
  have eA : (K ⊗[R] A) ≃ₗ[K] (⨁ j : ℤ, K ⊗[R] 𝒜 j) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K)
      (DirectSum.decomposeLinearEquiv 𝒜)).trans
      (baseChange_directSum_equiv R (fun j ↦ 𝒜 j))
  have hfinSum : Module.Finite K (⨁ j : ℤ, K ⊗[R] 𝒜 j) := Module.Finite.equiv eA
  have hfin_j : ∀ j : ℤ, Module.Finite K (K ⊗[R] 𝒜 j) := fun j ↦
    Module.Finite.of_injective (DirectSum.lof K ℤ (fun i ↦ K ⊗[R] 𝒜 i) j)
      (DirectSum.of_injective j)
  refine ⟨hfin_j, ?_⟩
  let S : Set ℤ := {j : ℤ | Nontrivial (K ⊗[R] 𝒜 j)}
  have hSfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, htS, hcard⟩ :=
      (Set.Infinite.exists_subset_card_eq hinf) (Module.finrank K (⨁ j : ℤ, K ⊗[R] 𝒜 j) + 1)
    have hv : ∀ j : t, ∃ v : K ⊗[R] 𝒜 j.1, v ≠ 0 := fun j ↦ by
      have : Nontrivial (K ⊗[R] 𝒜 j.1) := htS j.2
      exact exists_ne 0
    choose v hv using hv
    have hli : LinearIndependent K
        (fun j : t ↦ DirectSum.lof K ℤ (fun i ↦ K ⊗[R] 𝒜 i) j.1 (v j)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h0 := congrArg (DirectSum.component K ℤ (fun k ↦ K ⊗[R] 𝒜 k) j.1) hg
      simp only [map_sum, map_smul, map_zero] at h0
      rw [Finset.sum_eq_single j] at h0
      · rw [DirectSum.component.lof_self] at h0
        exact (smul_eq_zero.mp h0).resolve_right (hv j)
      · intro k _ hkj
        have hne : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
        rw [DirectSum.component.of, dite_eq_right (fun h ↦ absurd h hne), smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hcard] at hle
    omega
  refine ⟨hSfin.toFinset, fun j hj ↦ ?_⟩
  rw [Set.Finite.mem_toFinset] at hj
  exact not_nontrivial_iff_subsingleton.mp hj

private lemma qdimGraded_conv (R : Type*) [CommRing R] [IsDomain R]
    (M N : ℤ → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    (sM sN : Finset ℤ)
    (hfinM : ∀ a, Module.Finite (FractionRing R) (FractionRing R ⊗[R] M a))
    (hfinN : ∀ b, Module.Finite (FractionRing R) (FractionRing R ⊗[R] N b))
    (hsM : ∀ a ∉ sM, Subsingleton (FractionRing R ⊗[R] M a))
    (hsN : ∀ b ∉ sN, Subsingleton (FractionRing R ⊗[R] N b)) :
    (∀ j, Module.Finite (FractionRing R)
      (FractionRing R ⊗[R] (⨁ a : ℤ, M a ⊗[R] N (j - a)))) ∧
    (∀ j ∉ sM.biUnion (fun a ↦ sN.image (a + ·)),
      Subsingleton (FractionRing R ⊗[R] (⨁ a : ℤ, M a ⊗[R] N (j - a)))) ∧
    qdimGraded R (fun j ↦ ⨁ a : ℤ, M a ⊗[R] N (j - a)) =
      qdimGraded R M * qdimGraded R N := by
  classical
  let K := FractionRing R
  let P : ℤ → Type _ := fun j ↦ ⨁ a : ℤ, M a ⊗[R] N (j - a)
  let sP : Finset ℤ := sM.biUnion fun a ↦ sN.image (a + ·)
  have hsubL : ∀ a j, a ∉ sM → Subsingleton (K ⊗[R] (M a ⊗[R] N (j - a))) := fun a j ha ↦
    have := hsM a ha; (baseChange_tensorProduct_equiv R (M a) (N (j - a))).toEquiv.subsingleton
  have hfinP : ∀ j, Module.Finite K (K ⊗[R] P j) := fun j ↦
    finite_baseChange_directSum R (fun a ↦ M a ⊗[R] N (j - a)) sM
      (fun a _ ↦ finite_baseChange_tensorProduct R (M a) (N (j - a)))
      (fun a ha ↦ hsubL a j ha)
  have hsP : ∀ j ∉ sP, Subsingleton (K ⊗[R] P j) := fun j hj ↦ by
    have hzero : ∀ a : ℤ, Subsingleton (K ⊗[R] (M a ⊗[R] N (j - a))) := fun a ↦ by
      by_cases ha : a ∈ sM
      · have hja : j - a ∉ sN := fun hja ↦
          hj (Finset.mem_biUnion.mpr ⟨a, ha,
            Finset.mem_image.mpr ⟨j - a, hja, add_sub_cancel a j⟩⟩)
        have := hsN (j - a) hja
        exact (baseChange_tensorProduct_equiv R (M a) (N (j - a))).toEquiv.subsingleton
      · exact hsubL a j ha
    exact (baseChange_directSum_equiv R (fun a ↦ M a ⊗[R] N (j - a))).toEquiv.subsingleton
  have hrankP : ∀ j, Module.finrank K (K ⊗[R] P j) =
      ∑ a ∈ sM, Module.finrank K (K ⊗[R] M a) * Module.finrank K (K ⊗[R] N (j - a)) := fun j ↦ by
    rw [finrank_baseChange_directSum R (fun a ↦ M a ⊗[R] N (j - a)) sM
      (fun a _ ↦ finite_baseChange_tensorProduct R (M a) (N (j - a))) (fun a ha ↦ hsubL a j ha)]
    exact Finset.sum_congr rfl fun a _ ↦ finrank_baseChange_tensorProduct R (M a) (N (j - a))
  refine ⟨hfinP, hsP, ?_⟩
  rw [qdimGraded_eq_sum P sP (fun j hj ↦ by
        have := hsP j hj; exact Module.finrank_zero_of_subsingleton),
    qdimGraded_eq_sum M sM (fun a ha ↦ by
        have := hsM a ha; exact Module.finrank_zero_of_subsingleton),
    qdimGraded_eq_sum N sN (fun b hb ↦ by
        have := hsN b hb; exact Module.finrank_zero_of_subsingleton),
    Finset.sum_mul_sum]
  calc
    ∑ j ∈ sP, (Module.finrank K (K ⊗[R] P j) : ℤ) • LaurentPolynomial.T j
        = ∑ j ∈ sP, ∑ a ∈ sM,
            ((Module.finrank K (K ⊗[R] M a) : ℤ) *
              (Module.finrank K (K ⊗[R] N (j - a)) : ℤ)) • LaurentPolynomial.T j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hrankP j, Nat.cast_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Nat.cast_mul]
    _ = ∑ a ∈ sM, ∑ j ∈ sP,
            ((Module.finrank K (K ⊗[R] M a) : ℤ) *
              (Module.finrank K (K ⊗[R] N (j - a)) : ℤ)) • LaurentPolynomial.T j := Finset.sum_comm
    _ = ∑ a ∈ sM, ∑ b ∈ sN,
            ((Module.finrank K (K ⊗[R] M a) : ℤ) • LaurentPolynomial.T a) *
              ((Module.finrank K (K ⊗[R] N b) : ℤ) • LaurentPolynomial.T b) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hsub : sN.image (a + ·) ⊆ sP :=
            Finset.subset_biUnion_of_mem (fun x ↦ sN.image (x + ·)) ha
          have hzero : ∀ j ∈ sP, j ∉ sN.image (a + ·) →
              ((Module.finrank K (K ⊗[R] M a) : ℤ) *
                (Module.finrank K (K ⊗[R] N (j - a)) : ℤ)) • LaurentPolynomial.T j =
                (0 : LaurentPolynomial ℤ) := by
            intro j _ hj
            have hja : j - a ∉ sN := fun hja ↦
              hj (Finset.mem_image.mpr ⟨j - a, hja, add_sub_cancel a j⟩)
            have := hsN (j - a) hja
            have h0 : Module.finrank K (K ⊗[R] N (j - a)) = 0 :=
              Module.finrank_zero_of_subsingleton
            rw [h0]; simp
          rw [← Finset.sum_subset hsub hzero,
            Finset.sum_image (fun b₁ _ b₂ _ h ↦ add_left_cancel h)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [add_sub_cancel_left, smul_mul_smul_comm, ← LaurentPolynomial.T_add]

/-- Every iterated tensor power `tensorPowPiece R 𝒜 n` has finite `Q(R)`-rank in each degree and
finite support in `ℤ`, and its graded dimension satisfies `qdim(A^{\otimes n}) = qdim(A)^n`. -/
theorem tensorPowPiece_finite_and_qdim (R : Type u) {A : Type v} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Module.Finite R A] (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] (n : ℕ) :
    (∀ j : ℤ, Module.Finite (FractionRing R) (FractionRing R ⊗[R] tensorPowPiece R 𝒜 n j)) ∧
    (∃ s : Finset ℤ, ∀ j ∉ s, Subsingleton (FractionRing R ⊗[R] tensorPowPiece R 𝒜 n j)) ∧
    qdimGraded R (tensorPowPiece R 𝒜 n) = (qdimAlg R 𝒜) ^ n := by
  classical
  let K := FractionRing R
  obtain ⟨hfinA, sA, hsA⟩ := gradedAlgebra_finite_baseChange_support R 𝒜
  induction n with
  | zero =>
    have h0_eq : (K ⊗[R] tensorPowPiece R 𝒜 0 0) ≃ₗ[K] K := by
      have htop : (if (0 : ℤ) = 0 then (⊤ : Submodule R (ULift.{v} R)) else ⊥) = ⊤ :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      let eUlift : ULift.{v} R ≃ₗ[R] R :=
        { toFun := ULift.down, invFun := ULift.up,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have e1 : tensorPowPiece R 𝒜 0 0 ≃ₗ[R] R :=
        (LinearEquiv.ofEq _ _ htop).trans (Submodule.topEquiv.trans eUlift)
      exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e1).trans
        (TensorProduct.AlgebraTensorModule.rid R K K)
    have h0_ne : ∀ j : ℤ, j ≠ 0 → Subsingleton (K ⊗[R] tensorPowPiece R 𝒜 0 j) := fun j hj ↦ by
      have hbot : (if j = 0 then (⊤ : Submodule R (ULift.{v} R)) else ⊥) = ⊥ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hj
      have : Subsingleton (tensorPowPiece R 𝒜 0 j) :=
        (LinearEquiv.ofEq _ _ hbot).toEquiv.subsingleton
      infer_instance
    refine ⟨fun j ↦ ?_, ⟨{0}, fun j hj ↦ h0_ne j (Finset.notMem_singleton.mp hj)⟩, ?_⟩
    · by_cases hj : j = 0
      · subst hj; exact Module.Finite.equiv h0_eq.symm
      · have := h0_ne j hj; infer_instance
    · rw [qdimGraded_eq_sum _ {0} (fun j hj ↦ by
            have := h0_ne j (Finset.notMem_singleton.mp hj)
            exact Module.finrank_zero_of_subsingleton),
        Finset.sum_singleton, h0_eq.finrank_eq, Module.finrank_self, Nat.cast_one, one_smul,
        LaurentPolynomial.T_zero, pow_zero]
  | succ n ih =>
    obtain ⟨hfinN, ⟨sN, hsN⟩, hqN⟩ := ih
    obtain ⟨hfinS, hsS, hqS⟩ := qdimGraded_conv R (tensorPowPiece R 𝒜 n) (fun j ↦ 𝒜 j) sN sA
      hfinN hfinA hsN hsA
    refine ⟨hfinS, ⟨sN.biUnion fun a ↦ sA.image (a + ·), hsS⟩, ?_⟩
    rw [pow_succ, ← hqN, qdimAlg_def]
    exact hqS

/-- Graded dimension of the `n`-fold tensor power: `qdim(A^{\otimes n}) = qdim(A)^n`. -/
theorem qdimGraded_tensorPowPiece (R : Type u) {A : Type v} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Module.Finite R A] (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] (n : ℕ) :
    qdimGraded R (tensorPowPiece R 𝒜 n) = (qdimAlg R 𝒜) ^ n :=
  (tensorPowPiece_finite_and_qdim R 𝒜 n).2.2

/-- Degree-`j` homogeneous component `C_\mu^{i,j}(G; A)` of the `i`-th multipath cochain module
`C_\mu^i(G; A) = \bigoplus_{H \in \mathrm{Mult}_i(G)} A^{\otimes p_0(H)}`. -/
abbrev cochainPiece {V E : Type*} (G : MPDigraph V E) (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) (i : ℕ) (j : ℤ) :=
  ⨁ I : G.multipathsLen i, tensorPowPiece R 𝒜 (G.restrictEdges I.1).p0 j

/-- Graded dimension `\qdim(C_\mu^i(G; A))` of the `i`-th multipath cochain module. -/
noncomputable def qdimCochain {V E : Type*} (G : MPDigraph V E) (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) (i : ℕ) : LaurentPolynomial ℤ :=
  qdimGraded R (cochainPiece G R 𝒜 i)

/-- Unfolded definition of `qdimCochain`. -/
theorem qdimCochain_def {V E : Type*} (G : MPDigraph V E) (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) (i : ℕ) :
    qdimCochain G R 𝒜 i = qdimGraded R (cochainPiece G R 𝒜 i) := by
  cases G; dsimp only [qdimCochain]

/-- Graded Euler characteristic `\chi_\mu(G, q) = \sum_i (-1)^i \qdim(C_\mu^i(G; A))`. -/
noncomputable def chiMu {V E : Type*} (G : MPDigraph V E) (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range (G.edgeSet.ncard + 1),
    (-1 : LaurentPolynomial ℤ) ^ i * qdimCochain G R 𝒜 i

/-- Unfolded definition of `chiMu`. -/
theorem chiMu_def {V E : Type*} (G : MPDigraph V E) (R : Type u) {A : Type v}
    [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A) :
    chiMu G R 𝒜 =
      ∑ i ∈ Finset.range (G.edgeSet.ncard + 1),
        (-1 : LaurentPolynomial ℤ) ^ i * qdimCochain G R 𝒜 i := by
  cases G; dsimp only [chiMu]

private lemma finite_pathPoset {V E : Type*} (G : MPDigraph V E) : Finite G.PathPoset := by
  have hsub : {I : Set E | G.IsMultipathSet I} ⊆ 𝒫 G.edgeSet := fun _ hI ↦ hI.1
  exact (G.edgeSet_finite.powerset.subset hsub).to_subtype

private lemma finite_multipathsLen {V E : Type*} (G : MPDigraph V E) (i : ℕ) :
    Finite (G.multipathsLen i) := by
  have hsub : G.multipathsLen i ⊆ 𝒫 G.edgeSet := fun _ hI ↦ hI.1.1
  exact (G.edgeSet_finite.powerset.subset hsub).to_subtype

/-- The graded dimension of the `i`-th multipath cochain module equals the sum of
`qdim(A)^{p_0(m)}` over all multipaths `m` of length `i`. -/
theorem qdimCochain_eq_sum {V E : Type*} (G : MPDigraph V E) (R : Type u) {A : Type v}
    [CommRing R] [IsDomain R] [Ring A] [Algebra R A] [Module.Finite R A]
    (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] (i : ℕ) :
    qdimCochain G R 𝒜 i =
      ∑ᶠ I : G.multipathsLen i, (qdimAlg R 𝒜) ^ (G.restrictEdges I.1).p0 := by
  classical
  have : Finite (G.multipathsLen i) := finite_multipathsLen G i
  let : Fintype (G.multipathsLen i) := Fintype.ofFinite (G.multipathsLen i)
  let K := FractionRing R
  have hsup : ∀ I : G.multipathsLen i, ∃ s : Finset ℤ,
      ∀ j ∉ s, Subsingleton (K ⊗[R] tensorPowPiece R 𝒜 (G.restrictEdges I.1).p0 j) :=
    fun I ↦ (tensorPowPiece_finite_and_qdim R 𝒜 (G.restrictEdges I.1).p0).2.1
  choose sI hsI using hsup
  let S : Finset ℤ := Finset.univ.biUnion sI
  have hfinI : ∀ (I : G.multipathsLen i) (j : ℤ),
      Module.Finite K (K ⊗[R] tensorPowPiece R 𝒜 (G.restrictEdges I.1).p0 j) :=
    fun I j ↦ (tensorPowPiece_finite_and_qdim R 𝒜 (G.restrictEdges I.1).p0).1 j
  have hrank : ∀ j : ℤ,
      Module.finrank K (K ⊗[R] cochainPiece G R 𝒜 i j) =
        ∑ I : G.multipathsLen i,
          Module.finrank K (K ⊗[R] tensorPowPiece R 𝒜 (G.restrictEdges I.1).p0 j) := fun j ↦
    finrank_baseChange_directSum R _ Finset.univ
      (fun I _ ↦ hfinI I j) (fun I hI ↦ absurd (Finset.mem_univ I) hI)
  have hS : ∀ j ∉ S, Module.finrank K (K ⊗[R] cochainPiece G R 𝒜 i j) = 0 := fun j hj ↦ by
    rw [hrank j]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    have := hsI I j fun h ↦ hj (Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I, h⟩)
    exact Module.finrank_zero_of_subsingleton
  rw [qdimCochain_def, qdimGraded_eq_sum _ S hS, finsum_eq_sum_of_fintype]
  calc
    ∑ j ∈ S, (Module.finrank K (K ⊗[R] cochainPiece G R 𝒜 i j) : ℤ) • LaurentPolynomial.T j
        = ∑ j ∈ S, ∑ I : G.multipathsLen i,
            (Module.finrank K (K ⊗[R] tensorPowPiece R 𝒜 (G.restrictEdges I.1).p0 j) : ℤ) •
              LaurentPolynomial.T j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hrank j, Nat.cast_sum, Finset.sum_smul]
    _ = ∑ I : G.multipathsLen i, ∑ j ∈ S,
            (Module.finrank K (K ⊗[R] tensorPowPiece R 𝒜 (G.restrictEdges I.1).p0 j) : ℤ) •
              LaurentPolynomial.T j := Finset.sum_comm
    _ = ∑ I : G.multipathsLen i, (qdimAlg R 𝒜) ^ (G.restrictEdges I.1).p0 := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← qdimGraded_tensorPowPiece R 𝒜 (G.restrictEdges I.1).p0]
          exact (qdimGraded_eq_sum _ S fun j hj ↦ by
            have := hsI I j fun h ↦ hj (Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I, h⟩)
            exact Module.finrank_zero_of_subsingleton).symm

/-- Equation (6.2): the graded Euler characteristic of multipath cohomology equals the alternating
sum `\sum_{m \in \mathrm{Mult}(G)} (-1)^{|E(m)|} \alpha^{p_0(m)}`, where `\alpha = \qdim(A)`. -/
theorem eq_chiMu_sum {V E : Type*} (G : MPDigraph V E) (R : Type u) {A : Type v}
    [CommRing R] [IsDomain R] [Ring A] [Algebra R A] [Module.Finite R A]
    (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    chiMu G R 𝒜 =
      ∑ᶠ I : G.PathPoset,
        (-1 : LaurentPolynomial ℤ) ^ I.1.ncard *
          (qdimAlg R 𝒜) ^ (G.restrictEdges I.1).p0 := by
  classical
  have : Finite G.PathPoset := finite_pathPoset G
  let : Fintype G.PathPoset := Fintype.ofFinite G.PathPoset
  have : ∀ i, Finite (G.multipathsLen i) := finite_multipathsLen G
  let : ∀ i, Fintype (G.multipathsLen i) := fun i ↦ Fintype.ofFinite (G.multipathsLen i)
  rw [chiMu_def, finsum_eq_sum_of_fintype]
  have hfiber :
      ∑ i ∈ Finset.range (G.edgeSet.ncard + 1),
        (-1 : LaurentPolynomial ℤ) ^ i * qdimCochain G R 𝒜 i =
      ∑ i ∈ Finset.range (G.edgeSet.ncard + 1),
        ∑ I ∈ Finset.univ.filter (fun I : G.PathPoset ↦ I.1.ncard = i),
          (-1 : LaurentPolynomial ℤ) ^ I.1.ncard *
            (qdimAlg R 𝒜) ^ (G.restrictEdges I.1).p0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [qdimCochain_eq_sum, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_bij (fun (I : G.multipathsLen i) _ ↦ (⟨I.1, I.2.1⟩ : G.PathPoset))
      (fun I _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.2.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : G.PathPoset ↦ x.1) h))
      (fun I hI ↦ ⟨⟨I.1, I.2, (Finset.mem_filter.mp hI).2⟩, Finset.mem_univ _, rfl⟩)
      (fun I _ ↦ by dsimp only; rw [I.2.2])
  rw [hfiber]
  exact Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.range (G.edgeSet.ncard + 1))
    (g := fun I : G.PathPoset ↦ I.1.ncard)
    (f := fun I : G.PathPoset ↦
      (-1 : LaurentPolynomial ℤ) ^ I.1.ncard * (qdimAlg R 𝒜) ^ (G.restrictEdges I.1).p0)
    (fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Set.ncard_le_ncard I.2.1 G.edgeSet_finite)))

end GradedDimension

/-! ### 2. Remark (Hatcher Theorem 2.44): Cochain vs. Cohomology Euler Characteristic -/

/-- A bounded `ℤ`-graded cochain complex `(C^*, d)` of `R`-modules concentrated in cohomological
degrees `0, 1, …, N`, with grading-preserving differentials `d^{i,j} : C^{i,j} → C^{i+1,j}`. -/
structure GradedBoundedCochainComplex (R : Type*) [CommRing R] (N : ℕ) where
  /-- The homogeneous cochain module `C^{i,j}` in cohomological degree `i` and internal
  degree `j`. -/
  obj : Fin (N + 1) → ℤ → Type*
  /-- Abelian group structure on each `C^{i,j}`. -/
  [addCommGroup : ∀ i j, AddCommGroup (obj i j)]
  /-- `R`-module structure on each `C^{i,j}`. -/
  [module : ∀ i j, Module R (obj i j)]
  /-- The grading-preserving coboundary map `d^{i,j} : C^{i,j} → C^{i+1,j}`. -/
  d : ∀ (i : Fin N) (j : ℤ), obj i.castSucc j →ₗ[R] obj i.succ j
  /-- The cochain complex condition `d^{i+1,j} ∘ d^{i,j} = 0`. -/
  d_comp_d : ∀ (i : ℕ) (hi : i + 2 ≤ N) (j : ℤ),
    (d ⟨i + 1, by omega⟩ j).comp (d ⟨i, by omega⟩ j) = 0

scoped[Papers.arxiv_2409_14528] attribute [instance]
  GradedBoundedCochainComplex.addCommGroup GradedBoundedCochainComplex.module

namespace GradedBoundedCochainComplex

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The cocycle submodule `Z^{i,j} = \ker(d^{i,j}) \subseteq C^{i,j}` (with `d^N = 0`). -/
def cycles (C : GradedBoundedCochainComplex R N) (i : Fin (N + 1)) (j : ℤ) :
    Submodule R (C.obj i j) :=
  if h : i.1 < N then LinearMap.ker (C.d ⟨i.1, h⟩ j) else ⊤

/-- The coboundary submodule `B^{i,j} = \mathrm{im}(d^{i-1,j}) \subseteq C^{i,j}`
(with `d^{-1} = 0`). -/
def boundaries (C : GradedBoundedCochainComplex R N) :
    ∀ (i : Fin (N + 1)) (j : ℤ), Submodule R (C.obj i j)
  | ⟨0, _⟩, _ => ⊥
  | ⟨k + 1, hk⟩, j => LinearMap.range (C.d ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j)

/-- Coboundaries are contained in cocycles: `B^{i,j} \le Z^{i,j}`. -/
theorem boundaries_le_cycles (C : GradedBoundedCochainComplex R N) (i : Fin (N + 1)) (j : ℤ) :
    C.boundaries i j ≤ C.cycles i j := by
  rcases i with ⟨_ | k, hk⟩
  · exact bot_le
  · dsimp only [boundaries, cycles]
    split_ifs with h
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (C.d_comp_d k (by omega) j) x
    · exact le_top

/-- The `(i, j)`-th cohomology module `H^{i,j}(C^*, d) = Z^{i,j} / B^{i,j}`. -/
abbrev cohomology (C : GradedBoundedCochainComplex R N) (i : Fin (N + 1)) (j : ℤ) :=
  C.cycles i j ⧸ (C.boundaries i j).comap (C.cycles i j).subtype

private noncomputable def baseChange_ker_equiv
    {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (g : M →ₗ[R] P) :
    (FractionRing R ⊗[R] LinearMap.ker g) ≃ₗ[FractionRing R]
      LinearMap.ker (g.baseChange (FractionRing R)) := by
  let K := FractionRing R
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have hinj : Function.Injective ((LinearMap.ker g).subtype.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hex : Function.Exact ((LinearMap.ker g).subtype.baseChange K) (g.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_exact _ (LinearMap.exact_subtype_ker_map g)
  exact (LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hex).symm)

private lemma finrank_baseChange_quotient_range [IsDomain R]
    {L M : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [Module.Finite (FractionRing R) (FractionRing R ⊗[R] M)]
    (T : Submodule R M) (h : L →ₗ[R] M) (hle : LinearMap.range h ≤ T) :
    Module.finrank (FractionRing R)
        (FractionRing R ⊗[R] (T ⧸ (LinearMap.range h).comap T.subtype)) +
      Module.finrank (FractionRing R) (LinearMap.range (h.baseChange (FractionRing R))) =
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] T) := by
  let K := FractionRing R
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  let h' : L →ₗ[R] T := h.codRestrict T fun x ↦ hle ⟨x, rfl⟩
  have hcomap : (LinearMap.range h).comap T.subtype = LinearMap.range h' := by
    ext ⟨t, ht⟩; simp [h', LinearMap.mem_range, Subtype.ext_iff]
  have hsub_inj : Function.Injective (T.subtype.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have : Module.Finite K (K ⊗[R] T) := Module.Finite.of_injective _ hsub_inj
  have hex : Function.Exact (h'.baseChange K)
      (((LinearMap.range h).comap T.subtype).mkQ.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    refine lTensor_exact K ?_ (Submodule.mkQ_surjective _)
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, hcomap]
  have hsurj : Function.Surjective (((LinearMap.range h).comap T.subtype).mkQ.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _)
  have eqQ : ((K ⊗[R] T) ⧸ LinearMap.range (h'.baseChange K)) ≃ₗ[K]
      (K ⊗[R] (T ⧸ (LinearMap.range h).comap T.subtype)) :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp hex).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hsurj)
  have hcomp : (T.subtype.baseChange K).comp (h'.baseChange K) = h.baseChange K := by
    rw [← LinearMap.baseChange_comp]; congr 1
  have hrange : LinearMap.range (h.baseChange K) =
      (LinearMap.range (h'.baseChange K)).map (T.subtype.baseChange K) := by
    rw [← hcomp, LinearMap.range_comp]
  have hrank_range :
      Module.finrank K (LinearMap.range (h.baseChange K)) =
        Module.finrank K (LinearMap.range (h'.baseChange K)) := by
    rw [hrange]
    exact (Submodule.equivMapOfInjective (T.subtype.baseChange K) hsub_inj
      (LinearMap.range (h'.baseChange K))).finrank_eq.symm
  rw [← eqQ.finrank_eq, hrank_range]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.range (h'.baseChange K))

end GradedBoundedCochainComplex

private lemma sum_neg_one_pow_mul_qdimGraded {R : Type*} [CommRing R] {N : ℕ}
    (ℳ : Fin (N + 1) → ℤ → Type*) [∀ i j, AddCommGroup (ℳ i j)] [∀ i j, Module R (ℳ i j)]
    (S : Finset ℤ)
    (hS : ∀ i, ∀ j ∉ S, Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ i j) = 0) :
    ∑ i : Fin (N + 1), (-1 : LaurentPolynomial ℤ) ^ (i : ℕ) * qdimGraded R (ℳ i) =
      ∑ j ∈ S, (∑ i : Fin (N + 1),
        (-1 : ℤ) ^ (i : ℕ) * (Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ i j) : ℤ)) •
          LaurentPolynomial.T j := by
  calc
    ∑ i : Fin (N + 1), (-1 : LaurentPolynomial ℤ) ^ (i : ℕ) * qdimGraded R (ℳ i)
        = ∑ i : Fin (N + 1), ∑ j ∈ S,
            ((-1 : ℤ) ^ (i : ℕ) *
              (Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ i j) : ℤ)) •
              LaurentPolynomial.T j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [qdimGraded_eq_sum _ S (hS i), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcast : (-1 : LaurentPolynomial ℤ) ^ (i : ℕ) =
              (((-1 : ℤ) ^ (i : ℕ) : ℤ) : LaurentPolynomial ℤ) := by simp
          rw [hcast, ← zsmul_eq_mul, mul_smul]
    _ = ∑ j ∈ S, (∑ i : Fin (N + 1),
            (-1 : ℤ) ^ (i : ℕ) *
              (Module.finrank (FractionRing R) (FractionRing R ⊗[R] ℳ i j) : ℤ)) •
              LaurentPolynomial.T j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_smul]

/-- Remark (Hatcher, Theorem 2.44): for any bounded graded cochain complex of finite-rank
`R`-modules over an integral domain `R` whose differential preserves the grading, the graded Euler
characteristic computed from the cochain modules equals that computed from cohomology. -/
theorem rmk_cochain_eq_cohomology_euler {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    (C : GradedBoundedCochainComplex R N)
    [∀ i j, Module.Finite (FractionRing R) (FractionRing R ⊗[R] C.obj i j)]
    (hfin : ∀ i : Fin (N + 1),
      {j : ℤ | Module.finrank (FractionRing R) (FractionRing R ⊗[R] C.obj i j) ≠ 0}.Finite) :
    ∑ i : Fin (N + 1), (-1 : LaurentPolynomial ℤ) ^ (i : ℕ) * qdimGraded R (C.obj i) =
      ∑ i : Fin (N + 1), (-1 : LaurentPolynomial ℤ) ^ (i : ℕ) * qdimGraded R (C.cohomology i) := by
  classical
  let K := FractionRing R
  have hdeg : ∀ j : ℤ,
      ∑ i : Fin (N + 1),
        (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (K ⊗[R] C.obj i j) : ℤ) =
      ∑ i : Fin (N + 1),
        (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (K ⊗[R] C.cohomology i j) : ℤ) := by
    intro j
    let z : Fin (N + 1) → ℕ := fun i ↦
      if h : i.1 < N then Module.finrank K (LinearMap.ker ((C.d ⟨i.1, h⟩ j).baseChange K))
      else Module.finrank K (K ⊗[R] C.obj i j)
    let b : Fin (N + 1) → ℕ := fun i ↦
      match i with
      | ⟨0, _⟩ => 0
      | ⟨k + 1, hk⟩ =>
          Module.finrank K (LinearMap.range ((C.d ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j).baseChange K))
    have hz_eq : ∀ i : Fin (N + 1), Module.finrank K (K ⊗[R] C.cycles i j) = z i := by
      intro i
      by_cases h : i.1 < N
      · have hEq : C.cycles i j = LinearMap.ker (C.d ⟨i.1, h⟩ j) := by
          simp [GradedBoundedCochainComplex.cycles, h]
        have e : (K ⊗[R] C.cycles i j) ≃ₗ[K] LinearMap.ker ((C.d ⟨i.1, h⟩ j).baseChange K) :=
          (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K)
            (LinearEquiv.ofEq _ _ hEq)).trans
            (GradedBoundedCochainComplex.baseChange_ker_equiv (C.d ⟨i.1, h⟩ j))
        simpa [z, h] using e.finrank_eq
      · have hEq : C.cycles i j = ⊤ := by simp [GradedBoundedCochainComplex.cycles, h]
        have e : (K ⊗[R] C.cycles i j) ≃ₗ[K] (K ⊗[R] C.obj i j) :=
          TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K)
            ((LinearEquiv.ofEq _ _ hEq).trans Submodule.topEquiv)
        simpa [z, h] using e.finrank_eq
    have hH : ∀ i : Fin (N + 1),
        Module.finrank K (K ⊗[R] C.cohomology i j) + b i = z i := by
      rintro ⟨_ | k, hk⟩
      · simp only [b, add_zero, ← hz_eq ⟨0, hk⟩]
        dsimp only [GradedBoundedCochainComplex.cohomology, GradedBoundedCochainComplex.boundaries]
        have hbot : (⊥ : Submodule R (C.obj ⟨0, hk⟩ j)).comap (C.cycles ⟨0, hk⟩ j).subtype = ⊥ := by
          rw [Submodule.comap_bot, Submodule.ker_subtype]
        have e := (Submodule.quotEquivOfEq _ ⊥ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)
        exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e).finrank_eq
      · rw [← hz_eq ⟨k + 1, hk⟩]
        exact GradedBoundedCochainComplex.finrank_baseChange_quotient_range
          (C.cycles ⟨k + 1, hk⟩ j) (C.d ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j)
          (C.boundaries_le_cycles ⟨k + 1, hk⟩ j)
    have hobj : ∀ i : Fin N,
        b i.succ + z i.castSucc = Module.finrank K (K ⊗[R] C.obj i.castSucc j) := by
      rintro ⟨k, hk⟩
      have hb : b (Fin.succ ⟨k, hk⟩) =
          Module.finrank K (LinearMap.range ((C.d ⟨k, hk⟩ j).baseChange K)) := rfl
      have hz : z (Fin.castSucc ⟨k, hk⟩) =
          Module.finrank K (LinearMap.ker ((C.d ⟨k, hk⟩ j).baseChange K)) := by
        simp [z, hk]
      rw [hb, hz]
      exact LinearMap.finrank_range_add_finrank_ker ((C.d ⟨k, hk⟩ j).baseChange K)
    have hlast : z (Fin.last N) = Module.finrank K (K ⊗[R] C.obj (Fin.last N) j) := by simp [z]
    have hsub : ∀ i : Fin (N + 1),
        (Module.finrank K (K ⊗[R] C.obj i j) : ℤ) -
          (Module.finrank K (K ⊗[R] C.cohomology i j) : ℤ) =
        (b i : ℤ) + if h : i.1 < N then (b ⟨i.1 + 1, by omega⟩ : ℤ) else 0 := by
      rintro ⟨m, hm⟩
      have hiH := hH ⟨m, hm⟩
      by_cases h : m < N
      · have hiO := hobj ⟨m, h⟩
        simp only [h, dite_true]
        change (Module.finrank K (K ⊗[R] C.obj (Fin.castSucc ⟨m, h⟩) j) : ℤ) -
            (Module.finrank K (K ⊗[R] C.cohomology (Fin.castSucc ⟨m, h⟩) j) : ℤ) =
          (b (Fin.castSucc ⟨m, h⟩) : ℤ) + (b (Fin.succ ⟨m, h⟩) : ℤ)
        have hiH' : Module.finrank K (K ⊗[R] C.cohomology (Fin.castSucc ⟨m, h⟩) j) +
            b (Fin.castSucc ⟨m, h⟩) = z (Fin.castSucc ⟨m, h⟩) := hiH
        omega
      · have hEq : (⟨m, hm⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hEq]; simp only [Fin.val_last, lt_self_iff_false, dite_false, add_zero]
        have hiH' : Module.finrank K (K ⊗[R] C.cohomology (Fin.last N) j) +
            b (Fin.last N) = z (Fin.last N) := hH (Fin.last N)
        omega
    suffices hdiff :
        ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) *
          ((Module.finrank K (K ⊗[R] C.obj i j) : ℤ) -
            (Module.finrank K (K ⊗[R] C.cohomology i j) : ℤ)) = 0 by
      have h0 :
          ∑ i : Fin (N + 1),
            ((-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (K ⊗[R] C.obj i j) : ℤ) -
              (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (K ⊗[R] C.cohomology i j) : ℤ)) = 0 := by
        simpa [mul_sub] using hdiff
      rw [Finset.sum_sub_distrib, sub_eq_zero] at h0; exact h0
    have hb0 : b 0 = 0 := rfl
    calc
      ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) *
          ((Module.finrank K (K ⊗[R] C.obj i j) : ℤ) -
            (Module.finrank K (K ⊗[R] C.cohomology i j) : ℤ))
          = ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ) +
            ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) *
              (if h : i.1 < N then (b ⟨i.1 + 1, by omega⟩ : ℤ) else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hsub i, mul_add]
      _ = ∑ k : Fin N, (-1 : ℤ) ^ (k.1 + 1) * (b k.succ : ℤ) +
          ∑ k : Fin N, (-1 : ℤ) ^ k.1 * (b k.succ : ℤ) := by
            congr 1
            · rw [Fin.sum_univ_succ]; simp [hb0]
            · rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
                dite_false, mul_zero, add_zero]
              rfl
      _ = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [pow_succ]; ring
  have hle_coh : ∀ (i : Fin (N + 1)) (j : ℤ),
      Module.finrank K (K ⊗[R] C.cohomology i j) ≤ Module.finrank K (K ⊗[R] C.obj i j) := by
    intro i j
    have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    have hsub_inj : Function.Injective ((C.cycles i j).subtype.baseChange K) := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have : Module.Finite K (K ⊗[R] C.cycles i j) := Module.Finite.of_injective _ hsub_inj
    have hsurj : Function.Surjective
        (((C.boundaries i j).comap (C.cycles i j).subtype).mkQ.baseChange K) := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _)
    exact (LinearMap.finrank_le_finrank_of_surjective hsurj).trans
      (LinearMap.finrank_le_finrank_of_injective hsub_inj)
  let S : Finset ℤ := Finset.univ.biUnion fun i : Fin (N + 1) ↦ (hfin i).toFinset
  have hS_obj : ∀ i : Fin (N + 1), ∀ j ∉ S, Module.finrank K (K ⊗[R] C.obj i j) = 0 :=
    fun i j hj ↦ by
      by_contra hne
      exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hfin i).mem_toFinset.mpr hne⟩)
  have hS_coh : ∀ i : Fin (N + 1), ∀ j ∉ S, Module.finrank K (K ⊗[R] C.cohomology i j) = 0 :=
    fun i j hj ↦ Nat.eq_zero_of_le_zero ((hle_coh i j).trans (hS_obj i j hj).le)
  rw [sum_neg_one_pow_mul_qdimGraded C.obj S hS_obj,
    sum_neg_one_pow_mul_qdimGraded C.cohomology S hS_coh]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hdeg j]

/-! ### 3. Remark `rem:multChar`: Multiplicativity Under Disjoint Union -/

private lemma disjointUnion_restrictEdges {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) (I₁ : Set E₁) (I₂ : Set E₂) :
    (G₁.disjointUnion G₂).restrictEdges (Sum.inl '' I₁ ∪ Sum.inr '' I₂) =
      (G₁.restrictEdges I₁).disjointUnion (G₂.restrictEdges I₂) := by
  apply MPDigraph.ext
  · apply DirectedMultigraph.ext <;> funext e <;> rcases e with e | e <;>
      simp [← MPDigraph.src_def, ← MPDigraph.tgt_def]
  · simp [MPDigraph.restrictEdges_vertexSet, MPDigraph.disjointUnion_vertexSet]
  · simp only [MPDigraph.restrictEdges_edgeSet, MPDigraph.disjointUnion_edgeSet]
    ext (e | e) <;> simp

private def disjointUnionInlSubgraph {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) : MPDigraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  toMultigraph := (G₁.disjointUnion G₂).toMultigraph
  vertexSet := Sum.inl '' G₁.vertexSet
  edgeSet := Sum.inl '' G₁.edgeSet
  vertexSet_finite := G₁.vertexSet_finite.image _
  edgeSet_finite := G₁.edgeSet_finite.image _
  src_mem := fun {e} he ↦ by
    obtain ⟨a, ha, rfl⟩ := he
    change (G₁.disjointUnion G₂).src (Sum.inl a) ∈ _
    rw [MPDigraph.disjointUnion_src_inl]; exact ⟨G₁.src a, G₁.src_mem ha, rfl⟩
  tgt_mem := fun {e} he ↦ by
    obtain ⟨a, ha, rfl⟩ := he
    change (G₁.disjointUnion G₂).tgt (Sum.inl a) ∈ _
    rw [MPDigraph.disjointUnion_tgt_inl]; exact ⟨G₁.tgt a, G₁.tgt_mem ha, rfl⟩
  simple_nonloop := fun {e₁ e₂} he₁ he₂ hs ht hne ↦
    (G₁.disjointUnion G₂).simple_nonloop
      (by rw [MPDigraph.disjointUnion_edgeSet]; exact Or.inl he₁)
      (by rw [MPDigraph.disjointUnion_edgeSet]; exact Or.inl he₂) hs ht hne

private def disjointUnionInrSubgraph {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) : MPDigraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  toMultigraph := (G₁.disjointUnion G₂).toMultigraph
  vertexSet := Sum.inr '' G₂.vertexSet
  edgeSet := Sum.inr '' G₂.edgeSet
  vertexSet_finite := G₂.vertexSet_finite.image _
  edgeSet_finite := G₂.edgeSet_finite.image _
  src_mem := fun {e} he ↦ by
    obtain ⟨a, ha, rfl⟩ := he
    change (G₁.disjointUnion G₂).src (Sum.inr a) ∈ _
    rw [MPDigraph.disjointUnion_src_inr]; exact ⟨G₂.src a, G₂.src_mem ha, rfl⟩
  tgt_mem := fun {e} he ↦ by
    obtain ⟨a, ha, rfl⟩ := he
    change (G₁.disjointUnion G₂).tgt (Sum.inr a) ∈ _
    rw [MPDigraph.disjointUnion_tgt_inr]; exact ⟨G₂.tgt a, G₂.tgt_mem ha, rfl⟩
  simple_nonloop := fun {e₁ e₂} he₁ he₂ hs ht hne ↦
    (G₁.disjointUnion G₂).simple_nonloop
      (by rw [MPDigraph.disjointUnion_edgeSet]; exact Or.inr he₁)
      (by rw [MPDigraph.disjointUnion_edgeSet]; exact Or.inr he₂) hs ht hne

private lemma reachable_of_isLink {α β : Type*} {G : Graph α β} {e : β} {u v : α}
    (h : G.IsLink e u v) : G.Reachable u v :=
  Graph.reachable_def.mpr ⟨h.left_mem, ⟨Graph.Walk.cons e h Graph.Walk.nil⟩⟩

private lemma emb_reachable_iff {V₁ E₁ V E : Type*} {G₁ : MPDigraph V₁ E₁} {H₁ : MPDigraph V E}
    (fV : V₁ → V) (fE : E₁ → E) (hfV : Injective fV) (_hfE : Injective fE)
    (hV : H₁.vertexSet = fV '' G₁.vertexSet) (hE : H₁.edgeSet = fE '' G₁.edgeSet)
    (hsrc : ∀ e ∈ G₁.edgeSet, H₁.src (fE e) = fV (G₁.src e))
    (htgt : ∀ e ∈ G₁.edgeSet, H₁.tgt (fE e) = fV (G₁.tgt e)) {u v : V₁} :
    H₁.toGraph.Reachable (fV u) (fV v) ↔ G₁.toGraph.Reachable u v := by
  constructor
  · intro hr
    obtain ⟨hu, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ {a b : V}, H₁.toGraph.Walk a b → a ∈ V(H₁.toGraph) →
        ∀ x y : V₁, a = fV x → b = fV y → G₁.toGraph.Reachable x y := by
      intro a b w
      induction w with
      | nil =>
        intro hz x y hx hy; cases hfV (hx.symm.trans hy)
        rw [hx, MPDigraph.toGraph_vertexSet, hV] at hz
        obtain ⟨x', hx', hxx'⟩ := hz; cases hfV hxx'
        exact Graph.Reachable.refl (by rw [MPDigraph.toGraph_vertexSet]; exact hx')
      | @cons a b c e he w' ih =>
        intro _ x y ha hc; subst ha
        have hb : b ∈ V(H₁.toGraph) := he.right_mem
        rw [MPDigraph.toGraph_isLink, hE] at he
        obtain ⟨e₁, he₁, rfl⟩ := he.1
        rw [hsrc e₁ he₁, htgt e₁ he₁] at he
        rcases he.2 with ⟨hs, rfl⟩ | ⟨rfl, ht⟩
        · exact (reachable_of_isLink ((G₁.toGraph_isLink _ _ _).mpr
            ⟨he₁, Or.inl ⟨hfV hs, rfl⟩⟩)).trans (ih hb (G₁.tgt e₁) y rfl hc)
        · exact (reachable_of_isLink ((G₁.toGraph_isLink _ _ _).mpr
            ⟨he₁, Or.inr ⟨rfl, hfV ht⟩⟩)).trans (ih hb (G₁.src e₁) y rfl hc)
    exact hwalk w hu u v rfl rfl
  · intro hr
    obtain ⟨hu, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ {a b : V₁}, G₁.toGraph.Walk a b → a ∈ V(G₁.toGraph) →
        H₁.toGraph.Reachable (fV a) (fV b) := by
      intro a b w
      induction w with
      | nil =>
        intro hx
        rw [MPDigraph.toGraph_vertexSet] at hx
        exact Graph.Reachable.refl (by rw [MPDigraph.toGraph_vertexSet, hV]; exact ⟨_, hx, rfl⟩)
      | @cons a b c e he w' ih =>
        intro _
        have hb : b ∈ V(G₁.toGraph) := he.right_mem
        rw [MPDigraph.toGraph_isLink] at he
        have hlink : H₁.toGraph.IsLink (fE e) (fV a) (fV b) := by
          rw [H₁.toGraph_isLink, hE, hsrc e he.1, htgt e he.1]
          refine ⟨⟨e, he.1, rfl⟩, ?_⟩
          rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        exact (reachable_of_isLink hlink).trans (ih hb)
    exact hwalk w hu

private lemma emb_outdeg_indeg {V₁ E₁ V E : Type*} {G₁ : MPDigraph V₁ E₁} {H₁ : MPDigraph V E}
    (fV : V₁ → V) (fE : E₁ → E) (hfV : Injective fV) (hfE : Injective fE)
    (hE : H₁.edgeSet = fE '' G₁.edgeSet)
    (hsrc : ∀ e ∈ G₁.edgeSet, H₁.src (fE e) = fV (G₁.src e))
    (htgt : ∀ e ∈ G₁.edgeSet, H₁.tgt (fE e) = fV (G₁.tgt e)) (u : V₁) :
    H₁.outdeg (fV u) = G₁.outdeg u ∧ H₁.indeg (fV u) = G₁.indeg u := by
  constructor
  · rw [MPDigraph.outdeg_def, MPDigraph.outdeg_def]
    have hEq : H₁.outEdges (fV u) = fE '' G₁.outEdges u := by
      ext e; simp only [MPDigraph.mem_outEdges, Set.mem_image, hE]
      constructor
      · rintro ⟨⟨e₁, he₁, rfl⟩, hs⟩
        exact ⟨e₁, ⟨he₁, hfV ((hsrc e₁ he₁).symm.trans hs)⟩, rfl⟩
      · rintro ⟨e₁, ⟨he₁, hs⟩, rfl⟩
        exact ⟨⟨e₁, he₁, rfl⟩, (hsrc e₁ he₁).trans (congrArg fV hs)⟩
    rw [hEq, Set.ncard_image_of_injective _ hfE]
  · rw [MPDigraph.indeg_def, MPDigraph.indeg_def]
    have hEq : H₁.inEdges (fV u) = fE '' G₁.inEdges u := by
      ext e; simp only [MPDigraph.mem_inEdges, Set.mem_image, hE]
      constructor
      · rintro ⟨⟨e₁, he₁, rfl⟩, ht⟩
        exact ⟨e₁, ⟨he₁, hfV ((htgt e₁ he₁).symm.trans ht)⟩, rfl⟩
      · rintro ⟨e₁, ⟨he₁, ht⟩, rfl⟩
        exact ⟨⟨e₁, he₁, rfl⟩, (htgt e₁ he₁).trans (congrArg fV ht)⟩
    rw [hEq, Set.ncard_image_of_injective _ hfE]

private lemma emb_isCoherentCycleGraph_iff {V₁ E₁ V E : Type*}
    {G₁ : MPDigraph V₁ E₁} {H₁ : MPDigraph V E}
    (fV : V₁ → V) (fE : E₁ → E) (hfV : Injective fV) (hfE : Injective fE)
    (hV : H₁.vertexSet = fV '' G₁.vertexSet) (hE : H₁.edgeSet = fE '' G₁.edgeSet)
    (hsrc : ∀ e ∈ G₁.edgeSet, H₁.src (fE e) = fV (G₁.src e))
    (htgt : ∀ e ∈ G₁.edgeSet, H₁.tgt (fE e) = fV (G₁.tgt e)) :
    H₁.IsCoherentCycleGraph ↔ G₁.IsCoherentCycleGraph := by
  have hne : H₁.vertexSet.Nonempty ↔ G₁.vertexSet.Nonempty := by rw [hV]; exact image_nonempty
  have hconn : H₁.Connected ↔ G₁.Connected := by
    simp only [MPDigraph.connected_def, Graph.connected_iff_forall_reachable,
      MPDigraph.toGraph_vertexSet]
    rw [hne]
    refine and_congr_right fun _ ↦ ⟨fun h u v hu hv ↦
      (emb_reachable_iff fV fE hfV hfE hV hE hsrc htgt).mp
        (h (hV ▸ ⟨u, hu, rfl⟩) (hV ▸ ⟨v, hv, rfl⟩)), fun h x y hx hy ↦ ?_⟩
    rw [hV] at hx hy; obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    exact (emb_reachable_iff fV fE hfV hfE hV hE hsrc htgt).mpr (h hu hv)
  have hdeg : (∀ v ∈ H₁.vertexSet, H₁.outdeg v = 1 ∧ H₁.indeg v = 1) ↔
      (∀ u ∈ G₁.vertexSet, G₁.outdeg u = 1 ∧ G₁.indeg u = 1) := by
    rw [hV]
    constructor
    · intro h u hu
      have h' := h (fV u) ⟨u, hu, rfl⟩
      rwa [(emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).1,
        (emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).2] at h'
    · rintro h _ ⟨u, hu, rfl⟩
      rw [(emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).1,
        (emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).2]
      exact h u hu
  exact and_congr hne (and_congr hconn hdeg)

private lemma emb_isMultipathGraph_iff {V₁ E₁ V E : Type*}
    {G₁ : MPDigraph V₁ E₁} {H₁ : MPDigraph V E}
    (fV : V₁ → V) (fE : E₁ → E) (hfV : Injective fV) (hfE : Injective fE)
    (hV : H₁.vertexSet = fV '' G₁.vertexSet) (hE : H₁.edgeSet = fE '' G₁.edgeSet)
    (hsrc : ∀ e ∈ G₁.edgeSet, H₁.src (fE e) = fV (G₁.src e))
    (htgt : ∀ e ∈ G₁.edgeSet, H₁.tgt (fE e) = fV (G₁.tgt e)) :
    H₁.IsMultipathGraph ↔ G₁.IsMultipathGraph := by
  have hloop : H₁.Loopless ↔ G₁.Loopless := by
    simp only [MPDigraph.loopless_def, hE]
    constructor
    · intro hl e he hst
      exact hl (fE e) ⟨e, he, rfl⟩ ((hsrc e he).trans ((congrArg fV hst).trans (htgt e he).symm))
    · rintro hl _ ⟨e, he, rfl⟩ hst
      exact hl e he (hfV ((hsrc e he).symm.trans (hst.trans (htgt e he))))
  have hdeg : (∀ v ∈ H₁.vertexSet, H₁.outdeg v ≤ 1 ∧ H₁.indeg v ≤ 1) ↔
      (∀ u ∈ G₁.vertexSet, G₁.outdeg u ≤ 1 ∧ G₁.indeg u ≤ 1) := by
    rw [hV]
    constructor
    · intro h u hu
      have h' := h (fV u) ⟨u, hu, rfl⟩
      rwa [(emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).1,
        (emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).2] at h'
    · rintro h _ ⟨u, hu, rfl⟩
      rw [(emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).1,
        (emb_outdeg_indeg fV fE hfV hfE hE hsrc htgt u).2]
      exact h u hu
  have hcyc : (∀ C : MPDigraph V E, C.IsSubgraph H₁ → ¬ C.IsCoherentCycleGraph) ↔
      (∀ C : MPDigraph V₁ E₁, C.IsSubgraph G₁ → ¬ C.IsCoherentCycleGraph) := by
    constructor
    · intro hno C hCG hCcyc
      let C' : MPDigraph V E :=
        { toMultigraph := H₁.toMultigraph, vertexSet := fV '' C.vertexSet,
          edgeSet := fE '' C.edgeSet, vertexSet_finite := C.vertexSet_finite.image _,
          edgeSet_finite := C.edgeSet_finite.image _,
          src_mem := fun {e} ⟨a, ha, h⟩ ↦ by
            subst h; change H₁.src (fE a) ∈ fV '' C.vertexSet
            rw [hsrc a (hCG.2.1 ha), ← (hCG.2.2 a ha).1]; exact ⟨C.src a, C.src_mem ha, rfl⟩
          tgt_mem := fun {e} ⟨a, ha, h⟩ ↦ by
            subst h; change H₁.tgt (fE a) ∈ fV '' C.vertexSet
            rw [htgt a (hCG.2.1 ha), ← (hCG.2.2 a ha).2]; exact ⟨C.tgt a, C.tgt_mem ha, rfl⟩
          simple_nonloop := fun ⟨a₁, ha₁, h1⟩ ⟨a₂, ha₂, h2⟩ hs ht hne ↦ by
            subst h1 h2
            exact H₁.simple_nonloop (hE ▸ ⟨a₁, hCG.2.1 ha₁, rfl⟩)
              (hE ▸ ⟨a₂, hCG.2.1 ha₂, rfl⟩) hs ht hne }
      exact hno C' ⟨hV ▸ image_mono hCG.1, hE ▸ image_mono hCG.2.1, fun _ _ ↦ ⟨rfl, rfl⟩⟩
        ((emb_isCoherentCycleGraph_iff (G₁ := C) (H₁ := C') fV fE hfV hfE rfl rfl
          (fun a ha ↦ (hsrc a (hCG.2.1 ha)).trans (congrArg fV (hCG.2.2 a ha).1.symm))
          (fun a ha ↦ (htgt a (hCG.2.1 ha)).trans (congrArg fV (hCG.2.2 a ha).2.symm))).mpr hCcyc)
    · intro hno C hCH hCcyc
      have hpreE : ∀ {a}, fE a ∈ C.edgeSet → a ∈ G₁.edgeSet := fun {a} ha ↦ by
        have h := hCH.2.1 ha; rw [hE] at h; obtain ⟨b, hb, hba⟩ := h; cases hfE hba; exact hb
      let C₁ : MPDigraph V₁ E₁ :=
        { toMultigraph := G₁.toMultigraph, vertexSet := fV ⁻¹' C.vertexSet,
          edgeSet := fE ⁻¹' C.edgeSet,
          vertexSet_finite := C.vertexSet_finite.preimage hfV.injOn,
          edgeSet_finite := C.edgeSet_finite.preimage hfE.injOn,
          src_mem := fun {a} ha ↦ by
            change fV (G₁.src a) ∈ C.vertexSet
            rw [← hsrc a (hpreE ha), ← (hCH.2.2 (fE a) ha).1]; exact C.src_mem ha
          tgt_mem := fun {a} ha ↦ by
            change fV (G₁.tgt a) ∈ C.vertexSet
            rw [← htgt a (hpreE ha), ← (hCH.2.2 (fE a) ha).2]; exact C.tgt_mem ha
          simple_nonloop := fun ha₁ ha₂ hs ht hne ↦
            G₁.simple_nonloop (hpreE ha₁) (hpreE ha₂) hs ht hne }
      have hC₁G : C₁.IsSubgraph G₁ :=
        ⟨fun u hu ↦ by
          have h := hCH.1 hu; rw [hV] at h; obtain ⟨u', hu', huu'⟩ := h
          cases hfV huu'; exact hu', fun _ ha ↦ hpreE ha, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      have hCV : C.vertexSet = fV '' C₁.vertexSet := by
        ext x; exact ⟨fun hx ↦ by
          have h := hCH.1 hx; rw [hV] at h; obtain ⟨u, _, rfl⟩ := h; exact ⟨u, hx, rfl⟩,
          fun ⟨_, hu, h⟩ ↦ h ▸ hu⟩
      have hCE : C.edgeSet = fE '' C₁.edgeSet := by
        ext e; exact ⟨fun he ↦ by
          have h := hCH.2.1 he; rw [hE] at h; obtain ⟨a, _, rfl⟩ := h; exact ⟨a, he, rfl⟩,
          fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
      exact hno C₁ hC₁G ((emb_isCoherentCycleGraph_iff fV fE hfV hfE hCV hCE
        (fun a ha ↦ (hCH.2.2 (fE a) ha).1.trans (hsrc a (hpreE ha)))
        (fun a ha ↦ (hCH.2.2 (fE a) ha).2.trans (htgt a (hpreE ha)))).mp hCcyc)
  exact and_congr hloop (and_congr hdeg hcyc)

private lemma disjointUnion_not_reachable_inl_inr {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) (u : V₁) (v : V₂) :
    ¬ (G₁.disjointUnion G₂).toGraph.Reachable (Sum.inl u) (Sum.inr v) := by
  intro hr
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  have hwalk : ∀ {a b : V₁ ⊕ V₂}, (G₁.disjointUnion G₂).toGraph.Walk a b →
      (∃ x, a = Sum.inl x) → (∃ y, b = Sum.inr y) → False := by
    intro a b w
    induction w with
    | nil => rintro ⟨_, rfl⟩ ⟨_, h⟩; cases h
    | @cons a b c e he w' ih =>
      rintro ⟨_, rfl⟩ hy
      rw [MPDigraph.toGraph_isLink, MPDigraph.disjointUnion_edgeSet] at he
      rcases he.1 with ⟨e₁, _, rfl⟩ | ⟨e₂, _, rfl⟩
      · simp only [MPDigraph.disjointUnion_src_inl, MPDigraph.disjointUnion_tgt_inl] at he
        rcases he.2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact ih ⟨G₁.tgt e₁, rfl⟩ hy
        · exact ih ⟨G₁.src e₁, rfl⟩ hy
      · simp only [MPDigraph.disjointUnion_src_inr, MPDigraph.disjointUnion_tgt_inr] at he
        rcases he.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  exact hwalk w ⟨u, rfl⟩ ⟨v, rfl⟩

private lemma disjointUnion_reachable_inl_iff {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) {u v : V₁} :
    (G₁.disjointUnion G₂).toGraph.Reachable (Sum.inl u) (Sum.inl v) ↔
      G₁.toGraph.Reachable u v := by
  let H₁ := disjointUnionInlSubgraph G₁ G₂
  have hle : H₁.IsSubgraph (G₁.disjointUnion G₂) :=
    ⟨by rw [MPDigraph.disjointUnion_vertexSet]; exact subset_union_left,
     by rw [MPDigraph.disjointUnion_edgeSet]; exact subset_union_left, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  rw [← emb_reachable_iff (G₁ := G₁) (H₁ := H₁) Sum.inl Sum.inl Sum.inl_injective
    Sum.inl_injective rfl rfl (fun _ _ ↦ MPDigraph.disjointUnion_src_inl G₁ G₂ _)
    (fun _ _ ↦ MPDigraph.disjointUnion_tgt_inl G₁ G₂ _)]
  refine ⟨fun hr ↦ ?_, fun hr ↦ hr.mono hle.toGraph_le⟩
  obtain ⟨hu, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  have hwalk : ∀ {a b : V₁ ⊕ V₂}, (G₁.disjointUnion G₂).toGraph.Walk a b →
      a ∈ V((G₁.disjointUnion G₂).toGraph) →
      ∀ x y : V₁, a = Sum.inl x → b = Sum.inl y → H₁.toGraph.Reachable (Sum.inl x) (Sum.inl y) := by
    intro a b w
    induction w with
    | nil =>
      intro hz x y hx hy; cases hx.symm.trans hy
      rw [hx, MPDigraph.toGraph_vertexSet, MPDigraph.disjointUnion_vertexSet] at hz
      exact Graph.Reachable.refl (by
        rw [MPDigraph.toGraph_vertexSet]; simpa [H₁, disjointUnionInlSubgraph] using hz)
    | @cons a b c e he w' ih =>
      intro _ x y ha hc; subst ha
      have hb : b ∈ V((G₁.disjointUnion G₂).toGraph) := he.right_mem
      rw [MPDigraph.toGraph_isLink, MPDigraph.disjointUnion_edgeSet] at he
      rcases he.1 with ⟨e₁, he₁, rfl⟩ | ⟨e₂, _, rfl⟩
      · have hs1 : H₁.src (Sum.inl e₁) = Sum.inl (G₁.src e₁) :=
          MPDigraph.disjointUnion_src_inl G₁ G₂ e₁
        have ht1 : H₁.tgt (Sum.inl e₁) = Sum.inl (G₁.tgt e₁) :=
          MPDigraph.disjointUnion_tgt_inl G₁ G₂ e₁
        simp only [MPDigraph.disjointUnion_src_inl, MPDigraph.disjointUnion_tgt_inl] at he
        rcases he.2 with ⟨hs, rfl⟩ | ⟨rfl, ht⟩
        · exact (reachable_of_isLink ((H₁.toGraph_isLink _ _ _).mpr
            ⟨⟨e₁, he₁, rfl⟩, Or.inl ⟨hs1.trans hs, ht1⟩⟩)).trans (ih hb (G₁.tgt e₁) y rfl hc)
        · exact (reachable_of_isLink ((H₁.toGraph_isLink _ _ _).mpr
            ⟨⟨e₁, he₁, rfl⟩, Or.inr ⟨hs1, ht1.trans ht⟩⟩)).trans (ih hb (G₁.src e₁) y rfl hc)
      · simp only [MPDigraph.disjointUnion_src_inr, MPDigraph.disjointUnion_tgt_inr] at he
        rcases he.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  exact hwalk w hu u v rfl rfl

private lemma disjointUnion_reachable_inr_iff {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) {u v : V₂} :
    (G₁.disjointUnion G₂).toGraph.Reachable (Sum.inr u) (Sum.inr v) ↔
      G₂.toGraph.Reachable u v := by
  let H₂ := disjointUnionInrSubgraph G₁ G₂
  have hle : H₂.IsSubgraph (G₁.disjointUnion G₂) :=
    ⟨by rw [MPDigraph.disjointUnion_vertexSet]; exact subset_union_right,
     by rw [MPDigraph.disjointUnion_edgeSet]; exact subset_union_right, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  rw [← emb_reachable_iff (G₁ := G₂) (H₁ := H₂) Sum.inr Sum.inr Sum.inr_injective
    Sum.inr_injective rfl rfl (fun _ _ ↦ MPDigraph.disjointUnion_src_inr G₁ G₂ _)
    (fun _ _ ↦ MPDigraph.disjointUnion_tgt_inr G₁ G₂ _)]
  refine ⟨fun hr ↦ ?_, fun hr ↦ hr.mono hle.toGraph_le⟩
  obtain ⟨hu, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  have hwalk : ∀ {a b : V₁ ⊕ V₂}, (G₁.disjointUnion G₂).toGraph.Walk a b →
      a ∈ V((G₁.disjointUnion G₂).toGraph) →
      ∀ x y : V₂, a = Sum.inr x → b = Sum.inr y → H₂.toGraph.Reachable (Sum.inr x) (Sum.inr y) := by
    intro a b w
    induction w with
    | nil =>
      intro hz x y hx hy; cases hx.symm.trans hy
      rw [hx, MPDigraph.toGraph_vertexSet, MPDigraph.disjointUnion_vertexSet] at hz
      exact Graph.Reachable.refl (by
        rw [MPDigraph.toGraph_vertexSet]; simpa [H₂, disjointUnionInrSubgraph] using hz)
    | @cons a b c e he w' ih =>
      intro _ x y ha hc; subst ha
      have hb : b ∈ V((G₁.disjointUnion G₂).toGraph) := he.right_mem
      rw [MPDigraph.toGraph_isLink, MPDigraph.disjointUnion_edgeSet] at he
      rcases he.1 with ⟨e₁, _, rfl⟩ | ⟨e₂, he₂, rfl⟩
      · simp only [MPDigraph.disjointUnion_src_inl, MPDigraph.disjointUnion_tgt_inl] at he
        rcases he.2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
      · have hs2 : H₂.src (Sum.inr e₂) = Sum.inr (G₂.src e₂) :=
          MPDigraph.disjointUnion_src_inr G₁ G₂ e₂
        have ht2 : H₂.tgt (Sum.inr e₂) = Sum.inr (G₂.tgt e₂) :=
          MPDigraph.disjointUnion_tgt_inr G₁ G₂ e₂
        simp only [MPDigraph.disjointUnion_src_inr, MPDigraph.disjointUnion_tgt_inr] at he
        rcases he.2 with ⟨hs, rfl⟩ | ⟨rfl, ht⟩
        · exact (reachable_of_isLink ((H₂.toGraph_isLink _ _ _).mpr
            ⟨⟨e₂, he₂, rfl⟩, Or.inl ⟨hs2.trans hs, ht2⟩⟩)).trans (ih hb (G₂.tgt e₂) y rfl hc)
        · exact (reachable_of_isLink ((H₂.toGraph_isLink _ _ _).mpr
            ⟨⟨e₂, he₂, rfl⟩, Or.inr ⟨hs2, ht2.trans ht⟩⟩)).trans (ih hb (G₂.src e₂) y rfl hc)
  exact hwalk w hu u v rfl rfl

/-- The number of connected components `p_0` is additive under disjoint union of digraphs. -/
theorem p0_disjointUnion {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) :
    (G₁.disjointUnion G₂).p0 = G₁.p0 + G₂.p0 := by
  let H := G₁.disjointUnion G₂
  have h1mem : ∀ x : V(G₁.toGraph), Sum.inl x.1 ∈ V(H.toGraph) := fun x ↦ by
    have hx : x.1 ∈ G₁.vertexSet := (Set.ext_iff.mp G₁.toGraph_vertexSet x.1).mp x.2
    rw [MPDigraph.toGraph_vertexSet, MPDigraph.disjointUnion_vertexSet]
    exact Or.inl ⟨x.1, hx, rfl⟩
  have h2mem : ∀ x : V(G₂.toGraph), Sum.inr x.1 ∈ V(H.toGraph) := fun x ↦ by
    have hx : x.1 ∈ G₂.vertexSet := (Set.ext_iff.mp G₂.toGraph_vertexSet x.1).mp x.2
    rw [MPDigraph.toGraph_vertexSet, MPDigraph.disjointUnion_vertexSet]
    exact Or.inr ⟨x.1, hx, rfl⟩
  let toF : G₁.toGraph.toSimpleGraph.ConnectedComponent ⊕
      G₂.toGraph.toSimpleGraph.ConnectedComponent →
      H.toGraph.toSimpleGraph.ConnectedComponent :=
    Sum.elim
      (Quot.lift (fun x ↦ H.toGraph.toSimpleGraph.connectedComponentMk ⟨Sum.inl x.1, h1mem x⟩)
        fun _ _ hab ↦ by
          rw [Graph.toSimpleGraph_connectedComponentMk_eq_iff, disjointUnion_reachable_inl_iff]
          exact Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp (Quot.sound hab))
      (Quot.lift (fun x ↦ H.toGraph.toSimpleGraph.connectedComponentMk ⟨Sum.inr x.1, h2mem x⟩)
        fun _ _ hab ↦ by
          rw [Graph.toSimpleGraph_connectedComponentMk_eq_iff, disjointUnion_reachable_inr_iff]
          exact Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp (Quot.sound hab))
  let invF : H.toGraph.toSimpleGraph.ConnectedComponent →
      G₁.toGraph.toSimpleGraph.ConnectedComponent ⊕
        G₂.toGraph.toSimpleGraph.ConnectedComponent :=
    Quot.lift (fun x : V(H.toGraph) ↦
      match x with
      | ⟨Sum.inl v, hv⟩ =>
        Sum.inl (G₁.toGraph.toSimpleGraph.connectedComponentMk ⟨v, by
          rw [MPDigraph.toGraph_vertexSet] at hv ⊢
          rw [MPDigraph.disjointUnion_vertexSet] at hv; simpa using hv⟩)
      | ⟨Sum.inr v, hv⟩ =>
        Sum.inr (G₂.toGraph.toSimpleGraph.connectedComponentMk ⟨v, by
          rw [MPDigraph.toGraph_vertexSet] at hv ⊢
          rw [MPDigraph.disjointUnion_vertexSet] at hv; simpa using hv⟩))
      (fun a b hab ↦ by
        have hr : H.toGraph.Reachable a.1 b.1 :=
          Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp (Quot.sound hab)
        rcases a with ⟨va | va, hva⟩ <;> rcases b with ⟨vb | vb, hvb⟩
        · exact congrArg Sum.inl (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
            ((disjointUnion_reachable_inl_iff G₁ G₂).mp hr))
        · exact absurd hr (disjointUnion_not_reachable_inl_inr G₁ G₂ va vb)
        · exact absurd hr.symm (disjointUnion_not_reachable_inl_inr G₁ G₂ vb va)
        · exact congrArg Sum.inr (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
            ((disjointUnion_reachable_inr_iff G₁ G₂).mp hr)))
  let eqv : (G₁.toGraph.toSimpleGraph.ConnectedComponent ⊕
      G₂.toGraph.toSimpleGraph.ConnectedComponent) ≃
      H.toGraph.toSimpleGraph.ConnectedComponent :=
    { toFun := toF, invFun := invF,
      left_inv := by rintro (c | c) <;> exact Quot.inductionOn c fun _ ↦ rfl
      right_inv := fun c ↦ Quot.inductionOn c fun x ↦ by rcases x with ⟨_ | _, _⟩ <;> rfl }
  have : Finite V(G₁.toGraph) := by
    rw [MPDigraph.toGraph_vertexSet]; exact G₁.vertexSet_finite.to_subtype
  have : Finite V(G₂.toGraph) := by
    rw [MPDigraph.toGraph_vertexSet]; exact G₂.vertexSet_finite.to_subtype
  have : Finite G₁.toGraph.toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ G₁.toGraph.connectedComponentEquiv
  have : Finite G₂.toGraph.toSimpleGraph.ConnectedComponent :=
    Finite.of_equiv _ G₂.toGraph.connectedComponentEquiv
  rw [MPDigraph.p0_def, MPDigraph.p0_def, MPDigraph.p0_def,
    Graph.componentCount_eq_natCard_toSimpleGraph,
    Graph.componentCount_eq_natCard_toSimpleGraph,
    Graph.componentCount_eq_natCard_toSimpleGraph,
    ← Nat.card_congr eqv, Nat.card_sum]

private lemma disjointUnion_isMultipathSet_iff {V₁ E₁ V₂ E₂ : Type*}
    (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂) (I₁ : Set E₁) (I₂ : Set E₂) :
    (G₁.disjointUnion G₂).IsMultipathSet (Sum.inl '' I₁ ∪ Sum.inr '' I₂) ↔
      G₁.IsMultipathSet I₁ ∧ G₂.IsMultipathSet I₂ := by
  let H := G₁.disjointUnion G₂
  let H₁ := disjointUnionInlSubgraph G₁ G₂
  let H₂ := disjointUnionInrSubgraph G₁ G₂
  have h1sub : H₁.IsSubgraph H :=
    ⟨by rw [MPDigraph.disjointUnion_vertexSet]; exact subset_union_left,
     by rw [MPDigraph.disjointUnion_edgeSet]; exact subset_union_left, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have h2sub : H₂.IsSubgraph H :=
    ⟨by rw [MPDigraph.disjointUnion_vertexSet]; exact subset_union_right,
     by rw [MPDigraph.disjointUnion_edgeSet]; exact subset_union_right, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hVdisj : Disjoint H₁.vertexSet H₂.vertexSet := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  have hEunion : H.edgeSet = H₁.edgeSet ∪ H₂.edgeSet := MPDigraph.disjointUnion_edgeSet G₁ G₂
  let J : Set (E₁ ⊕ E₂) := Sum.inl '' I₁ ∪ Sum.inr '' I₂
  rw [MPDigraph.isMultipathSet_iff_of_disjoint_components h1sub h2sub hVdisj hEunion J]
  have hsubJ : J ⊆ H.edgeSet ↔ I₁ ⊆ G₁.edgeSet ∧ I₂ ⊆ G₂.edgeSet := by
    simp only [J, H, MPDigraph.disjointUnion_edgeSet, Set.subset_def]
    refine ⟨fun h ↦ ⟨fun e he ↦ by simpa using h (Sum.inl e) (Or.inl ⟨e, he, rfl⟩),
      fun e he ↦ by simpa using h (Sum.inr e) (Or.inr ⟨e, he, rfl⟩)⟩, ?_⟩
    rintro ⟨h1, h2⟩ (e | e) he
    · rcases he with ⟨a, ha, hae⟩ | ⟨_, _, hae⟩
      · cases hae; exact Or.inl ⟨e, h1 e ha, rfl⟩
      · cases hae
    · rcases he with ⟨_, _, hae⟩ | ⟨a, ha, hae⟩
      · cases hae
      · cases hae; exact Or.inr ⟨e, h2 e ha, rfl⟩
  have hJ1 : J ∩ H₁.edgeSet = Sum.inl '' (I₁ ∩ G₁.edgeSet) := by
    ext (e | e) <;> simp [J, H₁, disjointUnionInlSubgraph]
  have hJ2 : J ∩ H₂.edgeSet = Sum.inr '' (I₂ ∩ G₂.edgeSet) := by
    ext (e | e) <;> simp [J, H₂, disjointUnionInrSubgraph]
  have hmp1 : H₁.IsMultipathSet (J ∩ H₁.edgeSet) ↔ (G₁.restrictEdges I₁).IsMultipathGraph := by
    rw [MPDigraph.isMultipathSet_def, and_iff_right inter_subset_right]
    refine emb_isMultipathGraph_iff Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective
      (by simp [H₁, disjointUnionInlSubgraph])
      (by rw [MPDigraph.restrictEdges_edgeSet, MPDigraph.restrictEdges_edgeSet, hJ1]
          ext (e | e) <;> simp [H₁, disjointUnionInlSubgraph, and_comm])
      (fun e _ ↦ by
        rw [MPDigraph.restrictEdges_src, MPDigraph.restrictEdges_src]
        exact MPDigraph.disjointUnion_src_inl G₁ G₂ e)
      (fun e _ ↦ by
        rw [MPDigraph.restrictEdges_tgt, MPDigraph.restrictEdges_tgt]
        exact MPDigraph.disjointUnion_tgt_inl G₁ G₂ e)
  have hmp2 : H₂.IsMultipathSet (J ∩ H₂.edgeSet) ↔ (G₂.restrictEdges I₂).IsMultipathGraph := by
    rw [MPDigraph.isMultipathSet_def, and_iff_right inter_subset_right]
    refine emb_isMultipathGraph_iff Sum.inr Sum.inr Sum.inr_injective Sum.inr_injective
      (by simp [H₂, disjointUnionInrSubgraph])
      (by rw [MPDigraph.restrictEdges_edgeSet, MPDigraph.restrictEdges_edgeSet, hJ2]
          ext (e | e) <;> simp [H₂, disjointUnionInrSubgraph, and_comm])
      (fun e _ ↦ by
        rw [MPDigraph.restrictEdges_src, MPDigraph.restrictEdges_src]
        exact MPDigraph.disjointUnion_src_inr G₁ G₂ e)
      (fun e _ ↦ by
        rw [MPDigraph.restrictEdges_tgt, MPDigraph.restrictEdges_tgt]
        exact MPDigraph.disjointUnion_tgt_inr G₁ G₂ e)
  rw [hsubJ, hmp1, hmp2, MPDigraph.isMultipathSet_def, MPDigraph.isMultipathSet_def]
  tauto

/-- Remark `rem:multChar`: the graded Euler characteristic of multipath cohomology is
multiplicative under disjoint union of digraphs. -/
theorem rem_multChar {V₁ E₁ V₂ E₂ : Type*} (G₁ : MPDigraph V₁ E₁) (G₂ : MPDigraph V₂ E₂)
    (R : Type u) {A : Type v} [CommRing R] [IsDomain R] [Ring A] [Algebra R A] [Module.Finite R A]
    (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    chiMu (G₁.disjointUnion G₂) R 𝒜 = chiMu G₁ R 𝒜 * chiMu G₂ R 𝒜 := by
  classical
  have : Finite G₁.PathPoset := finite_pathPoset G₁
  have : Finite G₂.PathPoset := finite_pathPoset G₂
  have : Finite (G₁.disjointUnion G₂).PathPoset := finite_pathPoset (G₁.disjointUnion G₂)
  let : Fintype G₁.PathPoset := Fintype.ofFinite G₁.PathPoset
  let : Fintype G₂.PathPoset := Fintype.ofFinite G₂.PathPoset
  let : Fintype (G₁.disjointUnion G₂).PathPoset :=
    Fintype.ofFinite (G₁.disjointUnion G₂).PathPoset
  let e : G₁.PathPoset × G₂.PathPoset ≃ (G₁.disjointUnion G₂).PathPoset :=
    { toFun := fun p ↦
        ⟨Sum.inl '' p.1.1 ∪ Sum.inr '' p.2.1,
          (disjointUnion_isMultipathSet_iff G₁ G₂ p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2⟩⟩
      invFun := fun I ↦
        have hEq : I.1 = Sum.inl '' (Sum.inl ⁻¹' I.1) ∪ Sum.inr '' (Sum.inr ⁻¹' I.1) := by
          ext (a | a) <;> simp
        have hmp := (disjointUnion_isMultipathSet_iff G₁ G₂ (Sum.inl ⁻¹' I.1) (Sum.inr ⁻¹' I.1)).mp
          (hEq ▸ I.2)
        (⟨Sum.inl ⁻¹' I.1, hmp.1⟩, ⟨Sum.inr ⁻¹' I.1, hmp.2⟩)
      left_inv := fun ⟨⟨I₁, _⟩, ⟨I₂, _⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> ext x <;> simp
      right_inv := fun ⟨I, _⟩ ↦ by apply Subtype.ext; ext (a | a) <;> simp }
  rw [eq_chiMu_sum, eq_chiMu_sum, eq_chiMu_sum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul_sum, ← Finset.sum_product', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨I₁, I₂⟩ _ ↦ ?_
  have hfin1 : I₁.1.Finite := G₁.edgeSet_finite.subset I₁.2.1
  have hfin2 : I₂.1.Finite := G₂.edgeSet_finite.subset I₂.2.1
  have hdisj : Disjoint (Sum.inl '' I₁.1 : Set (E₁ ⊕ E₂)) (Sum.inr '' I₂.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  have hcard : (Sum.inl '' I₁.1 ∪ Sum.inr '' I₂.1 : Set (E₁ ⊕ E₂)).ncard =
      I₁.1.ncard + I₂.1.ncard := by
    rw [Set.ncard_union_eq hdisj (hfin1.image _) (hfin2.image _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have hp0 : ((G₁.disjointUnion G₂).restrictEdges (Sum.inl '' I₁.1 ∪ Sum.inr '' I₂.1)).p0 =
      (G₁.restrictEdges I₁.1).p0 + (G₂.restrictEdges I₂.1).p0 := by
    rw [disjointUnion_restrictEdges, p0_disjointUnion]
  change (-1 : LaurentPolynomial ℤ) ^ (Sum.inl '' I₁.1 ∪ Sum.inr '' I₂.1 : Set (E₁ ⊕ E₂)).ncard *
      (qdimAlg R 𝒜) ^
        ((G₁.disjointUnion G₂).restrictEdges (Sum.inl '' I₁.1 ∪ Sum.inr '' I₂.1)).p0 = _
  rw [hcard, hp0, pow_add, pow_add]
  ring

/-! ### 4. Theorem 6.3 (`thm:intro-chi`): Decategorification for MP-Forests -/

/-- For a directed forest `G` and any edge subset `I \subseteq E(G)`, restricting to `I` satisfies
`p_0(G|_I) + |I| = p_0(G) + |E(G)|`. -/
theorem p0_restrictEdges_of_isForest {V E : Type*} (G : MPDigraph V E) (hF : G.IsForest)
    {I : Set E} (hI : I ⊆ G.edgeSet) :
    (G.restrictEdges I).p0 + I.ncard = G.p0 + G.edgeSet.ncard := by
  have hle : (G.restrictEdges I).toGraph ≤ G.toGraph :=
    (G.restrictEdges_isSpanningSubgraph I).1.toGraph_le
  have hFI : (G.restrictEdges I).toGraph.IsForest := hF.anti hle
  have : Finite V(G.toGraph) := by
    rw [MPDigraph.toGraph_vertexSet]; exact G.vertexSet_finite.to_subtype
  have : Finite V((G.restrictEdges I).toGraph) := by
    rw [MPDigraph.toGraph_vertexSet, MPDigraph.restrictEdges_vertexSet]
    exact G.vertexSet_finite.to_subtype
  have h1 := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have h2 := hFI.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [MPDigraph.toGraph_vertexSet, MPDigraph.toGraph_edgeSet, ← MPDigraph.p0_def] at h1
  rw [MPDigraph.toGraph_vertexSet, MPDigraph.toGraph_edgeSet, MPDigraph.restrictEdges_vertexSet,
    MPDigraph.restrictEdges_edgeSet, Set.inter_eq_right.mpr hI, ← MPDigraph.p0_def] at h2
  omega

/-- Special case for a directed tree `G` (L1657): for any edge subset `I \subseteq E(G)`,
`p_0(G|_I) = |E(G)| - |I| + 1`. -/
theorem p0_restrictEdges_of_isTree {V E : Type*} (G : MPDigraph V E) (hT : G.IsTree)
    {I : Set E} (hI : I ⊆ G.edgeSet) :
    (G.restrictEdges I).p0 = G.edgeSet.ncard - I.ncard + 1 := by
  have h1 := p0_restrictEdges_of_isForest G hT.isForest hI
  have hp0 : G.p0 = 1 := by
    rw [MPDigraph.p0_def, Graph.componentCount_eq_one_iff]; exact hT.connected
  have hle : I.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard hI G.edgeSet_finite
  omega

/-- Theorem 6.3 / Theorem `thm:intro-chi`: for any MP-forest `G`, the graded Euler
characteristic of multipath cohomology is obtained from the Tutte polynomial of the multipath
matroid `M_G` by evaluating at `(1 - \alpha, 1)`, where `\alpha = \qdim(A)`. -/
theorem thm_decategorification {V E : Type*} (G : MPDigraph V E)
    (hF : G.IsForest) (hG : G.IsMPDigraph)
    (R : Type u) {A : Type v} [CommRing R] [IsDomain R] [Ring A] [Algebra R A] [Module.Finite R A]
    (𝒜 : ℤ → Submodule R A) [DirectSum.Decomposition 𝒜] :
    chiMu G R 𝒜 =
      (-1 : LaurentPolynomial ℤ) ^ (G.multipathMatroid hG).rank *
      (qdimAlg R 𝒜) ^ (G.edgeSet.ncard - (G.multipathMatroid hG).rank) *
      (qdimAlg R 𝒜) ^ G.p0 *
      MvPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ))
        ![1 - qdimAlg R 𝒜, 1] (G.multipathMatroid hG).tuttePoly := by
  classical
  let M := G.multipathMatroid hG
  let α : LaurentPolynomial ℤ := qdimAlg R 𝒜
  have : M.Finite := G.multipathMatroid_finite hG
  have : Finite {B : Set E // B ⊆ M.E} := M.ground_finite.powerset.to_subtype
  have : Finite G.PathPoset := finite_pathPoset G
  let : Fintype {B : Set E // B ⊆ M.E} := Fintype.ofFinite _
  let : Fintype G.PathPoset := Fintype.ofFinite G.PathPoset
  have hME : M.E = G.edgeSet := G.multipathMatroid_ground hG
  have hrank_le : M.rank ≤ G.edgeSet.ncard := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    rw [← Matroid.IsBase.ncard_eq_rank hB, ← hME]
    exact Set.ncard_le_ncard (Matroid.IsBase.subset_ground hB) M.ground_finite
  rw [eq_chiMu_sum, finsum_eq_sum_of_fintype, Matroid.tuttePoly_def, finsum_eq_sum_of_fintype]
  have heval :
      MvPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) ![1 - α, 1]
        (∑ B : {B : Set E // B ⊆ M.E},
          (MvPolynomial.X 0 - 1) ^ M.corank B.1 * (MvPolynomial.X 1 - 1) ^ M.nullity B.1) =
      ∑ B : {B : Set E // B ⊆ M.E},
        (-α) ^ M.corank B.1 * (if M.nullity B.1 = 0 then (1 : LaurentPolynomial ℤ) else 0) := by
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPolynomial ℤ)) ![1 - α, 1]
    change φ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [φ, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_sub_cancel_left, sub_self, zero_pow_eq]
  rw [heval, Finset.mul_sum]
  symm
  calc
    ∑ B : {B : Set E // B ⊆ M.E},
        (-1 : LaurentPolynomial ℤ) ^ M.rank * α ^ (G.edgeSet.ncard - M.rank) * α ^ G.p0 *
          ((-α) ^ M.corank B.1 * (if M.nullity B.1 = 0 then 1 else 0))
      = ∑ B ∈ Finset.univ.filter (fun B : {B : Set E // B ⊆ M.E} ↦ M.Indep B.1),
          (-1 : LaurentPolynomial ℤ) ^ B.1.ncard * α ^ (G.restrictEdges B.1).p0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        have hnull : M.nullity B.1 = 0 ↔ M.Indep B.1 :=
          M.nullity_eq_zero_iff_indep B.2 (M.set_finite B.1 B.2)
        simp only [hnull]
        split_ifs with hB
        · rw [mul_one]
          have hrk : M.rk B.1 = B.1.ncard := hB.rk_eq_ncard
          have hcorank : M.corank B.1 = M.rank - B.1.ncard := by rw [M.corank_def, hrk]
          have hB_le : B.1.ncard ≤ M.rank := by rw [← hrk]; exact M.rk_le_rank B.1
          have hBG : B.1 ⊆ G.edgeSet := by rw [← hME]; exact B.2
          have hp0 := p0_restrictEdges_of_isForest G hF hBG
          have hneg : (-α) ^ M.corank B.1 =
              (-1 : LaurentPolynomial ℤ) ^ M.corank B.1 * α ^ M.corank B.1 := by
            rw [show -α = (-1 : LaurentPolynomial ℤ) * α by ring, mul_pow]
          have hsign :
              (-1 : LaurentPolynomial ℤ) ^ M.rank * (-1) ^ M.corank B.1 =
                (-1 : LaurentPolynomial ℤ) ^ B.1.ncard := by
            rw [hcorank, ← pow_add,
              show M.rank + (M.rank - B.1.ncard) = B.1.ncard + 2 * (M.rank - B.1.ncard) by omega,
              pow_add, pow_mul]
            simp
          have hexp :
              α ^ (G.edgeSet.ncard - M.rank) * α ^ G.p0 * α ^ M.corank B.1 =
                α ^ (G.restrictEdges B.1).p0 := by
            rw [hcorank, ← pow_add, ← pow_add,
              show G.edgeSet.ncard - M.rank + G.p0 + (M.rank - B.1.ncard) =
                (G.restrictEdges B.1).p0 by omega]
          rw [hneg]
          calc
            (-1 : LaurentPolynomial ℤ) ^ M.rank * α ^ (G.edgeSet.ncard - M.rank) * α ^ G.p0 *
                ((-1 : LaurentPolynomial ℤ) ^ M.corank B.1 * α ^ M.corank B.1)
                = ((-1 : LaurentPolynomial ℤ) ^ M.rank * (-1) ^ M.corank B.1) *
                    (α ^ (G.edgeSet.ncard - M.rank) * α ^ G.p0 * α ^ M.corank B.1) := by ring
            _ = (-1 : LaurentPolynomial ℤ) ^ B.1.ncard * α ^ (G.restrictEdges B.1).p0 := by
                  rw [hsign, hexp]
        · simp
    _ = ∑ I : G.PathPoset,
          (-1 : LaurentPolynomial ℤ) ^ I.1.ncard * α ^ (G.restrictEdges I.1).p0 := by
        refine Finset.sum_bij
          (fun (B : {B : Set E // B ⊆ M.E}) hB ↦
            (⟨B.1, (G.multipathMatroid_indep_iff hG B.1).mp (Finset.mem_filter.mp hB).2⟩ :
              G.PathPoset))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : G.PathPoset ↦ x.1) h))
          (fun I _ ↦ ⟨⟨I.1, hME ▸ I.2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.multipathMatroid_indep_iff hG I.1).mpr I.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)

end Papers.arxiv_2409_14528
